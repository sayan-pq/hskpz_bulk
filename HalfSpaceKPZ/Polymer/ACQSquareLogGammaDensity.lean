module

public import HalfSpaceKPZ.Polymer.ACQLogGammaReduction
public import HalfSpaceKPZ.Polymer.GeometricRSKAnchorDensity
public import HalfSpaceKPZ.Polymer.PolymerAnchorStrip

/-! # The exact square log-gamma Laplace integral in gRSK coordinates -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem squareGRSKCorner_eq_partition (n : ℕ) (w : Site → ℝ)
    (W : GRSKRectangle (n+1) (n+1))
    (hW : ∀ p, (W p).val = w (verticalAnchorEmbedding 0 (n+1) p)) :
    (geometricRSKRectangle (n+1) (n+1) W (Fin.last n, Fin.last n)).val =
      partition w (0,0) (n,n) := by
  have h := grskPrefixProduct_one_eq_stripFlagMinor W (Fin.last n) (Fin.last n)
  rw [grskPrefixProduct,grskPrefix_last] at h
  change grskDiagonalProduct _ _ _ 1 = stripFlagMinor (grskRows W le_rfl) 1 (n+1) at h
  have hcorner : grskDiagonalProduct (geometricRSKRectangle (n+1) (n+1) W)
      (Fin.last n) (Fin.last n) 1 =
      (geometricRSKRectangle (n+1) (n+1) W (Fin.last n, Fin.last n)).val := by
    simp [grskDiagonalProduct,grskDiagonalCell]
    rfl
  rw [hcorner,grskRows_eq_verticalStripRows W hW,stripFlagMinor_one _ (by omega) le_rfl] at h
  have hi : (⟨n+1-1,by omega⟩ : Fin (n+1)) = Fin.last n := Fin.ext (by simp)
  rw [hi,verticalStripTransfer_apply_eq_partition] at h
  simpa only [Fin.val_last,zero_add] using h

private theorem map_squareLogGammaInput (n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    (environmentLaw θ).map (fun ω (p : Fin (n+1) × Fin (n+1)) ↦
      Real.log (bulkWeight ω (verticalAnchorEmbedding 0 (n+1) p))) =
      (Measure.pi (fun _ : Fin (n+1) × Fin (n+1) ↦ inverseGammaMeasure (2 * θ))).map
        (fun x p ↦ Real.log (1 * x p)) := by
  let a := verticalAnchorEmbedding 0 (n+1)
  let _ := isProbabilityMeasure_environmentLaw hθ
  let _ := isProbabilityMeasure_inverseGammaMeasure (mul_pos two_pos hθ)
  have hi := (iIndepFun_environment_coordinates hθ).precomp
    (Sum.inl_injective.comp a.injective : Function.Injective ((Sum.inl : Site → Site ⊕ ℤ) ∘ a))
  have h := hi.map_fun_eq_pi_map (fun p ↦ (measurable_environment_bulkWeight (a p)).aemeasurable)
  change (environmentLaw θ).map (fun ω p ↦ bulkWeight ω (a p)) =
    Measure.pi (fun p ↦ (environmentLaw θ).map (fun ω ↦ bulkWeight ω (a p))) at h
  simp_rw [map_environment_bulkWeight hθ] at h
  have mlog : Measurable (fun (x : (Fin (n+1) × Fin (n+1)) → ℝ) p ↦ Real.log (1*x p)) :=
    Measurable.of_eval fun p ↦ ((measurable_pi_apply p).const_mul 1).log
  rw [← h,Measure.map_map mlog (Measurable.of_eval fun p ↦ measurable_environment_bulkWeight (a p))]
  simp [Function.comp_def,a]

/-- The Laplace transform of an inclusive square polymer is an integral
against the explicit two-pattern gRSK density in logarithmic coordinates. -/
theorem squareLogGammaLaplace_eq_grsk_integral (n : ℕ) {θ : ℝ} (hθ : 0 < θ) (u : ℝ) :
    (∫ ω, exp (-(u*partition (bulkWeight ω) (0,0) (n,n))) ∂environmentLaw θ) =
      ∫ x : (Fin (n+1) × Fin (n+1)) → ℝ, exp (-(u*exp (x (Fin.last n,Fin.last n)))) ∂
        (volume.withDensity (fun x ↦ grskFullOutputDensity θ (expArray x))) := by
  let a := verticalAnchorEmbedding 0 (n+1)
  let A (ω : Environment) (p : Fin (n+1) × Fin (n+1)) := Real.log (bulkWeight ω (a p))
  let g := grskLogged (geometricRSKRectangle (n+1) (n+1))
  let test (x : (Fin (n+1) × Fin (n+1)) → ℝ) := exp (-(u*exp (x (Fin.last n,Fin.last n))))
  have mA : Measurable A := Measurable.of_eval fun p ↦ (measurable_environment_bulkWeight (a p)).log
  have mg : Measurable g := (measurePreserving_log_geometricRSKRectangle (n+1) (n+1)).measurable
  have mtest : Measurable test := ((measurable_pi_apply _).exp.const_mul u).neg.exp
  have hlaw : (environmentLaw θ).map (g ∘ A) =
      volume.withDensity (fun x ↦ grskFullOutputDensity θ (expArray x)) := by
    rw [← Measure.map_map mg mA,show (environmentLaw θ).map A = _ from map_squareLogGammaInput n hθ]
    exact map_geometricRSK_full_logGamma_density θ hθ
  change _ = ∫ x, test x ∂_
  rw [← hlaw,integral_map (mg.comp mA).aemeasurable mtest.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [ae_bulkWeight_pos hθ] with ω hω
  let W : GRSKRectangle (n+1) (n+1) := fun p ↦ ⟨bulkWeight ω (a p),hω _⟩
  change exp (-(u*partition (bulkWeight ω) (0,0) (n,n))) =
    exp (-(u*exp (logArray (geometricRSKRectangle (n+1) (n+1) (expArray (logArray W)))
      (Fin.last n,Fin.last n))))
  rw [expArray_logArray]
  simp only [logArray]
  rw [exp_log ((geometricRSKRectangle (n+1) (n+1) W) _).property,
    squareGRSKCorner_eq_partition n (bulkWeight ω) W (fun _ ↦ rfl)]

end HalfSpaceKPZ.Polymer

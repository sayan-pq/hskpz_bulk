module

public import HalfSpaceKPZ.Polymer.BarraquandWangFiniteArrays
public import HalfSpaceKPZ.Polymer.PolymerAnchorStrip
public import HalfSpaceKPZ.Polymer.WhittakerRectangularDensity

/-! # The exceptional-row rectangle side of the finite Barraquand–Wang transform -/

noncomputable section

public section

open MeasureTheory

namespace HalfSpaceKPZ.Polymer

/-- Index the physical rectangle by gRSK rows pointing up and columns pointing right. -/
@[expose] def wallTailRectangleCoordinates {T m : ℤ} (hw : 0 ≤ T-m) (hh : 0 ≤ T+m) :
    (Fin ((T+m).toNat+1) × Fin ((T-m).toNat+1)) ≃ wallTailRectangle T m where
  toFun p := ⟨(p.2.val,p.1.val), by
    have h₁ := p.1.isLt
    have h₂ := p.2.isLt
    simp only [wallTailRectangle, Finset.mem_product, Finset.mem_Icc]
    omega⟩
  invFun v := ⟨⟨v.val.2.toNat, by
      have h := v.property
      simp only [wallTailRectangle, Finset.mem_product, Finset.mem_Icc] at h
      omega⟩,⟨v.val.1.toNat, by
      have h := v.property
      simp only [wallTailRectangle, Finset.mem_product, Finset.mem_Icc] at h
      omega⟩⟩
  left_inv p := by
    apply Prod.ext <;> apply Fin.ext <;> simp
  right_inv v := by
    apply Subtype.val_injective
    have h := v.property
    simp only [wallTailRectangle, Finset.mem_product, Finset.mem_Icc] at h
    exact Prod.ext (Int.toNat_of_nonneg h.1.1) (Int.toNat_of_nonneg h.2.1)

/-- The special parameter is assigned to the bottom gRSK row. -/
@[expose] def wallTailRectangleRowParameter (r : ℕ) (θ a : ℝ) (i : Fin (r+1)) : ℝ :=
  if i.val = 0 then a-θ else θ

private theorem wallTailRectangleRowParameter_add (r : ℕ) (θ a : ℝ) (i : Fin (r+1)) :
    wallTailRectangleRowParameter r θ a i + θ = if i.val = 0 then a else 2*θ := by
  unfold wallTailRectangleRowParameter
  split_ifs <;> ring

private theorem map_wallTailRectangleLaw_coordinates {T m : ℤ} (hw : 0 ≤ T-m) (hh : 0 ≤ T+m)
    {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a) :
    (wallTailRectangleLaw T m θ a).map (fun w p => w (wallTailRectangleCoordinates hw hh p)) =
      Measure.pi (fun p : Fin ((T+m).toNat+1) × Fin ((T-m).toNat+1) =>
        inverseGammaMeasure (wallTailRectangleRowParameter (T+m).toNat θ a p.1 + θ)) := by
  let V (v : wallTailRectangle T m) := inverseGammaMeasure (if v.val.2 = 0 then a else 2*θ)
  let _ (v : wallTailRectangle T m) : IsProbabilityMeasure (V v) :=
    isProbabilityMeasure_inverseGammaMeasure (by split_ifs <;> positivity)
  let e := wallTailRectangleCoordinates hw hh
  change (Measure.pi V).map (fun w p => w (e p)) = _
  rw [← Measure.infinitePi_eq_pi, Measure.map_infinitePi_infinitePi_of_inj e.injective,
    Measure.infinitePi_eq_pi]
  congr 1
  funext p
  rw [wallTailRectangleRowParameter_add]
  simp [V,e,wallTailRectangleCoordinates]

/-- The corner of a rectangular gRSK output equals the inclusive one-path lattice partition. -/
theorem grskRectangleCorner_eq_partition (r c : ℕ) (w : Site → ℝ)
    (W : GRSKRectangle (r+1) (c+1)) (hW : ∀ p, (W p).val = w (p.2.val,p.1.val)) :
    (geometricRSKRectangle (r+1) (c+1) W (Fin.last r,Fin.last c)).val =
      partition w (0,0) (c,r) := by
  have h := grskPrefixProduct_one_eq_stripFlagMinor W (Fin.last r) (Fin.last c)
  rw [grskPrefixProduct,grskPrefix_last] at h
  change grskDiagonalProduct _ _ _ 1 = stripFlagMinor (grskRows W le_rfl) 1 (c+1) at h
  have hcorner : grskDiagonalProduct (geometricRSKRectangle (r+1) (c+1) W)
      (Fin.last r) (Fin.last c) 1 =
      (geometricRSKRectangle (r+1) (c+1) W (Fin.last r,Fin.last c)).val := by
    simp [grskDiagonalProduct,grskDiagonalCell]
    rfl
  have hrows : grskRows W le_rfl = verticalStripRows w 0 0 (r+1) (c+1) := by
    unfold grskRows verticalStripRows
    congr 1
    funext i j
    rw [hW]
    simp
  rw [hcorner,hrows,stripFlagMinor_one _ (by omega) le_rfl] at h
  have hi : (⟨c+1-1,by omega⟩ : Fin (c+1)) = Fin.last c := Fin.ext (by simp)
  rw [hi,verticalStripTransfer_apply_eq_partition] at h
  simpa only [Fin.val_last,zero_add] using h

private theorem ae_wallTailRectangleLaw_pos (T m : ℤ) {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a) :
    ∀ᵐ w ∂wallTailRectangleLaw T m θ a, ∀ v, 0 < w v := by
  let shape (v : wallTailRectangle T m) : ℝ := if v.val.2 = 0 then a else 2*θ
  let _ (v : wallTailRectangle T m) : IsProbabilityMeasure (inverseGammaMeasure (shape v)) :=
    isProbabilityMeasure_inverseGammaMeasure (by unfold shape; split_ifs <;> positivity)
  rw [ae_all_iff]
  intro v
  exact (measurePreserving_eval (fun u => inverseGammaMeasure (shape u)) v).quasiMeasurePreserving.ae
    (inverseGammaMeasure_ae_pos (shape v))

/-- The finite exceptional-row Laplace transform is the exact corner integral against the
rectangular Whittaker density. The weight is `exp (-u exp (x_corner))` in log coordinates. -/
theorem wallTailRectangleLaplace_eq_grsk_integral {T m : ℤ} (hw : 0 ≤ T-m) (hh : 0 ≤ T+m)
    {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a) (u : ℝ) :
    let r := (T+m).toNat
    let c := (T-m).toNat
    (∫ w, Real.exp (-(u*wallTailRectangleObservable T m w)) ∂wallTailRectangleLaw T m θ a) =
      ∫ x : (Fin (r+1) × Fin (c+1)) → ℝ, Real.exp (-(u*Real.exp (x (Fin.last r,Fin.last c)))) ∂
        (volume.withDensity (fun x => grskRectangularSpectralDensity
          (wallTailRectangleRowParameter r θ a) (fun _ => θ) (expArray x))) := by
  let r := (T+m).toNat
  let c := (T-m).toNat
  let e := wallTailRectangleCoordinates hw hh
  let A (w : wallTailRectangle T m → ℝ) (p : Fin (r+1) × Fin (c+1)) := w (e p)
  let L (x : (Fin (r+1) × Fin (c+1)) → ℝ) (p : Fin (r+1) × Fin (c+1)) := Real.log (x p)
  let G := grskLogged (geometricRSKRectangle (r+1) (c+1))
  let test (x : (Fin (r+1) × Fin (c+1)) → ℝ) := Real.exp (-(u*Real.exp (x (Fin.last r,Fin.last c))))
  have hshape i j : 0 < wallTailRectangleRowParameter r θ a i + (fun _ : Fin (c+1) => θ) j := by
    change 0 < wallTailRectangleRowParameter r θ a i + θ
    rw [wallTailRectangleRowParameter_add]
    split_ifs <;> positivity
  have mA : Measurable A := Measurable.of_eval fun p => measurable_pi_apply (e p)
  have mL : Measurable L := Measurable.of_eval fun p => (measurable_pi_apply p).log
  have mG : Measurable G := (measurePreserving_log_geometricRSKRectangle (r+1) (c+1)).measurable
  have mtest : Measurable test := ((measurable_pi_apply _).exp.const_mul u).neg.exp
  have hlaw : (wallTailRectangleLaw T m θ a).map (G ∘ (L ∘ A)) =
      volume.withDensity (fun x => grskRectangularSpectralDensity
        (wallTailRectangleRowParameter r θ a) (fun _ => θ) (expArray x)) := by
    rw [← Measure.map_map mG (mL.comp mA), ← Measure.map_map mL mA]
    have hA := map_wallTailRectangleLaw_coordinates hw hh hθ ha
    change (wallTailRectangleLaw T m θ a).map A = _ at hA
    rw [hA]
    exact map_geometricRSK_rectangular_spectral_logGamma_density
      (m := r) (n := c) (wallTailRectangleRowParameter r θ a) (fun _ => θ) hshape
  change _ = ∫ x, test x ∂_
  rw [← hlaw, integral_map (mG.comp (mL.comp mA)).aemeasurable mtest.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [ae_wallTailRectangleLaw_pos T m hθ ha] with w hwpos
  let W : GRSKRectangle (r+1) (c+1) := fun p => ⟨w (e p),hwpos _⟩
  have hW (p : Fin (r+1) × Fin (c+1)) :
      (W p).val = extendFiniteWeights (wallTailRectangle T m) w (p.2.val,p.1.val) := by
    change w (e p) = extendFiniteWeights (wallTailRectangle T m) w (e p).val
    rw [extendFiniteWeights, dite_eq_left (e p).property]
  change Real.exp (-(u*wallTailRectangleObservable T m w)) = Real.exp (-(u*Real.exp
    (logArray (geometricRSKRectangle (r+1) (c+1) (expArray (logArray W))) (Fin.last r,Fin.last c))))
  rw [expArray_logArray]
  simp only [logArray]
  rw [Real.exp_log ((geometricRSKRectangle (r+1) (c+1) W) _).property,
    grskRectangleCorner_eq_partition r c (extendFiniteWeights (wallTailRectangle T m) w) W hW]
  have hr : (r:ℤ) = T+m := Int.toNat_of_nonneg hh
  have hc : (c:ℤ) = T-m := Int.toNat_of_nonneg hw
  rw [hr,hc]
  rfl

/-- The same rectangle transform for the actual exceptional-row environment, with the
aligned physical cutoff and the shape `latticeTheta N + α`. -/
theorem exceptionalWallRectangleLaplace_eq_grsk_integral {N : ℕ} {α t x : ℝ}
    (ha : 1 ≤ latticeTheta N+α) (hwidth : ⌊x*Real.sqrt (N:ℝ)/2⌋ ≤ ⌊t*(N:ℝ)/2⌋)
    (hheight : 0 ≤ ⌊t*(N:ℝ)/2⌋ + ⌊x*Real.sqrt (N:ℝ)/2⌋) (u : ℝ) :
    let T := ⌊t*(N:ℝ)/2⌋
    let m := ⌊x*Real.sqrt (N:ℝ)/2⌋
    let r := (T+m).toNat
    let c := (T-m).toNat
    (∫ z, Real.exp (-(u*unnormalizedExceptionalWallRectangle N t x z))
      ∂(exceptionalRowLaw α N).prod (environmentLaw (latticeTheta N))) =
      ∫ y : (Fin (r+1) × Fin (c+1)) → ℝ, Real.exp (-(u*Real.exp (y (Fin.last r,Fin.last c)))) ∂
        (volume.withDensity (fun y => grskRectangularSpectralDensity
          (wallTailRectangleRowParameter r (latticeTheta N) (latticeTheta N+α))
          (fun _ => latticeTheta N) (expArray y))) := by
  let T := ⌊t*(N:ℝ)/2⌋
  let m := ⌊x*Real.sqrt (N:ℝ)/2⌋
  let θ := latticeTheta N
  let g (v : ℝ) := Real.exp (-(u*v))
  have hθ : 0 < θ := by unfold θ latticeTheta; positivity
  have mg : Measurable g := (measurable_id.const_mul u).neg.exp
  change (∫ z, g (unnormalizedExceptionalWallRectangle N t x z) ∂_) = _
  rw [← integral_map (measurable_unnormalizedExceptionalWallRectangle N t x).aemeasurable
      mg.aestronglyMeasurable, map_unnormalizedExceptionalWallRectangle_eq_rectangle ha t x]
  rw [integral_map (measurable_wallTailRectangleObservable T m).aemeasurable mg.aestronglyMeasurable]
  exact wallTailRectangleLaplace_eq_grsk_integral (sub_nonneg.mpr hwidth) hheight hθ (by linarith) u

end HalfSpaceKPZ.Polymer

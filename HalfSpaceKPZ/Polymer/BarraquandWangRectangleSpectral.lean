module

public import HalfSpaceKPZ.Polymer.BarraquandWangBaxterStripIntegral

/-! # Exact Sklyanin spectral formula for the finite rectangular wall law -/

noncomputable section

public section

open Finset MeasureTheory Real
open scoped ComplexConjugate

set_option maxHeartbeats 500000

namespace HalfSpaceKPZ.Polymer

theorem integrable_bwStripWeight_of_integral_ne_zero {n h : ℕ} (p : ℝ)
    (A B : GRSKAnchorDiag (n+1) → ℂ)
    (hI : (∫ z : BWStrip n h, A (bwStripDiagonal z 0)*bwStripWeight p z*
      B (bwStripDiagonal z (Fin.last h))) ≠ 0) :
    Integrable (fun z : BWStrip n h ↦ A (bwStripDiagonal z 0)*bwStripWeight p z*
      B (bwStripDiagonal z (Fin.last h))) :=
  Integrable.of_integral_ne_zero hI

theorem conj_bwStripRightIterate {n h : ℕ} (p : ℝ)
    {f : GRSKAnchorDiag (n+1) → ℂ} (hf : ∀ x, conj (f x) = f x) (x : GRSKAnchorDiag (n+1)) :
    conj (bwStripRightIterate p h f x) = bwStripRightIterate p h f x := by
  induction h generalizing x with
  | zero => exact hf x
  | succ h ih =>
    simp only [bwStripRightIterate,bwStripRightStep]
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    change conj (bwStripLink p x y * bwStripRightIterate p h f y) = _
    rw [map_mul,ih]
    have h := ofReal_norm_bwStripLink p x y
    rw [← h,Complex.conj_ofReal,h]

theorem integrable_grskImaginaryWhittaker_mul_of_envelope {n : ℕ}
    {f : GRSKAnchorDiag (n+1) → ℂ} (mf : Measurable f)
    (he : Integrable (fun x ↦ ‖f x‖*‖grskImaginaryWhittaker (fun _ ↦ 0) x‖))
    (ξ : Fin (n+1) → ℝ) :
    Integrable (fun x ↦ f x*conj (grskImaginaryWhittaker ξ x)) := by
  have mW : Measurable (grskImaginaryWhittaker ξ) := measurable_grskComplexWhittakerIntegral _
  refine he.mono' (mf.mul (Complex.continuous_conj.measurable.comp mW)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  simp only [norm_mul,Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (norm_grskImaginaryWhittaker_le_zero ξ x) (norm_nonneg _)

theorem conj_bwStripRightIterate_transform {n h : ℕ} {θ ρ : ℝ} (hp : 0 < ρ+2*θ)
    {f : GRSKAnchorDiag (n+1) → ℂ} (mf : Measurable f)
    (he : Integrable (fun x ↦ ‖f x‖*‖grskImaginaryWhittaker (fun _ ↦ 0) x‖))
    (ξ : Fin (n+1) → ℝ) :
    conj (grskWhittakerTransform (bwStripRightIterate (ρ+2*θ) h f) ξ) =
      bwStripSpectralMultiplier h θ ρ ξ * conj (grskWhittakerTransform f ξ) := by
  rw [(bwStripRightIterate_envelope_transform hp mf he).2 ξ]
  simp only [bwStripSpectralMultiplier,map_mul,map_pow,map_prod,← Complex.Gamma_conj,map_add,
    Complex.conj_ofReal,Complex.conj_I,mul_neg,← sub_eq_add_neg]

private theorem integral_wallTailRectangleLaplace_pos {T m : ℤ} {θ α : ℝ}
    (hθ : 0 < θ) (hα : 0 < θ+α) (u : ℝ) (hu : 0 ≤ u)
    (hae : ∀ᵐ w ∂wallTailRectangleLaw T m θ (θ+α), 0 ≤ wallTailRectangleObservable T m w) :
    0 < ∫ w, exp (-(u*wallTailRectangleObservable T m w)) ∂wallTailRectangleLaw T m θ (θ+α) := by
  let P := wallTailRectangleLaw T m θ (θ+α)
  let F (w : wallTailRectangle T m → ℝ) := exp (-(u*wallTailRectangleObservable T m w))
  have : IsProbabilityMeasure P := by
    let _ (v : wallTailRectangle T m) :
      IsProbabilityMeasure (inverseGammaMeasure (if v.val.2 = 0 then θ+α else 2*θ)) :=
      isProbabilityMeasure_inverseGammaMeasure (by split_ifs <;> positivity)
    unfold P wallTailRectangleLaw
    infer_instance
  have mF : Measurable F := (measurable_wallTailRectangleObservable T m).const_mul u |>.neg.exp
  have hF : Integrable F P := (integrable_const (1:ℝ)).mono' mF.aestronglyMeasurable (by
    filter_upwards [hae] with w hw
    unfold F
    rw [norm_of_nonneg (exp_nonneg _),exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hu hw))
  change 0 < ∫ w, F w ∂P
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ exp_nonneg _) hF]
  have hS : Function.support F = Set.univ := by ext w; simp [F,exp_ne_zero]
  rw [hS,measure_univ]
  exact zero_lt_one

private theorem ae_wallTailRectangleObservable_nonneg {T m : ℤ} {θ α : ℝ}
    (hθ : 0 < θ) (hα : 0 < θ+α) :
    ∀ᵐ w ∂wallTailRectangleLaw T m θ (θ+α), 0 ≤ wallTailRectangleObservable T m w := by
  let S (v : wallTailRectangle T m) := if v.val.2 = 0 then θ+α else 2*θ
  let _ (v : wallTailRectangle T m) : IsProbabilityMeasure (inverseGammaMeasure (S v)) :=
    isProbabilityMeasure_inverseGammaMeasure (by unfold S; split_ifs <;> positivity)
  have hp : ∀ᵐ w ∂wallTailRectangleLaw T m θ (θ+α), ∀ v, 0 < w v := by
    rw [ae_all_iff]
    intro v
    exact (measurePreserving_eval (fun i ↦ inverseGammaMeasure (S i)) v).quasiMeasurePreserving.ae
      (inverseGammaMeasure_ae_pos (S v))
  filter_upwards [hp] with w hw
  unfold wallTailRectangleObservable
  have hW (v : Site) : 0 ≤ extendFiniteWeights (wallTailRectangle T m) w v := by
    unfold extendFiniteWeights
    split_ifs with hv
    · exact (hw ⟨v,hv⟩).le
    · exact le_rfl
  unfold partition
  apply Finset.sum_nonneg
  intro v _
  split_ifs
  · exact List.prod_nonneg fun z hz ↦ by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
      exact hW a
  · exact le_rfl

/-- The actual rectangle transform in the Barraquand–Wang comparison is
the Sklyanin spectral pairing with exactly the full-width strip multiplier. -/
theorem wallTailRectangleLaplace_eq_spectral {T m : ℤ} (hm : 0 ≤ m) (hT : m ≤ T)
    {θ α ρ u : ℝ} (hθ : 0 < θ) (hα : 0 < θ+α) (hρ : 0 < ρ) (hu : 0 < u) :
    let n := (T-m).toNat
    let h := (2*m).toNat
    ((∫ w, exp (-(u*wallTailRectangleObservable T m w))
      ∂wallTailRectangleLaw T m θ (θ+α)):ℂ) =
      bwGammaNormalization (T+m).toNat n θ α *
        ∫ ξ, bwStripSpectralMultiplier h θ ρ ξ *
          (grskWhittakerTransform (bwRectangleLeftProfile θ α ρ) ξ *
            conj (grskWhittakerTransform (bwRectangleRightProfile ρ u) ξ)) ∂whittakerSklyaninMeasure n := by
  intro n h
  let A := bwRectangleLeftProfile (n := n) θ α ρ
  let B := bwRectangleRightProfile (n := n) ρ u
  let p := ρ+2*θ
  let R := bwStripRightIterate p h B
  have hp : 0 < p := by dsimp [p]; positivity
  have hA (i : Fin (n+1)) : 0 < (bwRectangleNorthShape θ α ρ i).re := by
    unfold bwRectangleNorthShape
    split_ifs <;> simp only [Complex.ofReal_re] <;> linarith
  have hB (i : Fin (n+1)) : (-(ρ:ℂ)).re < 0 := by simpa using hρ
  have mA : Measurable A := measurable_grskWhittakerNorthProfile _ _
  have mB : Measurable B := measurable_grskWhittakerSouthProfile _ _
  have hLA : MemLp A 2 volume := memLp_grskWhittakerNorthProfile _ hA one_pos
  have hLB : MemLp B 2 volume := memLp_grskWhittakerSouthProfile _ hB hu
  have hLR : MemLp R 2 volume := memLp_bwStripRightIterate hp mB hLB
  have hBE : Integrable (fun y ↦ ‖B y‖*‖grskImaginaryWhittaker (fun _ ↦ 0) y‖) := by
    have he := (integrable_grskWhittakerSouthProfile_imaginary _ hB (fun _ ↦ 0) hu).norm
    simpa only [B,bwRectangleRightProfile,norm_mul,Complex.norm_conj,grskImaginaryWhittaker] using he
  have hSpec := bwStripRightIterate_envelope_transform (h := h) hp mB hBE
  have hRe (d : GRSKAnchorDiag (n+1)) : conj (B d) = B d := by
    unfold B bwRectangleRightProfile grskWhittakerSouthProfile
    rw [map_mul,Complex.conj_ofReal,conj_grskComplexWhittakerIntegral]
    simp only [map_neg,Complex.conj_ofReal]
  have hOrig := wallTailRectangleLaplace_eq_strip hm hT hθ hα ρ hu.le
  change _ = _ * ∫ z : BWStrip n h, A (bwStripDiagonal z 0)*bwStripWeight p z*
    B (bwStripDiagonal z (Fin.last h)) at hOrig
  rw [hOrig]
  congr 1
  have hInt : Integrable (fun z : BWStrip n h ↦ A (bwStripDiagonal z 0)*bwStripWeight p z*
      B (bwStripDiagonal z (Fin.last h))) := by
    apply integrable_bwStripWeight_of_integral_ne_zero
    intro hz
    rw [hz,mul_zero] at hOrig
    have hPos := integral_wallTailRectangleLaplace_pos (T := T) (m := m) hθ hα u hu.le
      (ae_wallTailRectangleObservable_nonneg hθ hα)
    rw [integral_complex_ofReal,← Complex.ofReal_zero,Complex.ofReal_inj] at hOrig
    exact hPos.ne' hOrig
  rw [integral_bwStripWeight_eq_iterate p A B mA mB hInt]
  have hRe' (x : GRSKAnchorDiag (n+1)) : conj (R x) = R x := conj_bwStripRightIterate p hRe x
  rw [show (∫ d, A d*R d) = ∫ d, A d*conj (R d) from
    integral_congr_ae (ae_of_all _ fun d ↦ congrArg (A d*·) (hRe' d).symm)]
  rw [grskWhittakerPlancherel n A R hLA hLR]
  · refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    change grskWhittakerTransform A ξ * conj (grskWhittakerTransform (bwStripRightIterate (ρ+2*θ) h B) ξ) =
      bwStripSpectralMultiplier h θ ρ ξ * (grskWhittakerTransform A ξ * conj (grskWhittakerTransform B ξ))
    rw [conj_bwStripRightIterate_transform hp mB hBE]
    ring
  · exact ae_of_all _ fun ξ ↦
      ⟨integrable_grskWhittakerNorthProfile_imaginary _ hA ξ one_pos,
       integrable_grskImaginaryWhittaker_mul_of_envelope (measurable_bwStripRightIterate p mB) hSpec.1 ξ⟩

/-- Absolute integrability of the exact rectangle spectral integrand. -/
theorem integrable_bwRectangleSpectralIntegrand {T m : ℤ} (hm : 0 ≤ m) (hT : m ≤ T)
    {θ α ρ u : ℝ} (hθ : 0 < θ) (hα : 0 < θ+α) (hρ : 0 < ρ) (hu : 0 < u) :
    let n := (T-m).toNat
    let h := (2*m).toNat
    Integrable (fun ξ ↦ bwStripSpectralMultiplier h θ ρ ξ *
      (grskWhittakerTransform (bwRectangleLeftProfile θ α ρ) ξ *
        conj (grskWhittakerTransform (bwRectangleRightProfile ρ u) ξ))) (whittakerSklyaninMeasure n) := by
  intro n h
  apply Integrable.of_integral_ne_zero
  intro hz
  have hSpec := wallTailRectangleLaplace_eq_spectral hm hT hθ hα hρ hu
  change _ = bwGammaNormalization (T+m).toNat n θ α * _ at hSpec
  rw [hz,mul_zero,integral_complex_ofReal,← Complex.ofReal_zero,Complex.ofReal_inj] at hSpec
  exact (integral_wallTailRectangleLaplace_pos hθ hα u hu.le
    (ae_wallTailRectangleObservable_nonneg hθ hα)).ne' hSpec

end HalfSpaceKPZ.Polymer

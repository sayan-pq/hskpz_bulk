module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaWalkLimit
public import HalfSpaceKPZ.Polymer.HalfSpaceGibbsBridgeDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # The finite free alternating log-gamma bridge in increment coordinates -/

noncomputable section

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The Lebesgue density after subtracting `log θ` from the odd sites. -/
@[expose] def centeredFreeLogGammaStepDensity (θ : ℝ) (forward : Bool) (x : ℝ) : ℝ≥0∞ :=
  logInverseGammaDensity θ θ ((if forward then -1 else 1)*x)

theorem measurable_centeredFreeLogGammaStepDensity (θ : ℝ) (forward : Bool) :
    Measurable (centeredFreeLogGammaStepDensity θ forward) :=
  (measurable_logInverseGammaDensity _ _).comp (measurable_id.const_mul _)

theorem centeredFreeLogGammaStepDensity_lt_top (θ : ℝ) (forward : Bool) (x : ℝ) :
    centeredFreeLogGammaStepDensity θ forward x < ∞ := ENNReal.ofReal_lt_top

theorem centeredFreeLogGammaStep_eq_withDensity {θ : ℝ} (hθ : 0 < θ) (forward : Bool) :
    centeredFreeLogGammaStep θ forward = volume.withDensity (centeredFreeLogGammaStepDensity θ forward) := by
  rw [centeredFreeLogGammaStep_eq_inverseGamma hθ]
  cases forward with
  | false =>
    have h : centeredFreeLogGammaStepDensity θ false = logInverseGammaDensity θ θ := by
      funext x
      unfold centeredFreeLogGammaStepDensity
      simp
    rw [h]
    simp only [Bool.false_eq_true,ite_false,one_mul]
    exact map_log_scale_inverseGammaMeasure hθ
  | true =>
    have h : centeredFreeLogGammaStepDensity θ true = fun x => logInverseGammaDensity θ θ (-x) := by
      funext x
      unfold centeredFreeLogGammaStepDensity
      simp
    rw [h]
    simp only [ite_true,neg_one_mul]
    let f (x : ℝ) := Real.log (θ*x)
    change (inverseGammaMeasure θ).map (Neg.neg ∘ f) = volume.withDensity (fun x => logInverseGammaDensity θ θ (-x))
    rw [←Measure.map_map measurable_neg (by fun_prop : Measurable f),
      show (inverseGammaMeasure θ).map f = _ from map_log_scale_inverseGammaMeasure hθ]
    ext s hs
    have h₁ : Measurable fun x : ℝ => s.indicator 1 x * logInverseGammaDensity θ θ (-x) :=
      (measurable_const.indicator hs).mul ((measurable_logInverseGammaDensity _ _).comp measurable_neg)
    rw [Measure.map_apply measurable_neg hs,withDensity_apply _ (hs.preimage measurable_neg),
      withDensity_apply _ hs,←lintegral_indicator (hs.preimage measurable_neg),←lintegral_indicator hs]
    have he := (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp h₁
    convert he using 1
    · apply lintegral_congr
      intro x
      by_cases hx : -x ∈ s <;> simp [hx,Set.indicator]
    · apply lintegral_congr
      intro x
      by_cases hx : x ∈ s <;> simp [hx,Set.indicator]

/-- Density on the free first `m` increments of a bridge with `m+1` edges.
The final increment is `d - ∑ x`; `Z` is the total displacement density at `d`. -/
@[expose] def pinnedFreeGammaIncrementLaw (θ : ℝ) (m : ℕ) (initial : Bool) (d : ℝ) (Z : ℝ≥0∞) :
    Measure (Fin m → ℝ) :=
  volume.withDensity (fun x => (∏ i : Fin m, centeredFreeLogGammaStepDensity θ
    (freeLogGammaOrientation initial i.val) (x i))*centeredFreeLogGammaStepDensity θ
    (freeLogGammaOrientation initial m) (d-∑ i,x i)/Z)

/-- Split the integrals of a pinned walk in two blocks of free increments.
After removing the tail block, the prefix is tilted by the exact remainder
mass evaluated at the displacement left to the fixed endpoint. -/
theorem fst_pinnedIncrementLaw {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    (p : A → ℝ) (q : B → ℝ) (f : ℝ → ℝ≥0∞) (d : ℝ) (Z : ℝ≥0∞)
    (hp : Measurable p) (hq : Measurable q) (hf : Measurable f) :
    ((μ.prod ν).withDensity (fun z : A×B => f (d-p z.1-q z.2)/Z)).map Prod.fst =
      μ.withDensity (fun x => (∫⁻ y,f (d-p x-q y) ∂ν)/Z) := by
  ext s hs
  have hMeas : Measurable fun z : A×B => f (d-p z.1-q z.2)/Z :=
    (hf.comp ((measurable_const.sub (hp.comp measurable_fst)).sub (hq.comp measurable_snd))).div_const _
  rw [Measure.map_apply measurable_fst hs,withDensity_apply _ (hs.preimage measurable_fst),withDensity_apply _ hs,
    show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set B) by ext z; simp,
    ←Measure.prod_restrict,Measure.restrict_univ,lintegral_prod _ hMeas.aemeasurable]
  apply lintegral_congr
  intro x
  simp_rw [div_eq_mul_inv]
  exact lintegral_mul_const _ (hf.comp (measurable_const.sub hq))

theorem logInverseGammaDensity_shift_log_shape {θ : ℝ} (hθ : 0 < θ) (w : ℝ) :
    logInverseGammaDensity θ θ (w+Real.log θ) = logInverseGammaDensity θ 1 w := by
  unfold logInverseGammaDensity
  rw [Real.rpow_def_of_pos hθ,Real.one_rpow,one_mul]
  congr 1
  have hExp : θ * Real.exp (-(w + Real.log θ)) = Real.exp (-w) := by
    conv_lhs => lhs; rw [←Real.exp_log hθ]
    rw [←Real.exp_add]
    congr 1
    ring
  rw [hExp]
  calc
    _ = Real.exp (Real.log θ*θ + (-θ*(w+Real.log θ)-Real.exp (-w)))/Real.Gamma θ := by
      rw [Real.exp_add]; ring
    _ = _ := by rw [show Real.log θ*θ+(-θ*(w+Real.log θ)-Real.exp (-w)) = -θ*w-Real.exp (-w) by ring]; ring

/-- The original zigzag density is exactly the centered increment density
along the path obtained by subtracting `log θ` from its odd heights. -/
theorem zigzagLogGammaEdgeProduct_eq_centered {θ : ℝ} (hθ : 0 < θ) (n : ℕ) (x : ℕ → ℝ) :
    let y (i : ℕ) := x i - (if i%2=0 then 0 else Real.log θ)
    zigzagLogGammaEdgeProduct θ n x = ∏ i ∈ range n,
      centeredFreeLogGammaStepDensity θ (freeLogGammaOrientation true i) (y (i+1)-y i) := by
  intro y
  unfold zigzagLogGammaEdgeProduct
  apply Finset.prod_congr rfl
  intro i _
  unfold centeredFreeLogGammaStepDensity zigzagIncrement zigzagSign freeLogGammaOrientation
  rw [← logInverseGammaDensity_shift_log_shape hθ]
  congr 1
  by_cases hi : i%2=0
  · have hs : (i+1)%2≠0 := by omega
    simp [hi,hs,y]
    ring
  · have hs : (i+1)%2=0 := by omega
    simp [hi,hs,y]
    ring

end HalfSpaceKPZ.Polymer

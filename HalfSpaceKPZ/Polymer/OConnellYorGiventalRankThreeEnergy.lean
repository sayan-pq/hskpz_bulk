module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalFiniteInsertion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The adjacent-row energy cancellation for three-line insertion -/

noncomputable section
public section

open MeasureTheory Set Real
open scoped Interval

namespace HalfSpaceKPZ.Polymer

/-- If the second driver is initialized at `x₂`, the first two
insertion corrections replace the lower Toda action and the first
left link by the corresponding upper action and terminal left link. -/
theorem oyGiventalRankThree_leftLinkAction
    (x₂ : ℝ) (d y₁ y₂ : C(ℝ,ℝ)) {T : ℝ} (hT : 0 ≤ T) :
    let K₁ (s : ℝ) := 1+∫ u in 0..s, exp (y₁ u-d u)
    let U₁ (s : ℝ) := d s+log (K₁ (max 0 s))
    let U₂ (s : ℝ) := x₂+y₁ s-y₁ 0-log (K₁ (max 0 s))
    let K₂ (s : ℝ) := 1+∫ u in 0..s, exp (y₂ u-U₂ u)
    let X₂ (s : ℝ) := U₂ s+log (K₂ (max 0 s))
    exp (x₂-y₁ 0)+(∫ s in 0..T, exp (y₂ s-y₁ s)) =
      exp (X₂ T-y₁ T)+(∫ s in 0..T, exp (X₂ s-U₁ s)) := by
  intro K₁ U₁ U₂ K₂ X₂
  let k := exp (x₂-y₁ 0)
  let F (s : ℝ) := k*(K₂ s/K₁ s)
  have c₁ : Continuous (fun u ↦ exp (y₁ u-d u)) := continuous_exp.comp (y₁.continuous.sub d.continuous)
  have cK₁ : Continuous K₁ :=
    continuous_const.add (intervalIntegral.continuous_primitive (μ := volume) c₁.intervalIntegrable 0)
  have hK₁ (s : ℝ) (hs : 0 ≤ s) : 0 < K₁ s :=
    add_pos_of_pos_of_nonneg one_pos (intervalIntegral.integral_nonneg hs (fun _ _ ↦ exp_nonneg _))
  have cL₁ : Continuous (fun s ↦ log (K₁ (max 0 s))) :=
    (cK₁.comp (continuous_const.max continuous_id)).log fun s ↦ (hK₁ _ (le_max_left _ _)).ne'
  have cU₁ : Continuous U₁ := d.continuous.add cL₁
  have cU₂ : Continuous U₂ := ((continuous_const.add y₁.continuous).sub continuous_const).sub cL₁
  have c₂ : Continuous (fun u ↦ exp (y₂ u-U₂ u)) := continuous_exp.comp (y₂.continuous.sub cU₂)
  have cK₂ : Continuous K₂ :=
    continuous_const.add (intervalIntegral.continuous_primitive (μ := volume) c₂.intervalIntegrable 0)
  have hK₂ (s : ℝ) (hs : 0 ≤ s) : 0 < K₂ s :=
    add_pos_of_pos_of_nonneg one_pos (intervalIntegral.integral_nonneg hs (fun _ _ ↦ exp_nonneg _))
  have cL₂ : Continuous (fun s ↦ log (K₂ (max 0 s))) :=
    (cK₂.comp (continuous_const.max continuous_id)).log fun s ↦ (hK₂ _ (le_max_left _ _)).ne'
  have cX₂ : Continuous X₂ := cU₂.add cL₂
  have hU₁ (s : ℝ) (hs : 0 ≤ s) : U₁ s = d s+log (K₁ s) := by
    change d s+log (K₁ (max 0 s)) = _
    rw [max_eq_right hs]
  have hU₂ (s : ℝ) (hs : 0 ≤ s) : U₂ s = x₂+y₁ s-y₁ 0-log (K₁ s) := by
    change x₂+y₁ s-y₁ 0-log (K₁ (max 0 s)) = _
    rw [max_eq_right hs]
  have hX₂ (s : ℝ) (hs : 0 ≤ s) : X₂ s = U₂ s+log (K₂ s) := by
    change U₂ s+log (K₂ (max 0 s)) = _
    rw [max_eq_right hs]
  have hLeft (s : ℝ) (hs : 0 ≤ s) : exp (y₂ s-y₁ s) = k*exp (y₂ s-U₂ s)/K₁ s := by
    have h : y₂ s-y₁ s = (x₂-y₁ 0)+(y₂ s-U₂ s)-log (K₁ s) := by rw [hU₂ s hs]; ring
    calc
      exp (y₂ s-y₁ s) = exp ((x₂-y₁ 0)+(y₂ s-U₂ s)-log (K₁ s)) := congrArg exp h
      _ = _ := by rw [exp_sub,exp_add,exp_log (hK₁ s hs)]
  have hRight (s : ℝ) (hs : 0 ≤ s) : exp (X₂ s-U₁ s) = k*(K₂ s * exp (y₁ s-d s))/K₁ s^2 := by
    have h : X₂ s-U₁ s = (x₂-y₁ 0)+(log (K₂ s)+(y₁ s-d s))-(log (K₁ s)+log (K₁ s)) := by
      rw [hX₂ s hs,hU₁ s hs,hU₂ s hs]
      ring
    rw [h,exp_sub,exp_add,exp_add,exp_add,exp_log (hK₁ s hs),exp_log (hK₂ s hs),pow_two]
  have hD₁ (s : ℝ) : HasDerivAt K₁ (exp (y₁ s-d s)) s :=
    (intervalIntegral.integral_hasDerivAt_right (c₁.intervalIntegrable 0 s)
      c₁.stronglyMeasurable.stronglyMeasurableAtFilter c₁.continuousAt).const_add 1
  have hD₂ (s : ℝ) : HasDerivAt K₂ (exp (y₂ s-U₂ s)) s :=
    (intervalIntegral.integral_hasDerivAt_right (c₂.intervalIntegrable 0 s)
      c₂.stronglyMeasurable.stronglyMeasurableAtFilter c₂.continuousAt).const_add 1
  have hF (s : ℝ) (hs : s ∈ uIcc 0 T) :
      HasDerivAt F (exp (y₂ s-y₁ s)-exp (X₂ s-U₁ s)) s := by
    rw [uIcc_of_le hT] at hs
    rw [hLeft s hs.1,hRight s hs.1]
    convert (((hD₂ s).div (hD₁ s) (hK₁ s hs.1).ne').const_mul k) using 1
    field_simp [(hK₁ s hs.1).ne']
  have hS (s : ℝ) (hs : 0 ≤ s) : F s = exp (X₂ s-y₁ s) := by
    have h : X₂ s-y₁ s = (x₂-y₁ 0)+log (K₂ s)-log (K₁ s) := by
      rw [hX₂ s hs,hU₂ s hs]
      ring
    rw [h,exp_sub,exp_add,exp_log (hK₁ s hs),exp_log (hK₂ s hs)]
    unfold F k
    ring
  have hF₀ : F 0 = k := by
    simp only [F,K₁,K₂,intervalIntegral.integral_same,add_zero,div_self one_ne_zero,mul_one]
  have hOld : Continuous (fun s ↦ exp (y₂ s-y₁ s)) :=
    continuous_exp.comp (y₂.continuous.sub y₁.continuous)
  have hNew : Continuous (fun s ↦ exp (X₂ s-U₁ s)) :=
    continuous_exp.comp (cX₂.sub cU₁)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((hOld.sub hNew).intervalIntegrable 0 T)
  rw [intervalIntegral.integral_sub (hOld.intervalIntegrable 0 T) (hNew.intervalIntegrable 0 T),
    hS T hT,hF₀] at h
  change k+_ = _
  linarith

/-- The last initial left link splits into the terminal left link
and the adjacent upper Toda action. -/
theorem oyGiventalFiniteInsertion_lastLinkAction (x : ℝ) (d y : C(ℝ,ℝ)) {T : ℝ} (hT : 0 ≤ T) :
    let L := finiteInsertionCorrection d y
    let X := d+L
    let Y := finiteInsertionDriver x (y-L)
    exp (x-y 0) = exp (Y T-y T)+(∫ s in 0..T, exp (Y s-X s)) := by
  intro L X Y
  let A (s : ℝ) := 1+∫ u in 0..s, exp (y u-d u)
  let k := exp (x-y 0)
  let F (s : ℝ) := k/(A s)
  have cA : Continuous (fun s ↦ exp (y s-d s)) := continuous_exp.comp (y.continuous.sub d.continuous)
  have hA (s : ℝ) (hs : 0 ≤ s) : 0 < A s :=
    add_pos_of_pos_of_nonneg one_pos (intervalIntegral.integral_nonneg hs (fun _ _ ↦ exp_nonneg _))
  have hL (s : ℝ) (hs : 0 ≤ s) : L s = log (A s) := by
    unfold L
    rw [finiteInsertionCorrection_apply,max_eq_right hs]
  have hY (s : ℝ) : Y s = x+y s-y 0-L s := by
    unfold Y
    rw [finiteInsertionDriver_apply]
    simp only [sub_apply,L,finiteInsertionCorrection_zero,sub_zero]
    ring
  have hU (s : ℝ) (hs : 0 ≤ s) : exp (Y s-X s) = k*exp (y s-d s)/A s^2 := by
    have h : Y s-X s = (x-y 0)+(y s-d s)-(log (A s)+log (A s)) := by
      change Y s-(d s+L s) = _
      rw [hY,hL s hs]
      ring
    rw [h,exp_sub,exp_add,exp_add,exp_log (hA s hs),pow_two]
  have hD (s : ℝ) : HasDerivAt A (exp (y s-d s)) s :=
    (intervalIntegral.integral_hasDerivAt_right (cA.intervalIntegrable 0 s)
      cA.stronglyMeasurable.stronglyMeasurableAtFilter cA.continuousAt).const_add 1
  have hF (s : ℝ) (hs : s ∈ uIcc 0 T) : HasDerivAt F (-exp (Y s-X s)) s := by
    rw [uIcc_of_le hT] at hs
    rw [hU s hs.1]
    convert ((hasDerivAt_const s k).div (hD s) (hA s hs.1).ne') using 1
    ring
  have hFT : F T = exp (Y T-y T) := by
    have h : Y T-y T = x-y 0-log (A T) := by rw [hY,hL T hT]; ring
    rw [h,exp_sub,exp_log (hA T hT)]
  have hF₀ : F 0 = k := by simp only [F,A,intervalIntegral.integral_same,add_zero,div_one]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((continuous_exp.comp (Y.continuous.sub X.continuous)).neg.intervalIntegrable 0 T)
  rw [intervalIntegral.integral_neg,hFT,hF₀] at h
  change k = _
  linarith

/-- The full left link and the lower Toda action are converted to the
terminal left link and the upper Toda action by three-line insertion. -/
theorem oyGiventalFiniteInsertion_rankThree_leftAction (x : Fin 3 → ℝ)
    (y : Fin 2 → C(ℝ,ℝ)) (w : C(ℝ,ℝ)) {T : ℝ} (hT : 0 ≤ T) :
    let W := oyGiventalFiniteInsertion 2 x y w
    exp (x 1-y 0 0)+exp (x 2-y 1 0)+(∫ s in 0..T, exp (y 1 s-y 0 s)) =
      exp (W 1 T-y 0 T)+exp (W 2 T-y 1 T)+
        (∫ s in 0..T, exp (W 1 s-W 0 s))+(∫ s in 0..T, exp (W 2 s-W 1 s)) := by
  intro W
  let d := finiteInsertionDriver (x 0) w
  let L₁ := finiteInsertionCorrection d (y 0)
  let U₁ := d+L₁
  let U₂ := finiteInsertionDriver (x 1) (y 0-L₁)
  let L₂ := finiteInsertionCorrection U₂ (y 1)
  let X₂ := U₂+L₂
  let X₃ := finiteInsertionDriver (x 2) (y 1-L₂)
  obtain ⟨hW₀,hW₁,hW₂⟩ : W 0 = U₁ ∧ W 1 = X₂ ∧ W 2 = X₃ :=
    oyGiventalFiniteInsertion_rankThree_paths x y w
  have hU (s : ℝ) : U₂ s = x 1+y 0 s-y 0 0-L₁ s := by
    unfold U₂
    rw [finiteInsertionDriver_apply]
    simp only [sub_apply,L₁,finiteInsertionCorrection_zero,sub_zero]
    ring
  have hFirst := oyGiventalRankThree_leftLinkAction (x 1) d (y 0) (y 1) hT
  dsimp only at hFirst
  have hFirst' : exp (x 1-y 0 0)+(∫ s in 0..T, exp (y 1 s-y 0 s)) =
      exp (X₂ T-y 0 T)+(∫ s in 0..T, exp (X₂ s-U₁ s)) := by
    simp only [X₂,L₂,U₁,add_apply,finiteInsertionCorrection_apply,hU,L₁]
    exact hFirst
  have hLast := oyGiventalFiniteInsertion_lastLinkAction (x 2) U₂ (y 1) hT
  change exp (x 2-y 1 0) = exp (X₃ T-y 1 T)+(∫ s in 0..T, exp (X₃ s-X₂ s)) at hLast
  rw [hW₀,hW₁,hW₂]
  linarith

end HalfSpaceKPZ.Polymer

module

public import HalfSpaceKPZ.Polymer.AiryKernelProjection
public import HalfSpaceKPZ.Polymer.AiryNegativeDiagonalBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The logarithmic trace defect of an Airy upper-ray compression -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace HalfSpaceKPZ.Polymer

private def airyVarianceDepth (x : ℝ) : ℝ := sqrt (max 1 (-x))

private def airyVariancePositiveWeight (x : ℝ) : ℝ := exp (-2 * max x 0)

private theorem airyVarianceDepth_pos (x : ℝ) : 0 < airyVarianceDepth x :=
  sqrt_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

private theorem airyVariancePositiveWeight_nonneg (x : ℝ) :
    0 ≤ airyVariancePositiveWeight x := exp_nonneg _

private theorem exists_airyAi_sq_variance_bounds :
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ,
      airyAi x ^ 2 ≤ D * airyVariancePositiveWeight x / airyVarianceDepth x ∧
      deriv airyAi x ^ 2 ≤ D * airyVariancePositiveWeight x * airyVarianceDepth x := by
  obtain ⟨_, b, _, hb, hK⟩ := exists_airyKernel_negative_diagonal_bounds
  obtain ⟨d, hd, hDeriv⟩ := exists_norm_deriv_airyAi_le_exp
  let D := b + (airyBoundConstant * exp 1)^2 + (d * exp 1)^2
  refine ⟨D, by positivity, ?_⟩
  intro x
  by_cases hx : x ≤ -1
  · have hx' : 1 ≤ -x := by linarith
    have hs := sqrt_pos_of_pos (zero_lt_one.trans_le hx')
    have hK' := (hK (-x) hx').2
    rw [neg_neg, airyKernel_diag_eq_deriv] at hK'
    have he : airyVarianceDepth x = sqrt (-x) := by
      simp [airyVarianceDepth, max_eq_right hx']
    have hw : airyVariancePositiveWeight x = 1 := by
      unfold airyVariancePositiveWeight
      rw [max_eq_right (show x ≤ 0 by linarith), mul_zero, exp_zero]
    have hbD : b ≤ D := by
      unfold D
      nlinarith only [sq_nonneg (airyBoundConstant * exp 1), sq_nonneg (d * exp 1)]
    rw [he, hw, mul_one]
    constructor
    · apply (le_div_iff₀ hs).mpr
      have h₁ : (-x) * airyAi x ^ 2 ≤ D * sqrt (-x) := by
        have hd := mul_le_mul_of_nonneg_right hbD hs.le
        nlinarith only [hK', hd, sq_nonneg (deriv airyAi x)]
      apply le_of_mul_le_mul_right _ hs
      rw [mul_assoc, ← pow_two, Real.sq_sqrt (by linarith : 0 ≤ -x)]
      simpa only [mul_comm (airyAi x ^ 2)] using h₁
    · have hd := mul_le_mul_of_nonneg_right hbD hs.le
      have hz := mul_nonneg (show 0 ≤ -x by linarith) (sq_nonneg (airyAi x))
      linarith only [hK', hd, hz]
  · have he : airyVarianceDepth x = 1 := by
      unfold airyVarianceDepth
      rw [max_eq_left (by linarith : -x ≤ 1), sqrt_one]
    let W := exp (-max x 0)
    have hw : airyVariancePositiveWeight x = W^2 := by
      unfold airyVariancePositiveWeight W
      rw [← exp_natCast_mul]
      push_cast
      congr 1
      ring
    have hExp : exp (-x) ≤ exp 1 * W := by
      rw [← exp_add]
      apply exp_le_exp.mpr
      rcases le_total x 0 with h | h
      · rw [max_eq_right h]
        linarith
      · rw [max_eq_left h]
        linarith
    rw [he, hw, div_one, mul_one]
    constructor
    · have hc : 0 ≤ airyBoundConstant := by unfold airyBoundConstant; positivity
      have h := (norm_airyAi_le x).trans (mul_le_mul_of_nonneg_left hExp hc)
      rw [← mul_assoc] at h
      have hp := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [Real.norm_eq_abs, sq_abs, mul_pow] at hp
      exact hp.trans (mul_le_mul_of_nonneg_right (by unfold D; nlinarith [sq_nonneg (d * exp 1)]) (sq_nonneg _))
    · have h := (hDeriv x).trans (mul_le_mul_of_nonneg_left hExp hd)
      rw [← mul_assoc] at h
      have hp := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [Real.norm_eq_abs, sq_abs, mul_pow] at hp
      exact hp.trans (mul_le_mul_of_nonneg_right
        (by unfold D; nlinarith [sq_nonneg (airyBoundConstant * exp 1)]) (sq_nonneg _))

private theorem exists_airyKernel_sub_mul_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, y ≤ x →
      ((x-y) * airyKernel x y)^2 ≤
        C * airyVariancePositiveWeight x * airyVariancePositiveWeight y *
          (airyVarianceDepth y / airyVarianceDepth x) := by
  obtain ⟨D, hD, hA⟩ := exists_airyAi_sq_variance_bounds
  refine ⟨4*D^2, by positivity, ?_⟩
  intro x y hyx
  have hxpos := airyVarianceDepth_pos x
  have hypos := airyVarianceDepth_pos y
  have hxnon := airyVariancePositiveWeight_nonneg x
  have hynon := airyVariancePositiveWeight_nonneg y
  have hdepth : airyVarianceDepth x ≤ airyVarianceDepth y :=
    sqrt_le_sqrt (max_le_max le_rfl (neg_le_neg hyx))
  have h₁ := mul_le_mul (hA x).1 (hA y).2 (sq_nonneg _)
    (div_nonneg (mul_nonneg hD.le hxnon) hxpos.le)
  have h₂ := mul_le_mul (hA x).2 (hA y).1 (sq_nonneg _)
    (mul_nonneg (mul_nonneg hD.le hxnon) hxpos.le)
  have hdiv : airyVarianceDepth x / airyVarianceDepth y ≤
      airyVarianceDepth y / airyVarianceDepth x := by
    apply (div_le_div_iff₀ hypos hxpos).mpr
    nlinarith only [pow_le_pow_left₀ hxpos.le hdepth 2]
  have e₁ : (D * airyVariancePositiveWeight x / airyVarianceDepth x) *
      (D * airyVariancePositiveWeight y * airyVarianceDepth y) =
      D^2 * airyVariancePositiveWeight x * airyVariancePositiveWeight y *
        (airyVarianceDepth y / airyVarianceDepth x) := by ring
  have e₂ : (D * airyVariancePositiveWeight x * airyVarianceDepth x) *
      (D * airyVariancePositiveWeight y / airyVarianceDepth y) =
      D^2 * airyVariancePositiveWeight x * airyVariancePositiveWeight y *
        (airyVarianceDepth x / airyVarianceDepth y) := by ring
  rw [e₁] at h₁
  rw [e₂] at h₂
  have h₂' := h₂.trans (mul_le_mul_of_nonneg_left hdiv
    (mul_nonneg (mul_nonneg (sq_nonneg _) hxnon) hynon))
  rw [sub_mul_airyKernel_eq]
  nlinarith only [h₁, h₂', sq_nonneg (airyAi x * deriv airyAi y + deriv airyAi x * airyAi y)]

private theorem airyKernel_sq_le_diag_mul (x y : ℝ) :
    airyKernel x y ^ 2 ≤ airyKernel x x * airyKernel y y := by
  simp only [airyKernel_eq_inner, real_inner_self_eq_norm_sq]
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := ℝ) (airyFeature x) (airyFeature y)) 2
  simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using h

private def airyVarianceRightEnvelope (x : ℝ) : ℝ :=
  airyVariancePositiveWeight x / airyVarianceDepth x

private def airyVarianceLeftEnvelope (y : ℝ) : ℝ := (-y)^(-(3/2:ℝ))

private def airyVarianceNearEnvelope (t x y : ℝ) : ℝ :=
  (Ioc (-t) (-t/2)).indicator (fun x ↦ ((x-y+t⁻¹)^2)⁻¹) x

private theorem airyVarianceRightEnvelope_nonneg (x : ℝ) : 0 ≤ airyVarianceRightEnvelope x :=
  div_nonneg (airyVariancePositiveWeight_nonneg x) (airyVarianceDepth_pos x).le

private theorem airyVarianceLeftEnvelope_nonneg {y : ℝ} (hy : y ≤ 0) : 0 ≤ airyVarianceLeftEnvelope y :=
  rpow_nonneg (neg_nonneg.mpr hy) _

private theorem airyVarianceNearEnvelope_nonneg (t x y : ℝ) : 0 ≤ airyVarianceNearEnvelope t x y :=
  indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _)) _

private theorem airyVarianceDepth_of_le_neg_one {y : ℝ} (hy : y ≤ -1) :
    airyVarianceDepth y = sqrt (-y) := by
  unfold airyVarianceDepth
  rw [max_eq_right (by linarith : 1 ≤ -y)]

private theorem airyVariancePositiveWeight_of_nonpos {y : ℝ} (hy : y ≤ 0) :
    airyVariancePositiveWeight y = 1 := by
  unfold airyVariancePositiveWeight
  rw [max_eq_right hy, mul_zero, exp_zero]

private theorem airyKernel_sq_far_le {C x y : ℝ} (hy : y ≤ -1)
    (hGap : -y / 2 ≤ x-y)
    (hCD : ((x-y) * airyKernel x y)^2 ≤
      C * airyVariancePositiveWeight x * airyVariancePositiveWeight y *
        (airyVarianceDepth y / airyVarianceDepth x)) :
    airyKernel x y ^ 2 ≤ 4*C * airyVarianceRightEnvelope x * airyVarianceLeftEnvelope y := by
  have hy₀ : 0 < -y := by linarith
  have hPow : airyVarianceLeftEnvelope y * (-y)^2 = sqrt (-y) := by
    unfold airyVarianceLeftEnvelope
    rw [← Real.rpow_natCast (-y) 2, ← Real.rpow_add hy₀, Real.sqrt_eq_rpow]
    norm_num
  apply le_of_mul_le_mul_right _ (pow_pos hy₀ 2)
  rw [mul_assoc (4*C * airyVarianceRightEnvelope x), hPow]
  rw [airyVarianceDepth_of_le_neg_one hy,
    airyVariancePositiveWeight_of_nonpos (by linarith : y ≤ 0), mul_one] at hCD
  calc
    airyKernel x y ^ 2 * (-y)^2 ≤ 4*((x-y)*airyKernel x y)^2 := by
      have h₁ : 0 ≤ -y / 2 := by positivity
      have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ hGap 2) (sq_nonneg (airyKernel x y))
      rw [mul_pow]
      nlinarith only [h₂]
    _ ≤ 4*(C * airyVariancePositiveWeight x * (sqrt (-y) / airyVarianceDepth x)) :=
      mul_le_mul_of_nonneg_left hCD (by norm_num)
    _ = 4*C * airyVarianceRightEnvelope x * sqrt (-y) := by unfold airyVarianceRightEnvelope; ring

private theorem exists_airyKernel_sq_cross_envelope :
    ∃ C : ℝ, 0 < C ∧ ∀ t ≥ 2, ∀ x > -t, ∀ y ≤ -t,
      airyKernel x y ^ 2 ≤ C * (airyVarianceNearEnvelope t x y +
        airyVarianceRightEnvelope x * airyVarianceLeftEnvelope y) := by
  obtain ⟨C,hC,hCD⟩ := exists_airyKernel_sub_mul_sq_le
  obtain ⟨_,b,_,hb,hK⟩ := exists_airyKernel_negative_diagonal_bounds
  let A := 4*C + 4*b^2
  refine ⟨A,by unfold A; positivity,?_⟩
  intro t ht x hx y hy
  have hx' : x ∈ Ioi (-t) := hx
  have hxy : y < x := hy.trans_lt hx
  have hy₁ : y ≤ -1 := by linarith
  have hFar : -y / 2 ≤ x-y →
      airyKernel x y ^ 2 ≤ A * (airyVarianceNearEnvelope t x y +
        airyVarianceRightEnvelope x * airyVarianceLeftEnvelope y) := by
    intro hGap
    refine (airyKernel_sq_far_le hy₁ hGap (hCD x y hxy.le)).trans ?_
    calc
      _ = 4*C * (airyVarianceRightEnvelope x * airyVarianceLeftEnvelope y) := by ring
      _ ≤ A * (airyVarianceRightEnvelope x * airyVarianceLeftEnvelope y) :=
        mul_le_mul_of_nonneg_right (by unfold A; nlinarith only [sq_nonneg b])
          (mul_nonneg (airyVarianceRightEnvelope_nonneg x)
            (airyVarianceLeftEnvelope_nonneg (by linarith)))
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by linarith only [airyVarianceNearEnvelope_nonneg t x y]) (by unfold A; positivity)
  by_cases hx₀ : -t/2 ≤ x
  · exact hFar (by linarith)
  by_cases hy₀ : y ≤ -2*t
  · exact hFar (by linarith)
  have hx₁ : x ≤ -1 := by linarith
  have hxₚ : 0 < -x := by linarith
  have hRatio : sqrt (-y) / sqrt (-x) ≤ 2 := by
    apply (div_le_iff₀ (sqrt_pos_of_pos hxₚ)).mpr
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by linarith : 0 ≤ -y), mul_pow, sq_sqrt hxₚ.le]
    nlinarith only [hx₀, hy₀]
  have hOff := hCD x y hxy.le
  rw [airyVariancePositiveWeight_of_nonpos (by linarith : x ≤ 0),
    airyVariancePositiveWeight_of_nonpos (by linarith : y ≤ 0),
    airyVarianceDepth_of_le_neg_one hx₁, airyVarianceDepth_of_le_neg_one hy₁, mul_one, mul_one] at hOff
  have hOff' := hOff.trans (mul_le_mul_of_nonneg_left hRatio hC.le)
  have hDx : airyKernel x x ≤ b*sqrt (2*t) := by
    have h := (hK (-x) (by linarith)).2
    rw [neg_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) hb.le)
  have hDy : airyKernel y y ≤ b*sqrt (2*t) := by
    have h := (hK (-y) (by linarith)).2
    rw [neg_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) hb.le)
  have hDiag : airyKernel x y ^ 2 ≤ 2*b^2*t := by
    refine (airyKernel_sq_le_diag_mul x y).trans ((mul_le_mul hDx hDy ?_ (by positivity)).trans_eq ?_)
    · rw [airyKernel_eq_inner, real_inner_self_eq_norm_sq]
      positivity
    · rw [← pow_two, mul_pow, sq_sqrt (by positivity : 0 ≤ 2*t)]
      ring
  have hInv : t⁻¹^2 * airyKernel x y ^ 2 ≤ 2*b^2 := by
    have htₚ : 0 < t := by linarith
    calc
      _ ≤ t⁻¹^2 * (2*b^2*t) := mul_le_mul_of_nonneg_left hDiag (sq_nonneg _)
      _ = 2*b^2 * t⁻¹ := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        (inv_le_one_of_one_le₀ (by linarith))
  have hp : 0 < x-y+t⁻¹ := by
    have : 0 < t⁻¹ := inv_pos.mpr (by linarith)
    linarith
  have hN : airyKernel x y ^ 2 ≤ A * airyVarianceNearEnvelope t x y := by
    unfold airyVarianceNearEnvelope
    rw [indicator_of_mem (show x ∈ Ioc (-t) (-t/2) from ⟨hx, (lt_of_not_ge hx₀).le⟩), ← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos hp 2)).mpr
    have hm := mul_nonneg (sq_nonneg (airyKernel x y)) (sq_nonneg (x-y-t⁻¹))
    rw [mul_pow] at hOff'
    unfold A
    nlinarith only [hm, hOff', hInv]
  refine hN.trans (mul_le_mul_of_nonneg_left ?_ (by unfold A; positivity))
  linarith only [mul_nonneg (airyVarianceRightEnvelope_nonneg x)
    (airyVarianceLeftEnvelope_nonneg (by linarith : y ≤ 0))]


private theorem integral_sub_rpow_Iic {c d r : ℝ} (hc : c < d) (hr : r < -1) :
    IntegrableOn (fun y ↦ (d-y)^r) (Iic c) ∧
      (∫ y in Iic c, (d-y)^r) = -(d-c)^(r+1)/(r+1) := by
  let e (y : ℝ) := d-y
  have hEm : MeasurableEmbedding e :=
    ((Homeomorph.addLeft d).isClosedEmbedding.measurableEmbedding).comp
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hE : MeasurePreserving e (volume : Measure ℝ) volume :=
    (measurePreserving_add_left volume d).comp (Measure.measurePreserving_neg volume)
  have hPre : e ⁻¹' Ici (d-c) = Iic c := by
    ext x
    change d-c ≤ d-x ↔ x ≤ c
    constructor <;> intro h <;> linarith
  have h := hE.restrict_preimage (measurableSet_Ici (a := d-c))
  rw [hPre] at h
  have hdc : 0 < d-c := sub_pos.mpr hc
  have hi : IntegrableOn (fun y ↦ y^r) (Ici (d-c)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (integrableOn_Ioi_rpow_of_lt hr hdc)
  refine ⟨h.integrable_comp_of_integrable hi, ?_⟩
  change (∫ y in Iic c, (fun z : ℝ ↦ z^r) (e y)) = _
  rw [h.integral_comp hEm (fun z : ℝ ↦ z^r), integral_Ici_eq_integral_Ioi, integral_Ioi_rpow_of_lt hr hdc]

private theorem integral_airyVarianceLeftEnvelope {t : ℝ} (ht : 0 < t) :
    IntegrableOn airyVarianceLeftEnvelope (Iic (-t)) ∧
      (∫ y in Iic (-t), airyVarianceLeftEnvelope y) = 2 / sqrt t := by
  have h := integral_sub_rpow_Iic (c := -t) (d := 0) (r := -(3/2:ℝ)) (by linarith) (by norm_num)
  simp only [zero_sub, neg_neg, show -(3/2:ℝ)+1 = -(1/2) by norm_num] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [rpow_neg ht.le, ← sqrt_eq_rpow]
  ring

private theorem integral_airyVarianceRightEnvelope {t : ℝ} (ht : 1 ≤ t) :
    IntegrableOn airyVarianceRightEnvelope (Ioi (-t)) ∧
      (∫ x in Ioi (-t), airyVarianceRightEnvelope x) ≤ 2 * sqrt t := by
  let F := airyVarianceRightEnvelope
  have hF : Continuous F := by
    unfold F airyVarianceRightEnvelope airyVarianceDepth airyVariancePositiveWeight
    exact (by fun_prop : Continuous (fun x : ℝ ↦ exp (-2*max x 0))).div
      (by fun_prop) (fun x ↦ (airyVarianceDepth_pos x).ne')
  have hi₁ : IntegrableOn F (Ioc (-t) (-1)) := hF.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hi₂ : IntegrableOn F (Ioc (-1) 0) := hF.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he₃ (x : ℝ) (hx : x ∈ Ioi 0) : F x = exp (-2*x) := by
    change 0 < x at hx
    unfold F airyVarianceRightEnvelope airyVarianceDepth airyVariancePositiveWeight
    rw [max_eq_left hx.le, max_eq_left (by linarith : -x ≤ 1), sqrt_one, div_one]
  have hi₃ : IntegrableOn F (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).congr_fun (fun x hx ↦ (he₃ x hx).symm) measurableSet_Ioi
  have he₂ (x : ℝ) (hx : x ∈ Ioc (-1) 0) : F x = 1 := by
    obtain ⟨h₁,h₂⟩ := hx
    unfold F airyVarianceRightEnvelope airyVarianceDepth
    rw [airyVariancePositiveWeight_of_nonpos h₂, max_eq_left (by linarith : -x ≤ 1),
      sqrt_one, div_one]
  have he₁ (x : ℝ) (hx : x ∈ Ioc (-t) (-1)) : F x = (-x)^(-(1/2:ℝ)) := by
    have h := hx.2
    unfold F airyVarianceRightEnvelope
    rw [airyVarianceDepth_of_le_neg_one h, airyVariancePositiveWeight_of_nonpos (by linarith),
      sqrt_eq_rpow, rpow_neg (by linarith : 0 ≤ -x), one_div]
  have h₁ : (∫ x in Ioc (-t) (-1), F x) = 2*(sqrt t-1) := by
    rw [setIntegral_congr_fun measurableSet_Ioc he₁, ← intervalIntegral.integral_of_le (by linarith : -t ≤ -1)]
    rw [intervalIntegral.integral_comp_neg (fun z : ℝ ↦ z^(-(1/2:ℝ))), neg_neg, neg_neg,
      integral_rpow (Or.inl (by norm_num))]
    norm_num [sqrt_eq_rpow]
    ring
  have h₂ : (∫ x in Ioc (-1) 0, F x) = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioc he₂, integral_const, smul_eq_mul,
      mul_one, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (by norm_num)]
    norm_num
  have h₃ : (∫ x in Ioi 0, F x) = 1/2 := by
    rw [setIntegral_congr_fun measurableSet_Ioi he₃, integral_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0)]
    norm_num
  have hU₁ : Ioc (-t) (-1) ∪ Ioi (-1) = Ioi (-t) := Ioc_union_Ioi_eq_Ioi (by linarith)
  have hU₂ : Ioc (-1:ℝ) 0 ∪ Ioi 0 = Ioi (-1) := Ioc_union_Ioi_eq_Ioi (by norm_num)
  have hi₂₃ : IntegrableOn F (Ioi (-1)) := hU₂ ▸ hi₂.union hi₃
  refine ⟨hU₁ ▸ hi₁.union hi₂₃, ?_⟩
  rw [← hU₁, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi₁ hi₂₃, ← hU₂,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi₂ hi₃, h₁, h₂, h₃]
  linarith

private theorem integral_airyVarianceNearEnvelope_inner {t : ℝ} (ht : 0 < t) (x : ℝ) :
    IntegrableOn (airyVarianceNearEnvelope t x) (Iic (-t)) ∧
      (∫ y in Iic (-t), airyVarianceNearEnvelope t x y) =
        (Ioc (-t) (-t/2)).indicator (fun z ↦ (z+t+t⁻¹)⁻¹) x := by
  by_cases hx : x ∈ Ioc (-t) (-t/2)
  · have hr : 0 < t⁻¹ := inv_pos.mpr ht
    have hxd : -t < x + t⁻¹ := by linarith only [hx.1,hr]
    have h := integral_sub_rpow_Iic (c := -t) (d := x+t⁻¹) (r := -2) hxd (by norm_num)
    have he (y : ℝ) (hy : y ∈ Iic (-t)) :
        (x+t⁻¹-y)^(-2:ℝ) = airyVarianceNearEnvelope t x y := by
      change y ≤ -t at hy
      have hpos : 0 ≤ x+t⁻¹-y := by linarith only [hy,hxd]
      unfold airyVarianceNearEnvelope
      rw [indicator_of_mem hx, rpow_neg hpos, Real.rpow_two, show x+t⁻¹-y = x-y+t⁻¹ by ring]
    refine ⟨h.1.congr_fun he measurableSet_Iic, ?_⟩
    rw [indicator_of_mem hx, setIntegral_congr_fun measurableSet_Iic (fun y hy ↦ (he y hy).symm), h.2]
    norm_num [rpow_neg_one]
    rw [show x+t⁻¹+t = x+t+t⁻¹ by ring]
  · have hz : airyVarianceNearEnvelope t x = 0 := by funext y; simp [airyVarianceNearEnvelope, hx]
    rw [hz, indicator_of_notMem hx]
    exact ⟨(integrable_zero _ _ _).integrableOn, integral_zero _ _⟩

private theorem integral_airyVarianceNearEnvelope_outer {t : ℝ} (ht : 2 ≤ t) :
    let G (x : ℝ) := (Ioc (-t) (-t/2)).indicator (fun z ↦ (z+t+t⁻¹)⁻¹) x
    IntegrableOn G (Ioi (-t)) ∧
      (∫ x in Ioi (-t), G x) ≤ 2*log (1+t) := by
  intro G
  have ht₀ : 0 < t := by linarith
  have hi : 0 < t⁻¹ := inv_pos.mpr ht₀
  have hi' : 0 < -t/2+t+t⁻¹ := by linarith
  let f (x : ℝ) := (x+t+t⁻¹)⁻¹
  have hF : ContinuousOn f (Icc (-t) (-t/2)) := by
    apply ContinuousOn.inv₀ (by fun_prop : ContinuousOn (fun x : ℝ ↦ x+t+t⁻¹) (Icc (-t) (-t/2)))
    intro x hx
    exact (show 0 < x+t+t⁻¹ by linarith only [hx.1, hi]).ne'
  have hfi : IntegrableOn f (Icc (-t) (-t/2)) := hF.integrableOn_Icc
  have hg := ((hfi.mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc)
  refine ⟨hg.integrableOn, ?_⟩
  have hSub : Ioc (-t) (-t/2) ⊆ Ioi (-t) := Ioc_subset_Ioi_self
  change (∫ x in Ioi (-t), (Ioc (-t) (-t/2)).indicator f x) ≤ _
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr hSub, ← intervalIntegral.integral_of_le (by linarith : -t ≤ -t/2)]
  simp_rw [f, add_assoc]
  change (∫ x in -t..(-t/2), (fun z : ℝ ↦ z⁻¹) (x+(t+t⁻¹))) ≤ _
  rw [intervalIntegral.integral_comp_add_right, integral_inv_of_pos (by linarith) (by linarith)]
  have he : (-t/2+(t+t⁻¹))/(-t+(t+t⁻¹)) = 1+t^2/2 := by field_simp; ring
  rw [he, ← show ((2:ℕ):ℝ) = 2 by norm_num, ← Real.log_pow]
  exact log_le_log (by positivity) (by nlinarith)


/-- The squared Airy kernel integrated across a depth-`t` cutoff grows
at most logarithmically in `t`. -/
theorem exists_airyKernel_cross_cutoff_sq_le_log :
    ∃ C : ℝ, 0 < C ∧ ∀ t ≥ 2,
      (∫ x in Ioi (-t), ∫ y in Iic (-t), airyKernel x y ^ 2) ≤ C * (1 + log (1+t)) := by
  obtain ⟨C,hC,hBound⟩ := exists_airyKernel_sq_cross_envelope
  refine ⟨4*C, by positivity, ?_⟩
  intro t ht
  have ht₀ : 0 < t := by linarith
  have hs := sqrt_pos_of_pos ht₀
  let G (x : ℝ) := (Ioc (-t) (-t/2)).indicator (fun z ↦ (z+t+t⁻¹)⁻¹) x
  let R := airyVarianceRightEnvelope
  let q := 2 / sqrt t
  have hL := integral_airyVarianceLeftEnvelope ht₀
  have hR := integral_airyVarianceRightEnvelope (show 1 ≤ t by linarith)
  have hG := integral_airyVarianceNearEnvelope_outer ht
  have hi : IntegrableOn (fun x ↦ C * (G x + R x*q)) (Ioi (-t)) :=
    (hG.1.add (hR.1.mul_const q)).const_mul C
  have hiK : IntegrableOn (fun x ↦ ∫ y in Iic (-t), airyKernel x y^2) (Ioi (-t)) :=
    ((integrable_airyKernel_sq_upperRay_prod (-t)).mono_measure
      (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := Iic (-t))))).integral_prod_left
  have hInt : (∫ x in Ioi (-t), ∫ y in Iic (-t), airyKernel x y^2) ≤
      ∫ x in Ioi (-t), C * (G x + R x*q) := by
    apply setIntegral_mono_on hiK hi measurableSet_Ioi
    intro x hx
    have hN := integral_airyVarianceNearEnvelope_inner ht₀ x
    have hJ := hL.1.const_mul (R x)
    have h := setIntegral_mono_on (integral_airyKernel_row_sq x).1.integrableOn
      ((hN.1.add hJ).const_mul C) measurableSet_Iic (fun y hy ↦ hBound t ht x hx y hy)
    change (∫ y in Iic (-t), airyKernel x y^2) ≤
      ∫ y in Iic (-t), C * (airyVarianceNearEnvelope t x y + R x * airyVarianceLeftEnvelope y) at h
    rw [integral_const_mul, integral_add hN.1 hJ, integral_const_mul, hN.2, hL.2] at h
    exact h
  refine hInt.trans ?_
  rw [integral_const_mul, integral_add hG.1 (hR.1.mul_const q), integral_mul_const]
  have hRq : (∫ x in Ioi (-t), R x) * q ≤ 4 := by
    refine (mul_le_mul_of_nonneg_right hR.2 (by unfold q; positivity)).trans_eq ?_
    unfold q
    field_simp [hs.ne']
    norm_num
  have hl : 0 ≤ log (1+t) := log_nonneg (by linarith)
  calc
    _ ≤ C*(4*(1+log (1+t))) := mul_le_mul_of_nonneg_left (by linarith only [hG.2,hRq,hl]) hC.le
    _ = _ := by ring

/-- The upper-ray trace defect in DV Lemma 5.1 has logarithmic growth. -/
theorem exists_airyKernel_upperRay_trace_sub_sq_le_log :
    ∃ C : ℝ, 0 < C ∧ ∀ t ≥ 2,
      (∫ x in Ioi (-t), airyKernel x x) -
        (∫ x in Ioi (-t), ∫ y in Ioi (-t), airyKernel x y ^ 2) ≤ C * (1 + log (1+t)) := by
  obtain ⟨C,hC,h⟩ := exists_airyKernel_cross_cutoff_sq_le_log
  refine ⟨C,hC,fun t ht ↦ ?_⟩
  rw [airyKernel_upperRay_trace_sub_sq_eq]
  exact h t ht

end HalfSpaceKPZ.Polymer

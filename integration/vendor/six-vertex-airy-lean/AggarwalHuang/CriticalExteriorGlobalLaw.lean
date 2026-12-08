import AggarwalHuang.CriticalGapGeometry
import AggarwalHuang.RecenteringOnScale
import AggarwalHuang.ThreePointEstimate
import AggarwalHuang.RecenteringLargeBlockProfiles
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# The right endpoint and global-law parts of Lemma 3.21

Lemma 3.22 combines GAP on a larger rank scale, the global-law estimate,
and a conditional Markov bound. The curvature event of Lemma 3.23 is
a separate input.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

/-- The global-law event of Definition 3.10, using physical coordinates. -/
def globalLawEvent (n : ℕ) (δ B : ℝ) : Set Ensemble :=
  {L | ∀ i : Fin ⌊B*(n:ℝ)⌋₊, ∀ t ∈ onScaleInterval n B,
    |L i.val t - airyReferenceHeight i.val t| ≤ δ * onScaleTime n ^ 2}

theorem measurableSet_globalLawEvent (n : ℕ) (δ B : ℝ) :
    MeasurableSet (globalLawEvent n δ B) := by
  have he : globalLawEvent n δ B = ⋂ i : Fin ⌊B*(n:ℝ)⌋₊, ⋂ t : onScaleInterval n B,
      {L : Ensemble | |L i.val t - airyReferenceHeight i.val t| ≤ δ * onScaleTime n ^ 2} := by
    ext L
    simp only [globalLawEvent, mem_setOf_eq, mem_iInter, Subtype.forall]
  rw [he]
  apply IsClosed.measurableSet
  exact isClosed_iInter fun i : Fin ⌊B*(n:ℝ)⌋₊ =>
    isClosed_iInter fun t : onScaleInterval n B =>
      isClosed_le ((((continuous_eval_const (x := (t:ℝ))).comp
        (continuous_apply i.val)).sub continuous_const).abs) continuous_const

/-- The probability estimate of Theorem 3.11. -/
def HasGlobalLawEstimates (μ : Measure Ensemble) : Prop :=
  ∀ B > 1, ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
    μ (globalLawEvent n δ B)ᶜ ≤ ENNReal.ofReal δ

def criticalRightGood (m : ℕ) : Set Ensemble :=
  {L | L 0 (criticalRight m) ≤ L (m+1) (criticalRight m) + criticalCount m}

theorem measurableSet_criticalRightGood_exterior (m : ℕ) (δ : ℝ) :
    MeasurableSet[exteriorSigma 0 m (-criticalRadius m δ) (criticalRight m)] (criticalRightGood m) := by
  have hM (i : ℕ) : Measurable[exteriorSigma 0 m (-criticalRadius m δ) (criticalRight m)]
      (fun L => L i (criticalRight m)) := measurable_eval_exterior _ _ _ _ _ _ (by simp)
  letI : MeasurableSpace Ensemble := exteriorSigma 0 m (-criticalRadius m δ) (criticalRight m)
  exact measurableSet_le (hM 0) ((hM _).add_const _)

private theorem criticalCount_eq (m : ℕ) : criticalCount m = ((m + 1 : ℕ) : ℝ) := by
  unfold criticalCount
  push_cast
  rfl

private theorem positive_criticalCount (m : ℕ) : 1 ≤ criticalCount m := by
  unfold criticalCount
  exact le_add_of_nonneg_left (Nat.cast_nonneg m)

private theorem criticalScale_eq (m : ℕ) : criticalTimeScale m = onScaleTime (m+1) := by
  rw [criticalTimeScale, criticalCount_eq]
  rfl

set_option maxHeartbeats 1200000 in
/-- The larger GAP window covers the right endpoint and bounds the top
gap to rank n+1. A rank shift in the printed proof stops one rank early. -/
theorem eventually_onScale_subset_criticalRightGood {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ m in atTop, onScaleEvent ((m+1)^60) 2 2 R ⊆ criticalRightGood m := by
  let x (m : ℕ) := criticalCount m
  have hX : Tendsto x atTop atTop := by
    change Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop
    exact tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hL := (isLittleO_log_rpow_rpow_atTop (s := 1) 25 zero_lt_one).bound
    (show 0 < 1 / (2 * (60:ℝ)^25) by positivity)
  have hP := (tendsto_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).comp hX
  filter_upwards [hX.eventually hL, hP.eventually_ge_atTop (4*R),
    hX.eventually_ge_atTop 2] with m hLog hPow hx L hOn
  let N := (m+1)^60
  let X := x m
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hNcast : (N : ℝ) = X ^ (60 : ℕ) := by
    unfold N X x
    rw [criticalCount_eq, Nat.cast_pow]
  have hBig : m+1 < N := by
    have hXM : (2 : ℕ) ≤ m+1 := by
      change 2 ≤ criticalCount m at hx
      rw [criticalCount_eq] at hx
      exact_mod_cast hx
    have hSquare : m + 1 < (m + 1) ^ 2 := by
      simpa only [Nat.mul_one, pow_two] using Nat.mul_lt_mul_of_pos_left hXM (Nat.succ_pos m)
    have hPower : (m + 1) ^ 2 ≤ (m + 1) ^ 60 :=
      Nat.pow_le_pow_right (Nat.zero_lt_succ m) (by decide)
    exact hSquare.trans_le hPower
  have hT : onScaleTime N = X ^ (20 : ℕ) := by
    unfold onScaleTime
    rw [hNcast, ← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
    norm_num
  have hTime : criticalRight m ∈ onScaleInterval N 2 := by
    change X^(20:ℕ) ∈ Icc (-2*onScaleTime N) (2*onScaleTime N)
    rw [hT]
    have := pow_nonneg hXpos.le 20
    constructor <;> linarith
  have hgap := hOn.2 0 (m+1) (Nat.succ_pos _) hBig (criticalRight m) hTime
  have hRpow : onScaleRankHeight (m+1) ≤ 2 * X ^ (2/3:ℝ) := by
    unfold onScaleRankHeight
    have h : ((m+1:ℕ):ℝ) + 1 ≤ 2*X := by
      change ((m+1:ℕ):ℝ) + 1 ≤ 2*criticalCount m
      rw [← criticalCount_eq]
      linarith only [positive_criticalCount m]
    have hNonneg : 0 ≤ ((m+1:ℕ):ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
    refine (Real.rpow_le_rpow hNonneg h (by norm_num : (0:ℝ) ≤ 2/3)).trans ?_
    rw [Real.mul_rpow (by norm_num) hXpos.le]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hXpos.le _)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (by norm_num : (2/3:ℝ)≤1)
  have hRcap : R * (onScaleRankHeight (m+1) - onScaleRankHeight 0) ≤ X / 2 := by
    have hz : 0 ≤ onScaleRankHeight 0 :=
      Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ (0 : ℕ) + 1) (2/3:ℝ)
    have hh := mul_le_mul_of_nonneg_left ((sub_le_self _ hz).trans hRpow) hR
    have he : X^(1/3:ℝ)*X^(2/3:ℝ) = X := by rw [← Real.rpow_add hXpos]; norm_num
    change 4*R ≤ X^(1/3:ℝ) at hPow
    have hp := mul_le_mul_of_nonneg_right hPow (Real.rpow_nonneg hXpos.le (2/3:ℝ))
    rw [he] at hp
    linarith only [hh,hp]
  have hLogN : (Real.log (N:ℝ)) ^ (25:ℕ) ≤ X/2 := by
    change ‖Real.log X ^ (25:ℝ)‖ ≤ _ at hLog
    rw [show Real.log X ^ (25:ℝ) = Real.log X ^ (25:ℕ) by
      rw [← Real.rpow_natCast (Real.log X) 25]; norm_num,
      Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hX1) _),
      Real.rpow_one, Real.norm_of_nonneg hXpos.le] at hLog
    rw [hNcast, Real.log_pow, mul_pow]
    have hb : Real.log X ^ (25:ℕ) ≤ X / (2*(60:ℝ)^25) := by
      simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hLog
    have hh := (le_div_iff₀ (show 0 < 2*(60:ℝ)^25 by positivity)).mp hb
    norm_num at hh ⊢
    linarith only [hh]
  have hG : gapAllowance N R 0 (m+1) ≤ X := by
    unfold gapAllowance
    simp only [onScaleInverseRank, Nat.cast_zero, zero_add, Real.one_rpow, mul_one]
    linarith only [hLogN,hRcap]
  change L 0 (criticalRight m) ≤ L (m+1) (criticalRight m) + X
  exact (sub_le_iff_le_add.mp (hgap.trans hG)).trans_eq (add_comm _ _)

theorem eventually_criticalRightGood_high_probability
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    (hParabolic : HasParabolicDecay μ) (hScale : HasOnScaleEstimates μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, μ (criticalRightGood m)ᶜ ≤ ENNReal.ofReal ε := by
  obtain ⟨C,_,c,hc,hTop⟩ := exists_threePointTopEstimate_of_gibbs hG
  obtain ⟨R,hR,hOn⟩ := exists_onScaleEvent_probability_tendsto_one hTop hc hParabolic hScale
    (A := 2) (B := 2) le_rfl le_rfl
  have hIndex : Tendsto (fun m : ℕ => (m+1)^60) atTop atTop :=
    (tendsto_pow_atTop (by decide : (60:ℕ) ≠ 0)).comp (tendsto_add_atTop_nat 1)
  have hOnFail : Tendsto (fun m => μ (onScaleEvent ((m+1)^60) 2 2 R)ᶜ) atTop (𝓝 0) := by
    simp_rw [prob_compl_eq_one_sub (measurableSet_onScaleEvent _ _ _ _)]
    simpa only [Function.comp_def, tsub_self] using
      (ENNReal.continuous_sub_left ENNReal.one_ne_top).continuousAt.tendsto.comp (hOn.comp hIndex)
  filter_upwards [hOnFail.eventually_lt_const (ENNReal.ofReal_pos.mpr hε),
    eventually_onScale_subset_criticalRightGood hR.le] with m hm hSub
  exact (measure_mono (compl_subset_compl.mpr hSub)).trans hm.le


def criticalWallGood (m : ℕ) (δ : ℝ) : Set Ensemble :=
  {L | ∀ t ∈ Icc (-criticalRadius m δ) (criticalRadius m δ),
    |L (m+1) t - airyReferenceHeight m t| ≤ δ * criticalTimeScale m ^ 2 / 2}

theorem measurableSet_criticalWallGood_exterior (m : ℕ) (δ : ℝ) :
    MeasurableSet[exteriorSigma 0 m (-criticalRadius m δ) (criticalRight m)]
      (criticalWallGood m δ) := by
  let M := exteriorSigma 0 m (-criticalRadius m δ) (criticalRight m)
  letI : MeasurableSpace Ensemble := M
  let f (L : Ensemble) (t : ℝ) :=
    |L (m+1) t - airyReferenceHeight m t| - δ * criticalTimeScale m ^ 2 / 2
  have hf (L : Ensemble) : Continuous (f L) := by
    unfold f airyReferenceHeight
    fun_prop
  have hm (t : ℝ) : Measurable (fun L : Ensemble => f L t) := by
    have ht : Measurable[M] (fun L => L (m+1) t) := measurable_eval_exterior
      0 m (m+1) (-criticalRadius m δ) (criticalRight m) t (by simp)
    exact ((ht.sub_const _).abs).sub_const _
  simpa only [f, criticalWallGood, sub_nonpos] using
    measurableSet_forall_continuous_nonpos_on
      (Icc (-criticalRadius m δ) (criticalRadius m δ)) f hf hm

set_option maxHeartbeats 900000 in
/-- Lemma 3.22's wall estimate, accounting for the actual rank n+1. -/
theorem eventually_criticalWallGood_of_globalLaw {δ : ℝ} (hδ : δ ∈ Ioo (0:ℝ) (1/4)) :
    ∀ᶠ m in atTop, globalLawEvent (m+2) (δ^4) δ⁻¹ ⊆ criticalWallGood m δ := by
  have hX : Tendsto (fun m : ℕ => criticalCount m) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  filter_upwards [hX.eventually_ge_atTop (4*airyRankConstant/δ)] with m hm L hL t ht
  let x := criticalCount m
  let y := ((m+2:ℕ):ℝ)
  have hx := criticalCount_pos m
  have hx1 := positive_criticalCount m
  have hy : y = x+1 := by
    unfold y x; rw [criticalCount_eq]; push_cast; ring
  have hxy : x ≤ y := by linarith only [hy]
  have hy2 : y ≤ 2*x := by linarith only [hy,hx1]
  have hδinv : 1 ≤ δ⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hδ.1).mpr (by linarith only [hδ.2])
  have hi : m+1 < ⌊δ⁻¹*((m+2:ℕ):ℝ)⌋₊ := by
    apply Nat.lt_of_succ_le
    apply Nat.le_floor
    change y ≤ δ⁻¹*y
    exact le_mul_of_one_le_left (hx.le.trans hxy) hδinv
  have hTm : criticalRadius m δ = δ⁻¹ * x ^ (1/3:ℝ) := by
    unfold criticalRadius criticalTimeScale
    change x^(1/3:ℝ)/δ = _
    ring
  have hTy : onScaleTime (m+2) = y ^ (1/3:ℝ) := rfl
  have hTime : t ∈ onScaleInterval (m+2) δ⁻¹ := by
    have h := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le hxy (by norm_num : (0:ℝ) ≤ 1/3))
      (inv_nonneg.mpr hδ.1.le)
    rw [hTm] at ht
    change t ∈ Icc (-δ⁻¹*onScaleTime (m+2)) (δ⁻¹*onScaleTime (m+2))
    rw [hTy]
    exact ⟨by linarith only [h,ht.1], ht.2.trans h⟩
  have hErr := hL ⟨m+1,hi⟩ t hTime
  change |L (m+1) t - airyReferenceHeight (m+1) t| ≤ δ^4 * onScaleTime (m+2)^2 at hErr
  have hPow2 : (2:ℝ)^(2/3:ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ)≤2) (by norm_num : (2/3:ℝ)≤1)
  have hYpow : y^(2/3:ℝ) ≤ 2*x^(2/3:ℝ) := by
    refine (Real.rpow_le_rpow (hx.le.trans hxy) hy2 (by norm_num)).trans ?_
    rw [Real.mul_rpow (by norm_num) hx.le]
    exact mul_le_mul_of_nonneg_right hPow2 (Real.rpow_nonneg hx.le _)
  have hδ3 : δ^3 ≤ (1/8:ℝ) := by
    have h := pow_le_pow_left₀ hδ.1.le (show δ ≤ 1/2 by linarith only [hδ.2]) 3
    norm_num at h ⊢
    exact h
  have hE' : δ^4*onScaleTime (m+2)^2 ≤ δ*x^(2/3:ℝ)/4 := by
    rw [onScaleTime_sq]
    change δ^4*y^(2/3:ℝ) ≤ _
    have hh := mul_le_mul_of_nonneg_left hYpow (pow_nonneg hδ.1.le 4)
    have h := mul_le_mul_of_nonneg_right hδ3 (mul_nonneg hδ.1.le (Real.rpow_nonneg hx.le (2/3:ℝ)))
    nlinarith only [hh,h]
  have hProfile : |airyReferenceHeight (m+1) t - airyReferenceHeight m t| ≤ δ*x^(2/3:ℝ)/4 := by
    have hRef (i : ℕ) : airyReferenceHeight i t =
        -(t^2 / Real.sqrt 2) - airyRankConstant * ((i:ℝ)+1)^(2/3:ℝ) := rfl
    rw [hRef, hRef]
    have hI : ((m+1:ℕ):ℝ)+1 = y := by rw [hy]; unfold x; rw [criticalCount_eq]
    have hJ : (m:ℝ)+1 = x := rfl
    rw [hI, hJ]
    have hEq : (-(t^2/Real.sqrt 2)-airyRankConstant*y^(2/3:ℝ)) -
        (-(t^2/Real.sqrt 2)-airyRankConstant*x^(2/3:ℝ)) =
        -(airyRankConstant*(y^(2/3:ℝ)-x^(2/3:ℝ))) := by ring
    rw [hEq,abs_neg,abs_of_nonneg (mul_nonneg airyRankConstant_nonneg
      (sub_nonneg.mpr (Real.rpow_le_rpow hx.le hxy (by norm_num))))]
    have hDep := twoThirdsPower_rank_displacement hx (show (0:ℝ)≤1 by norm_num)
    rw [← hy,one_mul] at hDep
    have hSmall : airyRankConstant ≤ δ*x/4 := by
      have hz := (div_le_iff₀ hδ.1).mp hm
      change 4*airyRankConstant ≤ x*δ at hz
      linarith only [hz]
    have h := mul_le_mul_of_nonneg_right hSmall (Real.rpow_nonneg hx.le (-(1/3:ℝ)))
    have heq : (δ*x/4)*x^(-(1/3:ℝ)) = δ*x^(2/3:ℝ)/4 := by
      rw [show δ*x/4 = (δ/4)*x by ring, mul_assoc]
      nth_rw 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hx]
      norm_num
      ring
    rw [heq] at h
    exact (mul_le_mul_of_nonneg_left hDep airyRankConstant_nonneg).trans h
  have hTriangle := abs_sub (L (m+1) t - airyReferenceHeight (m+1) t)
    (airyReferenceHeight m t - airyReferenceHeight (m+1) t)
  have hEq : L (m+1) t - airyReferenceHeight m t =
      (L (m+1) t - airyReferenceHeight (m+1) t) -
        (airyReferenceHeight m t - airyReferenceHeight (m+1) t) := by ring
  change |L (m+1) t - airyReferenceHeight m t| ≤ _
  have hTs : criticalTimeScale m ^ 2 = x^(2/3:ℝ) := by
    change (x^(1/3:ℝ)) ^ (2:ℕ) = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num [x]
  rw [hEq, hTs]
  rw [abs_sub_comm (airyReferenceHeight m t)] at hTriangle
  have hErr' := hErr.trans hE'
  linarith only [hTriangle,hErr',hProfile]

theorem eventually_criticalWallGood_high_probability
    {μ : Measure Ensemble} (hGlobal : HasGlobalLawEstimates μ)
    {δ : ℝ} (hδ : δ ∈ Ioo (0:ℝ) (1/4)) :
    ∀ᶠ m in atTop, μ (criticalWallGood m δ)ᶜ ≤ ENNReal.ofReal (δ^4) := by
  have hB : 1 < δ⁻¹ := by
    rw [← one_div]
    exact (lt_div_iff₀ hδ.1).mpr (by linarith only [hδ.2])
  have he := (tendsto_add_atTop_nat 2).eventually (hGlobal δ⁻¹ hB (δ^4) (pow_pos hδ.1 _))
  filter_upwards [he,eventually_criticalWallGood_of_globalLaw hδ] with m hE hSub
  exact (measure_mono (compl_subset_compl.mpr hSub)).trans hE


private theorem criticalScale_le_radius {m : ℕ} {δ : ℝ} (hδ : δ ∈ Ioo (0:ℝ) 1) :
    criticalTimeScale m ≤ criticalRadius m δ :=
  (le_div_iff₀ hδ.1).mpr (mul_le_of_le_one_right (criticalTimeScale_pos m).le hδ.2.le)

private theorem criticalScale_le_right (m : ℕ) : criticalTimeScale m ≤ criticalRight m := by
  unfold criticalTimeScale criticalRight
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (positive_criticalCount m) (by norm_num)

def criticalAllReferenceEvent (m : ℕ) (δ : ℝ) : Set (Block m) :=
  ⋂ t : Icc (-criticalTimeScale m) (criticalTimeScale m), criticalReferenceEvent m δ t

theorem measurableSet_criticalAllReferenceEvent (m : ℕ) (δ : ℝ) :
    MeasurableSet (criticalAllReferenceEvent m δ) := by
  apply IsClosed.measurableSet
  apply isClosed_iInter
  intro t
  have he : criticalReferenceEvent m δ t =
      ⋂ j : Fin (m+1), {Z : Block m |
        |Z j (criticalUnitTime (-criticalRadius m δ) (criticalRight m) t) -
          airyReferenceHeight j.val t| ≤ δ * criticalTimeScale m ^ 2 / 2} := by
    ext Z
    simp only [criticalReferenceEvent, mem_iInter, mem_setOf_eq]
  rw [he]
  exact isClosed_iInter fun j => isClosed_le
    ((((continuous_eval_const _).comp (continuous_apply j)).sub continuous_const).abs)
      continuous_const

def criticalKernelReferenceGood (m : ℕ) (δ : ℝ) : Set Ensemble :=
  {L | avoidanceBlockMeasure 1 (-criticalRadius m δ) (criticalRight m) 0 m L
    (criticalAllReferenceEvent m δ)ᶜ ≤ ENNReal.ofReal δ}

theorem measurableSet_criticalKernelReferenceGood_exterior
    {μ : Measure Ensemble} (hG : HasBrownianGibbs 1 μ) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    MeasurableSet[exteriorSigma 0 m (-criticalRadius m δ) (criticalRight m)]
      (criticalKernelReferenceGood m δ) :=
  ((hG.2.2 _ _ 0 m (criticalInterval_nonempty m hδ)).2 _
    (measurableSet_criticalAllReferenceEvent m δ).compl).1 measurableSet_Iic

private theorem globalLawEvent_subset_criticalAllReference {m : ℕ} {δ : ℝ}
    (hδ : δ ∈ Ioo (0:ℝ) (1/4)) :
    globalLawEvent (m+1) (δ^4) δ⁻¹ ⊆
      extractBlock (-criticalRadius m δ) (criticalRight m) 0 m ⁻¹'
        criticalAllReferenceEvent m δ := by
  have hδ' : δ ∈ Ioo (0:ℝ) 1 := ⟨hδ.1, hδ.2.trans (by norm_num)⟩
  have hInv : 1 ≤ δ⁻¹ := by rw [← one_div]; exact (le_div_iff₀ hδ.1).mpr (by simpa only [one_mul] using hδ'.2.le)
  have hIdx : m+1 ≤ ⌊δ⁻¹*((m+1:ℕ):ℝ)⌋₊ := by
    apply Nat.le_floor
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) hInv
  have hBudget : δ^4 ≤ δ/2 := by
    have h := pow_le_pow_left₀ hδ.1.le hδ.2.le 3
    norm_num at h
    have hh := mul_le_mul_of_nonneg_right h hδ.1.le
    nlinarith only [hh,hδ.1]
  intro L hL
  apply mem_iInter.mpr
  intro t j
  let u := criticalUnitTime (-criticalRadius m δ) (criticalRight m) t
  have hIn : (t:ℝ) ∈ Icc (-criticalRadius m δ) (criticalRight m) := by
    exact ⟨(neg_le_neg (criticalScale_le_radius (m := m) hδ')).trans t.property.1,
      t.property.2.trans (criticalScale_le_right m)⟩
  have hEq := physicalTime_criticalUnitTime (criticalInterval_nonempty m hδ.1) hIn
  have hTimes : (t:ℝ) ∈ onScaleInterval (m+1) δ⁻¹ := by
    rw [onScaleInterval, ← criticalScale_eq]
    have h := le_mul_of_one_le_left (criticalTimeScale_pos m).le hInv
    exact ⟨((by rw [neg_mul]; exact neg_le_neg h) : -δ⁻¹*criticalTimeScale m ≤ -criticalTimeScale m).trans
      t.property.1, t.property.2.trans h⟩
  have h := hL ⟨j.val,j.isLt.trans_le hIdx⟩ t hTimes
  change |L j.val t - airyReferenceHeight j.val t| ≤ δ^4 * onScaleTime (m+1)^2 at h
  change |L (0+j.val) (physicalTime (-criticalRadius m δ) (criticalRight m) u) -
    airyReferenceHeight j.val t| ≤ δ * criticalTimeScale m ^ 2 / 2
  rw [zero_add, show physicalTime (-criticalRadius m δ) (criticalRight m) u = t from hEq]
  rw [← criticalScale_eq] at h
  have hh := mul_le_mul_of_nonneg_right hBudget (sq_nonneg (criticalTimeScale m))
  linarith only [h,hh]

set_option maxHeartbeats 780000 in
/-- The conditional Markov estimate in (3.26). It controls the
full critical reference window, and hence each individual time. -/
theorem eventually_criticalKernelReferenceGood_high_probability
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    (hGlobal : HasGlobalLawEstimates μ) {δ : ℝ} (hδ : δ ∈ Ioo (0:ℝ) (1/4)) :
    ∀ᶠ m in atTop, μ (criticalKernelReferenceGood m δ)ᶜ ≤ ENNReal.ofReal (δ^3) := by
  have hInv : 1 < δ⁻¹ := by
    rw [← one_div]
    exact (lt_div_iff₀ hδ.1).mpr (by linarith only [hδ.2])
  have he := (tendsto_add_atTop_nat 1).eventually (hGlobal δ⁻¹ hInv (δ^4) (pow_pos hδ.1 _))
  filter_upwards [he] with m hm
  let a := -criticalRadius m δ
  let b := criticalRight m
  let F := criticalAllReferenceEvent m δ
  let K (L : Ensemble) := avoidanceBlockMeasure 1 a b 0 m L Fᶜ
  have hF : MeasurableSet F := measurableSet_criticalAllReferenceEvent _ _
  have hB : μ (extractBlock a b 0 m ⁻¹' Fᶜ) ≤ ENNReal.ofReal (δ^4) := by
    refine (measure_mono ?_).trans hm
    rw [preimage_compl]
    exact compl_subset_compl.mpr (globalLawEvent_subset_criticalAllReference hδ)
  have hKint : (∫⁻ L, K L ∂μ) ≤ ENNReal.ofReal (δ^4) := by
    change (∫⁻ L, avoidanceBlockMeasure 1 a b 0 m L Fᶜ ∂μ) ≤ _
    rw [← measure_extractBlock_eq_lintegral hG (criticalInterval_nonempty m hδ.1) 0 m hF.compl]
    exact hB
  have hK : Measurable K :=
    (((hG.2.2 a b 0 m (criticalInterval_nonempty m hδ.1)).2 _ hF.compl).1).mono
      (exteriorSigma_le 0 m a b) le_rfl
  have hMk := (meas_ge_le_lintegral_div (μ := μ) hK.aemeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hδ.1) ENNReal.ofReal_ne_top)
  have hs : (criticalKernelReferenceGood m δ)ᶜ ⊆ {L | ENNReal.ofReal δ ≤ K L} := by
    intro L hL
    change ¬ K L ≤ ENNReal.ofReal δ at hL
    exact (lt_of_not_ge hL).le
  refine ((measure_mono hs).trans hMk).trans ?_
  have hLe := ENNReal.div_le_div_right hKint (ENNReal.ofReal δ)
  refine hLe.trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos hδ.1]
  congr 1
  field_simp [hδ.1.ne']

/-- The curvature event of Lemma 3.23, with the second derivative
normalization of the reference parabola. -/
def criticalCurvatureGood (m : ℕ) (δ : ℝ) : Set Ensemble :=
  {L | let T := criticalRadius m δ
    ∃ h : ℝ → ℝ, ContinuousOn h (Icc (-T) T) ∧
      (∀ s ∈ Ioo (-T) T, DifferentiableAt ℝ h s ∧ DifferentiableAt ℝ (deriv h) s ∧
        |deriv (deriv h) s + Real.sqrt 2| ≤ δ) ∧
      ∀ s ∈ Icc (-T) T, |L (m+1) s - h s| < criticalCount m ^ (-(1/6:ℝ))}

/-- The precise remaining curvature estimate in Lemma 3.23. -/
def HasCriticalCurvatureEstimates (μ : Measure Ensemble) : Prop :=
  ∀ δ ∈ Ioo (0:ℝ) (1/4), ∀ᶠ m in atTop, ∃ E : Set Ensemble,
    MeasurableSet[exteriorSigma 0 m (-criticalRadius m δ) (criticalRight m)] E ∧
    μ Eᶜ ≤ ENNReal.ofReal (δ/2) ∧ E ⊆ criticalCurvatureGood m δ

set_option maxHeartbeats 1050000 in
/-- Lemma 3.21 follows from the global law and the curvature statement
once the on-scale event is available. -/
theorem hasFixedCriticalExterior_of_globalLaw_and_curvature
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    (hParabolic : HasParabolicDecay μ) (hOnScale : HasOnScaleEstimates μ)
    (hGlobal : HasGlobalLawEstimates μ) (hCurv : HasCriticalCurvatureEstimates μ) :
    HasFixedCriticalExterior μ := by
  apply hasFixedCriticalExterior_of_reference_bounds hG
  intro δ hδ
  filter_upwards [eventually_criticalRightGood_high_probability hG hParabolic hOnScale (half_pos (half_pos hδ.1)),
    eventually_criticalWallGood_high_probability hGlobal hδ,
    eventually_criticalKernelReferenceGood_high_probability hG hGlobal hδ, hCurv δ hδ]
    with m hRight hWall hProfile hSmooth
  obtain ⟨E,hE,hEprob,hESub⟩ := hSmooth
  let X := ((criticalRightGood m ∩ criticalWallGood m δ) ∩ criticalKernelReferenceGood m δ) ∩ E
  letI : MeasurableSpace Ensemble := exteriorSigma 0 m (-criticalRadius m δ) (criticalRight m)
  have hX : MeasurableSet X :=
    (((measurableSet_criticalRightGood_exterior m δ).inter (measurableSet_criticalWallGood_exterior m δ)).inter
      (measurableSet_criticalKernelReferenceGood_exterior hG m hδ.1)).inter hE
  refine ⟨X,hX,?_,?_⟩
  · have h3 : δ^3 ≤ δ/16 := by
      have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.1.le hδ.2.le 2) hδ.1.le
      norm_num at h
      nlinarith only [h]
    have h4 : δ^4 ≤ δ/64 := by
      have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.1.le hδ.2.le 3) hδ.1.le
      norm_num at h
      nlinarith only [h]
    change μ Xᶜ ≤ _
    simp only [X, compl_inter]
    refine ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add hRight hWall)) hProfile)) hEprob)).trans ?_
    have hQuarter : 0 ≤ δ/2/2 := (half_pos (half_pos hδ.1)).le
    have hHalf : 0 ≤ δ/2 := (half_pos hδ.1).le
    have hp4 : 0 ≤ δ^4 := pow_nonneg hδ.1.le _
    have hp3 : 0 ≤ δ^3 := pow_nonneg hδ.1.le _
    rw [← ENNReal.ofReal_add hQuarter hp4,
      ← ENNReal.ofReal_add (add_nonneg hQuarter hp4) hp3,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg hQuarter hp4) hp3) hHalf]
    exact ENNReal.ofReal_le_ofReal (by linarith only [h3,h4,hδ.1])
  · intro L hL
    refine ⟨hL.1.1.1, hESub hL.2, ?_, ?_⟩
    · intro t ht
      exact hL.1.1.2 t ⟨(neg_le_neg (criticalScale_le_radius ⟨hδ.1,hδ.2.trans (by norm_num)⟩)).trans ht.1,
        ht.2.trans (criticalScale_le_radius ⟨hδ.1,hδ.2.trans (by norm_num)⟩)⟩
    · intro t ht
      exact (measure_mono (compl_subset_compl.mpr (iInter_subset _ (⟨t,ht⟩ :
        Icc (-criticalTimeScale m) (criticalTimeScale m))))).trans hL.1.2

end

end AggarwalHuang

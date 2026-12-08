import AggarwalHuang.ExteriorOnScale
import AggarwalHuang.RecenteringAiryStationarity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The on-scale events and the recentered floor

Definitions 3.5–3.7 give quantitative regularity estimates for the
curves at ranks comparable to the resampled rank. Section 20.1 applies
them to the two curves on either side of the bottom resampled boundary.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set SixVertexJams.LineEnsemble
open scoped ENNReal NNReal Topology

noncomputable section

theorem measurableSet_forall_continuous_nonpos_on
    {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
    (D : Set X) (F : Ω → X → ℝ) (hF : ∀ L, Continuous (F L))
    (hM : ∀ t, Measurable (fun L => F L t)) :
    MeasurableSet {L | ∀ t ∈ D, F L t ≤ 0} := by
  obtain ⟨s, hsub, hs, hcl⟩ := (TopologicalSpace.IsSeparable.of_separableSpace D).exists_countable_dense_subset
  have hE : {L | ∀ t ∈ D, F L t ≤ 0} = ⋂ t ∈ s, {L | F L t ≤ 0} := by
    ext L
    simp only [mem_setOf_eq, mem_iInter]
    refine ⟨fun h t ht => h t (hsub ht), fun h t ht => ?_⟩
    have hClosed : IsClosed {t | F L t ≤ 0} := isClosed_le (hF L) continuous_const
    exact closure_minimal (show s ⊆ {t | F L t ≤ 0} from h) hClosed (hcl ht)
  rw [hE]
  exact MeasurableSet.biInter hs fun t _ => measurableSet_le (hM t) measurable_const

/-- (k^{2/3}), with paper rank `k = i+1`. -/
def onScaleRankHeight (i : ℕ) : ℝ := ((i : ℝ) + 1) ^ (2 / 3 : ℝ)

/-- (k^{-1/3}), with paper rank `k = i+1`. -/
def onScaleInverseRank (i : ℕ) : ℝ := ((i : ℝ) + 1) ^ (-(1 / 3 : ℝ))

def gapAllowance (k : ℕ) (B : ℝ) (i j : ℕ) : ℝ :=
  B * (onScaleRankHeight j - onScaleRankHeight i) + (Real.log k) ^ 25 * onScaleInverseRank i

/-- Definition 3.5. The integer `k` counts the number of curves. -/
def onScaleGapEvent (k : ℕ) (D : Set ℝ) (B : ℝ) : Set Ensemble :=
  {L | ∀ i j : ℕ, i < j → j < k → ∀ t ∈ D, L i t - L j t ≤ gapAllowance k B i j}

theorem measurableSet_onScaleGapEvent (k : ℕ) (D : Set ℝ) (B : ℝ) :
    MeasurableSet (onScaleGapEvent k D B) := by
  let E (i j : ℕ) := {L : Ensemble | i < j → j < k → ∀ t ∈ D, L i t - L j t ≤ gapAllowance k B i j}
  have hE (i j : ℕ) : MeasurableSet (E i j) := by
    by_cases h : i < j ∧ j < k
    · have hs := measurableSet_forall_continuous_nonpos_on D
        (fun (L : Ensemble) t => L i t - L j t - gapAllowance k B i j)
        (fun L => ((L i).continuous.sub (L j).continuous).sub continuous_const)
        (fun t => ((measurable_eval i t).sub (measurable_eval j t)).sub_const _)
      simpa only [E, h.1, h.2, true_implies, sub_nonpos] using hs
    · by_cases hij : i < j
      · have hjk : ¬ j < k := fun hjk => h ⟨hij,hjk⟩
        simp [E, hjk]
      · simp [E, hij]
  have hEq : onScaleGapEvent k D B = ⋂ i, ⋂ j, E i j := by
    ext L
    simp [onScaleGapEvent, E]
  rw [hEq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter (hE i)

def regularAllowance (i : ℕ) (B v d : ℝ) : ℝ :=
  4 * Real.sqrt (v * d) + B * ((i : ℝ) + 1) ^ (1 / 3 : ℝ) * d +
    ((i : ℝ) + 1) ^ (-(25 : ℝ))

/-- Definition 3.6 with physical times `t,s` in place of `t,t+s`. -/
def onScaleRegularEvent (i : ℕ) (D : Set ℝ) (B v : ℝ) : Set Ensemble :=
  {L | ∀ t ∈ D, ∀ s ∈ D, |L i s - L i t| ≤ regularAllowance i B v |s - t|}

theorem measurableSet_onScaleRegularEvent (i : ℕ) (D : Set ℝ) (B v : ℝ) :
    MeasurableSet (onScaleRegularEvent i D B v) := by
  let F (L : Ensemble) (ts : ℝ × ℝ) :=
    |L i ts.2 - L i ts.1| - regularAllowance i B v |ts.2 - ts.1|
  have hF (L : Ensemble) : Continuous (F L) := by
    have h1 := (L i).continuous.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
    have h2 := (L i).continuous.comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
    exact (h2.sub h1).abs.sub (by unfold regularAllowance; fun_prop)
  have hM (ts : ℝ × ℝ) : Measurable (fun L => F L ts) :=
    (((measurable_eval i ts.2).sub (measurable_eval i ts.1)).abs).sub_const _
  have hEq : onScaleRegularEvent i D B v =
      {L | ∀ ts ∈ D ×ˢ D, F L ts ≤ 0} := by
    ext L
    simp only [onScaleRegularEvent, mem_setOf_eq, F, sub_nonpos]
    exact ⟨fun h ts ht => h ts.1 ht.1 ts.2 ht.2, fun h t ht s hs => h (t,s) ⟨ht,hs⟩⟩
  rw [hEq]
  exact measurableSet_forall_continuous_nonpos_on _ F hF hM

def onScaleInterval (k : ℕ) (A : ℝ) : Set ℝ :=
  Icc (-A * onScaleTime k) (A * onScaleTime k)

/-- Definition 3.7. All ranks in the index window are one-based. -/
def onScaleEvent (k : ℕ) (A B R : ℝ) : Set Ensemble :=
  (⋂ i : ℕ, if i+1 ∈ Icc ⌈(k : ℝ) / B⌉₊ ⌊B * (k : ℝ)⌋₊ then
    mediumEvent i (onScaleRankHeight i / 100) (450 * onScaleRankHeight i)
      (onScaleInterval k (3 * A)) ∩
    onScaleRegularEvent i (onScaleInterval k A) (1000 * A * B) (B * k) else univ) ∩
  onScaleGapEvent k (onScaleInterval k A) R

theorem measurableSet_onScaleEvent (k : ℕ) (A B R : ℝ) :
    MeasurableSet (onScaleEvent k A B R) := by
  classical
  unfold onScaleEvent
  apply MeasurableSet.inter _ (measurableSet_onScaleGapEvent _ _ _)
  apply MeasurableSet.iInter
  intro i
  split_ifs
  · exact (measurableSet_mediumEvent _ _ _ _).inter (measurableSet_onScaleRegularEvent _ _ _ _)
  · exact MeasurableSet.univ

/-- The quantitative input in Theorem 3.8. -/
def HasOnScaleEstimates (μ : Measure Ensemble) : Prop :=
  ∀ A ≥ 2, ∀ B ≥ 2, ∃ c > 0, ∃ C₁ > 1, ∃ C₂ > 1, ∀ R ≥ C₂, ∀ k : ℕ, 0 < k →
    μ (topEvent (C₁⁻¹ * onScaleTime k^2) (onScaleInterval k C₂) ∩
      (onScaleEvent k A B R)ᶜ) ≤ ENNReal.ofReal (c⁻¹ * Real.exp (-c * (Real.log k)^2))

/-- The floor constraint in (20.2), expressed on the original ensemble. -/
def prop20FloorEvent (n : ℕ) : Set Ensemble :=
  {L | ∀ t ∈ Icc (-prop20Radius n) (prop20Radius n),
    |boundaryRecenter (prop20Bottom n) (prop20Radius n) L (prop20Bottom n + 1) t -
      boundaryRecenter (prop20Bottom n) (prop20Radius n) L (prop20Bottom n) (-prop20Radius n)| ≤
      prop20FloorTolerance n}

theorem measurableSet_prop20FloorEvent (n : ℕ) : MeasurableSet (prop20FloorEvent n) := by
  let m := prop20Bottom n
  let T := prop20Radius n
  let F (L : Ensemble) (t : ℝ) :=
    |boundaryRecenter m T L (m+1) t - boundaryRecenter m T L m (-T)| - prop20FloorTolerance n
  have hF (L : Ensemble) : Continuous (F L) :=
    (((boundaryRecenter m T L (m+1)).continuous.sub continuous_const).abs).sub continuous_const
  have hM (t : ℝ) : Measurable (fun L => F L t) :=
    ((((measurable_eval (m+1) t).sub (measurable_eval m (-T))).comp
      (measurable_boundaryRecenter m T)).abs).sub_const _
  simpa only [F, sub_nonpos] using!
    measurableSet_forall_continuous_nonpos_on (Icc (-T) T) F hF hM

private theorem regularAllowance_mono_length (i : ℕ) {B v : ℝ} (hB : 0 ≤ B) (hv : 0 ≤ v) :
    Monotone (regularAllowance i B v) := by
  intro d e hde
  have h1 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hde hv)
  have hCoeff : 0 ≤ B * ((i : ℝ) + 1) ^ (1 / 3 : ℝ) :=
    mul_nonneg hB (Real.rpow_nonneg (by positivity) _)
  have h2 := mul_le_mul_of_nonneg_left hde hCoeff
  unfold regularAllowance
  linarith

private theorem slope_mul_le_endpointVariation (m : ℕ) {T t : ℝ}
    (hT : 0 < T) (ht : t ∈ Icc (-T) T) (L : Ensemble) :
    |boundarySlope m T L * (t + T)| ≤ |L m T - L m (-T)| := by
  rw [boundarySlope, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2*T),
    abs_of_nonneg (by linarith [ht.1] : 0 ≤ t + T)]
  have h := mul_le_mul_of_nonneg_left (show t + T ≤ 2 * T by linarith [ht.2])
    (show 0 ≤ |L m T - L m (-T)| / (2 * T) by positivity)
  rwa [div_mul_cancel₀ _ (by positivity : 2*T ≠ 0)] at h

/-- The deterministic floor oscillation bound before the final use of
the powers (N=n^{15}), (T=n^{1/3}) in §20.1. -/
theorem recenteredFloor_deviation_le
    {m : ℕ} {T v B R : ℝ} (L : Ensemble) (hT : 0 < T) (hv : 0 ≤ v) (hB : 0 ≤ B)
    (hOrder : StrictlyOrdered L)
    (hReg₁ : L ∈ onScaleRegularEvent m (Icc (-T) T) B v)
    (hReg₂ : L ∈ onScaleRegularEvent (m+1) (Icc (-T) T) B v)
    (hGap : L m (-T) - L (m+1) (-T) ≤ gapAllowance (m+2) R m (m+1))
    {t : ℝ} (ht : t ∈ Icc (-T) T) :
    |boundaryRecenter m T L (m+1) t - boundaryRecenter m T L m (-T)| ≤
      regularAllowance (m+1) B v (2*T) + regularAllowance m B v (2*T) +
        gapAllowance (m+2) R m (m+1) := by
  have hLeft : -T ∈ Icc (-T) T := ⟨le_rfl, by linarith⟩
  have hRight : T ∈ Icc (-T) T := ⟨by linarith, le_rfl⟩
  have hRegt := hReg₂ (-T) hLeft t ht
  have hRegT := hReg₁ (-T) hLeft T hRight
  have htDist : |t - -T| ≤ 2*T := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2]
  have hTDist : |T - -T| = 2*T := by rw [abs_of_nonneg (by linarith)]; ring
  rw [hTDist] at hRegT
  have hRegt' := hRegt.trans (regularAllowance_mono_length (m+1) hB hv htDist)
  have hSlope := (slope_mul_le_endpointVariation m hT ht L).trans hRegT
  have hEq :
      boundaryRecenter m T L (m+1) t - boundaryRecenter m T L m (-T) =
        ((L (m+1) t - L (m+1) (-T)) - boundarySlope m T L * (t+T)) +
          (L (m+1) (-T) - L m (-T)) := by
    simp only [boundaryRecenter_apply]
    ring
  rw [hEq]
  apply (abs_add_le _ _).trans
  have hDiff := (abs_sub _ _).trans (add_le_add hRegt' hSlope)
  have hLast : |L (m+1) (-T) - L m (-T)| ≤ gapAllowance (m+2) R m (m+1) := by
    rw [abs_of_nonpos (sub_nonpos.mpr (hOrder m (-T)).le), neg_sub]
    exact hGap
  exact add_le_add hDiff hLast

private theorem prop20Rank_eq (n : ℕ) : prop20Bottom n + 1 = (n+1)^15 := by
  have h : 0 < (n+1)^15 := by positivity
  unfold prop20Bottom
  omega

set_option maxHeartbeats 1000000 in
/-- The regularity and gap bounds used in (20.8) follow from
`SCL_{N+1}`. Its gap event includes both adjacent ranks `N,N+1`. -/
theorem floor_deviation_of_prop20OnScale
    (n : ℕ) {R : ℝ} {L : Ensemble} (hOrder : StrictlyOrdered L)
    (hSCL : L ∈ onScaleEvent (prop20Bottom n + 2) 2 2 R)
    {t : ℝ} (ht : t ∈ Icc (-prop20Radius n) (prop20Radius n)) :
    |boundaryRecenter (prop20Bottom n) (prop20Radius n) L (prop20Bottom n + 1) t -
      boundaryRecenter (prop20Bottom n) (prop20Radius n) L (prop20Bottom n) (-prop20Radius n)| ≤
      regularAllowance (prop20Bottom n + 1) 4000 (2 * (prop20Bottom n + 2 : ℕ)) (2 * prop20Radius n) +
      regularAllowance (prop20Bottom n) 4000 (2 * (prop20Bottom n + 2 : ℕ)) (2 * prop20Radius n) +
      gapAllowance (prop20Bottom n + 2) R (prop20Bottom n) (prop20Bottom n + 1) := by
  let m := prop20Bottom n
  let k := m + 2
  let T := prop20Radius n
  have hk : 0 < k := by dsimp [k]; positivity
  have hnto : n+1 ≤ k := by
    have h : n+1 ≤ (n+1)^15 := le_self_pow₀ (by omega) (by decide)
    rw [← prop20Rank_eq] at h
    dsimp [k, m]
    omega
  have hRad : T ≤ onScaleTime k := by
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnto) (by norm_num)
  have hSub : Icc (-T) T ⊆ onScaleInterval k 2 := by
    intro s hs
    change -2 * onScaleTime k ≤ s ∧ s ≤ 2 * onScaleTime k
    have hp := onScaleTime_pos hk
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hReg (i : ℕ) (hi : i = m ∨ i = m+1) :
      L ∈ onScaleRegularEvent i (Icc (-T) T) 4000 (2*k) := by
    have hI : i+1 ∈ Icc ⌈(k : ℝ) / 2⌉₊ ⌊2 * (k : ℝ)⌋₊ := by
      have h₁ : k ≤ 2*(i+1) := by dsimp [k]; omega
      have h₂ : i+1 ≤ 2*k := by dsimp [k]; omega
      refine ⟨Nat.ceil_le.mpr ?_, Nat.le_floor ?_⟩
      · have hh : (k : ℝ) ≤ 2*((i : ℝ)+1) := by exact_mod_cast h₁
        push_cast
        linarith
      · exact_mod_cast h₂
    have hIn := mem_iInter.mp hSCL.1 i
    rw [if_pos hI] at hIn
    intro s hs s' hs'
    simpa only [show (1000 : ℝ) * 2 * 2 = 4000 by norm_num] using hIn.2 s (hSub hs) s' (hSub hs')
  have hGap := hSCL.2 m (m+1) (by omega) (by omega) (-T)
    (hSub ⟨le_rfl, by linarith [pos_prop20Radius n]⟩)
  exact recenteredFloor_deviation_le (v := 2 * (k : ℝ)) (B := 4000) L (pos_prop20Radius n)
    (by positivity) (by norm_num) hOrder (hReg m (Or.inl rfl)) (hReg (m+1) (Or.inr rfl)) hGap ht

private theorem adjacentRankHeight_sub_le_one (i : ℕ) :
    onScaleRankHeight (i+1) - onScaleRankHeight i ≤ 1 := by
  let x := (i : ℝ) + 1
  have hx₁ : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg i)
  have hx : 0 < x := zero_lt_one.trans_le hx₁
  have hp := rpow_one_add_le_one_add_mul_self
    (s := 1/x) (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hx.le])
    (p := 2/3) (by norm_num) (by norm_num)
  have hfact : x * (1+1/x) = x+1 := by field_simp [hx.ne']
  have hle : x ^ (2/3 : ℝ) / x ≤ 1 := by
    apply (div_le_one hx).2
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx₁
      (by norm_num : (2/3 : ℝ) ≤ 1)
  unfold onScaleRankHeight
  push_cast
  change (x+1) ^ (2/3 : ℝ) - x ^ (2/3 : ℝ) ≤ 1
  rw [← hfact, Real.mul_rpow hx.le (by positivity)]
  calc
    _ ≤ x ^ (2/3 : ℝ) * (1 + (2/3) * (1/x)) - x ^ (2/3 : ℝ) := by
      have h : (1+1/x) ^ (2/3 : ℝ) ≤ 1 + (2/3) * (1/x) := by linarith
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left h (by positivity)) _
    _ = (x ^ (2/3 : ℝ) / x) * (2/3) := by ring
    _ ≤ 1 := by linarith

private theorem eventually_const_mul_rpow_le {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * x ^ a ≤ x ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop C,
    eventually_gt_atTop (0 : ℝ)] with x hx hp
  calc
    C * x ^ a ≤ x ^ (b - a) * x ^ a := mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hp.le _)
    _ = x ^ b := by rw [← Real.rpow_add hp, sub_add_cancel]

set_option maxHeartbeats 1000000 in
private theorem prop20RegularAllowance_bound (n : ℕ) (i : ℕ)
    (hi : i ≤ prop20Bottom n+1) :
    regularAllowance i 4000 (2 * ((prop20Bottom n+2 : ℕ) : ℝ)) (2*prop20Radius n) ≤
      4 * Real.sqrt 8 * ((n : ℝ)+1) ^ (23/3 : ℝ) +
        16000 * ((n : ℝ)+1) ^ (16/3 : ℝ) + 1 := by
  let x := (n : ℝ) + 1
  let v := ((prop20Bottom n+2 : ℕ) : ℝ)
  have hx₁ : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hx : 0 < x := zero_lt_one.trans_le hx₁
  have hX : 1 ≤ x ^ (15 : ℕ) := one_le_pow₀ hx₁
  have hv : v = x ^ (15 : ℕ) + 1 := by
    have h := congrArg (fun a : ℕ => (a : ℝ)) (prop20Rank_eq n)
    push_cast at h
    dsimp [v, x]
    push_cast
    linarith
  have hv' : v ≤ 2 * x ^ (15 : ℕ) := by linarith
  have hi' : (i : ℝ)+1 ≤ v := by
    have h : i+1 ≤ prop20Bottom n+2 := by omega
    simpa only [v, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using (Nat.cast_le.mpr h : (↑(i+1) : ℝ) ≤ ↑(prop20Bottom n+2))
  have hT : prop20Radius n = x ^ (1/3 : ℝ) := rfl
  have hPow : x ^ (15 : ℕ) * x ^ (1/3 : ℝ) = x ^ (46/3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx]
    norm_num
  have hSqrt : Real.sqrt (2 * v * (2*prop20Radius n)) ≤
      Real.sqrt 8 * x ^ (23/3 : ℝ) := by
    have h : 2 * v * (2*prop20Radius n) ≤ 8 * x ^ (46/3 : ℝ) := by
      rw [hT, ← hPow]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hv') (Real.rpow_nonneg hx.le (1/3 : ℝ))]
    refine (Real.sqrt_le_sqrt h).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8), Real.sqrt_eq_rpow (x ^ (46/3 : ℝ)),
      ← Real.rpow_mul hx.le]
    norm_num
  have hIRank : ((i : ℝ)+1) ^ (1/3 : ℝ) ≤ 2 * x ^ (5 : ℕ) := by
    refine (Real.rpow_le_rpow (by positivity) (hi'.trans hv') (by norm_num)).trans ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity), ← Real.rpow_natCast_mul hx.le]
    norm_num
    have hTwo : (2 : ℝ) ^ (1/3 : ℝ) ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1/3 : ℝ) ≤ 1)
    exact mul_le_mul_of_nonneg_right hTwo (by positivity)
  have hDrift : 4000 * ((i : ℝ)+1) ^ (1/3 : ℝ) * (2*prop20Radius n) ≤
      16000 * x ^ (16/3 : ℝ) := by
    rw [hT, show x ^ (16/3 : ℝ) = x ^ (5 : ℕ) * x ^ (1/3 : ℝ) by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx]; norm_num]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hIRank) (Real.rpow_nonneg hx.le (1/3 : ℝ))]
  have hSmall : ((i : ℝ)+1) ^ (-(25 : ℝ)) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_left (Nat.cast_nonneg i)) (by norm_num : -(25 : ℝ) ≤ 0)
  unfold regularAllowance
  linarith only [hSqrt, hDrift, hSmall]

private theorem prop20GapAllowance_bound (n : ℕ) (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R) :
    gapAllowance (prop20Bottom n + 2) R (prop20Bottom n) (prop20Bottom n + 1) ≤
      R + (16 * Real.log ((n : ℝ)+1)) ^ (25 : ℕ) := by
  let x := (n : ℝ)+1
  let k := ((prop20Bottom n+2 : ℕ) : ℝ)
  have hx₂ : 2 ≤ x := by
    have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [x]
    linarith
  have hx : 0 < x := by linarith
  have hk₁ : 1 ≤ k := by change (1 : ℝ) ≤ ↑(prop20Bottom n + 2); exact_mod_cast (by omega : 1 ≤ prop20Bottom n+2)
  have hk : k = x ^ (15 : ℕ) + 1 := by
    have h := congrArg (fun a : ℕ => (a : ℝ)) (prop20Rank_eq n)
    push_cast at h
    dsimp [k,x]
    push_cast
    linarith
  have hX : 1 ≤ x ^ (15 : ℕ) := one_le_pow₀ (by linarith)
  have hk' : k ≤ 2 * x ^ (15 : ℕ) := by linarith
  have hLog : Real.log k ≤ 16 * Real.log x := by
    apply (Real.log_le_log (by linarith) hk').trans
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ hx.ne'), Real.log_pow]
    norm_num
    linarith only [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx₂]
  have hP := pow_le_pow_left₀ (Real.log_nonneg hk₁) hLog 25
  have hInv : onScaleInverseRank (prop20Bottom n) ≤ 1 := by
    unfold onScaleInverseRank
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_left (Nat.cast_nonneg (prop20Bottom n))) (by norm_num : -(1/3 : ℝ) ≤ 0)
  have hG := mul_le_mul_of_nonneg_left (adjacentRankHeight_sub_le_one (prop20Bottom n)) hR
  have hL : (Real.log k)^25 * onScaleInverseRank (prop20Bottom n) ≤ (16 * Real.log x)^25 :=
    (mul_le_of_le_one_right (pow_nonneg (Real.log_nonneg hk₁) _) hInv).trans hP
  unfold gapAllowance
  linarith only [hG, hL]

set_option maxHeartbeats 1000000 in
private theorem eventually_prop20FloorAllowance_le {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ n in atTop,
      regularAllowance (prop20Bottom n + 1) 4000 (2 * (prop20Bottom n + 2 : ℕ)) (2 * prop20Radius n) +
      regularAllowance (prop20Bottom n) 4000 (2 * (prop20Bottom n + 2 : ℕ)) (2 * prop20Radius n) +
      gapAllowance (prop20Bottom n + 2) R (prop20Bottom n) (prop20Bottom n + 1) ≤
      prop20FloorTolerance n := by
  let x (n : ℕ) := (n : ℝ) + 1
  have hX : Tendsto x atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hLog := (isLittleO_log_rpow_rpow_atTop 25 (by norm_num : (0 : ℝ) < 8)).bound
    (c := (1 / (4 * (16 : ℝ)^25))) (by positivity)
  filter_upwards [hX.eventually (eventually_const_mul_rpow_le (a := 23/3) (b := 8) (by norm_num)
      (32 * Real.sqrt 8)),
    hX.eventually (eventually_const_mul_rpow_le (a := 16/3) (b := 8) (by norm_num) 128000),
    hX.eventually (eventually_const_mul_rpow_le (a := 0) (b := 8) (by norm_num) (4*(R+2))),
    hX.eventually hLog, eventually_ge_atTop (1 : ℕ)] with n h1 h2 h3 h4 hn
  have hx₁ : 1 ≤ x n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hn8 : (x n) ^ (8 : ℝ) = prop20FloorTolerance n := Real.rpow_natCast _ 8
  rw [hn8] at h1 h2 h3 h4
  simp only [Real.rpow_zero, mul_one] at h3
  have hLogPower : Real.log (x n) ^ (25 : ℝ) = Real.log (x n) ^ (25 : ℕ) :=
    Real.rpow_natCast _ 25
  rw [hLogPower, Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hx₁) _),
    Real.norm_of_nonneg (by unfold prop20FloorTolerance; positivity)] at h4
  have hLogBudget : 4 * (16 * Real.log (x n)) ^ (25 : ℕ) ≤ prop20FloorTolerance n := by
    have hW : Real.log (x n) ^ (25 : ℕ) ≤ prop20FloorTolerance n / (4 * (16 : ℝ)^25) := by
      simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using h4
    calc
      _ = (Real.log (x n)) ^ (25 : ℕ) * (4 * (16 : ℝ)^25) := by rw [mul_pow]; ac_rfl
      _ ≤ _ := (le_div_iff₀ (by norm_num)).mp hW
  have hA := prop20RegularAllowance_bound n (prop20Bottom n+1) le_rfl
  have hB := prop20RegularAllowance_bound n (prop20Bottom n) (Nat.le_succ _)
  have hGap := prop20GapAllowance_bound n hn hR
  dsimp [x] at h1 h2 hLogBudget
  linarith only [hA, hB, hGap, h1, h2, h3, hLogBudget]

/-- The good on-scale event implies the floor part of the good exterior
at all sufficiently large resampling sizes. -/
theorem eventually_floorEvent_of_onScale {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ n in atTop, ∀ L : Ensemble, StrictlyOrdered L →
      L ∈ onScaleEvent (prop20Bottom n + 2) 2 2 R → L ∈ prop20FloorEvent n := by
  filter_upwards [eventually_prop20FloorAllowance_le hR] with n hn L hOrd hScale t ht
  exact (floor_deviation_of_prop20OnScale n hOrd hScale ht).trans hn

private theorem tendsto_measure_compl_zero_iff {ι Ω : Type*} [MeasurableSpace Ω]
    {l : Filter ι} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ι → Set Ω} (hE : ∀ n, MeasurableSet (E n)) :
    Tendsto (fun n => μ (E n)ᶜ) l (𝓝 0) ↔ Tendsto (fun n => μ (E n)) l (𝓝 1) := by
  simp_rw [measure_compl (hE _) (measure_ne_top _ _), measure_univ]
  exact ENNReal.tendsto_const_sub_nhds_zero_iff ENNReal.one_ne_top (fun _ => prob_le_one)

private theorem tendsto_measure_inter_one {ι Ω : Type*} [MeasurableSpace Ω]
    {l : Filter ι} {μ : Measure Ω} [IsProbabilityMeasure μ] {E F : ι → Set Ω}
    (hE : ∀ n, MeasurableSet (E n)) (hF : ∀ n, MeasurableSet (F n))
    (he : Tendsto (fun n => μ (E n)) l (𝓝 1)) (hf : Tendsto (fun n => μ (F n)) l (𝓝 1)) :
    Tendsto (fun n => μ (E n ∩ F n)) l (𝓝 1) := by
  apply (tendsto_measure_compl_zero_iff (fun n => (hE n).inter (hF n))).mp
  have ht := ((tendsto_measure_compl_zero_iff hE).mpr he).add
    ((tendsto_measure_compl_zero_iff hF).mpr hf)
  rw [zero_add] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => zero_le
  · exact Eventually.of_forall fun n => by rw [compl_inter]; exact measure_union_le _ _

private theorem tendsto_zero_of_eventually_le_ofReal {f : ℕ → ℝ≥0∞}
    (h : ∀ ρ > 0, ∀ᶠ n in atTop, f n ≤ ENNReal.ofReal ρ) :
    Tendsto f atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨r, hr, hlt⟩ := exists_between hε
  lift r to ℝ≥0 using (ne_top_of_lt hlt)
  have hr' : 0 < (r : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr)
  exact (h r hr').mono fun _ hn => hn.trans (by rw [ENNReal.ofReal_coe_nnreal]; exact hlt.le)

private theorem tendsto_exp_neg_log_sq {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ => c⁻¹ * Real.exp (-c * (Real.log k)^2)) atTop (𝓝 0) := by
  have hLog : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hSq : Tendsto (fun k : ℕ => (Real.log (k : ℝ))^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hLog
  simpa only [Function.comp_def, mul_zero] using
    (Real.tendsto_exp_atBot.comp (hSq.const_mul_atTop_of_neg (neg_neg_of_pos hc))).const_mul c⁻¹

/-- Corollary 3.4 and Theorem 3.8 together give the on-scale event
with probability tending to one. -/
theorem exists_onScaleEvent_probability_tendsto_one
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] {C c₀ : ℝ}
    (hTop : HasThreePointTopEstimate μ C c₀) (hc₀ : 0 < c₀)
    (hParabolic : HasParabolicDecay μ) (hScale : HasOnScaleEstimates μ)
    {A B : ℝ} (hA : 2 ≤ A) (hB : 2 ≤ B) :
    ∃ R > 0, Tendsto (fun k => μ (onScaleEvent k A B R)) atTop (𝓝 1) := by
  obtain ⟨c, hc, C₁, hC₁, C₂, hC₂, hS⟩ := hScale A hA B hB
  refine ⟨C₂, by linarith, (tendsto_measure_compl_zero_iff
    (fun k => measurableSet_onScaleEvent k A B C₂)).mp ?_⟩
  let E (k : ℕ) := topEvent (C₁⁻¹*onScaleTime k^2) (onScaleInterval k C₂)
  have hE : Tendsto (fun k => μ (E k)ᶜ) atTop (𝓝 0) := by
    apply tendsto_zero_of_eventually_le_ofReal
    intro ρ hρ
    exact eventually_topEvent_compl_le hTop hc₀ hParabolic (B := C₂)
      (inv_pos.mpr (by linarith)) hρ
  have hSmall := (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_exp_neg_log_sq hc)
  simp only [ENNReal.ofReal_zero, Function.comp_def] at hSmall
  have hSum := hE.add hSmall
  rw [zero_add] at hSum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
  · exact Eventually.of_forall fun _ => zero_le
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hSub : (onScaleEvent k A B C₂)ᶜ ⊆ (E k)ᶜ ∪ (E k ∩ (onScaleEvent k A B C₂)ᶜ) := by
      intro L hL
      by_cases h : L ∈ E k
      · exact Or.inr ⟨h,hL⟩
      · exact Or.inl h
    exact ((measure_mono hSub).trans (measure_union_le _ _)).trans
      (add_le_add_right (hS C₂ le_rfl k hk) _)

theorem tendsto_prop20FloorEvent_probability
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hOrder : ∀ᵐ L ∂μ, StrictlyOrdered L)
    (hScale : Tendsto (fun k => μ (onScaleEvent k 2 2 R)) atTop (𝓝 1)) :
    Tendsto (fun n => μ (prop20FloorEvent n)) atTop (𝓝 1) := by
  have hk : Tendsto (fun n => prop20Bottom n + 2) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ?_
    obtain ⟨k, hk⟩ := tendsto_atTop_atTop.mp tendsto_prop20Bottom b
    exact ⟨k, fun n hn => (hk n hn).trans (by omega)⟩
  have hZ := ((tendsto_measure_compl_zero_iff (fun k => measurableSet_onScaleEvent k 2 2 R)).mpr
    hScale).comp hk
  apply (tendsto_measure_compl_zero_iff measurableSet_prop20FloorEvent).mp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hZ
  · exact Eventually.of_forall fun _ => zero_le
  · filter_upwards [eventually_floorEvent_of_onScale hR] with n hn
    have hSub : (prop20FloorEvent n)ᶜ ⊆
        (onScaleEvent (prop20Bottom n + 2) 2 2 R)ᶜ ∪ {L | ¬StrictlyOrdered L} := by
      intro L hL
      by_cases h : StrictlyOrdered L
      · exact Or.inl fun hh => hL (hn L h hh)
      · exact Or.inr h
    change μ (prop20FloorEvent n)ᶜ ≤ μ (onScaleEvent (prop20Bottom n + 2) 2 2 R)ᶜ
    refine ((measure_mono hSub).trans (measure_union_le _ _)).trans ?_
    rw [ae_iff.mp hOrder, add_zero]

/-- The three good-exterior estimates in (20.6). -/
theorem tendsto_prop20GoodExterior_probability
    {μ S : Measure Ensemble} [IsProbabilityMeasure μ]
    (hGap : HasScaledAiryGapMarginals μ S) (hEnd : HasProp20AiryEndpointControl S)
    (hFloor : Tendsto (fun n => μ (prop20FloorEvent n)) atTop (𝓝 1)) :
    Tendsto (fun n => μ (prop20GoodExterior n)) atTop (𝓝 1) := by
  let E (n : ℕ) := recenteredEndpointEvent (prop20Bottom n) (prop20Radius n) (-prop20Radius n)
    (prop20EndpointTolerance n)
  let F (n : ℕ) := recenteredEndpointEvent (prop20Bottom n) (prop20Radius n) (prop20Radius n)
    (prop20EndpointTolerance n)
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_recenteredEndpointEvent _ _ _ _
  have hF (n : ℕ) : MeasurableSet (F n) := measurableSet_recenteredEndpointEvent _ _ _ _
  have hEq (n : ℕ) : prop20GoodExterior n = (E n ∩ F n) ∩ prop20FloorEvent n := by
    ext L
    simp only [prop20GoodExterior, goodRecenteredBoundary, E, F, recenteredEndpointEvent,
      referenceProfileEvent, prop20FloorEvent, mem_setOf_eq, mem_inter_iff, mem_preimage, forall_and]
  simp_rw [hEq]
  exact tendsto_measure_inter_one (fun n => (hE n).inter (hF n)) measurableSet_prop20FloorEvent
    (tendsto_measure_inter_one hE hF
      (tendsto_prop20RecenteredEndpoint_probability hGap hEnd false)
      (tendsto_prop20RecenteredEndpoint_probability hGap hEnd true)) hFloor

open SixVertexJams in
/-- Proposition 3.20, with the quantitative on-scale, Airy rigidity,
and deterministic bridge estimates as its remaining inputs. -/
theorem independentAffineAiryShift_of_prop20_inputs
    {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hGibbs : HasBrownianGibbs 1 μ) (hParabolic : HasParabolicDecay μ)
    (hGap : HasAiryGapMarginals μ A)
    {C c : ℝ} (hTop : HasThreePointTopEstimate μ C c) (hc : 0 < c)
    (hScale : HasOnScaleEstimates μ)
    (hEnd : HasProp20AiryEndpointControl ((A : Measure Ensemble).map scaledParabolicAiry))
    (hRig : HasSummableAiryEndpointErrors ((A : Measure Ensemble).map scaledParabolicAiry)
      prop20Bottom prop20Radius)
    (hBridge : HasProp20BridgeLimit ((A : Measure Ensemble).map scaledParabolicAiry)) :
    HasIndependentAffineAiryShift μ := by
  obtain ⟨R, hR, hScaleLim⟩ := exists_onScaleEvent_probability_tendsto_one hTop hc hParabolic
    hScale (A := 2) (B := 2) le_rfl le_rfl
  have hFloor := tendsto_prop20FloorEvent_probability hR.le hGibbs.2.1 hScaleLim
  have hScaledGap := hasScaledAiryGapMarginals_of_airyGapMarginals hGap
    (stationaryAiryLaw_gapObservationLaw_at_zero hA)
  exact independentAffineAiryShift_of_prop20BridgeLimit hA hGibbs hBridge
    (tendsto_prop20GoodExterior_probability hScaledGap hEnd hFloor) hRig

end

end AggarwalHuang

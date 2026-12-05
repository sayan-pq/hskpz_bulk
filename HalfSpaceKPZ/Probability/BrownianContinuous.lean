module

public import HalfSpaceKPZ.Probability.Brownian
public import HalfSpaceKPZ.Probability.GaussianMoment
public import HalfSpaceKPZ.Probability.LinearInterpolation
public import HalfSpaceKPZ.Probability.PathLaws
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A continuous modification of the Brownian cylinder process

The dyadic interpolants are Cauchy locally uniformly by a Gaussian fourth-moment
bound and Borel–Cantelli. A separate one-time estimate identifies each limit
coordinate with the corresponding coordinate of the cylinder process.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private noncomputable def dyadicTime (n : ℕ) (k : ℤ) : ℝ≥0 :=
  ((k : ℝ) / 2 ^ n).toNNReal

private theorem coe_dyadicTime {n : ℕ} {k : ℤ} (hk : 0 ≤ k) :
    (dyadicTime n k : ℝ) = (k : ℝ) / 2 ^ n :=
  Real.coe_toNNReal _ (by positivity)

private theorem dyadicTime_double (n : ℕ) (k : ℤ) :
    dyadicTime (n + 1) (2 * k) = dyadicTime n k := by
  unfold dyadicTime
  congr 1
  push_cast
  rw [pow_succ]
  field_simp

private theorem dist_dyadicTime_succ (n : ℕ) {k : ℤ} (hk : 0 ≤ k) :
    dist (dyadicTime n (k + 1) : ℝ) (dyadicTime n k : ℝ) = (1 / 2 : ℝ) ^ n := by
  rw [Real.dist_eq, coe_dyadicTime (by omega), coe_dyadicTime hk, Int.cast_add, Int.cast_one,
    ← sub_div, add_sub_cancel_left, abs_of_nonneg (by positivity), div_pow, one_pow]

private noncomputable def brownianInterpolate (B : ℝ≥0 → Ω → ℝ) (n : ℕ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  linearInterpolate (fun k ↦ B (dyadicTime n k) ω) ((t : ℝ) * 2 ^ n)

omit [MeasurableSpace Ω] in
private theorem continuous_brownianInterpolate (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Continuous (fun t : ℝ≥0 ↦ brownianInterpolate B n t ω) :=
  (continuous_linearInterpolate _).comp (continuous_subtypeVal.mul continuous_const)

private noncomputable def dyadicThreshold (n : ℕ) : ℝ := (7 / 8 : ℝ) ^ n

private theorem dyadicThreshold_pos (n : ℕ) : 0 < dyadicThreshold n := by
  unfold dyadicThreshold
  positivity

private noncomputable def dyadicTailRatio : ℝ := (1 / 2) / (7 / 8 : ℝ) ^ (4 : ℕ)

private theorem dyadicTailRatio_nonneg : 0 ≤ dyadicTailRatio := by norm_num [dyadicTailRatio]

private theorem dyadicTailRatio_lt_one : dyadicTailRatio < 1 := by norm_num [dyadicTailRatio]

private theorem dyadic_tail_algebra (n : ℕ) :
    (1 / 2 : ℝ) ^ n / dyadicThreshold n ^ 4 = dyadicTailRatio ^ n := by
  rw [dyadicThreshold, dyadicTailRatio, div_pow (1 / 2), ← pow_mul, Nat.mul_comm n 4, pow_mul]

private theorem ae_eventually_notMem_of_geometric {E : ℕ → Set Ω} {C r : ℝ}
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hr' : r < 1)
    (hE : ∀ n, P (E n) ≤ ENNReal.ofReal (C * r ^ n)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E n := by
  apply ae_eventually_notMem
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hE)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg hC (pow_nonneg hr n))
    ((summable_geometric_of_lt_one hr hr').mul_left C)]
  exact ENNReal.ofReal_ne_top

private def QuarticIncrementTail (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (C : ℝ) : Prop :=
  ∀ (s t : ℝ≥0) (r : ℝ), 0 < r →
    P {ω | r ≤ |B s ω - B t ω|} ≤ ENNReal.ofReal (dist (s : ℝ) t ^ 2 * C / r ^ 4)

private theorem brownian_quarticIncrementTail (hB : IsPreBrownianReal B P) :
    QuarticIncrementTail P B gaussianFourthMoment :=
  fun s t _ hr ↦ measure_abs_ge_of_hasLaw_gaussianReal (hB.hasLaw_sub s t) hr

private def dyadicBadEdges (B : ℝ≥0 → Ω → ℝ) (M n : ℕ) : Set Ω :=
  ⋃ k : Fin (M * 2 ^ n), {ω | dyadicThreshold n ≤
    |B (dyadicTime n ((k : ℕ) + 1 : ℤ)) ω - B (dyadicTime n (k : ℕ)) ω|}

private theorem measure_dyadicBadEdges {C : ℝ} (hTail : QuarticIncrementTail P B C) (M n : ℕ) :
    P (dyadicBadEdges B M n) ≤
      ENNReal.ofReal ((M : ℝ) * C * dyadicTailRatio ^ n) := by
  let c := ((1 / 2 : ℝ) ^ n) ^ 2 * C / dyadicThreshold n ^ 4
  let E (k : Fin (M * 2 ^ n)) : Set Ω := {ω | dyadicThreshold n ≤
    |B (dyadicTime n ((k : ℕ) + 1 : ℤ)) ω - B (dyadicTime n (k : ℕ)) ω|}
  have hE (k : Fin (M * 2 ^ n)) : P (E k) ≤ ENNReal.ofReal c := by
    have h := hTail (dyadicTime n ((k : ℕ) + 1 : ℤ)) (dyadicTime n (k : ℕ))
      _ (dyadicThreshold_pos n)
    rw [dist_dyadicTime_succ n (by positivity)] at h
    exact h
  calc
    _ ≤ ∑' k, P (E k) := measure_iUnion_le E
    _ ≤ ∑' _ : Fin (M * 2 ^ n), ENNReal.ofReal c := tsum_le_tsum hE
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      have hmn : ((M * 2 ^ n : ℕ) : ℝ) = (M : ℝ) * 2 ^ n := by push_cast; rfl
      rw [hmn, ← dyadic_tail_algebra]
      dsimp only [c]
      simp only [div_pow, one_pow]
      have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
      have hq := (dyadicThreshold_pos n).ne'
      field_simp

private theorem ae_eventually_brownian_edges {C : ℝ} (hC : 0 ≤ C) (hTail : QuarticIncrementTail P B C) (M : ℕ) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ k : ℤ, 0 ≤ k → k < (M * 2 ^ n : ℕ) →
      |B (dyadicTime n (k + 1)) ω - B (dyadicTime n k) ω| ≤ dyadicThreshold n := by
  have hc : 0 ≤ (M : ℝ) * C := mul_nonneg (by positivity) hC
  filter_upwards [ae_eventually_notMem_of_geometric hc dyadicTailRatio_nonneg dyadicTailRatio_lt_one
    (measure_dyadicBadEdges hTail M)] with ω hω
  filter_upwards [hω] with n hn k hk hkM
  have he : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
  have hk' : k.toNat < M * 2 ^ n := by exact_mod_cast (he ▸ hkM)
  let i : Fin (M * 2 ^ n) := ⟨k.toNat, hk'⟩
  apply le_of_lt
  apply lt_of_not_ge
  intro h
  apply hn
  refine mem_iUnion.mpr ⟨i, ?_⟩
  change dyadicThreshold n ≤ |B (dyadicTime n ((k.toNat : ℤ) + 1)) ω -
    B (dyadicTime n (k.toNat : ℤ)) ω|
  rwa [he]

omit [MeasurableSpace Ω] in
private theorem abs_brownianInterpolate_succ_sub_le {n M : ℕ} {t : ℝ≥0} {ω : Ω}
    (ht : t < (M : ℝ≥0)) (hω : ∀ k : ℤ, 0 ≤ k → k < ((M * 2 ^ (n + 1) : ℕ) : ℤ) →
      |B (dyadicTime (n + 1) (k + 1)) ω - B (dyadicTime (n + 1) k) ω| ≤ dyadicThreshold (n + 1)) :
    |brownianInterpolate B (n + 1) t ω - brownianInterpolate B n t ω| ≤
      4 * dyadicThreshold (n + 1) := by
  let x := (t : ℝ) * 2 ^ n
  let k := ⌊x⌋
  have hx : x ∈ Icc (k : ℝ) ((k : ℝ) + 1) := ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  have hk : 0 ≤ k := Int.floor_nonneg.mpr (by dsimp [x]; positivity)
  have hkM : k < ((M * 2 ^ n : ℕ) : ℤ) := by
    apply Int.floor_lt.mpr
    have ht' : (t : ℝ) < (M : ℝ) := by exact_mod_cast ht
    push_cast
    exact mul_lt_mul_of_pos_right ht' (by positivity)
  have hscale : ((M * 2 ^ (n + 1) : ℕ) : ℤ) = 2 * ((M * 2 ^ n : ℕ) : ℤ) := by
    push_cast
    rw [pow_succ]
    ring
  have h₁ := hω (2 * k) (by omega) (by rw [hscale]; omega)
  have h₂ := hω (2 * k + 1) (by omega) (by rw [hscale]; omega)
  let f (j : ℤ) : ℝ := B (dyadicTime (n + 1) j) ω
  have he : 2 * k + 1 + 1 = 2 * k + 2 := by ring
  have h := abs_linearInterpolate_double_sub_le f (dyadicThreshold_pos _).le hx h₁
    (by simpa only [f, he] using h₂)
  have hleft : (t : ℝ) * 2 ^ (n + 1) = 2 * x := by dsimp [x]; rw [pow_succ]; ring
  simpa only [brownianInterpolate, hleft, f, dyadicTime_double, x] using h

private theorem ae_bound_interpolants {C : ℝ} (hC : 0 ≤ C) (hTail : QuarticIncrementTail P B C) (M : ℕ) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ t ∈ Iio (M : ℝ≥0),
      ‖brownianInterpolate B (n + 1) t ω - brownianInterpolate B n t ω‖ ≤
        4 * dyadicThreshold (n + 1) := by
  filter_upwards [ae_eventually_brownian_edges hC hTail M] with ω hω
  have hshift : ∀ᶠ n in atTop, ∀ k : ℤ, 0 ≤ k → k < ((M * 2 ^ (n + 1) : ℕ) : ℤ) →
      |B (dyadicTime (n + 1) (k + 1)) ω - B (dyadicTime (n + 1) k) ω| ≤ dyadicThreshold (n + 1) :=
    (tendsto_add_atTop_nat 1).eventually hω
  filter_upwards [hshift] with n hn t ht
  rw [Real.norm_eq_abs]
  exact abs_brownianInterpolate_succ_sub_le ht hn

private noncomputable def brownianInterpolationLimit (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  brownianInterpolate B 0 t ω +
    ∑' n, (brownianInterpolate B (n + 1) t ω - brownianInterpolate B n t ω)

omit [MeasurableSpace Ω] in
private theorem tendstoUniformlyOn_brownian_differences {ω : Ω} {M : ℕ}
    (h : ∀ᶠ n in atTop, ∀ t ∈ Iio (M : ℝ≥0),
      ‖brownianInterpolate B (n + 1) t ω - brownianInterpolate B n t ω‖ ≤
        4 * dyadicThreshold (n + 1)) :
    TendstoUniformlyOn
      (fun N t ↦ ∑ n ∈ Finset.range N, (brownianInterpolate B (n + 1) t ω - brownianInterpolate B n t ω))
      (fun t ↦ ∑' n, (brownianInterpolate B (n + 1) t ω - brownianInterpolate B n t ω))
      atTop (Iio (M : ℝ≥0)) := by
  apply tendstoUniformlyOn_tsum_nat_eventually _ h
  simp only [dyadicThreshold, pow_succ, ← mul_assoc]
  exact ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 7 / 8)
    (by norm_num)).mul_left 4).mul_right (7 / 8)

omit [MeasurableSpace Ω] in
private theorem tendsto_brownianInterpolate_limit {ω : Ω} {M : ℕ} {t : ℝ≥0}
    (ht : t ∈ Iio (M : ℝ≥0)) (h : ∀ᶠ n in atTop, ∀ t ∈ Iio (M : ℝ≥0),
      ‖brownianInterpolate B (n + 1) t ω - brownianInterpolate B n t ω‖ ≤
        4 * dyadicThreshold (n + 1)) :
    Tendsto (fun n ↦ brownianInterpolate B n t ω) atTop (𝓝 (brownianInterpolationLimit B t ω)) := by
  have h' := (tendstoUniformlyOn_brownian_differences h).tendsto_at ht
  rw [funext fun n ↦ Finset.sum_range_sub (fun m ↦ brownianInterpolate B m t ω) n] at h'
  have hlim := h'.add_const (brownianInterpolate B 0 t ω)
  have heq : (fun n ↦ brownianInterpolate B n t ω - brownianInterpolate B 0 t ω +
      brownianInterpolate B 0 t ω) = (fun n ↦ brownianInterpolate B n t ω) := by
    funext n
    ring
  rw [heq] at hlim
  simpa only [brownianInterpolationLimit, add_comm] using hlim

omit [MeasurableSpace Ω] in
private theorem continuous_brownianInterpolationLimit {ω : Ω}
    (hω : ∀ M : ℕ, ∀ᶠ n in atTop, ∀ t ∈ Iio (M : ℝ≥0),
      ‖brownianInterpolate B (n + 1) t ω - brownianInterpolate B n t ω‖ ≤
        4 * dyadicThreshold (n + 1)) : Continuous (fun t ↦ brownianInterpolationLimit B t ω) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  obtain ⟨M, hM⟩ := exists_nat_gt t
  have hcont : ContinuousOn (fun t ↦ brownianInterpolationLimit B t ω) (Iio (M : ℝ≥0)) := by
    apply (continuous_brownianInterpolate B 0 ω).continuousOn.add
    apply (tendstoUniformlyOn_brownian_differences (hω M)).continuousOn
    exact Frequently.of_forall fun N ↦
      (continuous_finsetSum _ fun n _ ↦ (continuous_brownianInterpolate B (n + 1) ω).sub
        (continuous_brownianInterpolate B n ω)).continuousOn
  exact hcont.continuousAt (Iio_mem_nhds hM)

private theorem ae_continuous_brownianInterpolationLimit {C : ℝ} (hC : 0 ≤ C) (hTail : QuarticIncrementTail P B C) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ brownianInterpolationLimit B t ω) :=
  (ae_all_iff.mpr (ae_bound_interpolants hC hTail)).mono fun _ hω ↦
    continuous_brownianInterpolationLimit hω

private theorem ae_brownian_increment_dyadic {C : ℝ} (hC : 0 ≤ C) (hTail : QuarticIncrementTail P B C)
    (s : ℕ → ℝ≥0) (t : ℝ≥0) (hs : ∀ n, dist ((s n : ℝ≥0) : ℝ) t ≤ (1 / 2 : ℝ) ^ n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |B (s n) ω - B t ω| ≤ dyadicThreshold n := by
  let E (n : ℕ) := {ω | dyadicThreshold n ≤ |B (s n) ω - B t ω|}
  have hE (n : ℕ) : P (E n) ≤ ENNReal.ofReal (C * dyadicTailRatio ^ n) := by
    refine (hTail (s n) t _ (dyadicThreshold_pos n)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hhalf : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hdist : dist ((s n : ℝ≥0) : ℝ) t ^ 2 ≤ (1 / 2 : ℝ) ^ n :=
      (pow_le_pow_left₀ dist_nonneg (hs n) _).trans (by nlinarith only [hhalf, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n])
    rw [← dyadic_tail_algebra]
    calc
      _ ≤ (1 / 2 : ℝ) ^ n * C / dyadicThreshold n ^ 4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdist hC)
          (pow_nonneg (dyadicThreshold_pos n).le _)
      _ = _ := by ring
  filter_upwards [ae_eventually_notMem_of_geometric hC dyadicTailRatio_nonneg
    dyadicTailRatio_lt_one hE] with ω hω
  exact hω.mono fun n hn ↦ (lt_of_not_ge hn).le

private theorem ae_tendsto_brownianInterpolate_eval {C : ℝ} (hC : 0 ≤ C) (hTail : QuarticIncrementTail P B C) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ brownianInterpolate B n t ω) atTop (𝓝 (B t ω)) := by
  let x (n : ℕ) := (t : ℝ) * 2 ^ n
  let k (n : ℕ) := ⌊x n⌋
  let s (n : ℕ) := dyadicTime n (k n)
  let u (n : ℕ) := dyadicTime n (k n + 1)
  have hx (n : ℕ) : x n ∈ Icc (k n : ℝ) ((k n : ℝ) + 1) :=
    ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  have hk (n : ℕ) : 0 ≤ k n := Int.floor_nonneg.mpr (by dsimp [x]; positivity)
  have hst (n : ℕ) : dist (s n : ℝ) t ≤ (1 / 2 : ℝ) ^ n := by
    rw [Real.dist_eq, coe_dyadicTime (hk n), div_pow, one_pow, div_sub' (by positivity)]
    rw [abs_div, abs_of_nonneg (show 0 ≤ (2 : ℝ) ^ n by positivity),
      div_le_div_iff_of_pos_right (by positivity), mul_comm ((2 : ℝ) ^ n) (t : ℝ)]
    change |(k n : ℝ) - x n| ≤ 1
    exact abs_le.mpr ⟨by linarith [(hx n).2], by linarith [(hx n).1]⟩
  have hut (n : ℕ) : dist (u n : ℝ) t ≤ (1 / 2 : ℝ) ^ n := by
    have hk' : 0 ≤ k n + 1 := by have := hk n; omega
    rw [Real.dist_eq, coe_dyadicTime hk', Int.cast_add, Int.cast_one, div_pow, one_pow,
      div_sub' (by positivity)]
    rw [abs_div, abs_of_nonneg (show 0 ≤ (2 : ℝ) ^ n by positivity),
      div_le_div_iff_of_pos_right (by positivity), mul_comm ((2 : ℝ) ^ n) (t : ℝ)]
    change |(k n : ℝ) + 1 - x n| ≤ 1
    exact abs_le.mpr ⟨by linarith [(hx n).2], by linarith [(hx n).1]⟩
  filter_upwards [ae_brownian_increment_dyadic hC hTail s t hst, ae_brownian_increment_dyadic hC hTail u t hut] with
    ω hs hu
  have hnorm : ∀ᶠ n in atTop, dist (brownianInterpolate B n t ω) (B t ω) ≤ dyadicThreshold n := by
    filter_upwards [hs, hu] with n hs' hu'
    rw [Real.dist_eq]
    exact abs_linearInterpolate_sub_le _ (hx n) hs' hu'
  have hq : Tendsto dyadicThreshold atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) hnorm hq)

/-- A real process with a fourth-power increment tail proportional to the
squared time difference admits an almost-surely continuous modification. -/
theorem exists_continuous_modification_of_quartic_increment_tail
    {C : ℝ} (hC : 0 ≤ C)
    (hTail : ∀ (s t : ℝ≥0) (r : ℝ), 0 < r →
      P {ω | r ≤ |B s ω - B t ω|} ≤ ENNReal.ofReal (dist (s : ℝ) t ^ 2 * C / r ^ 4)) :
    ∃ X : ℝ≥0 → Ω → ℝ, (∀ t, B t =ᵐ[P] X t) ∧
      ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := by
  refine ⟨brownianInterpolationLimit B, ?_, ae_continuous_brownianInterpolationLimit hC hTail⟩
  intro t
  obtain ⟨M,hM⟩ := exists_nat_gt t
  filter_upwards [ae_tendsto_brownianInterpolate_eval hC hTail t,
    ae_bound_interpolants hC hTail M] with ω h₁ h₂
  exact tendsto_nhds_unique h₁ (tendsto_brownianInterpolate_limit hM h₂)

/-- Every real pre-Brownian process has a continuous modification on its own probability space. -/
theorem exists_brownianReal_modification (hB : IsPreBrownianReal B P) :
    ∃ C : ℝ≥0 → Ω → ℝ, IsBrownianReal C P ∧ ∀ t, B t =ᵐ[P] C t := by
  obtain ⟨X,hX,hcont⟩ := exists_continuous_modification_of_quartic_increment_tail
    gaussianFourthMoment_nonneg (brownian_quarticIncrementTail hB)
  exact ⟨X, ⟨hB.congr hX,hcont⟩, hX⟩

/-- A continuous real Brownian motion on the canonical cylinder probability space. -/
noncomputable def canonicalBrownian : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ :=
  brownianInterpolationLimit (fun t ω ↦ ω t)

theorem isBrownianReal_canonicalBrownian : IsBrownianReal canonicalBrownian preBrownianLaw := by
  have h := isPreBrownianReal_eval
  have hTail := brownian_quarticIncrementTail h
  refine ⟨h.congr ?_, ae_continuous_brownianInterpolationLimit gaussianFourthMoment_nonneg hTail⟩
  intro t
  obtain ⟨M, hM⟩ := exists_nat_gt t
  filter_upwards [ae_tendsto_brownianInterpolate_eval gaussianFourthMoment_nonneg hTail t, ae_bound_interpolants gaussianFourthMoment_nonneg hTail M] with ω h₁ h₂
  exact tendsto_nhds_unique h₁ (tendsto_brownianInterpolate_limit hM h₂)

private theorem measurable_brownianInterpolate (t : ℝ≥0) (n : ℕ) :
    Measurable (fun ω : ℝ≥0 → ℝ ↦ brownianInterpolate (fun t ω ↦ ω t) n t ω) := by
  unfold brownianInterpolate linearInterpolate
  exact (measurable_pi_apply _).add (measurable_const.mul
    ((measurable_pi_apply _).sub (measurable_pi_apply _)))

theorem measurable_canonicalBrownian (t : ℝ≥0) : Measurable (canonicalBrownian t) := by
  change Measurable (brownianInterpolationLimit (fun t (ω : ℝ≥0 → ℝ) ↦ ω t) t)
  unfold brownianInterpolationLimit
  exact (measurable_brownianInterpolate t 0).add
    (Measurable.tsum fun n ↦ (measurable_brownianInterpolate t (n + 1)).sub
      (measurable_brownianInterpolate t n))

private def brownianGoodPaths : Set (ℝ≥0 → ℝ) :=
  ⋂ M : ℕ, ⋃ N : ℕ, ⋂ n : {n : ℕ // N ≤ n}, (dyadicBadEdges (fun t ω ↦ ω t) M n)ᶜ

private theorem measurableSet_brownianGoodPaths : MeasurableSet brownianGoodPaths := by
  apply MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦ ?_
  apply MeasurableSet.compl
  apply MeasurableSet.iUnion
  intro i
  have hm : Measurable (fun ω : ℝ≥0 → ℝ ↦
      |ω (dyadicTime n ((i : ℕ) + 1 : ℤ)) - ω (dyadicTime n (i : ℕ))|) :=
    (continuous_abs.measurable.comp ((measurable_pi_apply (dyadicTime n ((i : ℕ) + 1 : ℤ))).sub
      (measurable_pi_apply (dyadicTime n (i : ℕ)))))
  exact measurableSet_le measurable_const hm

private theorem ae_brownianGoodPaths : ∀ᵐ ω ∂preBrownianLaw, ω ∈ brownianGoodPaths := by
  have hM (M : ℕ) : ∀ᵐ ω ∂preBrownianLaw, ∀ᶠ n in atTop,
      ω ∉ dyadicBadEdges (fun t ω ↦ ω t) M n := by
    exact ae_eventually_notMem_of_geometric
      (mul_nonneg (Nat.cast_nonneg M) gaussianFourthMoment_nonneg) dyadicTailRatio_nonneg
      dyadicTailRatio_lt_one (measure_dyadicBadEdges (brownian_quarticIncrementTail isPreBrownianReal_eval) M)
  filter_upwards [ae_all_iff.mpr hM] with ω hω
  simpa only [brownianGoodPaths, mem_iInter, mem_iUnion, mem_compl_iff, Subtype.forall,
    eventually_atTop] using hω

private theorem continuous_canonicalBrownian_of_mem {ω : ℝ≥0 → ℝ} (hω : ω ∈ brownianGoodPaths) :
    Continuous (fun t ↦ canonicalBrownian t ω) := by
  apply continuous_brownianInterpolationLimit
  intro M
  obtain ⟨N, hN⟩ := mem_iUnion.mp (mem_iInter.mp hω M)
  refine eventually_atTop.mpr ⟨N, fun n hn t ht ↦ ?_⟩
  rw [Real.norm_eq_abs]
  apply abs_brownianInterpolate_succ_sub_le ht
  intro k hk hkM
  have hgood := mem_iInter.mp hN (⟨n + 1, by omega⟩ : {a : ℕ // N ≤ a})
  have he : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
  have hk' : k.toNat < M * 2 ^ (n + 1) := by exact_mod_cast (he ▸ hkM)
  let i : Fin (M * 2 ^ (n + 1)) := ⟨k.toNat, hk'⟩
  apply le_of_lt
  apply lt_of_not_ge
  intro h
  apply hgood
  refine mem_iUnion.mpr ⟨i, ?_⟩
  change dyadicThreshold (n + 1) ≤ |ω (dyadicTime (n + 1) ((k.toNat : ℤ) + 1)) -
    ω (dyadicTime (n + 1) k.toNat)|
  rwa [he]

/-- A measurable continuous-path realization of the Brownian cylinder law. -/
noncomputable def canonicalBrownianPath (ω : ℝ≥0 → ℝ) : C(ℝ≥0, ℝ) := by
  classical
  exact if hω : ω ∈ brownianGoodPaths then
    ⟨fun t ↦ canonicalBrownian t ω, continuous_canonicalBrownian_of_mem hω⟩ else 0

theorem measurable_canonicalBrownianPath : Measurable canonicalBrownianPath := by
  classical
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have hEq (ω : ℝ≥0 → ℝ) : canonicalBrownianPath ω t =
      brownianGoodPaths.indicator (canonicalBrownian t) ω := by
    by_cases hω : ω ∈ brownianGoodPaths <;> simp [canonicalBrownianPath, hω]
  simp_rw [hEq]
  exact (measurable_canonicalBrownian t).indicator measurableSet_brownianGoodPaths

theorem ae_eq_eval_canonicalBrownianPath (t : ℝ≥0) :
    (fun ω ↦ canonicalBrownianPath ω t) =ᵐ[preBrownianLaw] canonicalBrownian t := by
  filter_upwards [ae_brownianGoodPaths] with ω hω
  simp [canonicalBrownianPath, hω]

/-- The standard Brownian probability measure on continuous one-sided paths. -/
noncomputable def brownianPathLaw : Measure C(ℝ≥0, ℝ) := preBrownianLaw.map canonicalBrownianPath

instance : IsProbabilityMeasure brownianPathLaw where
  measure_univ := by rw [brownianPathLaw, Measure.map_apply measurable_canonicalBrownianPath
    MeasurableSet.univ, preimage_univ, measure_univ]

theorem isBrownianReal_eval_brownianPathLaw :
    IsBrownianReal (fun t (f : C(ℝ≥0, ℝ)) ↦ f t) brownianPathLaw where
  toIsPreBrownianReal := by
    constructor
    intro I
    let F (f : C(ℝ≥0, ℝ)) (t : I) := f t
    have hF : Measurable F := Measurable.of_eval fun t ↦
      ContinuousMap.measurable_eval (Y := ℝ) (t : ℝ≥0)
    refine ⟨hF.aemeasurable, ?_⟩
    change (preBrownianLaw.map canonicalBrownianPath).map F = _
    rw [Measure.map_map hF measurable_canonicalBrownianPath]
    apply HasLaw.map_eq
    apply (isBrownianReal_canonicalBrownian.toIsPreBrownianReal.hasLaw I).congr
    have h := ae_all_iff.mpr fun t : I ↦ ae_eq_eval_canonicalBrownianPath t
    exact h.mono fun ω hω ↦ funext hω
  cont := ae_of_all _ fun f ↦ f.continuous

end HalfSpaceKPZ

module

public import HalfSpaceKPZ.Probability.GaussianConcentration
public import HalfSpaceKPZ.Probability.GaussianWickPartition
public import HalfSpaceKPZ.Probability.PositivityUpgrade
import HalfSpaceKPZ.Probability.SecondMomentLowerBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Inverse moments of finite Gaussian Wick partitions -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype J]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

private theorem finiteWickPartition_goodSet (m : J → ℝ) (f : J → E)
    (hm : ∀ j, 0 ≤ m j) (hm₁ : ∑ j, m j = 1) {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    (h₂ : (∫ x, finiteWickPartition m f x ^ 2 ∂stdGaussian E) ≤ C)
    (hG : (∫ x, ‖finiteWickGradient m f x‖ ^ 2 ∂stdGaussian E) ≤ D) :
    let M := √(8*C*D)
    let G := {x | 1/2 < finiteWickPartition m f x ∧ ‖finiteWickGradient m f x‖ ≤ M}
    MeasurableSet G ∧ ENNReal.ofReal (1/(8*C)) ≤ stdGaussian E G := by
  let μ := stdGaussian E
  let M := √(8*C*D)
  let X := finiteWickPartition m f
  let Y := finiteWickGradient m f
  let A : Set E := {x | 1/2 < X x}
  let B : Set E := {x | M < ‖Y x‖}
  have hx : ∃ j, 0 < m j := by
    by_contra! h
    have hM : ∀ j, m j = 0 := fun j ↦ le_antisymm (h j) (hm j)
    simp [hM] at hm₁
  have hAm : MeasurableSet A := measurableSet_lt measurable_const
    (continuous_finiteWickPartition m f).measurable
  have hBm : MeasurableSet B := measurableSet_lt measurable_const
    (continuous_finiteWickGradient m f).measurable.norm
  have hZ := one_div_four_mul_le_measureReal_of_secondMoment
    (continuous_finiteWickPartition m f).measurable (fun x ↦ (finiteWickPartition_pos m f x hm hx).le)
    (integrable_and_integral_sq_finiteWickPartition m f).1 (m := 1) (by norm_num) hC
    ((integral_finiteWickPartition m f).trans hm₁) (by simpa using h₂)
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (ae_of_all _ fun x ↦ sq_nonneg ‖Y x‖)
    (integrable_and_integral_sq_finiteWickGradient m f).1 (M^2)
  have hBsub : B ⊆ {x | M^2 ≤ ‖Y x‖^2} := fun _ h ↦
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_lt h) _
  have hM : M^2 = 8*C*D := Real.sq_sqrt (by positivity)
  have hBd : μ.real B ≤ 1/(8*C) := by
    have h := (mul_le_mul_of_nonneg_left (measureReal_mono hBsub) (sq_nonneg M)).trans (hMarkov.trans hG)
    rw [hM] at h
    have hh : (8*C) * μ.real B ≤ 1 := (mul_le_mul_iff_right₀ hD).mp
      (by calc
        _ = 8*C*D*μ.real B := by ring
        _ ≤ D := h
        _ = _ := by simp)
    exact (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  have hMass : 1/(8*C) ≤ μ.real (A \ B) := by
    have hDec := measureReal_inter_add_sdiff (μ := μ) (s := A) hBm
    have hAB : μ.real (A ∩ B) ≤ μ.real B := measureReal_mono inter_subset_right
    change 1/(4*C) ≤ μ.real A at hZ
    have hEq : 1/(4*C) = 2*(1/(8*C)) := by field_simp; ring
    linarith only [hDec,hAB,hBd,hZ,hEq]
  have hSet : {x | 1/2 < X x ∧ ‖Y x‖ ≤ M} = A \ B := by
    ext x
    simp only [A,B, mem_sdiff,mem_ofPred_eq,not_lt]
  change MeasurableSet {x | 1/2 < X x ∧ ‖Y x‖ ≤ M} ∧
    ENNReal.ofReal (1/(8*C)) ≤ μ {x | 1/2 < X x ∧ ‖Y x‖ ≤ M}
  rw [hSet]
  refine ⟨hAm.diff hBm,?_⟩
  exact (ENNReal.ofReal_le_ofReal hMass).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))

/-- The good set controls an exponential moment of its distance under the
standard Gaussian. The cost is the reciprocal of the good-set probability. -/
theorem lintegral_exp_infDist_le_stdGaussian (G : Set E) (hG : MeasurableSet G) (l : ℝ)
    {c : ℝ} (hc : 0 < c) (hLower : ENNReal.ofReal c ≤ stdGaussian E G) :
    (∫⁻ x : E, ENNReal.ofReal (Real.exp (l * Metric.infDist x G)) ∂stdGaussian E) ≤
      ENNReal.ofReal (Real.exp ((l*(Real.pi/2))^2/2) / c) := by
  let μ := stdGaussian E
  let F (x : E) := ENNReal.ofReal (Real.exp (l * Metric.infDist x G))
  let P (x : E × E) := ENNReal.ofReal (Real.exp (l*(Metric.infDist x.2 G-Metric.infDist x.1 G)))
  have hFm : Measurable F :=
    (measurable_const.mul (Metric.lipschitz_infDist_pt G).continuous.measurable).exp.ennreal_ofReal
  have hInd : AEMeasurable (G.indicator (fun _ : E ↦ (1:ℝ≥0∞))) μ :=
    (measurable_const.indicator hG).aemeasurable
  have hBound : μ G * (∫⁻ x, F x ∂μ) ≤ ENNReal.ofReal (Real.exp ((l*(Real.pi/2))^2/2)) := by
    have he : (∫⁻ x, G.indicator (fun _ : E ↦ (1:ℝ≥0∞)) x ∂μ) = μ G := by
      rw [lintegral_indicator_const hG, one_mul]
    rw [← he, ← lintegral_prod_mul hInd hFm.aemeasurable]
    refine (lintegral_mono (g := P) fun x ↦ ?_).trans ?_
    · by_cases hx : x.1 ∈ G
      · simp [indicator_of_mem hx, F, P, Metric.infDist_zero_of_mem hx]
      · simp [indicator_of_notMem hx]
    · simpa only [P, NNReal.coe_one, one_pow, mul_one] using
        lintegral_exp_sub_le_stdGaussian (Metric.lipschitz_infDist_pt G) l
  change (∫⁻ x, F x ∂μ) ≤ _
  rw [ENNReal.ofReal_div_of_pos hc]
  exact (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top)).2
    ((mul_le_mul' le_rfl hLower).trans (by simpa only [mul_comm] using hBound))

/-- Uniform bounds on the second moment and the overlap moment give
inverse moments of all integer orders with dimension-independent
constants. -/
theorem inversePowerMoment_finiteWickPartition_le (m : J → ℝ) (f : J → E)
    (hm : ∀ j, 0 ≤ m j) (hm₁ : ∑ j, m j = 1) {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    (h₂ : (∫ x, finiteWickPartition m f x ^ 2 ∂stdGaussian E) ≤ C)
    (hG : (∫ x, ‖finiteWickGradient m f x‖ ^ 2 ∂stdGaussian E) ≤ D) (q : ℕ) :
    let L := 2*√(8*C*D)
    inversePowerMoment (stdGaussian E) (q:ℝ) (finiteWickPartition m f) ≤
      ENNReal.ofReal ((2:ℝ)^q * Real.exp ((q:ℝ)*L) *
        (Real.exp ((((q:ℝ)*L)*(Real.pi/2))^2/2) / (1/(8*C)))) := by
  let μ := stdGaussian E
  let X := finiteWickPartition m f
  let Y := finiteWickGradient m f
  let M := √(8*C*D)
  let L := 2*M
  let G : Set E := {x | 1/2 < X x ∧ ‖Y x‖ ≤ M}
  have hL : 0 ≤ L := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  obtain ⟨hGm,hMass⟩ := finiteWickPartition_goodSet m f hm hm₁ hC hD h₂ hG
  have hc : 0 < 1/(8*C) := by positivity
  have hGn : G.Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := μ) ?_
    exact ne_of_gt ((ENNReal.ofReal_pos.mpr hc).trans_le hMass)
  have hx : ∃ j, 0 < m j := by
    by_contra! h
    have hM : ∀ j, m j = 0 := fun j ↦ le_antisymm (h j) (hm j)
    simp [hM] at hm₁
  have hX (x : E) : 0 < X x := finiteWickPartition_pos m f x hm hx
  have hMean (x : E) (hxG : x ∈ G) : ‖wickPartitionMeanTest m f x‖ ≤ L := by
    have h := congrArg norm (finiteWickPartition_smul_wickPartitionMeanTest m f x (hX x).ne')
    rw [norm_smul, Real.norm_of_nonneg (hX x).le] at h
    have hd := (mul_le_mul_of_nonneg_right hxG.1.le (norm_nonneg (wickPartitionMeanTest m f x))).trans
      (h.trans_le hxG.2)
    dsimp only [L]
    linarith only [hd]
  have hPoint (y : E) : (1/2) * Real.exp (-L*(Metric.infDist y G+1)) ≤ X y := by
    obtain ⟨x,hxG,hxDist⟩ := (Metric.infDist_lt_iff hGn).mp (lt_add_one _)
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      hxDist.le (neg_nonpos.mpr hL))) (by norm_num)).trans ?_
    exact finiteWickPartition_ge_exp_neg_dist m f x y hm hx hxG.1.le (hMean x hxG)
  let c := (2:ℝ)^q * Real.exp ((q:ℝ)*L)
  let d := (q:ℝ)*L
  have hDom (x : E) : (ENNReal.ofReal (X x))⁻¹ ^ (q:ℝ) ≤
      ENNReal.ofReal c * ENNReal.ofReal (Real.exp (d * Metric.infDist x G)) := by
    rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_inv_of_pos (hX x), ← ENNReal.ofReal_pow (inv_nonneg.mpr (hX x).le),
      ← ENNReal.ofReal_mul (by dsimp only [c]; positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hi := inv_anti₀ (by positivity : 0 < (1/2)*Real.exp (-L*(Metric.infDist x G+1))) (hPoint x)
    refine (pow_le_pow_left₀ (inv_nonneg.mpr (hX x).le) hi q).trans_eq ?_
    rw [mul_inv, ← Real.exp_neg, mul_pow, ← Real.exp_natCast_mul]
    dsimp only [c,d]
    rw [mul_assoc, ← Real.exp_add]
    norm_num
    ring
  unfold inversePowerMoment
  change (∫⁻ x, (ENNReal.ofReal (X x))⁻¹ ^ (q:ℝ) ∂μ) ≤ _
  refine (lintegral_mono hDom).trans ?_
  have hMeas : Measurable (fun x : E ↦ ENNReal.ofReal (Real.exp (d * Metric.infDist x G))) :=
    (measurable_const.mul (Metric.lipschitz_infDist_pt G).continuous.measurable).exp.ennreal_ofReal
  rw [lintegral_const_mul _ hMeas]
  exact (mul_le_mul' le_rfl (lintegral_exp_infDist_le_stdGaussian G hGm d hc hMass)).trans_eq
    ((ENNReal.ofReal_mul (show 0 ≤ c by dsimp only [c]; positivity)).symm)

end HalfSpaceKPZ

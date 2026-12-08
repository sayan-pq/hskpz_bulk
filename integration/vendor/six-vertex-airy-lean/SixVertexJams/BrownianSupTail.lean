import SixVertexJams.BrownianContinuous
import SixVertexJams.BrownianGaussianTools

/-!
# Exponential tails for the unit Brownian sup norm

Gaussian Chernoff bounds control all dyadic midpoint levels at once.
The level thresholds grow like `(4/3)^n`, while the interpolation
coefficients decay faster, so the path norms inherit arbitrarily
fast exponential tail estimates.
-/

namespace SixVertexJams.Brownian

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

noncomputable section

theorem gaussianReal_standard_abs_tail (θ R : ℝ) (hθ : 0 ≤ θ) :
    gaussianReal 0 1 {z : ℝ | R < |z|} ≤ ENNReal.ofReal (2 * Real.exp (θ ^ 2 / 2 - θ * R)) := by
  let μ := gaussianReal 0 1
  have hLaw : μ.map (id : ℝ → ℝ) = gaussianReal 0 1 := by simp [μ]
  have hp := measure_ge_le_exp_cgf (μ := μ) (X := (id : ℝ → ℝ)) (t := θ)
    R hθ (integrable_exp_mul_gaussianReal θ)
  have hn := measure_le_le_exp_cgf (μ := μ) (X := (id : ℝ → ℝ)) (t := -θ)
    (-R) (neg_nonpos.mpr hθ) (integrable_exp_mul_gaussianReal (-θ))
  rw [cgf_gaussianReal ⟨measurable_id.aemeasurable, hLaw⟩] at hp hn
  have hE := ENNReal.ofReal_le_ofReal hp
  have hF := ENNReal.ofReal_le_ofReal hn
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hE hF
  have hu : μ (Ici R) ≤ ENNReal.ofReal (Real.exp (θ ^ 2 / 2 - θ * R)) := by
    change μ (Ici R) ≤ _ at hE
    norm_num at hE
    convert hE using 1 <;> ring
  have hv : μ (Iic (-R)) ≤ ENNReal.ofReal (Real.exp (θ ^ 2 / 2 - θ * R)) := by
    change μ (Iic (-R)) ≤ _ at hF
    norm_num at hF
    convert hF using 1 <;> ring
  have hs : {z : ℝ | R < |z|} ⊆ Ici R ∪ Iic (-R) := by
    intro z hz
    have hz' : R < |z| := hz
    by_cases h : 0 ≤ z
    · exact Or.inl (mem_Ici.mpr (by simpa only [abs_of_nonneg h] using hz'.le))
    · right
      rw [abs_of_neg (lt_of_not_ge h)] at hz'
      change z ≤ -R
      linarith only [hz']
  calc
    _ ≤ μ (Ici R ∪ Iic (-R)) := measure_mono hs
    _ ≤ μ (Ici R) + μ (Iic (-R)) := measure_union_le _ _
    _ ≤ _ + _ := add_le_add hu hv
    _ = _ := by rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

private theorem coordinate_abs_tail (i : NoiseIndex) (θ R : ℝ) (hθ : 0 ≤ θ) :
    normalProduct {ω : NoiseSpace | R < |ω i|} ≤
      ENNReal.ofReal (2 * Real.exp (θ ^ 2 / 2 - θ * R)) := by
  let E := {z : ℝ | R < |z|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (by fun_prop)
  change normalProduct ((fun ω : NoiseSpace => ω i) ⁻¹' E) ≤ _
  rw [← Measure.map_apply (measurable_noise_coordinate _) hE, noise_coordinate_law]
  exact gaussianReal_standard_abs_tail θ R hθ

private theorem levelNoiseBound_ge_linear (n : ℕ) :
    1 + (n : ℝ) / 3 ≤ levelNoiseBound n := by
  unfold levelNoiseBound
  induction n with
  | zero => norm_num
  | succ n hn =>
    rw [pow_succ, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right hn (show (0 : ℝ) ≤ 4 / 3 by norm_num)
    linarith [Nat.cast_nonneg (α := ℝ) n]

def expLevelRatio (θ : ℝ) : ℝ≥0∞ := 2 * ENNReal.ofReal (Real.exp (-θ / 3))

theorem expLevelRatio_lt_one {θ : ℝ} (hθ : 3 ≤ θ) : expLevelRatio θ < 1 := by
  have h1 : 2 < Real.exp 1 := by
    linarith only [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hx : Real.exp (-θ / 3) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).2 h1
  unfold expLevelRatio
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).2
    (by linarith [hx.trans_lt h2])

def expBadLevel (R : ℝ) (n : ℕ) : Set NoiseSpace :=
  ⋃ j : Fin (2 ^ n), {ω | R * levelNoiseBound n < |ω (freshIndex n j)|}

theorem expBadLevel_mass_le {θ R : ℝ} (hθ : 0 ≤ θ) (hR : 1 ≤ R) (n : ℕ) :
    normalProduct (expBadLevel R n) ≤
      ENNReal.ofReal (2 * Real.exp (θ ^ 2 / 2 - θ * R)) * expLevelRatio θ ^ n := by
  have hTail (j : Fin (2 ^ n)) :
      normalProduct {ω : NoiseSpace | R * levelNoiseBound n < |ω (freshIndex n j)|} ≤
        ENNReal.ofReal (2 * Real.exp (θ ^ 2 / 2 - θ * R)) *
          (ENNReal.ofReal (Real.exp (-θ / 3))) ^ n := by
    refine (coordinate_abs_tail (freshIndex n j) θ (R * levelNoiseBound n) hθ).trans ?_
    have hH : R + (n : ℝ) / 3 ≤ R * levelNoiseBound n := by
      have h := mul_le_mul_of_nonneg_left (levelNoiseBound_ge_linear n) (zero_le_one.trans hR)
      have hc : 0 ≤ (R - 1) * (n : ℝ) := mul_nonneg (sub_nonneg.mpr hR) (Nat.cast_nonneg _)
      nlinarith
    have hEx : θ ^ 2 / 2 - θ * (R * levelNoiseBound n) ≤
        (θ ^ 2 / 2 - θ * R) + (n : ℝ) * (-θ / 3) := by
      have h := mul_le_mul_of_nonneg_left hH hθ
      linarith
    have hPow : (ENNReal.ofReal (Real.exp (-θ / 3))) ^ n =
        ENNReal.ofReal (Real.exp ((n : ℝ) * (-θ / 3))) := by
      rw [Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos _).le]
    rw [hPow, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hEx) (by norm_num)
  unfold expBadLevel
  refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun j _ => hTail j).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    expLevelRatio, mul_pow]
  simp only [mul_left_comm]

/-- A fixed norm scale for translating the midpoint cutoff to a sup bound. -/
def brownianUnitNormScale : ℝ :=
  1 + ∑' n : ℕ, splitAmplitude n / 2 * levelNoiseBound n

theorem brownianUnitNormScale_pos : 0 < brownianUnitNormScale := by
  unfold brownianUnitNormScale
  exact add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg (fun _ => by
    exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) (by unfold levelNoiseBound; positivity)))

private theorem norm_brownianApprox_zero_le (ω : NoiseSpace) : ‖brownianApprox 0 ω‖ ≤ |ω none| := by
  apply (ContinuousMap.norm_le _ (abs_nonneg _)).2
  intro t
  rw [brownianApprox_apply, incrementCombination]
  let j : Fin (2 ^ (0 : ℕ)) := 0
  have h : (∑ k : Fin (2 ^ (0 : ℕ)), interpolationWeight 0 k t * dyadicIncrement 0 k ω) =
      interpolationWeight 0 j t * ω none := by
    simp [j, dyadicIncrement]
  rw [h, Real.norm_eq_abs, abs_mul]
  unfold interpolationWeight
  rw [abs_of_nonneg (clipUnit_nonneg _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (clipUnit_le_one _)

private theorem norm_brownianUnitSample_le_of_cutoff (R : ℝ) (hR : 0 ≤ R) (ω : NoiseSpace)
    (h0 : |ω none| ≤ R)
    (hl : ∀ n : ℕ, ∀ j : Fin (2 ^ n), |ω (freshIndex n j)| ≤ R * levelNoiseBound n) :
    ‖brownianUnitSample ω‖ ≤ brownianUnitNormScale * R := by
  let d (n : ℕ) := R * (splitAmplitude n / 2 * levelNoiseBound n)
  have hs : Summable d := summable_level_increments.mul_left _
  have hd (n : ℕ) : dist (brownianApprox n ω) (brownianApprox n.succ ω) ≤ d n := by
    rw [dist_comm, dist_eq_norm]
    have h := norm_brownianApprox_succ_sub_le n ω
      (mul_nonneg hR (show 0 ≤ levelNoiseBound n by unfold levelNoiseBound; positivity)) (hl n)
    exact h.trans_eq (by dsimp only [d]; ring)
  have hC := cauchySeq_of_dist_le_of_summable _ hd hs
  have hLim : Tendsto (fun n => brownianApprox n ω) atTop (𝓝 (brownianUnitSample ω)) := by
    rw [brownianUnitSample, dif_pos hC]
    exact (cauchySeq_tendsto_of_complete hC).choose_spec
  have hTail := dist_le_tsum_of_dist_le_of_tendsto _ hd hs hLim 0
  rw [dist_comm, dist_eq_norm] at hTail
  simp only [zero_add, d, tsum_mul_left] at hTail
  calc
    _ = ‖(brownianUnitSample ω - brownianApprox 0 ω) + brownianApprox 0 ω‖ := by rw [sub_add_cancel]
    _ ≤ _ + _ := norm_add_le _ _
    _ ≤ _ := add_le_add hTail ((norm_brownianApprox_zero_le ω).trans h0)
    _ = _ := by unfold brownianUnitNormScale; ring

/-- Sup-norm tails have an exponential bound with an arbitrary rate
parameter (and a rate-dependent prefactor). -/
theorem brownianUnitMeasure_norm_tail {θ R : ℝ} (hθ : 3 ≤ θ) (hR : 1 ≤ R) :
    brownianUnitMeasure {f : UnitPath | brownianUnitNormScale * R < ‖f‖} ≤
      ENNReal.ofReal (2 * Real.exp (θ ^ 2 / 2 - θ * R)) *
        (1 + (1 - expLevelRatio θ)⁻¹) := by
  let E := {f : UnitPath | brownianUnitNormScale * R < ‖f‖}
  have hE : MeasurableSet E := measurableSet_lt measurable_const continuous_norm.measurable
  change brownianUnitMeasure E ≤ _
  rw [brownianUnitMeasure, Measure.map_apply_of_aemeasurable aemeasurable_brownianUnitSample hE]
  have hs : brownianUnitSample ⁻¹' E ⊆
      {ω : NoiseSpace | R < |ω none|} ∪ ⋃ n : ℕ, expBadLevel R n := by
    intro ω hω
    by_contra! hn
    have h0 : |ω none| ≤ R := le_of_not_gt (fun h => hn (Or.inl h))
    have hL (n : ℕ) (j : Fin (2 ^ n)) : |ω (freshIndex n j)| ≤ R * levelNoiseBound n := by
      by_contra! h
      exact hn (Or.inr (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨j, h⟩⟩))
    have h' : brownianUnitNormScale * R < ‖brownianUnitSample ω‖ := hω
    exact h'.not_ge (norm_brownianUnitSample_le_of_cutoff R (zero_le_one.trans hR) ω h0 hL)
  let K := ENNReal.ofReal (2 * Real.exp (θ ^ 2 / 2 - θ * R))
  have hθ₀ : 0 ≤ θ := (by norm_num : (0 : ℝ) ≤ 3).trans hθ
  have hsum : normalProduct (⋃ n, expBadLevel R n) ≤ K * (1 - expLevelRatio θ)⁻¹ := by
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (expBadLevel_mass_le hθ₀ hR)).trans_eq ?_)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  calc
    _ ≤ normalProduct ({ω : NoiseSpace | R < |ω none|} ∪ ⋃ n, expBadLevel R n) := measure_mono hs
    _ ≤ _ + _ := measure_union_le _ _
    _ ≤ K + K * (1 - expLevelRatio θ)⁻¹ := add_le_add (coordinate_abs_tail none θ R hθ₀) hsum
    _ = _ := by rw [mul_add, mul_one]

end

end SixVertexJams.Brownian

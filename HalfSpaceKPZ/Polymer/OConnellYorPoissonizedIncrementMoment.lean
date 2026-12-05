module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonizedIncrementL2
public import HalfSpaceKPZ.Probability.SHEMomentIncrements
public import HalfSpaceKPZ.Probability.LpIncrementTails
import HalfSpaceKPZ.Polymer.OConnellYorWickTailBound

/-! # Uniform terminal moment increments of the finite Brownian polymer -/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology InnerProductSpace

namespace HalfSpaceKPZ.Polymer

private theorem hasSum_ordered_oyRescaledWickPartitionL2 {N : ℕ} (hN : 0 < N) (β : ℝ)
    (base k : ℕ) (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n ↦ orderedWienerIntegral n (orderedWienerCoefficient n
      (oyRescaledWickPartitionL2 N β base k 0 t))) (oyRescaledWickPartitionL2 N β base k 0 t) := by
  let Q (u : Fin k → ℝ) := oyDiffusiveNoisePullback N (oyWickPathTest β base k (oyPathTimes 0 t u))
  let μ := oyJumpLaw k 0 t
  let F := oyRescaledWickPartitionL2 N β base k 0 t
  let L := β^2*((t-0)/√(k:ℝ))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨K,hK,hB⟩ := exists_uniform_oyWickMixture_coeff_norm_le_geometric L hL
  have hS : Summable (fun n ↦ orderedWienerIntegral n (orderedWienerCoefficient n F)) := by
    refine ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left K).of_norm_bounded ?_
    intro n
    rw [LinearIsometry.norm_map]
    exact hB n k hk le_rfl ht β base le_rfl (oyDiffusiveNoisePullback N)
      (continuous_oyDiffusiveNoisePullback hN) (inner_oyDiffusiveNoisePullback hN)
  have hEq : (∑' n, orderedWienerIntegral n (orderedWienerCoefficient n F)) = F := by
    have hP : IsProbabilityMeasure μ := isProbabilityMeasure_oyJumpLaw k ht
    simp_rw [show ∀ n, orderedWienerCoefficient n F = ∫ u, orderedWickTest (Q u) n ∂μ from fun n ↦
      orderedWienerCoefficient_oyRescaledWickPartitionL2 hN β base k n le_rfl ht]
    change _ = ∫ u, whiteNoiseWickExpL2 (Q u) ∂μ
    have hQ : Continuous Q := (continuous_oyDiffusiveNoisePullback hN).comp
      ((continuous_oyWickPathTest β base k).comp (continuous_oyPathTimes 0 t))
    refine tsum_orderedWienerIntegral_integral_orderedWickTest hQ.stronglyMeasurable
      (C := √((t-0)*β^2)) ?_
    have hSupp : ∀ᵐ u ∂μ, u ∈ oyJumpSimplex k 0 t :=
      Measure.ae_smul_measure (ae_restrict_mem (isOpen_oyJumpSimplex k 0 t).measurableSet) _
    filter_upwards [hSupp] with u hu
    have hNQ : ‖Q u‖^2 = ‖oyWickPathTest β base k (oyPathTimes 0 t u)‖^2 := by
      rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
      exact inner_oyDiffusiveNoisePullback hN _ _
    rw [← norm_sq_oyWickPathTest β base k (s := 0) (t := t) le_rfl
      (oyPathTimes_mem_lineEnsembleJumpTimes ht hu),← hNQ,Real.sqrt_sq (norm_nonneg _)]
  change HasSum (fun n ↦ orderedWienerIntegral n (orderedWienerCoefficient n F)) F
  exact Eq.mp (congrArg (fun f ↦ HasSum (fun n ↦ orderedWienerIntegral n (orderedWienerCoefficient n F)) f) hEq)
    hS.hasSum

private theorem hasSum_ordered_oyPoissonizedWickPartitionL2 {N : ℕ} (hN : 0 < N)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) (hR : oyDiffusiveRank N y t < oyDiffusiveRank N x 0) :
    HasSum (fun n ↦ orderedWienerIntegral n (orderedWienerCoefficient n (oyPoissonizedWickPartitionL2 N t x y)))
      (oyPoissonizedWickPartitionL2 N t x y) := by
  have hk : 0 < oyDiffusiveCount N 0 x t y := by dsimp only [oyDiffusiveCount]; omega
  have h := hasSum_ordered_oyRescaledWickPartitionL2 hN (oyDiffusiveTemperature N) (oyDiffusiveRank N y t).toNat
    (oyDiffusiveCount N 0 x t y) hk ht
  simpa only [oyPoissonizedWickPartitionL2,map_smul,LinearIsometry.map_smul] using
    h.const_smul (oyDiffusivePoissonMean N t x y)

/-- Convert a bounded square norm at every ordered Wiener coefficient into
a uniform even-moment bound for the full increment. -/
theorem exists_lp_oyPoissonizedWickPartitionL2_increment_of_coeffBounds {t C D : ℝ}
    (ht : 0 < t) (p : ℕ) (hp : p ≠ 0) (hC : 0 < C) (hD : 0 < D) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ), 0 < N → ∀ (x y w v d : ℝ), 0 ≤ d →
      oyDiffusiveRank N y t < oyDiffusiveRank N x 0 → oyDiffusiveRank N v t < oyDiffusiveRank N w 0 →
      (∀ n, ‖orderedWienerCoefficient n (oyPoissonizedWickPartitionL2 N t x y)-
          orderedWienerCoefficient n (oyPoissonizedWickPartitionL2 N t w v)‖^2 ≤
          D*C^n*√d*timeGapIntegral (1/4) (List.replicate n (1/2)) t) →
      HasLpIncrement whiteNoiseLaw ((2*p : ℕ) : ℝ≥0∞)
        (oyPoissonizedWickPartitionL2 N t x y) (oyPoissonizedWickPartitionL2 N t w v)
        (B*d^(1/4:ℝ)) := by
  obtain ⟨A,hA,hLp⟩ := exists_lp_tsum_orderedWienerIntegral_le p hp
  let J (n : ℕ) := timeGapIntegral (1/4) (List.replicate n (1/2)) t
  let U (n : ℕ) := √D*√((A^2*C)^n*J n)
  have hU : Summable U :=
    (summable_sqrt_pow_mul_timeGapIntegral (by norm_num : 0 < (1/4:ℝ)) ht (by positivity : 0 ≤ A^2*C)).mul_left _
  have hU₀ (n : ℕ) : 0 ≤ U n := by unfold U; positivity
  refine ⟨∑' n, U n,tsum_nonneg hU₀,?_⟩
  intro N hN x y w v d hd hry hrv hS
  let Z := oyPoissonizedWickPartitionL2 N t x y
  let Z' := oyPoissonizedWickPartitionL2 N t w v
  let g (n : ℕ) := orderedWienerCoefficient n Z-orderedWienerCoefficient n Z'
  have hD (n : ℕ) : A^n*‖g n‖ ≤ d^(1/4:ℝ)*U n := by
    have hSquare := hS n
    have hJ : 0 ≤ J n := by
      rw [show J n = timeGapIntegral (1/4) (List.replicate n (1/2)) (t-0) by simp [J],
        ← (integrable_timeGapChain (by norm_num : 0 < (1/4:ℝ)) n ht).2]
      exact integral_nonneg fun q ↦ timeGapChain_nonneg _ _ _ _ q
    apply (sq_le_sq₀ (by positivity) (mul_nonneg (Real.rpow_nonneg hd _) (hU₀ n))).mp
    have hUeq : (d^(1/4:ℝ)*U n)^2 = √d*(D*((A^2*C)^n*J n)) := by
      rw [mul_pow,← Real.rpow_natCast,← Real.rpow_mul hd,show (1/4:ℝ)*(2:ℕ) = 1/2 by norm_num,
        ← Real.sqrt_eq_rpow]
      unfold U
      rw [mul_pow,Real.sq_sqrt hD.le,Real.sq_sqrt (mul_nonneg (by positivity) hJ)]
    rw [mul_pow,hUeq]
    exact (mul_le_mul_of_nonneg_left hSquare (sq_nonneg (A^n))).trans_eq (by
      change (A^n)^2*(D*C^n*√d*J n) = _
      rw [mul_pow,← pow_mul,Nat.mul_comm n 2,pow_mul]
      ring)
  obtain ⟨F,hF,hBn⟩ := hLp g (fun n ↦ d^(1/4:ℝ)*U n) (hU.mul_left _) hD
  have hSum := (hasSum_ordered_oyPoissonizedWickPartitionL2 hN ht x y hry).sub
    (hasSum_ordered_oyPoissonizedWickPartitionL2 hN ht w v hrv)
  have he : (∑' n, orderedWienerIntegral n (g n)) = Z-Z' := by
    simpa only [g,map_sub] using hSum.tsum_eq
  refine ⟨F,hF.trans ?_,?_⟩
  · rw [he]
    exact Lp.coeFn_sub Z Z'
  · rw [tsum_mul_left] at hBn
    exact hBn.trans_eq (mul_comm _ _)

/-- For every even moment the actual Poissonized Brownian polymer has a uniform
quarter-Hölder bound in the rescaled terminal grid displacement. -/
theorem exists_lp_oyPoissonizedWickPartitionL2_increment {t : ℝ} (ht : 0 < t) (p : ℕ) (hp : p ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ), 0 < N → ∀ (x y w : ℝ),
      0 ≤ oyDiffusiveRank N y t → 0 ≤ oyDiffusiveRank N w t →
      oyDiffusiveRank N y t < oyDiffusiveRank N x 0 → oyDiffusiveRank N w t < oyDiffusiveRank N x 0 →
      HasLpIncrement whiteNoiseLaw ((2*p : ℕ) : ℝ≥0∞)
        (oyPoissonizedWickPartitionL2 N t x y) (oyPoissonizedWickPartitionL2 N t x w)
        (B*(|(oyDiffusiveRank N y t:ℝ)-(oyDiffusiveRank N w t:ℝ)|/√(N:ℝ))^(1/4:ℝ)) := by
  obtain ⟨C,D,hC,hD,hS⟩ := exists_norm_sq_ordered_oyPoissonizedWickPartitionL2_sub_le ht
  obtain ⟨B,hB,hLift⟩ := exists_lp_oyPoissonizedWickPartitionL2_increment_of_coeffBounds ht p hp hC hD
  refine ⟨B,hB,fun N hN x y w hy hw hry hrw ↦ ?_⟩
  exact hLift N hN x y x w _ (by positivity) hry hrw
    (fun n ↦ hS N n hN x y w hy hw hry.le hrw.le)

end HalfSpaceKPZ.Polymer

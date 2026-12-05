module

public import HalfSpaceKPZ.Polymer.KPZScaledDyadicSecondModulus
public import HalfSpaceKPZ.Polymer.KPZScaledSecondRankHolderTightness

/-! # Compact-open tightness of the actual second scaled KPZ curve -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The second scaled ranked KPZ curve has uniform stochastic Hölder
seminorms of order (1/4) on deterministic unit spatial intervals. -/
theorem exists_eventually_oyLargeDurationSecondRank_unit_holder
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (hScale : Tendsto t atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (t n) (ht n))
    (hG : ∀ n, OYContinuumTopBlockSoftGibbs (whiteNoiseLaw.map (G n).paths))
    (a : ℝ) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      whiteNoiseLaw {ω | ∃ s ∈ Icc (0:ℝ) 1, ∃ u ∈ Icc (0:ℝ) 1,
        K*dist s u^(1/4:ℝ) < dist (oyLargeDurationRankedPaths (G n) ω 1 (a+s))
          (oyLargeDurationRankedPaths (G n) ω 1 (a+u))} ≤ ε := by
  let η := ε/3
  have hη : 0 < η := ENNReal.div_pos hε.ne' (by norm_num)
  have hηSum : η+η+η = ε := by
    calc
      _ = η*3 := by rw [show (3:ℝ≥0∞) = 1+1+1 by norm_num]; simp only [mul_add,mul_one]
      _ = ε := ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  obtain ⟨M,hM,hCap⟩ := exists_oyLargeDurationTentForceCaps_compl_le
    Z mZ t ht hScale G hG (a-1) 4 η hη
  obtain ⟨B,hB,hChord⟩ := exists_oyLargeDurationSecondRank_unit_chordTail_le Z mZ t ht hScale G hG a η hη
  let Q := kpzScaledSecondDyadicForceBudget 1 M
  have hQ : Q ≠ ∞ := kpzScaledSecondDyadicForceBudget_ne_top 1 M
  have hD' : ∀ᶠ D in atTop, kpzDyadicMidpointTailMassBudget 1 Q D < η :=
    (tendsto_kpzDyadicMidpointTailMassBudget (show (0:ℝ≥0) < 1 by norm_num) hQ).eventually_lt_const hη
  obtain ⟨D,hD,hBudget⟩ := ((eventually_gt_atTop (0:ℝ)).and hD').exists
  let A := max B (4*kpzDyadicMidpointTolerance 1 D)
  have hA : 0 ≤ A := hB.trans (le_max_left _ _)
  have hTol : kpzDyadicMidpointTolerance 1 D ≤ A/4 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).2
    rw [mul_comm]
    exact le_max_right _ _
  let K := (A+2*(A*((3:ℝ)/4))/(1-(3:ℝ)/4))*(2:ℝ)^(1/4:ℝ)
  have hK : 0 ≤ K := by
    unfold K
    have h : 0 < (1:ℝ)-3/4 := by norm_num
    positivity
  let P (n : ℕ) := oyLargeDurationRankedPaths (G n)
  let μ (n : ℕ) := whiteNoiseLaw.toProbabilityMeasure.map (P n)
  let c (n : ℕ) := (landscapeSHEInverseTemperature (t n)).toNNReal
  have hC : Tendsto (fun n ↦ (c n:ℝ)) atTop atTop := by
    simpa only [c,Function.comp_def,Real.coe_toNNReal _ (landscapeSHEInverseTemperature_pos (ht _)).le] using
      tendsto_landscapeSHEInverseTemperature.comp hScale
  have hc : ∀ᶠ n in atTop, 1 ≤ c n := hC.eventually_ge_atTop 1
  let C := kpzScaledTentForceCap 0 (a-1) 4 M (fun z ↦ z 0) ∩
    kpzScaledTentForceCap 1 (a-1) 4 M (fun z ↦ (z 0+z 1)/2)
  have mC : MeasurableSet C :=
    (measurableSet_kpzScaledTentForceCap 0 _ _ _ _ (continuous_apply 0)).inter
      (measurableSet_kpzScaledTentForceCap 1 _ _ _ _ (((continuous_apply 0).add (continuous_apply 1)).div_const _))
  let S : Set (ℕ → C(ℝ,ℝ)) := {p | A < dist (p 1 (a+1)) (p 1 a)}
  have mS : MeasurableSet S := measurableSet_lt measurable_const
    (((continuous_eval_const (a+1)).comp (continuous_apply 1)).dist
      ((continuous_eval_const a).comp (continuous_apply 1))).measurable
  let F : Set (ℕ → C(ℝ,ℝ)) := {p | ∃ s ∈ Icc (0:ℝ) 1, ∃ u ∈ Icc (0:ℝ) 1,
    K*dist s u^(1/4:ℝ) < dist (p 1 (a+s)) (p 1 (a+u))}
  have mF : MeasurableSet F := by
    change MeasurableSet ((fun p : ℕ → C(ℝ,ℝ) ↦ p 1) ⁻¹'
      {f | ∃ s ∈ Icc (0:ℝ) 1, ∃ u ∈ Icc (0:ℝ) 1,
        K*dist s u^(1/4:ℝ) < dist (f (a+s)) (f (a+u))})
    exact (measurable_pi_apply 1) (isOpen_continuousPath_unit_holder_bad a (1/4:ℝ) K).measurableSet
  refine ⟨K,hK,?_⟩
  filter_upwards [hc] with n hn
  have mP : Measurable (P n) := measurable_oyLargeDurationRankedPaths (G n)
  have hCap' : (μ n).toMeasure Cᶜ ≤ η := by
    change (whiteNoiseLaw.map (P n)) Cᶜ ≤ η
    rw [Measure.map_apply mP mC.compl]
    exact hCap n
  have hChord' : (μ n).toMeasure S ≤ η := by
    change (whiteNoiseLaw.map (P n)) S ≤ η
    rw [Measure.map_apply mP mS]
    have hSub : P n ⁻¹' S ⊆ {ω | B < dist (P n ω 1 (a+1)) (P n ω 1 a)} := by
      intro ω h
      change A < dist (P n ω 1 (a+1)) (P n ω 1 a) at h
      exact (le_max_left B _).trans_lt h
    exact (measure_mono hSub).trans (hChord n)
  have h := measure_kpzScaledSecondDyadic_modulus_le (μ n) a (show (0:ℝ≥0) < 1 by norm_num)
    (c n) hn hM hD hA hTol (fun m b T hT ↦
      oyLargeDurationRankedPaths_prefixScaledSoftGibbs (G n) (hG n) m 0 b T hT)
  have hF' : (μ n).toMeasure F ≤ (μ n).toMeasure Cᶜ+(μ n).toMeasure S+
      kpzDyadicMidpointTailMassBudget 1 Q D := by
    simpa only [F,C,S,K,Q,NNReal.coe_one,one_mul,mul_one] using h
  have hFin := hF'.trans ((add_le_add (add_le_add hCap' hChord') hBudget.le).trans_eq hηSum)
  change (whiteNoiseLaw.map (P n)) F ≤ ε at hFin
  rwa [Measure.map_apply mP mF] at hFin

/-- The second curve of the actual large-duration scaled ranked KPZ law is
tight in the compact-open topology. -/
theorem isTightMeasureSet_oyLargeDurationSecondRank
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (hScale : Tendsto t atTop atTop)
    (G : ∀ n, OYGaussianRankedPathVersion (t n) (ht n))
    (hG : ∀ n, OYContinuumTopBlockSoftGibbs (whiteNoiseLaw.map (G n).paths)) :
    IsTightMeasureSet (range fun n ↦ whiteNoiseLaw.map (fun ω ↦ oyLargeDurationRankedPaths (G n) ω 1)) := by
  apply isTightMeasureSet_oyLargeDurationSecondRank_of_eventually_unit_holder Z mZ t ht hScale G hG
  intro a ε hε
  obtain ⟨K,hK,h⟩ := exists_eventually_oyLargeDurationSecondRank_unit_holder Z mZ t ht hScale G hG a ε hε
  exact ⟨1/4,K,by norm_num,hK,h⟩

end HalfSpaceKPZ.Polymer

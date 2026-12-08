import SixVertexJams.ArcticProbeWindowComparison
import SixVertexJams.ArcticProbeMomentBounds
import SixVertexJams.ProbeExpectation

/-!
# The limiting probe expectation at the arctic edge

The lattice window at radius T is inside the continuous window. The
continuous window, in turn, is bounded by the lattice window at T+1.
This lets the two exterior estimates identify the full expectation.
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory Spectral Brownian
open scoped ENNReal Topology

noncomputable section

set_option maxHeartbeats 4000000 in
theorem lintegral_continuumProbe_eq_one_of_arcticHeightLimit (P : Parameters)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {u : ℕ → ℝ} (hU : ∀ j, 0 < u j)
    {v r : ℝ} (hv : 0 < v) (hu : Tendsto u atTop (𝓝 v)) (hr : 0 < r)
    {μ : ProbabilityMeasure ContinuousPath}
    (hμ : Tendsto (fun j => arcticProbeHeightLaw P (N j) (u j)) atTop (𝓝 μ)) :
    (∫⁻ f, continuumProbe twoSidedBrownianMeasure r f ∂(μ : Measure ContinuousPath)) = 1 := by
  let J := Icc (v / 2) (v + 1)
  have hJ : IsCompact J := isCompact_Icc
  have hPos : J ⊆ Ioi (0 : ℝ) := fun _ h => (half_pos hv).trans_le h.1
  have hComp : ∀ᶠ j in atTop, u j ∈ J :=
    hu (Icc_mem_nhds (half_lt_self hv) (lt_add_of_pos_right _ zero_lt_one))
  let k (j : ℕ) := continuumProbeTilt P (N j) (u j) r
  let a (j : ℕ) := arcticProbeAnchor P (N j) (hU j)
  let dμ (j : ℕ) := Configuration.probabilityMeasure P.weights (N j + 1)
  let dν (j : ℕ) := inhomogeneousProbeMeasure P.weights (anchorRowTilt (a j) (u j) (k j))
    (anchorRowTilt_pos _ (hU j) (add_pos (hU j) (continuumProbeTilt_pos P (N j) (hU j) hr)))
  let μs (j : ℕ) := arcticProbeHeightLaw P (N j) (u j)
  let νs (j : ℕ) := arcticAnchoredProbePathLaw P (N j) (hU j) hr
  let q (j : ℕ) := arcticProbeLogNormalization P (N j) (hU j) r
  let ν := driftedProbeBrownianLaw r
  have hν : Tendsto νs atTop (𝓝 ν) :=
    tendsto_arcticAnchoredProbePathLaw P N hN u hU hJ hPos hComp hr
  have hq : Tendsto q atTop (𝓝 (-r ^ 3 / 3)) := tendsto_probeNormalizationExponent P hN hU hv hu hr
  have hk₀ : Tendsto k atTop (𝓝 0) :=
    tendsto_continuumProbeTilt P (tendsto_probe_scales P N hN u hv hu).1
  have hMean := tendsto_integral_normalizedRejectionValue P J hJ hPos hComp hk₀ (N := N)
  obtain ⟨M, d, hM, hd, hMom⟩ := eventually_arcticNormalizedProbe_momentBounds P hN hU hv hu hr
  have hWindow (T : ℝ) (hT : 1 ≤ T) :
      let A := ∫⁻ f, truncatedContinuumProbe twoSidedBrownianMeasure r T f ∂(μ : Measure ContinuousPath)
      A ≠ ∞ ∧ |A.toReal - 1| ≤ Real.sqrt M * Real.exp (-(d / 2) * T ^ 2) := by
    intro A
    let L (j : ℕ) := arcticProbeWindowCuts P (N j) (u j) T
    let U (j : ℕ) := arcticProbeWindowCuts P (N j) (u j) (T + 1)
    let B := M * Real.exp (-d * T ^ 2)
    let E (j : ℕ) := (1 - Real.exp (-k j)) * Real.sqrt M + Real.sqrt B
    let I (j : ℕ) := ∫ z, pathWindowExp r T (q j, z) ∂(μs j : Measure ContinuousPath).prod (νs j)
    let R (j : ℕ) := ∫ σ, normalizedRejectionValue P (u j) (k j) σ ∂dμ j
    let Ilim := ∫ z, pathWindowExp r T (-r ^ 3 / 3, z) ∂(μ : Measure ContinuousPath).prod ν
    have hT₀ : 0 ≤ T := zero_le_one.trans hT
    have hm : Continuous (pathWindowExp r T) := continuous_pathWindowExp r hT₀
    let F (j : ℕ) (z : ContinuousPath × ContinuousPath) := pathWindowExp r T (q j, z)
    let G (j : ℕ) (z : Configuration (N j + 1) × (Fin (N j + 1) → ℕ)) :=
      F j (arcticProbeInputs P (N j) (hU j) z.1 z.2)
    have hF (j : ℕ) : Measurable (F j) := hm.measurable.comp (measurable_const.prodMk measurable_id)
    have hSqF (j : ℕ) : Measurable (fun z => ENNReal.ofReal (F j z ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((hF j).pow_const 2)
    have hB : 0 ≤ B := mul_nonneg hM.le (Real.exp_nonneg _)
    have hE : Tendsto E atTop (𝓝 (Real.sqrt B)) := by
      have hExp := Real.continuous_exp.continuousAt.tendsto.comp hk₀.neg
      simpa only [E, Function.comp_def, neg_zero, Real.exp_zero, sub_self, zero_mul, zero_add] using
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hExp).mul_const (Real.sqrt M)).add_const (Real.sqrt B)
    have hData : ∀ᶠ j in atTop,
        ((∫⁻ z, ENNReal.ofReal (F j z ^ 2) ∂(μs j : Measure ContinuousPath).prod (νs j)) ≤ ENNReal.ofReal M) ∧
          R j - E j ≤ I j ∧ I j ≤ R j + E j := by
      filter_upwards [hMom, eventually_arcticProbe_inside P hN hv hu T,
        eventually_arcticProbe_inside P hN hv hu (T + 1)] with j hMomJ hIn hIn'
      have hMesh := hIn.2.2
      have hL : (L j).Nonempty := probeWindowCuts_nonempty_of_anchor P (N j) (hU j) (hMesh.trans hT)
      have hU' : (U j).Nonempty := probeWindowCuts_nonempty_of_anchor P (N j) (hU j)
        (hMesh.trans (by linarith))
      have hL' : (L j)ᶜ.Nonempty := probeWindowCuts_compl_nonempty_of_center P (N j) (hU j) hIn.1
      have hU'' : (U j)ᶜ.Nonempty := probeWindowCuts_compl_nonempty_of_center P (N j) (hU j) hIn'.1
      have hP (z : Configuration (N j + 1) × (Fin (N j + 1) → ℕ)) :
          normalizedProbeIntegrand P (u j) (k j) (a j) (L j) hL z.1 z.2 ≤ G j z ∧
            G j z ≤ normalizedProbeIntegrand P (u j) (k j) (a j) (U j) hU' z.1 z.2 :=
        arcticProbeIntegrand_window_sandwich P (N j) (hU j) hr hT₀ hL hU'
          hMesh hIn.1.le hIn.2.1 z.1 z.2
      have hPathMap := arcticProbeInputLaw_eq_map P (N j) (hU j) hr
      have hMap : Measurable (fun z : Configuration (N j + 1) × (Fin (N j + 1) → ℕ) =>
          arcticProbeInputs P (N j) (hU j) z.1 z.2) := measurable_of_countable _
      have hCutBound₁ := hMomJ.1 (L j) hL
      have hCutBound₂ := hMomJ.1 (U j) hU'
      have hGSq : (∫⁻ z, ENNReal.ofReal (G j z ^ 2) ∂(dμ j).prod (dν j)) ≤ ENNReal.ofReal M := by
        apply le_trans _ hCutBound₂
        apply lintegral_mono
        intro z
        exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (Real.exp_nonneg _) (Real.exp_nonneg _)).mpr (hP z).2)
      refine ⟨?_, ?_⟩
      · change (∫⁻ z, ENNReal.ofReal (F j z ^ 2) ∂(μs j : Measure ContinuousPath).prod (νs j)) ≤ _
        change (μs j : Measure ContinuousPath).prod (νs j : Measure ContinuousPath) =
          ((dμ j).prod (dν j)).map (fun z => arcticProbeInputs P (N j) (hU j) z.1 z.2) at hPathMap
        rw [hPathMap, lintegral_map (hSqF j) hMap]
        exact hGSq
      · have hI : I j = ∫ z, G j z ∂(dμ j).prod (dν j) := by
          change (∫ z, F j z ∂(μs j : Measure ContinuousPath).prod (νs j)) = _
          change (μs j : Measure ContinuousPath).prod (νs j : Measure ContinuousPath) =
            ((dμ j).prod (dν j)).map (fun z => arcticProbeInputs P (N j) (hU j) z.1 z.2) at hPathMap
          rw [hPathMap, integral_map hMap.aemeasurable (hF j).aestronglyMeasurable]
        have hIG := integrable_of_lintegral_sq_lt_top (measurable_of_countable (G j)) (fun _ => Real.exp_nonneg _)
          (hGSq.trans_lt ENNReal.ofReal_lt_top)
        have hk := (continuumProbeTilt_pos P (N j) (hU j) hr).le
        have hFull := hMomJ.2 0 le_rfl Finset.univ Finset.univ_nonempty (fun _ _ => abs_nonneg _)
        rw [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, Real.exp_zero, mul_one] at hFull
        have hComparison (S : Finset (Fin (N j + 1))) (hS : S.Nonempty) (hOut : Sᶜ.Nonempty)
            (hExterior : ∀ i ∈ Sᶜ, T ≤ |probeGridTime (probeTimeScale P (N j) (u j))
              (probeRowCenter P (N j) (u j)) i.val|) :
            |R j - ∫ z, normalizedProbeIntegrand P (u j) (k j) (a j) S hS z.1 z.2
              ∂(dμ j).prod (dν j)| ≤ E j := by
          change |R j - ∫ z, normalizedProbeIntegrand P (u j) (k j) (a j) S hS z.1 z.2
              ∂(dμ j).prod (dν j)| ≤ _
          rw [integral_normalizedProbeIntegrand P (hU j) hk (a j) S hS]
          exact integral_normalizedProbeValue_error_le P (hU j) hk S hS hOut hM.le hB
            hFull (hMomJ.2 T hT₀ _ hOut hExterior)
        have hExtL (i : Fin (N j + 1)) (hi : i ∈ (L j)ᶜ) :
            T ≤ |probeGridTime (probeTimeScale P (N j) (u j)) (probeRowCenter P (N j) (u j)) i.val| :=
          (lt_of_not_ge (fun h => (Finset.mem_compl.mp hi) (mem_probeWindowCuts.mpr h))).le
        have hExtU (i : Fin (N j + 1)) (hi : i ∈ (U j)ᶜ) :
            T ≤ |probeGridTime (probeTimeScale P (N j) (u j)) (probeRowCenter P (N j) (u j)) i.val| :=
          (le_add_of_nonneg_right zero_le_one).trans
            (lt_of_not_ge (fun h => (Finset.mem_compl.mp hi) (mem_probeWindowCuts.mpr h))).le
        have hLower := (abs_le.mp (hComparison (L j) hL hL' hExtL)).2
        have hUpper := (abs_le.mp (hComparison (U j) hU' hU'' hExtU)).1
        have hI₁ := integrable_of_lintegral_sq_lt_top (measurable_of_countable _)
          (fun _ => Real.exp_nonneg _) (hCutBound₁.trans_lt ENNReal.ofReal_lt_top)
        have hI₂ := integrable_of_lintegral_sq_lt_top (measurable_of_countable _)
          (fun _ => Real.exp_nonneg _) (hCutBound₂.trans_lt ENNReal.ofReal_lt_top)
        have hLo := integral_mono hI₁ hIG (fun z => (hP z).1)
        have hHi := integral_mono hIG hI₂ (fun z => (hP z).2)
        rw [← hI] at hLo hHi
        refine ⟨(sub_le_comm.mp hLower).trans hLo, hHi.trans ?_⟩
        apply sub_le_iff_le_add.mp
        simpa only [sub_eq_add_neg, add_comm] using (le_sub_iff_add_le.mp hUpper)
    obtain ⟨hIlim, hWin⟩ := tendsto_integral_pathWindowExp r hT₀ hμ hν hq hM.le
      (hData.mono fun _ h => h.1)
    have hLow := le_of_tendsto_of_tendsto (hMean.sub hE) hWin (hData.mono fun _ h => h.2.1)
    have hHigh := le_of_tendsto_of_tendsto hWin (hMean.add hE) (hData.mono fun _ h => h.2.2)
    change 1 - Real.sqrt B ≤ Ilim at hLow
    change Ilim ≤ 1 + Real.sqrt B at hHigh
    have hNonneg : 0 ≤ᵐ[(μ : Measure ContinuousPath).prod ν] fun z => pathWindowExp r T (-r ^ 3 / 3, z) :=
      Eventually.of_forall fun _ => Real.exp_nonneg _
    have hA : A = ENNReal.ofReal Ilim := by
      calc
        A = ∫⁻ z, ENNReal.ofReal (pathWindowExp r T (-r ^ 3 / 3, z))
            ∂(μ : Measure ContinuousPath).prod ν :=
          (lintegral_pathWindowExp_driftedProbeLaw r hr.le hT₀ μ).symm
        _ = ENNReal.ofReal Ilim := (ofReal_integral_eq_lintegral_ofReal hIlim hNonneg).symm
    have hPosI : 0 ≤ Ilim := integral_nonneg fun _ => Real.exp_nonneg _
    rw [hA, ENNReal.toReal_ofReal hPosI]
    refine ⟨ENNReal.ofReal_ne_top, ?_⟩
    have hSB : Real.sqrt B = Real.sqrt M * Real.exp (-(d / 2) * T ^ 2) := by
      unfold B
      rw [Real.sqrt_mul hM.le, Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul]
      congr 2
      ring
    rw [← hSB, abs_le]
    constructor <;> linarith only [hLow, hHigh]
  refine lintegral_continuumProbe_eq_one_of_window_error (μ : Measure ContinuousPath) twoSidedBrownianMeasure r
    (K := Real.sqrt M) (d := d / 2) (half_pos hd) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with T hT
    exact (hWindow T (by exact_mod_cast hT)).1
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with T hT
    exact (hWindow T (by exact_mod_cast hT)).2

end

end SixVertexJams.Probe

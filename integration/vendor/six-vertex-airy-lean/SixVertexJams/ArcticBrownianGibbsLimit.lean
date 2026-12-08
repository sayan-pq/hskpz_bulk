import SixVertexJams.ArcticBlockTestLimit

/-!
# Brownian Gibbs resampling for strictly ordered arctic subsequential limits
-/

namespace SixVertexJams.LineEnsemble

open Set Filter MeasureTheory Spectral Probe WindowLowerTail
open scoped Topology BigOperators

noncomputable section

set_option maxHeartbeats 2400000 in
/-- Step 3 of Proposition 6.5 for the actual six-vertex ensemble. The strict
ordering hypothesis is the conclusion of the compact small-gap estimate. -/
theorem arcticEnsembleLimit_hasBrownianGibbs_of_strictOrder (P : Parameters)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {u : ℕ → ℝ} (hU : ∀ j, 0 < u j)
    {v : ℝ} (hv : 0 < v) (hu : Tendsto u atTop (𝓝 v))
    {μ : ProbabilityMeasure Ensemble}
    (hμ : Tendsto (fun j => arcticEnsembleLaw P (N j) (u j)) atTop (𝓝 μ))
    (hOrder : ∀ᵐ L ∂(μ : Measure Ensemble), StrictlyOrdered L) :
    HasBrownianGibbs 2 (μ : Measure Ensemble) := by
  apply hasBrownianGibbs_of_continuous_test_integrals (by norm_num) hOrder
  intro a b k m hab I ψ
  let T := |a| + |b| + ∑ i : I, |i.val.val.2|
  have hTₐ : |a| ≤ T := by
    dsimp only [T]
    linarith only [abs_nonneg b, Finset.sum_nonneg (fun (i : I) (_ : i ∈ Finset.univ) => abs_nonneg i.val.val.2)]
  have hT_b : |b| ≤ T := by
    dsimp only [T]
    linarith only [abs_nonneg a, Finset.sum_nonneg (fun (i : I) (_ : i ∈ Finset.univ) => abs_nonneg i.val.val.2)]
  have hTI (i : I) : |i.val.val.2| ≤ T := by
    dsimp only [T]
    have hi := Finset.single_le_sum (fun x (_ : x ∈ Finset.univ) => abs_nonneg x.val.val.2) (Finset.mem_univ i)
    linarith only [hi, abs_nonneg a, abs_nonneg b]
  have hTimes : ∀ᶠ j in atTop, ∀ t : ℝ, |t| ≤ T →
      0 ≤ arcticRowTime P (N j) (u j) t ∧ arcticRowTime P (N j) (u j) t < N j + 1 := by
    filter_upwards [eventually_arcticProbe_inside P hN hv hu T] with j hj
    intro t ht
    have hH := (probeTimeScale_pos P (N j) (hU j)).le
    have hl := mul_le_mul_of_nonneg_left (abs_le.mp ht).1 hH
    have hr := mul_le_mul_of_nonneg_left (abs_le.mp ht).2 hH
    rw [mul_neg] at hl
    unfold arcticRowTime
    exact ⟨by linarith only [hl, hj.1], by linarith only [hr, hj.2.1]⟩
  have hExist := eventually_exists_arcticRoundedBlock P hN hv hu hab k m
  obtain ⟨j₀, hJ₀⟩ := eventually_atTop.mp (hTimes.and hExist)
  let Ns (j : ℕ) := N (j + j₀)
  let us (j : ℕ) := u (j + j₀)
  have hNs : Tendsto Ns atTop atTop := hN.comp (tendsto_add_atTop_nat j₀)
  have hUs : ∀ j, 0 < us j := fun j => hU (j + j₀)
  have hus : Tendsto us atTop (𝓝 v) := hu.comp (tendsto_add_atTop_nat j₀)
  have hμs : Tendsto (fun j => arcticEnsembleLaw P (Ns j) (us j)) atTop (𝓝 μ) :=
    hμ.comp (tendsto_add_atTop_nat j₀)
  have hJs (j : ℕ) := hJ₀ (j + j₀) (by omega)
  have hB (j : ℕ) : ∃ d > 0, ∃ B : Resampling.Block (Ns j + 1) m d,
      B.firstRank = k ∧ B.firstRow = firstRowAfter P (Ns j) (us j) a ∧
        B.endRow = lastRowAtOrBefore P (Ns j) (us j) b ∧ B.lowerRank < B.firstRow :=
    (hJs j).2
  choose d hd B hData using hB
  have hLeft (j : ℕ) : arcticGridTime P (Ns j) (us j) (B j).firstRow ∈
      Ioc a (a + (probeTimeScale P (Ns j) (us j))⁻¹) := by
    rw [(hData j).2.1]
    exact arcticGridTime_firstRowAfter P (Ns j) (hUs j) (((hJs j).1 a hTₐ).1)
  have hRight (j : ℕ) : arcticGridTime P (Ns j) (us j) (B j).endRow ∈
      Ioc (b - (probeTimeScale P (Ns j) (us j))⁻¹) b := by
    rw [(hData j).2.2.1]
    exact arcticGridTime_lastRowAtOrBefore P (Ns j) (hUs j) (((hJs j).1 b hT_b).1)
  have hInv := tendsto_inv_atTop_zero.comp (tendsto_probe_scales P Ns hNs us hv hus).2.1
  have hLa : Tendsto (fun j => arcticGridTime P (Ns j) (us j) (B j).firstRow) atTop (𝓝 a) := by
    have hU := (tendsto_const_nhds (x := a)).add hInv
    rw [add_zero] at hU
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU
      (fun j => (hLeft j).1.le) (fun j => (hLeft j).2)
  have hRb : Tendsto (fun j => arcticGridTime P (Ns j) (us j) (B j).endRow) atTop (𝓝 b) := by
    have hL := (tendsto_const_nhds (x := b)).sub hInv
    rw [sub_zero] at hL
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hL tendsto_const_nhds
      (fun j => (hRight j).1.le) (fun j => (hRight j).2)
  apply arcticBlock_weakTestLimit P hNs hUs hv hus B (fun j => (hData j).1)
    (fun j => (hData j).2.2.2) hd hab hLa hRb hμs hOrder I ψ
  intro j
  have hF := arcticBlock_continuous_test_identity (B j) P (hUs j) (hd j) I ψ
    (hData j).1 (hData j).2.1 (hData j).2.2.1 (((hJs j).1 b hT_b).1)
    (fun i => (hJs j).1 _ (hTI i))
  simpa only [(hData j).1] using hF

end

end SixVertexJams.LineEnsemble

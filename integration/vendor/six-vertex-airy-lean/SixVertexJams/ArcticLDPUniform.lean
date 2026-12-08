import SixVertexJams.ArcticLargeDeviation
import Mathlib.Topology.Sequences

/-!
# Compact-uniform upper-tail large deviations
-/

namespace SixVertexJams.Probe

open Filter Set Spectral
open scoped Topology

noncomputable section

private def rowApprox (y : ℝ) (hy : y ∈ Icc 0 1) (n : ℕ) : Fin (n + 1) :=
  ⟨⌊y * (n : ℝ)⌋₊, Nat.lt_succ_of_le (by
    have h := (Nat.floor_le (mul_nonneg hy.1 (Nat.cast_nonneg n))).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg n) hy.2)
    exact_mod_cast h)⟩

private theorem tendsto_rowApprox {y : ℝ} (hy : y ∈ Icc 0 1) :
    Tendsto (fun n : ℕ => (((rowApprox y hy n).val : ℝ) + 1) / (n + 1 : ℝ)) atTop (𝓝 y) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp tendsto_one_div_add_atTop_nhds_zero_nat ε hε
  refine ⟨N, fun n hn => ?_⟩
  have hden : 0 < (n + 1 : ℝ) := by positivity
  have h0 := Nat.floor_le (mul_nonneg hy.1 (Nat.cast_nonneg n))
  have h1 := Nat.lt_floor_add_one (y * (n : ℝ))
  change dist (((⌊y * (n : ℝ)⌋₊ : ℝ) + 1) / (n + 1 : ℝ)) y < ε
  refine lt_of_le_of_lt (b := 1 / (n + 1 : ℝ)) ?_ ?_
  · rw [Real.dist_eq, div_sub' hden.ne', abs_div, abs_of_pos hden, div_le_div_iff_of_pos_right hden, abs_le]
    constructor <;> linarith only [h0, h1, hy.1, hy.2, mul_add y (n : ℝ) 1, mul_one y]
  · simpa only [Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr hden)] using hN n hn

/-- The log tail in Theorem 1.6 converges uniformly over lattice observations
in any compact subset of the open frozen corner. -/
theorem eventually_fixedRowLogTail_arcticRate_uniform (P : Parameters) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hD : K ⊆ largeDeviationDomain P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (r : Fin (n + 1)) (u : ℝ),
      let z : ℝ × ℝ := (u / (n + 1 : ℝ), ((r.val : ℝ) + 1) / (n + 1 : ℝ))
      z ∈ K → |fixedRowLogTail P r u + arcticRate P z| < ε := by
  classical
  let pos {n : ℕ} (r : Fin (n + 1)) (u : ℝ) : ℝ × ℝ :=
    (u / (n + 1 : ℝ), ((r.val : ℝ) + 1) / (n + 1 : ℝ))
  change ∀ᶠ n : ℕ in atTop, ∀ (r : Fin (n + 1)) (u : ℝ),
    pos r u ∈ K → |fixedRowLogTail P r u + arcticRate P (pos r u)| < ε
  by_contra h
  have hBad := not_eventually.mp h
  have hFreq : ∃ᶠ n : ℕ in atTop, ∃ (r : Fin (n + 1)) (u : ℝ),
      pos r u ∈ K ∧ ε ≤ |fixedRowLogTail P r u + arcticRate P (pos r u)| := by
    apply hBad.mono
    intro n hn
    push_neg at hn
    exact hn
  obtain ⟨m, hm, hHit⟩ := extraction_of_frequently_atTop hFreq
  choose r u hIn hErr using hHit
  obtain ⟨z, hz, j, hj, hZ⟩ := hK.tendsto_subseq hIn
  let N := m ∘ j
  have hN : StrictMono N := hm.comp hj
  have hDom := hD hz
  have hy : z.2 ∈ Icc 0 1 := ⟨hDom.1.1.le, hDom.1.2.le.trans
    (sub_le_self _ (lowerEndpointAbscissa_pos_lt_one P).1.le)⟩
  let rn (n : ℕ) : ℕ := Function.extend N (fun i => (r (j i)).val)
    (fun n => (rowApprox z.2 hy n).val) n
  let un (n : ℕ) : ℝ := Function.extend N (fun i => u (j i)) (fun n => z.1 * (n + 1 : ℝ)) n
  have hRN (i : ℕ) : rn (N i) = (r (j i)).val := hN.injective.extend_apply _ _ _
  have hUN (i : ℕ) : un (N i) = u (j i) := hN.injective.extend_apply _ _ _
  have hRL (n : ℕ) (hn : ¬∃ i, N i = n) : rn n = (rowApprox z.2 hy n).val :=
    Function.extend_apply' _ _ _ hn
  have hUL (n : ℕ) (hn : ¬∃ i, N i = n) : un n = z.1 * (n + 1 : ℝ) :=
    Function.extend_apply' _ _ _ hn
  have hRbound (n : ℕ) : rn n < n + 1 := by
    by_cases hn : ∃ i, N i = n
    · obtain ⟨i, rfl⟩ := hn
      rw [hRN]
      exact (r (j i)).isLt
    · rw [hRL n hn]
      exact (rowApprox z.2 hy n).isLt
  let R (n : ℕ) : Fin (n + 1) := ⟨rn n, hRbound n⟩
  have hR (i : ℕ) : R (N i) = r (j i) := Fin.ext (hRN i)
  let W (n : ℕ) : ℝ × ℝ := (z.1, (((rowApprox z.2 hy n).val : ℝ) + 1) / (n + 1 : ℝ))
  have hW : Tendsto W atTop (𝓝 z) := tendsto_const_nhds.prodMk_nhds (tendsto_rowApprox hy)
  have hSeq : Tendsto (fun n => pos (R n) (un n)) atTop (𝓝 z) := by
    apply Metric.tendsto_atTop.mpr
    intro δ hδ
    obtain ⟨a, ha⟩ := Metric.tendsto_atTop.mp hZ δ hδ
    obtain ⟨b, hb⟩ := Metric.tendsto_atTop.mp hW δ hδ
    refine ⟨max (N a) b, fun n hn => ?_⟩
    by_cases he : ∃ i, N i = n
    · obtain ⟨i, rfl⟩ := he
      rw [hR, hUN]
      exact ha i (hN.le_iff_le.mp ((le_max_left _ _).trans hn))
    · have heq : pos (R n) (un n) = W n := by
        change (un n / (n + 1 : ℝ), ((rn n : ℝ) + 1) / (n + 1 : ℝ)) = W n
        rw [hRL n he, hUL n he, mul_div_cancel_right₀ _ (by positivity : (n + 1 : ℝ) ≠ 0)]
      rw [heq]
      exact hb n ((le_max_right _ _).trans hn)
  have hxT : Tendsto (fun n => un n / (n + 1 : ℝ)) atTop (𝓝 z.1) :=
    hSeq.fst_nhds
  have hyT : Tendsto (fun n => (((R n).val : ℝ) + 1) / (n + 1 : ℝ)) atTop (𝓝 z.2) :=
    hSeq.snd_nhds
  have hTail := tendsto_fixedRowLogTail_arcticRate P hDom R un hxT hyT
  have hRate := (analyticAt_arcticRate P hDom).continuousAt.tendsto.comp hSeq
  have hSum := (hTail.add hRate).comp hN.tendsto_atTop
  rw [neg_add_cancel] at hSum
  obtain ⟨i, hi⟩ := Metric.tendsto_atTop.mp hSum ε hε
  have hSmall := hi i le_rfl
  change dist (fixedRowLogTail P (R (N i)) (un (N i)) + arcticRate P (pos (R (N i)) (un (N i)))) 0 < ε at hSmall
  rw [hR, hUN, Real.dist_eq, sub_zero] at hSmall
  exact (not_lt_of_ge (hErr (j i))) hSmall

end

end SixVertexJams.Probe

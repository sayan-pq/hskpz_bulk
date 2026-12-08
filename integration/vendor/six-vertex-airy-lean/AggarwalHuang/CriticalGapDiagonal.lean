import AggarwalHuang.GapReduction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Find

/-!
# Diagonalizing the fixed-parameter exterior estimates

The proof of Theorem 2.9 uses Lemma 3.21 at a slowly decreasing sequence
of parameters. This file supplies the diagonal choice, including the
lower bound required by Assumption 3.18.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams SixVertexJams.LineEnsemble
open scoped ENNReal Topology

/-- Choose stages slowly enough that the fixed-parameter predicates and
the lower bound have both become valid. -/
theorem exists_antitone_diagonal {Good : ℕ → ℝ → Prop} {d floor : ℕ → ℝ}
    (hd : Antitone d) (hd₀ : ∀ j, 0 < d j) (hdlim : Tendsto d atTop (𝓝 0))
    (hfloor : Tendsto floor atTop (𝓝 0)) {n₀ : ℕ}
    (hfirst : ∀ n ≥ n₀, floor n ≤ d 0)
    (hGood : ∀ j, ∀ᶠ n in atTop, Good n (d j)) :
    ∃ δ : ℕ → ℝ, Antitone δ ∧ (∀ n, 0 < δ n ∧ δ n ≤ d 0) ∧
      Tendsto δ atTop (𝓝 0) ∧ (∀ n ≥ n₀, floor n ≤ δ n) ∧
      ∀ᶠ n in atTop, Good n (δ n) := by
  classical
  have hCut (j : ℕ) : ∃ N : ℕ, ∀ n ≥ N, Good n (d j) ∧ floor n ≤ d j :=
    eventually_atTop.mp ((hGood j).and
      (((tendsto_order.mp hfloor).2 _ (hd₀ j)).mono fun _ h => h.le))
  choose N hN using hCut
  let cutoff (j : ℕ) := max j (N j)
  let stage (n : ℕ) := Nat.findGreatest (fun j => cutoff j ≤ n) n
  have hStageMono : Monotone stage := by
    intro m n hmn
    exact Nat.findGreatest_mono (fun _ hj => hj.trans hmn) hmn
  have hStageLim : Tendsto stage atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro j
    refine ⟨cutoff j, fun n hn => Nat.le_findGreatest ((le_max_left _ _).trans hn) hn⟩
  have hStageValid {n : ℕ} (h : cutoff 0 ≤ n) : cutoff (stage n) ≤ n :=
    Nat.findGreatest_spec (P := fun j => cutoff j ≤ n) (Nat.zero_le n) h
  refine ⟨d ∘ stage, hd.comp_monotone hStageMono, fun n => ⟨hd₀ _, hd (Nat.zero_le _)⟩,
    hdlim.comp hStageLim, ?_, ?_⟩
  · intro n hn
    by_cases h : stage n = 0
    · simpa [Function.comp_apply, h] using hfirst n hn
    · have hvalid : cutoff (stage n) ≤ n :=
        ((Nat.findGreatest_eq_iff (P := fun j => cutoff j ≤ n)).mp rfl).2.1 h
      exact (hN (stage n) n ((le_max_right _ _).trans hvalid)).2
  · filter_upwards [eventually_ge_atTop (cutoff 0)] with n hn
    exact (hN (stage n) n ((le_max_right _ _).trans (hStageValid hn))).1

/-- The number of active paths in a block of type `Block m` is `m+1`. -/
def criticalCount (m : ℕ) : ℝ := (m : ℝ) + 1

private theorem tendsto_criticalCount : Tendsto criticalCount atTop atTop := by
  simpa [criticalCount, Nat.cast_add, Function.comp_def, Nat.cast_one] using!
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))

/-- The decreasing parameters in Section 3.5 can be chosen in `(0, 1/4)`
and with the stated lower bound for every path count greater than `2^20`. -/
theorem exists_criticalGap_parameters {Good : ℕ → ℝ → Prop}
    (hGood : ∀ δ ∈ Ioo (0 : ℝ) (1 / 4), ∀ᶠ m in atTop, Good m δ) :
    ∃ δ : ℕ → ℝ, Antitone δ ∧ (∀ m, δ m ∈ Ioo (0 : ℝ) (1 / 4)) ∧
      Tendsto δ atTop (𝓝 0) ∧
      (∀ m ≥ 2 ^ (20 : ℕ), criticalCount m ^ (-(1 / 10 : ℝ)) ≤ δ m) ∧
      ∀ᶠ m in atTop, Good m (δ m) := by
  let c : ℝ := criticalCount (2 ^ (20 : ℕ)) ^ (-(1 / 10 : ℝ))
  have hcPos : 0 < c := Real.rpow_pos_of_pos (by unfold criticalCount; positivity) _
  have hcLt : c < 1 / 4 := by
    have hBase : (4 : ℝ) ^ (10 : ℝ) < criticalCount (2 ^ (20 : ℕ)) := by
      change (4 : ℝ) ^ ((10 : ℕ) : ℝ) < criticalCount (2 ^ (20 : ℕ))
      rw [Real.rpow_natCast]
      norm_num [criticalCount]
    have h := Real.rpow_lt_rpow_of_neg (by positivity : 0 < (4 : ℝ) ^ (10 : ℝ))
      hBase (by norm_num : -(1 / 10 : ℝ) < 0)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)] at h
    convert h using 1
    norm_num
  let d (j : ℕ) := c / criticalCount j
  have hd₀ (j : ℕ) : 0 < d j := div_pos hcPos (by unfold criticalCount; positivity)
  have hmono : Monotone criticalCount := by
    intro i j hij
    exact add_le_add_left (show (i : ℝ) ≤ j by exact_mod_cast hij) 1
  have hdAnti : Antitone d := by
    intro i j hij
    exact div_le_div_of_nonneg_left hcPos.le (by unfold criticalCount; positivity) (hmono hij)
  have hdTop : ∀ j, d j ∈ Ioo (0 : ℝ) (1 / 4) := by
    intro j
    refine ⟨hd₀ j, (hdAnti (Nat.zero_le j)).trans_lt ?_⟩
    simpa [d, criticalCount] using hcLt
  have hdLim : Tendsto d atTop (𝓝 0) := by
    simpa [d, div_eq_mul_inv] using tendsto_criticalCount.inv_tendsto_atTop.const_mul c
  have hfLim : Tendsto (fun m => criticalCount m ^ (-(1 / 10 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_criticalCount
  have hInit : ∀ m : ℕ, 2 ^ (20 : ℕ) ≤ m →
      criticalCount m ^ (-(1 / 10 : ℝ)) ≤ d 0 := by
    intro m hm
    simpa [d, criticalCount, c] using Real.rpow_le_rpow_of_nonpos
      (show 0 < criticalCount (2 ^ (20 : ℕ)) by unfold criticalCount; positivity)
      (hmono hm) (show -(1 / 10 : ℝ) ≤ 0 by norm_num)
  obtain ⟨δ, hδA, hδB, hδL, hδF, hδG⟩ :=
    exists_antitone_diagonal hdAnti hd₀ hdLim hfLim hInit (fun j => hGood _ (hdTop j))
  exact ⟨δ, hδA, fun m => ⟨(hδB m).1, (hδB m).2.trans_lt (hdTop 0).2⟩, hδL, hδF, hδG⟩

/-- Convergence along every sequence of permitted exterior data gives
uniform eventual inclusion in each neighborhood of the limit. -/
theorem eventually_uniform_of_tendsto_for_sequences {Ω β : Type*} [Nonempty Ω]
    [TopologicalSpace β] {E : ℕ → Set Ω} {q : ℕ → Ω → β} {b : β}
    (hE : ∀ᶠ n in atTop, (E n).Nonempty)
    (hSeq : ∀ L : ℕ → Ω, (∀ᶠ n in atTop, L n ∈ E n) →
      Tendsto (fun n => q n (L n)) atTop (𝓝 b))
    {U : Set β} (hU : U ∈ 𝓝 b) :
    ∀ᶠ n in atTop, ∀ L ∈ E n, q n L ∈ U := by
  classical
  let select (n : ℕ) : Ω :=
    if hn : ∃ L ∈ E n, q n L ∉ U then hn.choose
    else if hn : (E n).Nonempty then hn.choose else Classical.choice inferInstance
  have hSelect : ∀ᶠ n in atTop, select n ∈ E n := hE.mono fun n hn => by
    unfold select
    split
    · rename_i hBad
      exact hBad.choose_spec.1
    · exact hn.choose_spec
  refine ((hSeq select hSelect).eventually hU).mono fun n hn L hL => ?_
  by_contra hOff
  have hBad : ∃ L' ∈ E n, q n L' ∉ U := ⟨L, hL, hOff⟩
  exact hBad.choose_spec.2 (by simpa only [select, dif_pos hBad] using! hn)

/-- The averaged Gibbs probabilities converge when every deterministic
sequence of exteriors in the good events has the same limit. -/
theorem tendsto_normalized_lintegral_of_tendsto_for_sequences {Ω : Type*} [Nonempty Ω]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (hProb : Tendsto (fun n => μ (E n)) atTop (𝓝 1))
    {q : ℕ → Ω → ℝ≥0∞} {b : ℝ≥0∞}
    (hSeq : ∀ L : ℕ → Ω, (∀ᶠ n in atTop, L n ∈ E n) →
      Tendsto (fun n => q n (L n)) atTop (𝓝 b)) :
    Tendsto (fun n => (μ (E n))⁻¹ * ∫⁻ L in E n, q n L ∂μ) atTop (𝓝 b) := by
  have hPos : ∀ᶠ n in atTop, 0 < μ (E n) := (tendsto_order.mp hProb).1 0 (by simp)
  have hNonempty : ∀ᶠ n in atTop, (E n).Nonempty := hPos.mono fun n hn => by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hn
    exact lt_irrefl _ hn
  have hCancel {n : ℕ} (hn : 0 < μ (E n)) (c : ℝ≥0∞) :
      (μ (E n))⁻¹ * (c * μ (E n)) = c := by
    rw [mul_left_comm, ENNReal.inv_mul_cancel hn.ne' (measure_ne_top μ _), mul_one]
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨c, hac, hcb⟩ := exists_between ha
    have hu := eventually_uniform_of_tendsto_for_sequences hNonempty hSeq (Ioi_mem_nhds hcb)
    filter_upwards [hu, hPos] with n hn hp
    have hAE : ∀ᵐ L ∂(μ.restrict (E n)), c ≤ q n L := by
      filter_upwards [ae_restrict_mem (hE n)] with L hL
      exact (hn L hL).le
    have hInt := lintegral_mono_ae hAE
    rw [lintegral_const, Measure.restrict_apply_univ] at hInt
    exact hac.trans_le ((hCancel hp c).symm.trans_le (mul_le_mul_right hInt _))
  · intro a ha
    obtain ⟨c, hbc, hca⟩ := exists_between ha
    have hu := eventually_uniform_of_tendsto_for_sequences hNonempty hSeq (Iio_mem_nhds hbc)
    filter_upwards [hu, hPos] with n hn hp
    have hAE : ∀ᵐ L ∂(μ.restrict (E n)), q n L ≤ c := by
      filter_upwards [ae_restrict_mem (hE n)] with L hL
      exact (hn L hL).le
    have hInt := lintegral_mono_ae hAE
    rw [lintegral_const, Measure.restrict_apply_univ] at hInt
    exact ((mul_le_mul_right hInt _).trans_eq (hCancel hp c)).trans_lt hca

end AggarwalHuang

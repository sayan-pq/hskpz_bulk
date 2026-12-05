module

public import HalfSpaceKPZ.Polymer.BrownianMelonSweepChargeComparison
public import HalfSpaceKPZ.Polymer.BrownianMelonBulkDiameterTail
import HalfSpaceKPZ.Polymer.BrownianMelonSweepRecordObstruction
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Quantitative reduction of global sweep success to raw retention -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The raw retained-start cost deficit for the active suffix. -/
@[expose] def brownianMelonDriverRawRetentionDeficit (k p : ℕ) (u T : ℝ)
    (w : ℕ → C(ℝ≥0,ℝ)) : ℝ :=
  let f := brownianMelonDriverLines w
  lineEnsembleLastPassage f (k-p) p 0 T-
    ((w k u.toNNReal-w k 0)+lineEnsembleLastPassage f (k-p) p u T)

/-- The bottom block of a sweep contributes at most this raw suffix
increment over the starting line. -/
@[expose] def brownianMelonDriverBottomSweepFrontier (k q : ℕ) (T : ℝ)
    (w : ℕ → C(ℝ≥0,ℝ)) : ℝ :=
  let f := brownianMelonDriverLines w
  lineEnsembleLastPassage f (k-q) q 0 T-lineEnsembleLastPassage f k 0 0 T

/-- A single deterministic cutoff across the entire sweep pays a raw
retention deficit via the bottom frontier and the frozen terminal charges.
The errors are uniform in the number of retained sweep steps. -/
theorem exists_measure_brownianMelonSweepGapChain_le_retention :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ {q k p : ℕ}, 0 < q → p ≤ k → q ≤ p →
      ∀ {s t : ℝ≥0}, 0 < s → s < t → ∀ {u a : ℝ}, 0 ≤ u → 0 < a →
      brownianMelonDriverLaw {w | ∃ X : ℕ → ℝ, Monotone X ∧ u ≤ X 0 ∧
          X p ≤ (s:ℝ) ∧ brownianMelonSweepGapEvidence k p (t:ℝ) X w} ≤
        brownianMelonDriverLaw {w | brownianMelonDriverRawRetentionDeficit k p u (t:ℝ) w ≤ a}+
        brownianMelonDriverLaw {w | a/2 ≤ brownianMelonDriverBottomSweepFrontier k q (t:ℝ) w}+
        ENNReal.ofReal (C*exp (-(q:ℝ)))+ENNReal.ofReal (K*(t:ℝ)/(a*√((t:ℝ)-(s:ℝ)))) := by
  obtain ⟨L₀,C,hL₀,hC,hDiam⟩ := exists_measure_brownianMelonDriver_diameter_far_le
  let L := max 1 L₀
  have hL : 1 ≤ L := le_max_left _ _
  obtain ⟨K,hK,hCharges⟩ := exists_lintegral_sum_brownianMelonDriverCappedFrozenSuffixCharge_le hL
  let R := exp (-1:ℝ)
  have hR : 0 ≤ R := exp_nonneg _
  have hR₁ : R < 1 := exp_lt_one_iff.mpr (by norm_num)
  refine ⟨C/(1-R),2*K,by positivity [sub_pos.mpr hR₁],by positivity,?_⟩
  intro q k p hq hp hqp s t hs hst u a hu ha
  let Ω := ℕ → C(ℝ≥0,ℝ)
  let μ := brownianMelonDriverLaw
  let A : Set Ω := {w | brownianMelonDriverRawRetentionDeficit k p u (t:ℝ) w ≤ a}
  let B : Set Ω := {w | a/2 ≤ brownianMelonDriverBottomSweepFrontier k q (t:ℝ) w}
  let D (j : ℕ) := L*√(((j:ℝ)+2)*(t:ℝ))
  let Z (j : ℕ) (w : Ω) (i : ℕ) := w ((k-(j+1))+i)
  let E (j : ℕ) : Set Ω := {w | D j < brownianMelonDriverTerminalDiameter j t w}
  let F : Set Ω := ⋃ i : Fin (p-q), (Z (q+i.val)) ⁻¹' E (q+i.val)
  let H (w : Ω) := ∑ j ∈ Finset.range p, brownianMelonDriverCappedFrozenSuffixCharge k (j+1) s t L w
  let G : Set Ω := {w | ENNReal.ofReal (a/2) ≤ H w}
  have mH : Measurable H := Finset.measurable_sum _ fun j _ ↦
    measurable_brownianMelonDriverCappedFrozenSuffixCharge k (j+1) hst.le L
  have hT : 0 < t := hs.trans hst
  have hΔ : 0 < (t:ℝ)-(s:ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)
  have hF : μ F ≤ ENNReal.ofReal ((C/(1-R))*exp (-(q:ℝ))) := by
    have hOne (i : Fin (p-q)) : μ (Z (q+i.val) ⁻¹' E (q+i.val)) ≤
        ENNReal.ofReal ((C*exp (-(q:ℝ)))*R^i.val) := by
      let j := q+i.val
      have mE : MeasurableSet (E j) := by
        have mD : Measurable (brownianMelonDriverTerminalDiameter j t) :=
          ((measurable_pi_apply (Fin.last (j+1))).comp (measurable_brownianMelonDriverTimeRow (j+1) t)).sub
            ((measurable_pi_apply (0 : Fin (j+2))).comp (measurable_brownianMelonDriverTimeRow (j+1) t))
        exact measurableSet_lt measurable_const mD
      have hZ : MeasurePreserving (Z j) μ μ :=
        ⟨Measurable.of_eval fun i ↦ measurable_pi_apply ((k-(j+1))+i),
          map_brownianMelonDriverLaw_shiftRank _⟩
      rw [hZ.measure_preimage mE.nullMeasurableSet]
      have h := hDiam (j+1) hT
      rw [Nat.cast_add,Nat.cast_one,show (j:ℝ)+1+1 = (j:ℝ)+2 by ring] at h
      change μ {w | L₀*√(((j:ℝ)+2)*(t:ℝ)) < brownianMelonDriverTerminalDiameter j t w} ≤
        ENNReal.ofReal (C*exp (-((j:ℝ)+2))) at h
      refine ((measure_mono (t := _ ) ?_).trans h).trans ?_
      · intro w hw
        exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _)).trans_lt hw
      · apply ENNReal.ofReal_le_ofReal
        rw [← exp_natCast_mul, mul_assoc,← exp_add]
        apply mul_le_mul_of_nonneg_left _ hC.le
        apply exp_le_exp.mpr
        unfold j
        rw [Nat.cast_add]
        linarith
    calc
      _ ≤ ∑ i : Fin (p-q), μ (Z (q+i.val) ⁻¹' E (q+i.val)) := measure_iUnion_fintype_le μ _
      _ ≤ ∑ i : Fin (p-q), ENNReal.ofReal ((C*exp (-(q:ℝ)))*R^i.val) := Finset.sum_le_sum fun i _ ↦ hOne i
      _ = ENNReal.ofReal ((C*exp (-(q:ℝ)))*∑ i ∈ Finset.range (p-q), R^i) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity),← Finset.mul_sum,
          Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ R^j)]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hGeo := (summable_geometric_of_lt_one hR hR₁).sum_le_tsum (Finset.range (p-q))
          (fun i _ ↦ pow_nonneg hR i)
        rw [tsum_geometric_of_lt_one hR hR₁] at hGeo
        calc
          _ ≤ (C*exp (-(q:ℝ)))*(1-R)⁻¹ := mul_le_mul_of_nonneg_left hGeo (by positivity)
          _ = _ := by ring
  have hG : μ G ≤ ENNReal.ofReal (2*K*(t:ℝ)/(a*√((t:ℝ)-(s:ℝ)))) := by
    refine (meas_ge_le_lintegral_div mH.aemeasurable (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
      ENNReal.ofReal_ne_top).trans ?_
    refine (ENNReal.div_le_div (hCharges k p hs hst) le_rfl).trans_eq ?_
    rw [← ENNReal.ofReal_div_of_pos (by positivity : 0 < a/2)]
    congr 1
    ring
  have hSub : {w | ∃ X : ℕ → ℝ, Monotone X ∧ u ≤ X 0 ∧
      X p ≤ (s:ℝ) ∧ brownianMelonSweepGapEvidence k p (t:ℝ) X w} ⊆ ((A∪B)∪F)∪G := by
    rintro w ⟨X,hX,hStart,hEnd,hEvidence⟩
    by_contra hw
    simp only [mem_union,not_or] at hw
    have hc : ∀ j < p, q ≤ j → brownianMelonDriverTerminalDiameter j t (Z j w) ≤ D j := by
      intro j hj hqj
      by_contra! hj'
      let i : Fin (p-q) := ⟨j-q,by omega⟩
      apply hw.1.2
      apply mem_iUnion.mpr
      refine ⟨i,?_⟩
      have he : q+i.val = j := by change q+(j-q) = j; omega
      rw [he]
      exact hj'
    have hCompare := brownianMelonSweepGapEvidence_retentionDeficit_le_frontier_add_charges
      hp hqp hq hst.le L hu w X hX hStart hEnd hEvidence hc
    change brownianMelonDriverRawRetentionDeficit k p u t w ≤
      brownianMelonDriverBottomSweepFrontier k q t w+
        ∑ j ∈ Finset.range p, (brownianMelonDriverCappedFrozenSuffixCharge k (j+1) s t L w).toReal at hCompare
    have hwA : a < brownianMelonDriverRawRetentionDeficit k p u t w := lt_of_not_ge hw.1.1.1
    have hwB : brownianMelonDriverBottomSweepFrontier k q t w < a/2 := lt_of_not_ge hw.1.1.2
    have hA : a/2 ≤ ∑ j ∈ Finset.range p, (brownianMelonDriverCappedFrozenSuffixCharge k (j+1) s t L w).toReal :=
      by linarith only [hCompare,hwA,hwB]
    apply hw.2
    change ENNReal.ofReal (a/2) ≤ H w
    refine (ENNReal.ofReal_le_ofReal hA).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ ENNReal.toReal_nonneg)]
    exact Finset.sum_le_sum fun i _ ↦ ENNReal.ofReal_toReal_le
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans
    (add_le_add (((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) hF))) hG))

end HalfSpaceKPZ.Polymer

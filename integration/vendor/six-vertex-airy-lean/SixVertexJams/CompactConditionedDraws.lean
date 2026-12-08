import AHPortCompat
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Separation.Regular

/-!
# Compact support estimates for conditionally accepted continuous draws
-/

namespace SixVertexJams

open Set MeasureTheory
open scoped Topology ENNReal

noncomputable section

/-- A family of draws constructed continuously from one noise law and
conditioned on an open event with positive continuous acceptance probability
admits common high-probability compact subsets of that event. -/
theorem exists_compact_conditionedDraws {P R X : Type*}
    [TopologicalSpace P] [LocallyCompactSpace P] [RegularSpace P]
    [MetricSpace R] [CompleteSpace R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure R) [IsProbabilityMeasure ν] (F : P × R → X) (hF : Continuous F)
    {A : Set X} (hA : IsOpen A) {K : Set P} (hK : IsCompact K)
    (Z : P → ℝ≥0∞) (hZ : Continuous Z)
    (hMass : ∀ p ∈ K, Z p = (ν.map (fun r => F (p, r))) A)
    (hPos : ∀ p ∈ K, 0 < Z p) {ε : ℝ≥0∞} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ C, IsCompact C ∧ C ⊆ A ∧ ∀ p ∈ K,
      ((Z p)⁻¹ • (ν.map (fun r => F (p, r))).restrict A) Cᶜ ≤ ε := by
  classical
  have hSec (p : P) : Continuous (fun r => F (p, r)) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hTop (p : P) (hp : p ∈ K) : Z p ≠ ∞ := by
    rw [hMass p hp]
    exact measure_ne_top _ _
  have hlocal (p : K) : ∃ (U : Set P) (L : Set R), IsOpen U ∧ p.val ∈ U ∧
      IsCompact (closure U) ∧ IsCompact L ∧
      closure U ×ˢ L ⊆ F ⁻¹' A ∧ ∀ q ∈ U, (1 - ε) * Z q ≤ ν L := by
    let W := (fun r => F (p.val, r)) ⁻¹' A
    have hW : IsOpen W := hA.preimage (hSec p.val)
    have hμW : ν W = Z p.val := by
      rw [hMass p.val p.property, Measure.map_apply (hSec p.val).measurable hA.measurableSet]
    have hT : (1 - ε) * Z p.val < ν W := by
      rw [hμW]
      simpa only [one_mul] using ENNReal.mul_lt_mul_left (hPos _ p.property).ne' (hTop _ p.property)
        (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hε.ne')
    obtain ⟨L, hLW, hLc, hLmass⟩ :=
      hW.measurableSet.exists_lt_isCompact_of_ne_top (measure_ne_top ν W) hT
    have hIncl : ({p.val} : Set P) ×ˢ L ⊆ F ⁻¹' A := by
      intro z hz
      have hfst : z.1 = p.val := mem_singleton_iff.mp hz.1
      have hsnd : z.2 ∈ W := hLW hz.2
      change F (p.val, z.2) ∈ A at hsnd
      change F z ∈ A
      obtain ⟨x,y⟩ := z
      dsimp only at hfst hsnd
      subst x
      exact hsnd
    obtain ⟨U, V, hU, hV, hpU, hLV, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton hLc (hA.preimage hF) hIncl
    let B : Set P := {q | (1 - ε) * Z q < ν L}
    have hB : IsOpen B := isOpen_lt (by
      apply continuous_iff_continuousAt.mpr
      intro q
      exact ENNReal.Tendsto.const_mul (hZ.tendsto q)
        (Or.inr (ENNReal.sub_ne_top ENNReal.one_ne_top))) continuous_const
    have hUB : IsOpen (U ∩ B) := hU.inter hB
    have hP : ({p.val} : Set P) ⊆ U ∩ B := singleton_subset_iff.mpr ⟨
      hpU (mem_singleton _), hLmass⟩
    obtain ⟨N, hN, hpN, hNSub, hNc⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton hUB hP
    refine ⟨N, L, hN, hpN (mem_singleton _), hNc, hLc, ?_, ?_⟩
    · intro z hz
      exact hUV ⟨(hNSub hz.1).1, hLV hz.2⟩
    · intro q hq
      exact (show (1 - ε) * Z q < ν L from (hNSub (subset_closure hq)).2).le
  choose U L hU hpU hUc hL hUL hULmass using hlocal
  have hCover : K ⊆ ⋃ p : K, U p := fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hpU _⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU hCover
  let C := ⋃ p ∈ s, F '' (closure (U p) ×ˢ L p)
  have hC : IsCompact C := by
    exact s.isCompact_biUnion fun p _ => ((hUc p).prod (hL p)).image hF
  have hCA : C ⊆ A := by
    intro y hy
    obtain ⟨p, _, z, hz, rfl⟩ := mem_iUnion₂.mp hy
    exact hUL p hz
  refine ⟨C, hC, hCA, ?_⟩
  intro p hp
  obtain ⟨q, hqs, hq⟩ := mem_iUnion₂.mp (hs hp)
  let ρ := ν.map (fun r => F (p, r))
  let Q := (Z p)⁻¹ • ρ.restrict A
  have hρ : Measurable (fun r => F (p, r)) := (hSec p).measurable
  haveI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hρ.aemeasurable
  haveI : IsProbabilityMeasure Q := ⟨by
    unfold Q
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, ← hMass p hp]
    exact ENNReal.inv_mul_cancel (hPos p hp).ne' (hTop p hp)⟩
  have hLC : L q ⊆ (fun r => F (p, r)) ⁻¹' C := by
    intro r hr
    exact mem_iUnion₂.mpr ⟨q, hqs, ⟨(p, r), ⟨subset_closure hq, hr⟩, rfl⟩⟩
  have hLower : 1 - ε ≤ Q C := by
    unfold Q
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hC.isClosed.measurableSet,
      inter_eq_left.mpr hCA]
    have hBound := hULmass q p hq
    calc
      1 - ε = (Z p)⁻¹ * ((1 - ε) * Z p) := by
        rw [mul_left_comm, ENNReal.inv_mul_cancel (hPos p hp).ne' (hTop p hp), mul_one]
      _ ≤ (Z p)⁻¹ * ν (L q) := mul_le_mul_right hBound _
      _ ≤ (Z p)⁻¹ * ρ C := by
        apply mul_le_mul_right
        unfold ρ
        rw [Measure.map_apply hρ hC.isClosed.measurableSet]
        exact measure_mono hLC
  exact (prob_compl_le_one_sub_of_le_prob hLower hC.isClosed.measurableSet).trans_eq
    (ENNReal.sub_sub_cancel ENNReal.one_ne_top hε₁)

end

end SixVertexJams

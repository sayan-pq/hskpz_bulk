module

public import HalfSpaceKPZ.Polymer.HalfSpaceGibbsLineProfile
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Reduction of joint line tightness to a positive two-path partition -/

public section

open MeasureTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private noncomputable def clippedLog (δ : ℝ) (hδ : 0 < δ) : C(ℝ,ℝ) :=
  ⟨fun z ↦ log (max δ z), (continuous_const.max continuous_id).log (fun z ↦ (hδ.trans_le (le_max_left δ z)).ne')⟩

/-- Given tight top profiles, a tight positive rank-two partition with
a compact-window lower tail yields joint tightness of both log lines. -/
theorem isTightMeasureSet_pair_of_positiveProduct {I E Ω : Type*} [TopologicalSpace E] [LocallyCompactSpace E]
    [MeasurableSpace Ω] [SecondCountableTopology C(E,ℝ)] [MeasurableSpace C(E,ℝ)] [BorelSpace C(E,ℝ)]
    (μ : I → Measure Ω) (U V P : I → Ω → C(E,ℝ))
    (mU : ∀ i, Measurable (U i)) (mV : ∀ i, Measurable (V i)) (mP : ∀ i, Measurable (P i))
    (hP : ∀ i ω x, P i ω x = exp (U i ω x+V i ω x))
    (hTop : IsTightMeasureSet (range fun i ↦ (μ i).map (U i)))
    (hProd : IsTightMeasureSet (range fun i ↦ (μ i).map (P i)))
    (hLow : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ i,
      μ i {ω | ∃ x, P i ω x < δ} ≤ ε) :
    IsTightMeasureSet (range fun i ↦ (μ i).map (fun ω ↦ (U i ω,V i ω))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hTop hProd ⊢
  intro ε hε
  have h₂ : 0 < ε/2 := ENNReal.div_pos hε.ne' (by simp)
  have h₄ : 0 < (ε/2)/2 := ENNReal.div_pos h₂.ne' (by simp)
  obtain ⟨A,hA,hMassA⟩ := hTop (ε/2) h₂
  obtain ⟨B,hB,hMassB⟩ := hProd ((ε/2)/2) h₄
  obtain ⟨δ,hδ,hMassC⟩ := hLow ((ε/2)/2) h₄
  let F (p : C(E,ℝ) × C(E,ℝ)) := (p.1,(clippedLog δ hδ).comp p.2-p.1)
  have cF : Continuous F := continuous_fst.prodMk
    (((ContinuousMap.continuous_postcomp (clippedLog δ hδ)).comp continuous_snd).sub continuous_fst)
  let C := F '' (A ×ˢ B)
  have hC : IsCompact C := (hA.prod hB).image cF
  refine ⟨C,hC,?_⟩
  rintro _ ⟨i,rfl⟩
  rw [Measure.map_apply ((mU i).prodMk (mV i)) hC.isClosed.measurableSet.compl]
  have hNotIn : (fun ω ↦ (U i ω,V i ω)) ⁻¹' Cᶜ ⊆
      (U i ⁻¹' Aᶜ) ∪ ((P i ⁻¹' Bᶜ) ∪ {ω | ∃ x, P i ω x < δ}) := by
    intro ω hω
    by_contra hBad
    have hU : U i ω ∈ A := by
      by_contra hn
      exact hBad (Or.inl hn)
    have hB' : P i ω ∈ B := by
      by_contra hn
      exact hBad (Or.inr (Or.inl hn))
    have hPositive (x : E) : δ ≤ P i ω x := by
      by_contra hn
      exact hBad (Or.inr (Or.inr ⟨x,lt_of_not_ge hn⟩))
    apply hω
    refine ⟨(U i ω,P i ω),⟨hU,hB'⟩,Prod.ext rfl ?_⟩
    ext x
    change log (max δ (P i ω x))-U i ω x = V i ω x
    rw [max_eq_right (hPositive x),hP,log_exp]
    ring
  have hMU : μ i (U i ⁻¹' Aᶜ) ≤ ε/2 := by
    rw [← Measure.map_apply (mU i) hA.isClosed.measurableSet.compl]
    exact hMassA _ (mem_range_self i)
  have hMP : μ i (P i ⁻¹' Bᶜ) ≤ (ε/2)/2 := by
    rw [← Measure.map_apply (mP i) hB.isClosed.measurableSet.compl]
    exact hMassB _ (mem_range_self i)
  refine (measure_mono hNotIn).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hMU ((measure_union_le _ _).trans (add_le_add hMP (hMassC i)))).trans ?_
  rw [ENNReal.add_halves,ENNReal.add_halves]

/-- The positive rank-two profile, obtained by exponentiating the sum
of the two interpolated logs. Its grid values are the normalized Greene
partitions. -/
@[expose] noncomputable def halfSpaceIntermediateRankTwoProfile (N : ℕ) (α t : ℝ)
    (ω : Environment) : C(ℝ,ℝ) :=
  (⟨exp,continuous_exp⟩ : C(ℝ,ℝ)).comp
    (halfSpaceIntermediateLineProfile N α t 0 ω+halfSpaceIntermediateLineProfile N α t 1 ω)

theorem measurable_halfSpaceIntermediateRankTwoProfile (N : ℕ) (α t : ℝ) :
    Measurable (halfSpaceIntermediateRankTwoProfile N α t) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  exact (((ContinuousMap.measurable_eval x).comp (measurable_halfSpaceIntermediateLineProfile N α t 0)).add
    ((ContinuousMap.measurable_eval x).comp (measurable_halfSpaceIntermediateLineProfile N α t 1))).exp

/-- The remaining positive rank-two input for compact-window path
tightness. It requires both a modulus estimate in distribution for the
normalized Greene partition and a lower tail for its minimum on the window. -/
@[expose] def HalfSpaceRankTwoCompactTightness : Prop :=
  ∀ (α t a b : ℝ), 1 ≤ t → 0 ≤ a → a ≤ b →
    let μ (N : ℕ) := environmentLaw (latticeTheta N)
    let P (N : ℕ) (ω : Environment) := (halfSpaceIntermediateRankTwoProfile N α t ω).restrict (Icc a b)
    IsTightMeasureSet (range fun N ↦ (μ N).map (P N)) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ N, μ N {ω | ∃ x, P N ω x < δ} ≤ ε

/-- The actual two-curve law is tight on each compact interval once the
normalized rank-two observable and the top curve obey their tightness inputs. -/
theorem isTightMeasureSet_halfSpaceIntermediatePair_of_rankTwo (hTwo : HalfSpaceRankTwoCompactTightness)
    {α t a b : ℝ} (ht : 1 ≤ t) (ha : 0 ≤ a) (hab : a ≤ b)
    (hTop : IsTightMeasureSet (range fun N : ℕ ↦ (environmentLaw (latticeTheta N)).map
      (fun ω ↦ (halfSpaceIntermediateLineProfile N α t 0 ω).restrict (Icc a b)))) :
    IsTightMeasureSet (range fun N : ℕ ↦ (environmentLaw (latticeTheta N)).map (fun ω ↦
      ((halfSpaceIntermediateLineProfile N α t 0 ω).restrict (Icc a b),
        (halfSpaceIntermediateLineProfile N α t 1 ω).restrict (Icc a b)))) := by
  obtain ⟨hProd,hLow⟩ := hTwo α t a b ht ha hab
  exact isTightMeasureSet_pair_of_positiveProduct _ _ _ _
    (fun N ↦ (ContinuousMap.continuous_restrict _).measurable.comp (measurable_halfSpaceIntermediateLineProfile N α t 0))
    (fun N ↦ (ContinuousMap.continuous_restrict _).measurable.comp (measurable_halfSpaceIntermediateLineProfile N α t 1))
    (fun N ↦ (ContinuousMap.continuous_restrict _).measurable.comp (measurable_halfSpaceIntermediateRankTwoProfile N α t))
    (fun _ _ _ ↦ rfl) hTop hProd hLow

end HalfSpaceKPZ.Polymer

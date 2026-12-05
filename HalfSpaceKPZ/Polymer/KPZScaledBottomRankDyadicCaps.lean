module

public import HalfSpaceKPZ.Polymer.KPZScaledTentForceMoment
public import HalfSpaceKPZ.Polymer.CompactOpenChartLawTightness

/-! # Controlling the dyadic caps and initial chord at any rank -/

noncomputable section
public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Pointwise tightness through the selected curve gives uniformly likely
macro caps for both adjacent forces and a uniformly bounded initial chord. -/
theorem exists_kpzScaledBottomRankDyadicCaps_chord_le
    (μ : ℕ → ProbabilityMeasure (ℕ → C(ℝ,ℝ))) (m : ℕ)
    (hPoint : ∀ (j : Fin (m+1+1)) (x : ℝ),
      IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map (fun p ↦ p j.val x)))
    (a : ℝ) (ε : ℝ≥0∞) (hε : 0 < ε)
    (v : (Fin (m+1) → ℝ) → ℝ) (w : (Fin (m+1+1) → ℝ) → ℝ)
    (hv : Continuous v) (hw : Continuous w) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n,
      (μ n).toMeasure (kpzScaledTentForceCap m (a-1) 4 M v ∩
        kpzScaledTentForceCap (m+1) (a-1) 4 M w)ᶜ ≤ ε ∧
      (μ n).toMeasure {p | M < dist (p (m+1) (a+1)) (p (m+1) a)} ≤ ε := by
  let I := Fin (m+1+1) × Fin 4
  let x : Fin 4 → ℝ := ![a-1,(a-1)+((4/2:ℝ≥0):ℝ),(a-1)+(4:ℝ),a]
  let F (p : ℕ → C(ℝ,ℝ)) (i : I) := p i.1.val (x i.2)
  let J (j : Fin 4) (z : I → ℝ) := max
    |v (fun i ↦ z (i.castSucc,j))| |w (fun i ↦ z (i,j))|
  let R (z : I → ℝ) := max (max (J 0 z) (max (J 1 z) (J 2 z)))
    (dist (z (Fin.last (m+1),1)) (z (Fin.last (m+1),3)))
  have cJ (j : Fin 4) : Continuous (J j) := by
    unfold J
    exact (hv.comp (continuous_pi fun i ↦ continuous_apply (i.castSucc,j))).abs.max
      (hw.comp (continuous_pi fun i ↦ continuous_apply (i,j))).abs
  have cR : Continuous R := ((cJ 0).max ((cJ 1).max (cJ 2))).max
    ((continuous_apply (Fin.last (m+1),1)).dist (continuous_apply (Fin.last (m+1),3)))
  have mF : Measurable F := Measurable.of_eval fun i ↦
    (continuous_eval_const _).measurable.comp (measurable_pi_apply _)
  have hF : IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map F) := by
    apply isTightMeasureSet_pi_of_coordinate
    intro i
    have e (n : ℕ) : ((μ n).toMeasure.map F).map (fun z ↦ z i) =
        (μ n).toMeasure.map (fun p ↦ p i.1.val (x i.2)) :=
      Measure.map_map (measurable_pi_apply i) mF
    simpa only [e] using hPoint i.1 (x i.2)
  have hR : IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map (R ∘ F)) := by
    have h := hF.map cR
    rw [← Set.range_comp'] at h
    have e (n : ℕ) : ((μ n).toMeasure.map F).map R = (μ n).toMeasure.map (R ∘ F) :=
      Measure.map_map cR.measurable mF
    simpa only [Function.comp_def,e] using h
  obtain ⟨K,hK,hTail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hR ε hε
  obtain ⟨B,hB⟩ := hK.bddAbove
  let M := max 0 B
  refine ⟨M,le_max_left _ _,fun n ↦ ?_⟩
  let C := kpzScaledTentForceCap m (a-1) 4 M v ∩ kpzScaledTentForceCap (m+1) (a-1) 4 M w
  let D : Set (ℕ → C(ℝ,ℝ)) := {p | M < dist (p (m+1) (a+1)) (p (m+1) a)}
  have hCap : Cᶜ ⊆ (R ∘ F) ⁻¹' Kᶜ := by
    intro p hp hh
    have hpR : R (F p) ≤ M := (hB (show R (F p) ∈ K from hh)).trans (le_max_right _ _)
    have p₀ : J 0 (F p) ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hpR)
    have p₁ : J 1 (F p) ≤ M :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hpR))
    have p₂ : J 2 (F p) ≤ M :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hpR))
    exact hp ⟨⟨(le_max_left _ _).trans p₀,(le_max_left _ _).trans p₁,(le_max_left _ _).trans p₂⟩,
      ⟨(le_max_right _ _).trans p₀,(le_max_right _ _).trans p₁,(le_max_right _ _).trans p₂⟩⟩
  have hChord : D ⊆ (R ∘ F) ⁻¹' Kᶜ := by
    intro p hp hh
    have hpR : R (F p) ≤ M := (hB (show R (F p) ∈ K from hh)).trans (le_max_right _ _)
    have h : dist (p (m+1) (x 1)) (p (m+1) (x 3)) ≤ M := (le_max_right _ _).trans hpR
    have h₁ : x 1 = a+1 := by
      change a-1+((4/2:ℝ≥0):ℝ) = _
      norm_num
      ring
    rw [h₁] at h
    exact (show M < dist (p (m+1) (a+1)) (p (m+1) a) from hp).not_ge h
  have hK' : (μ n).toMeasure ((R ∘ F) ⁻¹' Kᶜ) ≤ ε := by
    rw [← Measure.map_apply (cR.measurable.comp mF) hK.measurableSet.compl]
    exact hTail _ (mem_range_self n)
  exact ⟨(measure_mono hCap).trans hK',(measure_mono hChord).trans hK'⟩

/-- A single three-pin cap is tight using pointwise laws only through
the curve above the one whose upper tail is being studied. -/
theorem exists_kpzScaledTentForceCap_compl_le
    (μ : ℕ → ProbabilityMeasure (ℕ → C(ℝ,ℝ))) (m : ℕ)
    (hPoint : ∀ (j : Fin (m+1)) (x : ℝ),
      IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map (fun p ↦ p j.val x)))
    (a : ℝ) (T : ℝ≥0) (ε : ℝ≥0∞) (hε : 0 < ε)
    (v : (Fin (m+1) → ℝ) → ℝ) (hv : Continuous v) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, (μ n).toMeasure (kpzScaledTentForceCap m a T M v)ᶜ ≤ ε := by
  let I := Fin (m+1) × Fin 3
  let x : Fin 3 → ℝ := ![a,a+((T/2:ℝ≥0):ℝ),a+(T:ℝ)]
  let F (p : ℕ → C(ℝ,ℝ)) (i : I) := p i.1.val (x i.2)
  let J (j : Fin 3) (z : I → ℝ) := |v (fun i ↦ z (i,j))|
  let R (z : I → ℝ) := max (J 0 z) (max (J 1 z) (J 2 z))
  have cJ (j : Fin 3) : Continuous (J j) :=
    (hv.comp (continuous_pi fun i ↦ continuous_apply (i,j))).abs
  have cR : Continuous R := (cJ 0).max ((cJ 1).max (cJ 2))
  have mF : Measurable F := Measurable.of_eval fun i ↦
    (continuous_eval_const _).measurable.comp (measurable_pi_apply _)
  have hF : IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map F) := by
    apply isTightMeasureSet_pi_of_coordinate
    intro i
    have e (n : ℕ) : ((μ n).toMeasure.map F).map (fun z ↦ z i) =
        (μ n).toMeasure.map (fun p ↦ p i.1.val (x i.2)) :=
      Measure.map_map (measurable_pi_apply i) mF
    simpa only [e] using hPoint i.1 (x i.2)
  have hR : IsTightMeasureSet (range fun n ↦ (μ n).toMeasure.map (R ∘ F)) := by
    have h := hF.map cR
    rw [← Set.range_comp'] at h
    have e (n : ℕ) : ((μ n).toMeasure.map F).map R = (μ n).toMeasure.map (R ∘ F) :=
      Measure.map_map cR.measurable mF
    simpa only [Function.comp_def,e] using h
  obtain ⟨K,hK,hTail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hR ε hε
  obtain ⟨B,hB⟩ := hK.bddAbove
  let M := max 0 B
  refine ⟨M,le_max_left _ _,fun n ↦ ?_⟩
  have hCap : (kpzScaledTentForceCap m a T M v)ᶜ ⊆ (R ∘ F) ⁻¹' Kᶜ := by
    intro p hp hh
    have hpR : R (F p) ≤ M := (hB (show R (F p) ∈ K from hh)).trans (le_max_right _ _)
    exact hp ⟨(le_max_left _ _).trans hpR,
      (le_max_left _ _).trans ((le_max_right _ _).trans hpR),
      (le_max_right _ _).trans ((le_max_right _ _).trans hpR)⟩
  refine (measure_mono hCap).trans ?_
  rw [← Measure.map_apply (cR.measurable.comp mF) hK.measurableSet.compl]
  exact hTail _ (mem_range_self n)

end HalfSpaceKPZ.Polymer

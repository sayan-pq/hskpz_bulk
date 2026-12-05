module

public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Weak convergence determined by increasing finite prefixes -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ

/-- Weak convergence on a countable product is determined by its finite
initial marginals. Open sets are increasing unions of open cylinders that
depend on a single finite prefix. -/
theorem tendsto_probabilityMeasure_natProduct_of_prefix
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace (ℕ → E)] [∀ d : ℕ, OpensMeasurableSpace (Fin (d+1) → E)]
    [∀ d : ℕ, HasOuterApproxClosed (Fin (d+1) → E)]
    {μ : ProbabilityMeasure (ℕ → E)} {μs : ℕ → ProbabilityMeasure (ℕ → E)}
    (h : ∀ d, Tendsto (fun n ↦ (μs n).map (fun x (i : Fin (d+1)) ↦ x i.val))
      atTop (𝓝 (μ.map (fun x (i : Fin (d+1)) ↦ x i.val)))) :
    Tendsto μs atTop (𝓝 μ) := by
  classical
  apply tendsto_of_forall_isOpen_le_liminf'
  intro U hU
  let P (d : ℕ) (x : ℕ → E) (i : Fin (d+1)) := x i.val
  have mP (d : ℕ) : Measurable (P d) := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  let V (d : ℕ) : Set (Fin (d+1) → E) :=
    ⋃ W : {W : Set (Fin (d+1) → E) // IsOpen W ∧ (P d) ⁻¹' W ⊆ U}, (W : Set _)
  let A (d : ℕ) := (P d) ⁻¹' V d
  have hV (d : ℕ) : IsOpen (V d) := isOpen_iUnion fun W ↦ W.prop.1
  have hSub (d : ℕ) : A d ⊆ U := by
    intro x hx
    obtain ⟨W,hW⟩ := mem_iUnion.mp hx
    exact W.prop.2 hW
  have hMono : Monotone A := by
    intro d e hde x hx
    obtain ⟨W,hW⟩ := mem_iUnion.mp hx
    let Q (z : Fin (e+1) → E) (i : Fin (d+1)) := z (Fin.castLE (Nat.succ_le_succ hde) i)
    have cQ : Continuous Q := continuous_pi fun _ ↦ continuous_apply _
    have hP : (Q ∘ P e) = P d := rfl
    let W' : {W : Set (Fin (e+1) → E) // IsOpen W ∧ (P e) ⁻¹' W ⊆ U} :=
      ⟨Q ⁻¹' W, W.prop.1.preimage cQ, by simpa only [← preimage_comp, hP] using W.prop.2⟩
    exact mem_iUnion.mpr ⟨W', hW⟩
  have he : (⋃ d, A d) = U := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨d, hd⟩ := mem_iUnion.mp hx
      exact hSub d hd
    · obtain ⟨I,B,hB,hI⟩ := isOpen_pi_iff.mp hU x hx
      let d := I.sup id
      have hi (j : ℕ) (hj : j ∈ I) : j < d+1 :=
        Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
      let C (i : Fin (d+1)) := if i.val ∈ I then B i.val else univ
      let W := univ.pi C
      have hW : IsOpen W := by
        apply isOpen_set_pi (finite_univ : (univ : Set (Fin (d+1))).Finite)
        intro i _
        by_cases hI' : i.val ∈ I
        · simpa only [C, ite_eq_left hI'] using (hB i.val hI').1
        · simpa only [C, ite_eq_right hI'] using (isOpen_univ : IsOpen (univ : Set E))
      have hS : (P d) ⁻¹' W ⊆ U := by
        intro z hz
        apply hI
        intro j hj
        have hh := hz (⟨j, hi j hj⟩ : Fin (d+1)) (mem_univ _)
        simp only [C, P] at hh
        rwa [ite_eq_left (show j ∈ I from hj)] at hh
      have hMem : P d x ∈ W := by
        intro i _
        by_cases hI' : i.val ∈ I
        · simpa only [C, ite_eq_left hI', P] using (hB i.val hI').2
        · simp only [C, ite_eq_right hI', mem_univ]
      exact mem_iUnion.mpr ⟨d, mem_iUnion.mpr ⟨⟨W,hW,hS⟩, hMem⟩⟩
  rw [← he, hMono.measure_iUnion]
  refine iSup_le fun d ↦ ?_
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (h d) (hV d)
  have hMap (ν : ProbabilityMeasure (ℕ → E)) : ((ν.map (P d)).toMeasure) (V d) = ν.toMeasure (A d) := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (mP d) (hV d).measurableSet]
  change ((μ.map (P d)).toMeasure) (V d) ≤ atTop.liminf
    (fun n ↦ ((μs n).map (P d)).toMeasure (V d)) at hlim
  simp_rw [hMap] at hlim
  exact hlim.trans (liminf_le_liminf (Eventually.of_forall fun n ↦ measure_mono (subset_iUnion A d)))

end HalfSpaceKPZ

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# A finite Borel observation of a compact metric set
-/

namespace AggarwalHuang

open Set MeasureTheory Metric

noncomputable section

namespace FiniteObservation
scoped instance optionFinMeasurableSpace (n : ℕ) : MeasurableSpace (Option (Fin n)) := ⊤
scoped instance optionFinMeasurableSingletonClass (n : ℕ) :
    MeasurableSingletonClass (Option (Fin n)) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
end FiniteObservation

open scoped FiniteObservation

private theorem exists_finite_ball_observation {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {n : ℕ} (p : Fin n → X) {δ : ℝ} :
    ∃ f : X → Option (Fin n), Measurable f ∧
      (∀ x, (f x=none) ↔ ∀ i, x ∉ ball (p i) δ) ∧
      ∀ x i, f x=some i → x ∈ ball (p i) δ := by
  classical
  let A (x : X) := Finset.univ.filter (fun i : Fin n => x ∈ ball (p i) δ)
  let f (x : X) : Option (Fin n) := if h : (A x).Nonempty then some ((A x).min' h) else none
  have hMem (x : X) (i : Fin n) : i ∈ A x ↔ x ∈ ball (p i) δ := by simp [A]
  have hNone (x : X) : f x=none ↔ ∀ i, x ∉ ball (p i) δ := by
    by_cases h : (A x).Nonempty
    · obtain ⟨i,hi⟩ := h
      have hA : (A x).Nonempty := ⟨i,hi⟩
      refine ⟨fun hN => ?_,fun hh => (hh i ((hMem x i).mp hi)).elim⟩
      simp only [f,dif_pos hA,reduceCtorEq] at hN
    · refine ⟨fun _ i hi => h ⟨i,(hMem x i).mpr hi⟩,fun _ => ?_⟩
      simp only [f,dif_neg h]
  have hSome (x : X) (i : Fin n) :
      f x=some i ↔ x ∈ ball (p i) δ ∧ ∀ j, j < i → x ∉ ball (p j) δ := by
    by_cases h : (A x).Nonempty
    · simp only [f,dif_pos h,Option.some.injEq]
      refine ⟨?_,?_⟩
      · rintro rfl
        refine ⟨(hMem _ _).mp (Finset.min'_mem _ _),fun j hj hJ => ?_⟩
        exact (not_lt_of_ge (Finset.min'_le _ j ((hMem _ _).mpr hJ))) hj
      · rintro ⟨hi,hMin⟩
        exact (Finset.min'_le _ i ((hMem _ _).mpr hi)).antisymm
          (le_of_not_gt fun hLt => hMin _ hLt ((hMem _ _).mp (Finset.min'_mem _ _)))
    · have hNo : x ∉ ball (p i) δ := fun hM => h ⟨i,(hMem _ _).mpr hM⟩
      simp only [f,dif_neg h,reduceCtorEq,hNo,false_and]
  refine ⟨f,?_,hNone,fun x i hi => ((hSome x i).mp hi).1⟩
  apply measurable_to_countable'
  intro i
  cases i with
  | none =>
    have hEq : f ⁻¹' {none} = ⋂ i, (ball (p i) δ)ᶜ := by
      ext x
      simp only [mem_preimage,mem_singleton_iff,hNone,mem_iInter,mem_compl_iff]
    rw [hEq]
    exact MeasurableSet.iInter fun _ => isOpen_ball.measurableSet.compl
  | some i =>
    have hEq : f ⁻¹' {some i} = ball (p i) δ ∩ ⋂ j : Fin n, ⋂ (_ : j < i), (ball (p j) δ)ᶜ := by
      ext x
      simp only [mem_preimage,mem_singleton_iff,hSome,mem_iInter,mem_compl_iff,mem_inter_iff]
    rw [hEq]
    exact isOpen_ball.measurableSet.inter
      (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => isOpen_ball.measurableSet.compl)

/-- The exceptional observation is outside the chosen compact set.
Each ordinary fiber lies in a ball of the requested radius. -/
theorem exists_finite_metric_observation {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {K : Set X} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (f : X → Option (Fin n)), Measurable f ∧
      (f ⁻¹' {none} ⊆ Kᶜ) ∧
        ∀ i x y, f x=some i → f y=some i → dist x y < 2*δ := by
  classical
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun p : X => ball p δ) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self hδ⟩)
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let p (i : Fin s.card) : X := (e i).val
  obtain ⟨f,hf,hNone,hSome⟩ := exists_finite_ball_observation (δ := δ) p
  refine ⟨s.card,f,hf,?_,?_⟩
  · intro x hx hxK
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hs hxK)
    have hh := (hNone x).mp hx (e.symm ⟨y,hy⟩)
    exact hh (by simpa only [p,Equiv.apply_symm_apply] using hxy)
  · intro i x y hx hy
    have hx' := hSome x i hx
    have hy' := hSome y i hy
    rw [mem_ball] at hx' hy'
    have h := (dist_triangle x (p i) y).trans_lt
      (add_lt_add hx' (by rwa [dist_comm]))
    linarith only [h]

end
end AggarwalHuang

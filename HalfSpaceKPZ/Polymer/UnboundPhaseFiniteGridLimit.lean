module

public import HalfSpaceKPZ.Polymer.UnboundPhaseStoppedWindow
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Passing finite-window comparisons to continuous paths -/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- A strict hit in the right window is observable on any dense grid. -/
@[expose] def unboundRightWindowStrictHit (r K : ℝ) : Set C(ℝ,ℝ) :=
  {f | ∃ y ∈ Icc 1 (1+r), -K < f y}

theorem isOpen_unboundRightWindowStrictHit (r K : ℝ) : IsOpen (unboundRightWindowStrictHit r K) := by
  rw [show unboundRightWindowStrictHit r K = ⋃ y : Icc (1:ℝ) (1+r), {f : C(ℝ,ℝ) | -K < f y} by
    ext f
    constructor
    · rintro ⟨y,hy,hf⟩
      exact mem_iUnion.mpr ⟨⟨y,hy⟩,hf⟩
    · intro hf
      obtain ⟨y,hy⟩ := mem_iUnion.mp hf
      exact ⟨y.val,y.property,hy⟩]
  exact isOpen_iUnion fun y ↦ isOpen_lt continuous_const (continuous_eval_const y.val)

/-- The numerical comparison furnished by a free bridge on arbitrary
finitely sampled left and right windows. Either finite grid can include
its neighboring endpoint. -/
@[expose] def FiniteUnboundWindowComparison (μ : Measure C(ℝ,ℝ)) (r K : ℝ) : Prop :=
  ∀ {n m : ℕ} (right : Fin n → Icc (1:ℝ) (1+r)) (left : Fin m → Icc (0:ℝ) r),
    (1/2:ℝ≥0∞)*μ ({f | ∃ i, -K < f (right i).val} ∩ {f | 2*K < f 0}) ≤
      μ {f | ∀ i, K ≤ f (left i).val}

/-- Left survival is a decreasing limit of its dense finite-grid
tests. Strict right-window hitting is the corresponding increasing limit. -/
theorem half_measure_unboundStrictHit_and_start_le_of_finite {μ : Measure C(ℝ,ℝ)} [IsFiniteMeasure μ]
    {r K : ℝ} (hr : 0 ≤ r) (hGrid : FiniteUnboundWindowComparison μ r K) :
    (1/2:ℝ≥0∞)*μ (unboundRightWindowStrictHit r K ∩ {f | 2*K < f 0}) ≤
      μ (unboundLeftWindowAbove r K) := by
  let L := Icc (0:ℝ) r
  let H := Icc (1:ℝ) (1+r)
  let : Nonempty L := ⟨⟨0,le_rfl,hr⟩⟩
  let : Nonempty H := ⟨⟨1,le_rfl,le_add_of_nonneg_right hr⟩⟩
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq H
  obtain ⟨l,hl⟩ := TopologicalSpace.exists_dense_seq L
  let B : Set C(ℝ,ℝ) := {f | 2*K < f 0}
  let A (n : ℕ) : Set C(ℝ,ℝ) := {f | ∃ i : Fin (n+1), -K < f (u i.val).val} ∩ B
  let C (n : ℕ) : Set C(ℝ,ℝ) := {f | ∀ i : Fin (n+1), K ≤ f (l i.val).val}
  have hA : Monotone A := by
    intro i j hij f hf
    obtain ⟨k,hk⟩ := hf.1
    exact ⟨⟨Fin.castLE (Nat.succ_le_succ hij) k,hk⟩,hf.2⟩
  have hC : Antitone C := by
    intro i j hij f hf k
    exact hf (Fin.castLE (Nat.succ_le_succ hij) k)
  have mC (n : ℕ) : MeasurableSet (C n) := by
    rw [show C n = ⋂ i : Fin (n+1), {f : C(ℝ,ℝ) | K ≤ f (l i.val).val} by ext f; simp [C]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (ContinuousMap.measurable_eval _)
  have hAllRight : (⋃ n, A n) = unboundRightWindowStrictHit r K ∩ B := by
    ext f
    constructor
    · intro hf
      obtain ⟨n,⟨⟨i,hi⟩,hB⟩⟩ := mem_iUnion.mp hf
      exact ⟨⟨(u i.val).val,(u i.val).property,hi⟩,hB⟩
    · rintro ⟨⟨z,hz,hf⟩,hB⟩
      have cF : Continuous (fun y : H ↦ f y.val) := f.continuous.comp continuous_subtypeVal
      obtain ⟨n,hn⟩ := hu.exists_mem_open (isOpen_lt continuous_const cF)
        ⟨⟨z,hz⟩,hf⟩
      exact mem_iUnion.mpr ⟨n,⟨⟨Fin.last n,hn⟩,hB⟩⟩
  have hAllLeft : (⋂ n, C n) = unboundLeftWindowAbove r K := by
    ext f
    constructor
    · intro hf y hy
      have cF : Continuous (fun z : L ↦ f z.val) := f.continuous.comp continuous_subtypeVal
      exact hl.induction_on (p := fun z : L ↦ K ≤ f z.val) (⟨y,hy⟩ : L) (isClosed_le continuous_const cF)
        (fun n ↦ (mem_iInter.mp hf n) (Fin.last n))
    · intro hf
      exact mem_iInter.mpr fun n i ↦ hf _ (l i.val).property
  change (1/2:ℝ≥0∞)*μ (unboundRightWindowStrictHit r K ∩ B) ≤ μ (unboundLeftWindowAbove r K)
  rw [← hAllRight,← hAllLeft,hA.measure_iUnion,hC.measure_iInter (fun n ↦ (mC n).nullMeasurableSet)
    ⟨0,measure_ne_top _ _⟩,ENNReal.mul_iSup]
  exact iSup_le fun n ↦ le_iInf fun m ↦ hGrid (fun i : Fin (n+1) ↦ u i.val) (fun i : Fin (m+1) ↦ l i.val)

/-- The finite-grid comparison implies the same height-tail bound as
the stopped bridge estimate, with a strict right-window hit. -/
theorem measure_unboundHeight_ge_of_finiteComparison {μ : Measure C(ℝ,ℝ)} [IsFiniteMeasure μ]
    {r K : ℝ} (hr : 0 ≤ r) (δ : ℝ≥0∞)
    (hGrid : FiniteUnboundWindowComparison μ r K)
    (hRight : μ (unboundRightWindowStrictHit r K)ᶜ ≤ δ)
    (hLeft : μ (unboundLeftWindowAbove r K) ≤ δ) :
    μ {f | 2*K < f 0} ≤ δ+2*δ := by
  classical
  let A := unboundRightWindowStrictHit r K
  let B : Set C(ℝ,ℝ) := {f | 2*K < f 0}
  have hMass : (1/2:ℝ≥0∞)*μ (A∩B) ≤ δ :=
    (half_measure_unboundStrictHit_and_start_le_of_finite hr hGrid).trans hLeft
  have hAB : μ (A∩B) ≤ 2*δ := by
    have h : (2:ℝ≥0∞)*((1/2)*μ (A∩B)) ≤ 2*δ := by gcongr
    rwa [← mul_assoc,one_div,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul] at h
  exact (measure_mono (show B ⊆ Aᶜ ∪ (A∩B) from fun f hf ↦
    if ha : f ∈ A then Or.inr ⟨ha,hf⟩ else Or.inl ha)).trans
    ((measure_union_le _ _).trans (add_le_add hRight hAB))

/-- A numerical inequality with an open event on the left and a closed
event on the right passes to the weak limit if every positive additive
error works eventually. -/
theorem mul_measure_open_le_measure_closed_of_gridWeakApprox {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace E] [HasOuterApproxClosed E] {μs : ℕ → ProbabilityMeasure E}
    {μ : ProbabilityMeasure E} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hμ : Tendsto μs atTop (𝓝 μ)) {A B : Set E} (hA : IsOpen A) (hB : IsClosed B)
    (h : ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ N in atTop, c*(μs N : Measure E) A ≤ (μs N : Measure E) B+ε) :
    c*(μ : Measure E) A ≤ (μ : Measure E) B := by
  have hL := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hA
  have hU := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ hB
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hStep : liminf (fun N ↦ c*(μs N : Measure E) A) atTop ≤
      limsup (fun N ↦ (μs N : Measure E) B+(ε:ℝ≥0∞)) atTop :=
    (liminf_le_liminf (h ε hε)).trans liminf_le_limsup
  have hBound : limsup (fun N ↦ (μs N : Measure E) B+(ε:ℝ≥0∞)) atTop ≤ (μ : Measure E) B+ε := by
    refine (ENNReal.limsup_add_le (f := atTop) (fun N ↦ (μs N : Measure E) B) (fun _ ↦ (ε:ℝ≥0∞))).trans ?_
    rw [limsup_const]
    gcongr
  rw [ENNReal.liminf_const_mul_of_ne_top hc] at hStep
  exact (show c*(μ : Measure E) A ≤ c*liminf (fun N ↦ (μs N : Measure E) A) atTop by
    gcongr).trans (hStep.trans hBound)

end HalfSpaceKPZ.Polymer

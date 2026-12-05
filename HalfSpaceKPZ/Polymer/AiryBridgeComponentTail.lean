module

public import HalfSpaceKPZ.Polymer.AiryTupleProbability
public import HalfSpaceKPZ.Polymer.AiryBridgeClosePairs
public import HalfSpaceKPZ.Polymer.AiryBridgeAiryLaw

/-! # Component probabilities from localized close pairs -/

noncomputable section
public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Some component spans at least four times the specified number of pairs. -/
@[expose] def airyBridgeLargeComponentEvent {n m : ℕ} (δ : ℝ) (pairs : ℕ) :
    Set (AiryBridgeExterior n m) :=
  {z | ∃ (r : Fin m) (i j : Fin (n+1)), i.val+4*pairs ≤ j.val ∧
    airyBridgeSameComponent δ z.1 r i j}

theorem measurableSet_airyBridgeLargeComponentEvent {n m : ℕ} (δ : ℝ) (pairs : ℕ) :
    MeasurableSet (airyBridgeLargeComponentEvent (n := n) (m := m) δ pairs) := by
  let H (r : Fin m) (i j : Fin (n+1)) : Set (AiryBridgeExterior n m) :=
    {z | i.val+4*pairs ≤ j.val ∧ airyBridgeSameComponent δ z.1 r i j}
  rw [show airyBridgeLargeComponentEvent (n := n) (m := m) δ pairs = ⋃ r, ⋃ i, ⋃ j, H r i j by
    ext z; simp [airyBridgeLargeComponentEvent,H]]
  refine MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ ?_
  by_cases h : i.val+4*pairs ≤ j.val
  · rw [show H r i j = ⋂ a : Fin n, {z | min i.val j.val ≤ a.val → a.val < max i.val j.val →
      airyBridgeCloseEdge δ z.1 r a} by ext z; simp [H,h,airyBridgeSameComponent]]
    apply MeasurableSet.iInter
    intro a
    by_cases h₀ : min i.val j.val ≤ a.val
    · by_cases h₁ : a.val < max i.val j.val
      · simp only [h₀,h₁,true_implies]
        exact (isClosed_airyBridgeCloseEdge δ r a).measurableSet.preimage measurable_fst
      · simp [h₁]
    · simp [h₀]
  · simp [H,h]

/-- Confining each consecutive rank window to a short spatial interval
reduces a large component to a one-time close-pair probability. -/
theorem exists_airyBridgeAiryExteriorLaw_largeComponent_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {n m : ℕ} (a : ℝ) (T : ℝ≥0)
      {δ δ' : ℝ}, 0 ≤ δ → δ < δ' → ∀ (pairs : ℕ)
      (low len : Fin (n+1) → ℝ), (∀ i, 1 ≤ low i) → (∀ i, 0 ≤ len i) →
      ∀ {B : Set (AiryBridgeExterior n m)}, MeasurableSet B →
      (∀ z ∉ B, ∀ (t : Fin (m+1)) (i j : Fin (n+1)),
        i ≤ j → j.val ≤ i.val+4*pairs →
        z.1 t j+(a+t.val*(T:ℝ))^2 ∈ Ioo (-low i) (-low i+len i)) →
      airyBridgeAiryExteriorLaw n m a T (airyBridgeLargeComponentEvent δ pairs) ≤
        airyBridgeAiryExteriorLaw n m a T B +
          ((m+1:ℕ):ℝ≥0∞) * ∑ i, ENNReal.ofReal ((C*(low i)^2*(len i)*δ'^3)^pairs) := by
  obtain ⟨C,hC,h⟩ := exists_parabolicAiryRankedPathLaw_disjoint_close_pairs_le
  refine ⟨C,hC,?_⟩
  intro n m a T δ δ' hδ hδ' pairs low len hLow hLen B mB hBand
  let ν := parabolicAiryRankedPathLaw
  let F := airyBridgeAiryExterior n m a T
  let A := airyBridgeLargeComponentEvent (n := n) (m := m) δ pairs
  let time (t : Fin (m+1)) := a+t.val*(T:ℝ)
  let E (t : Fin (m+1)) (i : Fin (n+1)) : Set (ℕ → C(ℝ,ℝ)) :=
    {f | ∃ e : (Fin pairs ⊕ Fin pairs) ↪ Fin (n+1),
      ∀ j, f (e (.inl j)).val (time t)+(time t)^2 ∈ Ioo (-low i) (-low i+len i) ∧
        -low i < f (e (.inr j)).val (time t)+(time t)^2 ∧
        |f (e (.inl j)).val (time t)-f (e (.inr j)).val (time t)| < δ'}
  have hSub : F ⁻¹' A ⊆ F ⁻¹' B ∪ ⋃ t, ⋃ i, E t i := by
    rintro f ⟨r,i,j,hLong,hComp⟩
    by_cases hB : F f ∈ B
    · exact Or.inl hB
    · let u : Fin (n+1) := ⟨i.val+4*pairs, lt_of_le_of_lt hLong j.isLt⟩
      have hiu : i.val ≤ u.val := Nat.le_add_right _ _
      have hij : i.val ≤ j.val := hiu.trans hLong
      have hComp' : airyBridgeSameComponent δ (F f).1 r i u := by
        intro b hp hq
        rw [min_eq_left hiu] at hp
        rw [max_eq_right hiu] at hq
        exact hComp b (by simpa only [min_eq_left hij] using hp)
          (by simpa only [max_eq_right hij] using hq.trans_le hLong)
      obtain ⟨t,_,e,hRange,hClose⟩ := airyBridgeSameComponent_exists_disjoint_close_pairs
        δ (F f).1 r i u pairs le_rfl hComp'
      refine Or.inr (mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨i, e, ?_⟩⟩)
      intro l
      have band (k : Fin pairs ⊕ Fin pairs) := hBand (F f) hB t i (e k) (hRange k).1 (hRange k).2
      exact ⟨band (.inl l),(band (.inr l)).1,(hClose l).trans_lt hδ'⟩
  have hPair (t : Fin (m+1)) (i : Fin (n+1)) :
      ν (E t i) ≤ ENNReal.ofReal ((C*(low i)^2*(len i)*δ'^3)^pairs) :=
    h (low i) (hLow i) (len i) δ' (hLen i) (hδ.trans hδ'.le) pairs (n+1) (time t)
  have mF := (continuous_airyBridgeAiryExterior n m a T).measurable
  change (ν.map F) A ≤ (ν.map F) B + _
  rw [Measure.map_apply mF (measurableSet_airyBridgeLargeComponentEvent δ pairs), Measure.map_apply mF mB]
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans (add_le_add_right ?_ _))
  refine (measure_iUnion_fintype_le _ _).trans ?_
  refine le_trans (b := ∑ _ : Fin (m+1), ∑ i, ENNReal.ofReal ((C*(low i)^2*(len i)*δ'^3)^pairs)) ?_ ?_
  · exact Finset.sum_le_sum fun t _ ↦ (measure_iUnion_fintype_le _ _).trans
      (Finset.sum_le_sum fun i _ ↦ hPair t i)
  · simp

end HalfSpaceKPZ.Polymer

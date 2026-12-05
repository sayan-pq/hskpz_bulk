module

public import HalfSpaceKPZ.Polymer.TropicalFiberCoordinates
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Geometry and stability of general Gelfand–Tsetlin fibers -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The real fiber below a fixed descending top row. -/
@[expose] def tropicalHiddenFiber {n : ℕ} (x : Fin n → ℝ) : Set (TropicalHiddenIndex n → ℝ) :=
  {y | tropicalHiddenInterlaces n x y}

/-- Strict interlacing, describing an open subset of a real fiber. -/
@[expose] def tropicalHiddenStrictInterlaces :
    (n : ℕ) → (Fin n → ℝ) → (TropicalHiddenIndex n → ℝ) → Prop
  | 0, _, _ => True
  | n+1, x, y =>
      (∀ i : Fin n, x i.succ < y (.inr i) ∧ y (.inr i) < x i.castSucc) ∧
      tropicalHiddenStrictInterlaces n (fun i ↦ y (.inr i)) (fun i ↦ y (.inl i))

theorem isClosed_tropicalHiddenInterlaces_joint (n : ℕ) :
    IsClosed {z : (Fin n → ℝ) × (TropicalHiddenIndex n → ℝ) |
      tropicalHiddenInterlaces n z.1 z.2} := by
    induction n with
    | zero => exact isClosed_univ
    | succ n ih =>
      let L (z : (Fin (n+1) → ℝ) × (TropicalHiddenIndex (n+1) → ℝ)) :
          (Fin n → ℝ) × (TropicalHiddenIndex n → ℝ) :=
        (fun i ↦ z.2 (.inr i),fun i ↦ z.2 (.inl i))
      rw [show {z : (Fin (n+1) → ℝ) × (TropicalHiddenIndex (n+1) → ℝ) |
            tropicalHiddenInterlaces (n+1) z.1 z.2} =
          {z | ∀ i : Fin n, z.1 i.succ ≤ z.2 (.inr i) ∧ z.2 (.inr i) ≤ z.1 i.castSucc} ∩
            L ⁻¹' {z | tropicalHiddenInterlaces n z.1 z.2} by ext z; rfl]
      · refine IsClosed.inter ?_ (ih.preimage (f := L) ?_)
        · rw [show {z : (Fin (n+1) → ℝ) × (TropicalHiddenIndex (n+1) → ℝ) |
              ∀ i : Fin n, z.1 i.succ ≤ z.2 (.inr i) ∧ z.2 (.inr i) ≤ z.1 i.castSucc} =
              ⋂ i : Fin n, {z | z.1 i.succ ≤ z.2 (.inr i) ∧ z.2 (.inr i) ≤ z.1 i.castSucc} by
                ext z; simp]
          refine isClosed_iInter fun i ↦ ?_
          have h1 : Continuous (fun z : (Fin (n+1) → ℝ) ×
              (TropicalHiddenIndex (n+1) → ℝ) ↦ z.1 i.succ) :=
            (continuous_apply _).comp continuous_fst
          have h2 : Continuous (fun z : (Fin (n+1) → ℝ) ×
              (TropicalHiddenIndex (n+1) → ℝ) ↦ z.2 (.inr i)) :=
            (continuous_apply _).comp continuous_snd
          have h3 : Continuous (fun z : (Fin (n+1) → ℝ) ×
              (TropicalHiddenIndex (n+1) → ℝ) ↦ z.1 i.castSucc) :=
            (continuous_apply _).comp continuous_fst
          exact (isClosed_le h1 h2).inter (isClosed_le h2 h3)
        · exact (continuous_pi fun i ↦ (continuous_apply (Sum.inr i)).comp continuous_snd).prodMk
            (continuous_pi fun i ↦ (continuous_apply (Sum.inl i)).comp continuous_snd)

theorem isClosed_tropicalHiddenFiber {n : ℕ} (x : Fin n → ℝ) :
    IsClosed (tropicalHiddenFiber x) :=
  (isClosed_tropicalHiddenInterlaces_joint n).preimage (continuous_const.prodMk continuous_id)

theorem isOpen_tropicalHiddenStrictInterlaces {n : ℕ} (x : Fin n → ℝ) :
    IsOpen {y : TropicalHiddenIndex n → ℝ | tropicalHiddenStrictInterlaces n x y} := by
  have h : IsOpen {z : (Fin n → ℝ) × (TropicalHiddenIndex n → ℝ) |
      tropicalHiddenStrictInterlaces n z.1 z.2} := by
    clear x
    induction n with
    | zero => exact isOpen_univ
    | succ n ih =>
      let L (z : (Fin (n+1) → ℝ) × (TropicalHiddenIndex (n+1) → ℝ)) :
          (Fin n → ℝ) × (TropicalHiddenIndex n → ℝ) :=
        (fun i ↦ z.2 (.inr i),fun i ↦ z.2 (.inl i))
      rw [show {z : (Fin (n+1) → ℝ) × (TropicalHiddenIndex (n+1) → ℝ) |
            tropicalHiddenStrictInterlaces (n+1) z.1 z.2} =
          {z | ∀ i : Fin n, z.1 i.succ < z.2 (.inr i) ∧ z.2 (.inr i) < z.1 i.castSucc} ∩
            L ⁻¹' {z | tropicalHiddenStrictInterlaces n z.1 z.2} by ext z; rfl]
      · refine IsOpen.inter ?_ (ih.preimage (f := L) ?_)
        · rw [show {z : (Fin (n+1) → ℝ) × (TropicalHiddenIndex (n+1) → ℝ) |
              ∀ i : Fin n, z.1 i.succ < z.2 (.inr i) ∧ z.2 (.inr i) < z.1 i.castSucc} =
              ⋂ i : Fin n, {z | z.1 i.succ < z.2 (.inr i) ∧ z.2 (.inr i) < z.1 i.castSucc} by
                ext z; simp]
          refine isOpen_iInter_of_finite fun i ↦ ?_
          have h1 : Continuous (fun z : (Fin (n+1) → ℝ) ×
              (TropicalHiddenIndex (n+1) → ℝ) ↦ z.1 i.succ) :=
            (continuous_apply _).comp continuous_fst
          have h2 : Continuous (fun z : (Fin (n+1) → ℝ) ×
              (TropicalHiddenIndex (n+1) → ℝ) ↦ z.2 (.inr i)) :=
            (continuous_apply _).comp continuous_snd
          have h3 : Continuous (fun z : (Fin (n+1) → ℝ) ×
              (TropicalHiddenIndex (n+1) → ℝ) ↦ z.1 i.castSucc) :=
            (continuous_apply _).comp continuous_fst
          exact (isOpen_lt h1 h2).inter (isOpen_lt h2 h3)
        · exact (continuous_pi fun i ↦ (continuous_apply (Sum.inr i)).comp continuous_snd).prodMk
            (continuous_pi fun i ↦ (continuous_apply (Sum.inl i)).comp continuous_snd)
  exact h.preimage (continuous_const.prodMk continuous_id)

theorem tropicalHiddenStrictInterlaces.interlaces {n : ℕ} {x : Fin n → ℝ}
    {y : TropicalHiddenIndex n → ℝ} (h : tropicalHiddenStrictInterlaces n x y) :
    tropicalHiddenInterlaces n x y := by
  induction n with
  | zero => trivial
  | succ n ih =>
    exact ⟨fun i ↦ ⟨(h.1 i).1.le,(h.1 i).2.le⟩,ih h.2⟩

theorem exists_tropicalHiddenStrictInterlaces {n : ℕ} {x : Fin n → ℝ} (hx : StrictAnti x) :
    ∃ y, tropicalHiddenStrictInterlaces n x y := by
  induction n with
  | zero => exact ⟨(fun i ↦ nomatch i),trivial⟩
  | succ n ih =>
    let lower (i : Fin n) := (x i.succ+x i.castSucc)/2
    have hLt (i : Fin n) : x i.succ < lower i ∧ lower i < x i.castSucc := by
      have h := hx (Fin.castSucc_lt_succ (i := i))
      dsimp [lower]
      constructor <;> linarith only [h]
    have hlo : StrictAnti lower := by
      intro i j hij
      have hle : i.succ ≤ j.castSucc := by
        change i.val+1 ≤ j.val
        exact hij
      exact ((hLt j).2.trans_le (hx.antitone hle)).trans (hLt i).1
    obtain ⟨y,hy⟩ := ih hlo
    exact ⟨Sum.elim y lower,hLt,hy⟩

theorem tropicalHiddenFiber_subset_box {n : ℕ} {x : Fin n → ℝ} {A B : ℝ}
    (hx : ∀ i, x i ∈ Icc A B) :
    tropicalHiddenFiber x ⊆ univ.pi (fun _ ↦ Icc A B) := by
  intro y hy
  rw [mem_univ_pi]
  induction n with
  | zero => intro i; exact nomatch i
  | succ n ih =>
    have h : tropicalHiddenInterlaces (n+1) x y := hy
    have hLo (i : Fin n) : y (.inr i) ∈ Icc A B :=
      ⟨(hx i.succ).1.trans (h.1 i).1,(h.1 i).2.trans (hx i.castSucc).2⟩
    intro i
    cases i with
    | inl i => exact ih hLo h.2 i
    | inr i => exact hLo i

theorem volume_tropicalHiddenFiber_pos {n : ℕ} {x : Fin n → ℝ} (hx : StrictAnti x) :
    0 < volume (tropicalHiddenFiber x) := by
  have hp := (isOpen_tropicalHiddenStrictInterlaces x).measure_pos volume
    (exists_tropicalHiddenStrictInterlaces hx)
  exact hp.trans_le (measure_mono fun _ hy ↦
    tropicalHiddenStrictInterlaces.interlaces hy)

end HalfSpaceKPZ.Polymer

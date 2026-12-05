module

public import HalfSpaceKPZ.Polymer.AiryBridgeRepresentation
import Mathlib.Data.Finset.Sort

/-! # Extracting disjoint close pairs from an Airy bridge component -/

noncomputable section
public section

open MeasureTheory Set

namespace HalfSpaceKPZ.Polymer

/-- Within a component spanning at least four times the requested
number of pairs, one of the two slab endpoints contains that many
disjoint close pairs. The pairs lie between the original ranks. -/
theorem airyBridgeSameComponent_exists_disjoint_close_pairs {n m : ℕ}
    (δ : ℝ) (z : AiryBridgePins n m) (r : Fin m) (i j : Fin (n+1)) (h : ℕ)
    (hLength : i.val+4*h ≤ j.val) (hComp : airyBridgeSameComponent δ z r i j) :
    ∃ t : Fin (m+1), (t = r.castSucc ∨ t = r.succ) ∧
      ∃ e : (Fin h ⊕ Fin h) ↪ Fin (n+1),
        (∀ k, i ≤ e k ∧ e k ≤ j) ∧
        ∀ k, |z t (e (.inl k))-z t (e (.inr k))| ≤ δ := by
  classical
  let a (k : Fin (2*h)) : Fin n := ⟨i.val+2*k.val,by have := k.isLt; have := j.isLt; omega⟩
  have hij : i.val ≤ j.val := by omega
  have ha (k : Fin (2*h)) : airyBridgeCloseEdge δ z r (a k) := by
    apply hComp
    · rw [min_eq_left hij]
      exact Nat.le_add_right _ _
    · rw [max_eq_right hij]
      have hk := k.isLt
      change i.val+2*k.val < j.val
      omega
  let S := (Finset.univ : Finset (Fin (2*h))).filter
    (fun k ↦ |z r.castSucc (a k).castSucc-z r.castSucc (a k).succ| ≤ δ)
  have hSide :
      ∃ t : Fin (m+1), (t = r.castSucc ∨ t = r.succ) ∧
        ∃ s : Finset (Fin (2*h)), h ≤ s.card ∧
          ∀ k ∈ s, |z t (a k).castSucc-z t (a k).succ| ≤ δ := by
    by_cases hS : h ≤ S.card
    · exact ⟨r.castSucc,Or.inl rfl,S,hS,fun _ hk ↦ (Finset.mem_filter.mp hk).2⟩
    · let Q := (Finset.univ : Finset (Fin (2*h))).filter
        (fun k ↦ ¬ |z r.castSucc (a k).castSucc-z r.castSucc (a k).succ| ≤ δ)
      have hCard : S.card+Q.card = 2*h := by
        simpa only [Finset.card_univ,Fintype.card_fin] using
          (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2*h))))
            (p := fun k ↦ |z r.castSucc (a k).castSucc-z r.castSucc (a k).succ| ≤ δ))
      refine ⟨r.succ,Or.inr rfl,Q,by omega,?_⟩
      exact fun k hk ↦ (ha k).resolve_left (Finset.mem_filter.mp hk).2
  obtain ⟨t,ht,s,hs,hGap⟩ := hSide
  obtain ⟨v,hvs,hv⟩ := Finset.exists_subset_card_eq hs
  let f : Fin h ↪ Fin (2*h) := (v.orderIsoOfFin hv).toOrderEmbedding.toEmbedding.trans
    (Function.Embedding.subtype fun k ↦ k ∈ v)
  have hf (k : Fin h) : f k ∈ s := hvs ((v.orderIsoOfFin hv k).property)
  let e₀ : Fin h ⊕ Fin h → Fin (n+1) :=
    Sum.elim (fun k ↦ (a (f k)).castSucc) (fun k ↦ (a (f k)).succ)
  have he : Function.Injective e₀ := by
    rintro (k | k) (l | l) hkl
    · have hh := congrArg Fin.val hkl
      change i.val+2*(f k).val = i.val+2*(f l).val at hh
      exact congrArg Sum.inl (f.injective (Fin.ext (by omega)))
    · have hh := congrArg Fin.val hkl
      change i.val+2*(f k).val = i.val+2*(f l).val+1 at hh
      omega
    · have hh := congrArg Fin.val hkl
      change i.val+2*(f k).val+1 = i.val+2*(f l).val at hh
      omega
    · have hh := congrArg Fin.val hkl
      change i.val+2*(f k).val+1 = i.val+2*(f l).val+1 at hh
      exact congrArg Sum.inr (f.injective (Fin.ext (by omega)))
  refine ⟨t,ht,⟨e₀,he⟩,?_,fun k ↦ hGap _ (hf k)⟩
  rintro (k | k)
  · have hk := (f k).isLt
    change i.val ≤ i.val+2*(f k).val ∧ i.val+2*(f k).val ≤ j.val
    omega
  · have hk := (f k).isLt
    change i.val ≤ i.val+2*(f k).val+1 ∧ i.val+2*(f k).val+1 ≤ j.val
    omega

private def lastWideCut {n : ℕ} (allowed : Finset (Fin n)) (wide : Fin n → Bool) : Fin (n+1) :=
  let good := allowed.filter fun i ↦ wide i = true
  if h : good.Nonempty then (good.max' h).succ else 0

/-- Select the last admissible wide edge on each slab, or rank zero when
the slab contains no such edge. The selection depends only on the pins. -/
def airyBridgeChooseCut {n m : ℕ} (δ : ℝ) (allowed : Finset (Fin n))
    (z : AiryBridgePins n m) (r : Fin m) : Fin (n+1) := by
  classical
  exact lastWideCut allowed (fun i ↦ if airyBridgeCloseEdge δ z r i then false else true)

theorem measurable_airyBridgeChooseCut {n m : ℕ} (δ : ℝ) (allowed : Finset (Fin n)) :
    Measurable (airyBridgeChooseCut (m := m) δ allowed) := by
  classical
  apply Measurable.of_eval
  intro r
  let W (z : AiryBridgePins n m) (i : Fin n) :=
    if airyBridgeCloseEdge δ z r i then false else true
  have hW : Measurable W := Measurable.of_eval fun i ↦
    Measurable.ite (isClosed_airyBridgeCloseEdge δ r i).measurableSet measurable_const measurable_const
  exact (measurable_of_finite (lastWideCut allowed)).comp hW

theorem airyBridgeChooseCut_spec {n m : ℕ} (δ : ℝ) (allowed : Finset (Fin n))
    (z : AiryBridgePins n m) (r : Fin m)
    (h : ∃ i ∈ allowed, ¬ airyBridgeCloseEdge δ z r i) :
    ∃ i ∈ allowed, ¬ airyBridgeCloseEdge δ z r i ∧ airyBridgeChooseCut δ allowed z r = i.succ := by
  classical
  let good := allowed.filter fun i ↦ (if airyBridgeCloseEdge δ z r i then false else true) = true
  have hg : good.Nonempty := by
    obtain ⟨i,hi,hW⟩ := h
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,by simp [hW]⟩⟩
  let i := good.max' hg
  obtain ⟨hi,hW⟩ := Finset.mem_filter.mp (Finset.max'_mem good hg)
  refine ⟨i,hi,?_,?_⟩
  · intro hClose
    simp [show airyBridgeCloseEdge δ z r (good.max' hg) from hClose] at hW
  · unfold airyBridgeChooseCut lastWideCut
    exact dite_eq_left hg

/-- If the interval of ranks fails to form a single close component,
the admissible edges in that interval contain a wide cut. -/
theorem exists_airyBridgeWideCut_of_not_sameComponent {n m : ℕ}
    (δ : ℝ) (z : AiryBridgePins n m) (r : Fin m) (i j : Fin (n+1))
    (hij : i ≤ j) (h : ¬ airyBridgeSameComponent δ z r i j) :
    ∃ a : Fin n, i.val ≤ a.val ∧ a.val < j.val ∧ ¬ airyBridgeCloseEdge δ z r a := by
  simpa only [airyBridgeSameComponent,min_eq_left (show i.val ≤ j.val from hij),
    max_eq_right (show i.val ≤ j.val from hij),not_forall,not_imp,exists_prop] using h

/-- Enumerate the component of a rank by consecutive ascending indices.
Each adjacent pair in the enumeration is a close edge and every close
edge touching the enumeration stays inside it. -/
theorem exists_airyBridgeComponent_enumeration {n m : ℕ}
    (δ : ℝ) (z : AiryBridgePins n m) (r : Fin m) (i : Fin (n+1)) :
    ∃ (d : ℕ) (e : Fin (d+1) ↪o Fin (n+1)),
      i ∈ range e ∧
      (∃ l u : Fin (n+1), l.val+d = u.val ∧ airyBridgeSameComponent δ z r l u) ∧
      (∀ j : Fin d, ∃ a : Fin n, e j.castSucc = a.castSucc ∧ e j.succ = a.succ ∧
        airyBridgeCloseEdge δ z r a) ∧
      (∀ a : Fin n, airyBridgeCloseEdge δ z r a → (a.castSucc ∈ range e ↔ a.succ ∈ range e)) := by
  classical
  let C (a b : Fin (n+1)) := airyBridgeSameComponent δ z r a b
  have hSelf (a : Fin (n+1)) : C a a := by
    intro j h₁ h₂
    simp only [min_self,max_self] at h₁ h₂
    omega
  have hSymm {a b : Fin (n+1)} (h : C a b) : C b a := by
    intro j h₁ h₂
    exact h j (by rwa [min_comm]) (by rwa [max_comm])
  have hTrans {a b c : Fin (n+1)} (h : C a b) (h' : C b c) : C a c := by
    intro j h₁ h₂
    have hSpan : (min a.val b.val ≤ j.val ∧ j.val < max a.val b.val) ∨
        (min b.val c.val ≤ j.val ∧ j.val < max b.val c.val) := by omega
    rcases hSpan with ⟨hl,hu⟩ | ⟨hl,hu⟩
    · exact h j hl hu
    · exact h' j hl hu
  let S := Finset.univ.filter (C i)
  have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hSelf i⟩
  have hS : S.Nonempty := ⟨i,hi⟩
  let l := S.min' hS
  let u := S.max' hS
  have hl : C i l := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hu : C i u := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hli : l ≤ i := Finset.min'_le S i hi
  have hiu : i ≤ u := Finset.le_max' S i hi
  have hlu : l ≤ u := hli.trans hiu
  have hc : C l u := hTrans (hSymm hl) hu
  have hInterval (j : Fin (n+1)) : C i j ↔ l ≤ j ∧ j ≤ u := by
    constructor
    · intro h
      have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      exact ⟨Finset.min'_le S j hj,Finset.le_max' S j hj⟩
    · rintro ⟨hjl,hju⟩
      intro a ha hb
      refine hc a ?_ ?_
      · rw [min_eq_left (show l.val ≤ u.val from hlu)]
        have h₀ : l.val ≤ i.val := hli
        have h₁ : l.val ≤ j.val := hjl
        omega
      · rw [max_eq_right (show l.val ≤ u.val from hlu)]
        have h₀ : i.val ≤ u.val := hiu
        have h₁ : j.val ≤ u.val := hju
        omega
  let d := u.val-l.val
  have hdu : l.val+d = u.val := Nat.add_sub_of_le hlu
  let e₀ (j : Fin (d+1)) : Fin (n+1) :=
    ⟨l.val+j.val,by have hj := j.isLt; have hu := u.isLt; omega⟩
  let e := OrderEmbedding.ofStrictMono e₀ (fun a b hab ↦ by
    change l.val+a.val < l.val+b.val
    exact Nat.add_lt_add_left hab _)
  have hrange (j : Fin (n+1)) : j ∈ range e ↔ l ≤ j ∧ j ≤ u := by
    constructor
    · rintro ⟨a,rfl⟩
      have ha := a.isLt
      change l.val ≤ l.val+a.val ∧ l.val+a.val ≤ u.val
      omega
    · rintro ⟨h₀,h₁⟩
      have h₀' : l.val ≤ j.val := h₀
      have h₁' : j.val ≤ u.val := h₁
      exact ⟨⟨j.val-l.val,by omega⟩,Fin.ext (by change l.val+(j.val-l.val) = j.val; omega)⟩
  refine ⟨d,e,(hrange i).2 ⟨hli,hiu⟩,⟨l,u,hdu,hc⟩,?_,?_⟩
  · intro j
    have hj := j.isLt
    let a : Fin n := ⟨l.val+j.val,by have hu := u.isLt; omega⟩
    refine ⟨a,Fin.ext rfl,Fin.ext (by change l.val+(j.val+1) = l.val+j.val+1; omega),?_⟩
    exact hc a (by rw [min_eq_left (show l.val ≤ u.val from hlu)]; exact Nat.le_add_right _ _)
      (by rw [max_eq_right (show l.val ≤ u.val from hlu)]; change l.val+j.val < u.val; omega)
  · intro a h
    have ha : C a.castSucc a.succ := by
      intro b hb₀ hb₁
      have hab : b = a := Fin.ext (by simp only [Fin.val_castSucc,Fin.val_succ,
        min_eq_left (Nat.le_succ _),max_eq_right (Nat.le_succ _)] at hb₀ hb₁; omega)
      simpa only [hab] using h
    rw [hrange,hrange,← hInterval,← hInterval]
    exact ⟨fun h ↦ hTrans h ha,fun h ↦ hTrans h (hSymm ha)⟩

end HalfSpaceKPZ.Polymer

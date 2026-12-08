import SixVertexJams.GeometricBurke

/-!
# Rectangular geometric last passage and the Burke bijection
-/

namespace SixVertexJams.GeometricLPP

open scoped ENNReal

noncomputable section

abbrev Rectangle (m n : ℕ) :=
  (Fin m → ℕ) × ((Fin n → ℕ) × (Fin n → Fin m → ℕ))

/-- Resample the full rectangle, with the outgoing top and right
increments in the two boundary fields of the result. -/
def sweepRectangle (m : ℕ) : (n : ℕ) → Rectangle m n → Rectangle m n
  | 0, x => x
  | n + 1, x =>
      let r := sweepRow m (x.1, (x.2.1 0, x.2.2 0))
      let s := sweepRectangle m n (r.1, (fun i => x.2.1 i.succ, fun i => x.2.2 i.succ))
      (s.1, (Fin.cons r.2.1 s.2.1, Fin.cons r.2.2 s.2.2))

private def unsweepRectangle (m : ℕ) : (n : ℕ) → Rectangle m n → Rectangle m n
  | 0, x => x
  | n + 1, x =>
      let s := unsweepRectangle m n (x.1, (fun i => x.2.1 i.succ, fun i => x.2.2 i.succ))
      let r := (rowBurkeEquiv m).symm (s.1, (x.2.1 0, x.2.2 0))
      (r.1, (Fin.cons r.2.1 s.2.1, Fin.cons r.2.2 s.2.2))

private theorem cons_const_self_tail {m : ℕ} {X : Type*} (f : Fin (m + 1) → X) :
    Fin.cons (α := fun _ => X) (f 0) (fun i => f i.succ) = f := Fin.cons_self_tail f

private theorem unsweepRectangle_sweepRectangle (m n : ℕ) (x : Rectangle m n) :
    unsweepRectangle m n (sweepRectangle m n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      dsimp only [sweepRectangle, unsweepRectangle]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [ih]
      have hr (r : Row m) : (rowBurkeEquiv m).symm (sweepRow m r) = r :=
        (rowBurkeEquiv m).symm_apply_apply r
      simp only [Prod.mk.eta, hr, cons_const_self_tail]

private theorem sweepRectangle_unsweepRectangle (m n : ℕ) (x : Rectangle m n) :
    sweepRectangle m n (unsweepRectangle m n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      dsimp only [sweepRectangle, unsweepRectangle]
      have hr (r : Row m) : sweepRow m ((rowBurkeEquiv m).symm r) = r :=
        (rowBurkeEquiv m).apply_symm_apply r
      simp only [Fin.cons_zero, Fin.cons_succ, Prod.mk.eta, hr, ih, cons_const_self_tail]

/-- The rectangle sweep is the bijection induced by all cell updates. -/
def rectangleBurkeEquiv (m n : ℕ) : Rectangle m n ≃ Rectangle m n :=
  ⟨sweepRectangle m n, unsweepRectangle m n, unsweepRectangle_sweepRectangle m n,
    sweepRectangle_unsweepRectangle m n⟩

def rectangleWeight (m n : ℕ) (p q d : ℝ≥0∞) (x : Rectangle m n) : ℝ≥0∞ :=
  (∏ i, geometricWeight p (x.1 i)) *
    ((∏ j, geometricWeight q (x.2.1 j)) *
      ∏ j, ∏ i, geometricWeight d (x.2.2 j i))

theorem sweepRectangle_preserves_weight (m n : ℕ) (p q : ℝ≥0∞) (x : Rectangle m n) :
    rectangleWeight m n p q (p * q) (sweepRectangle m n x) =
      rectangleWeight m n p q (p * q) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      let r := sweepRow m (x.1, (x.2.1 0, x.2.2 0))
      let y : Rectangle m n := (r.1, (fun i => x.2.1 i.succ, fun i => x.2.2 i.succ))
      let s := sweepRectangle m n y
      have hr := sweepRow_preserves_weight m p q (x.1, (x.2.1 0, x.2.2 0))
      change rowWeight m p q r = rowWeight m p q (x.1, (x.2.1 0, x.2.2 0)) at hr
      have hs : rectangleWeight m n p q (p * q) s = rectangleWeight m n p q (p * q) y := ih y
      unfold rectangleWeight
      change (∏ i, geometricWeight p (s.1 i)) *
        ((∏ j, geometricWeight q (Fin.cons (α := fun _ => ℕ) r.2.1 s.2.1 j)) *
          ∏ j, ∏ i, geometricWeight (p * q)
            (Fin.cons (α := fun _ => Fin m → ℕ) r.2.2 s.2.2 j i)) = _
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      calc
        _ = geometricWeight q r.2.1 *
            ((∏ i, geometricWeight (p * q) (r.2.2 i)) * rectangleWeight m n p q (p * q) s) := by
          unfold rectangleWeight
          ring
        _ = geometricWeight q r.2.1 *
            ((∏ i, geometricWeight (p * q) (r.2.2 i)) * rectangleWeight m n p q (p * q) y) := by rw [hs]
        _ = rowWeight m p q r * ((∏ j : Fin n, geometricWeight q (x.2.1 j.succ)) *
            ∏ j : Fin n, ∏ i, geometricWeight (p * q) (x.2.2 j.succ i)) := by
          unfold rowWeight rectangleWeight
          dsimp only [y]
          ring
        _ = _ := by rw [hr]; unfold rowWeight; ring

theorem sweepRow_conserves_passage (m : ℕ) (x : Row m) :
    (∑ i, (sweepRow m x).1 i) + x.2.1 = (∑ i, x.1 i) + (sweepRow m x).2.1 := by
  induction m with
  | zero => simp [sweepRow]
  | succ m ih =>
      let z := localBurke (x.1 0) x.2.1 (x.2.2 0)
      let y : Row m := (fun i => x.1 i.succ, (z.2.1, fun i => x.2.2 i.succ))
      let r := sweepRow m y
      have hz : z.1 + x.2.1 = x.1 0 + z.2.1 := by
        change x.1 0 - x.2.1 + x.2.2 0 + x.2.1 =
          x.1 0 + (x.2.1 - x.1 0 + x.2.2 0)
        omega
      have hr : (∑ i, r.1 i) + z.2.1 = (∑ i : Fin m, x.1 i.succ) + r.2.1 := ih y
      change (∑ i, Fin.cons (α := fun _ => ℕ) z.1 r.1 i) + x.2.1 =
        (∑ i, x.1 i) + r.2.1
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega

theorem sweepRectangle_conserves_passage (m n : ℕ) (x : Rectangle m n) :
    (∑ i, (sweepRectangle m n x).1 i) + (∑ j, x.2.1 j) =
      (∑ i, x.1 i) + (∑ j, (sweepRectangle m n x).2.1 j) := by
  induction n with
  | zero => simp [sweepRectangle]
  | succ n ih =>
      let r := sweepRow m (x.1, (x.2.1 0, x.2.2 0))
      let y : Rectangle m n := (r.1, (fun i => x.2.1 i.succ, fun i => x.2.2 i.succ))
      let s := sweepRectangle m n y
      have hr : (∑ i, r.1 i) + x.2.1 0 = (∑ i, x.1 i) + r.2.1 :=
        sweepRow_conserves_passage m (x.1, (x.2.1 0, x.2.2 0))
      have hs : (∑ i, s.1 i) + (∑ j : Fin n, x.2.1 j.succ) =
        (∑ i, r.1 i) + (∑ j, s.2.1 j) := ih y
      change (∑ i, s.1 i) + (∑ j, x.2.1 j) =
        (∑ i, x.1 i) + (∑ j, Fin.cons (α := fun _ => ℕ) r.2.1 s.2.1 j)
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      omega

private theorem cons_eq_snoc_singleton {X : Type*} (f g : Fin 0 → X) (x : X) :
    Fin.cons (α := fun _ => X) x f = Fin.snoc (α := fun _ => X) g x := by
  funext i
  have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
  rw [hi, Fin.cons_zero, show (0 : Fin 1) = Fin.last 0 from Subsingleton.elim _ _, Fin.snoc_last]

theorem sweepRectangle_snoc (m n : ℕ) (x : Rectangle m n) (b : ℕ) (w : Fin m → ℕ) :
    let s := sweepRectangle m n x
    let r := sweepRow m (s.1, (b, w))
    sweepRectangle m (n + 1) (x.1, (Fin.snoc x.2.1 b, Fin.snoc x.2.2 w)) =
      (r.1, (Fin.snoc s.2.1 r.2.1, Fin.snoc s.2.2 r.2.2)) := by
  induction n with
  | zero =>
      have h0 : (0 : Fin 1) = Fin.last 0 := Subsingleton.elim _ _
      dsimp only [sweepRectangle]
      simp only [h0, Fin.snoc_last]
      rw [cons_eq_snoc_singleton _ x.2.1, cons_eq_snoc_singleton _ x.2.2]
  | succ n ih =>
      dsimp only
      nth_rw 1 [sweepRectangle]
      simp only [Fin.snoc_apply_zero, tuple_snoc_tail]
      let r := sweepRow m (x.1, (x.2.1 0, x.2.2 0))
      let y : Rectangle m n := (r.1, (fun i => x.2.1 i.succ, fun i => x.2.2 i.succ))
      have he := ih y
      change sweepRectangle m (n + 1) (y.1, (Fin.snoc y.2.1 b, Fin.snoc y.2.2 w)) = _ at he
      change ((sweepRectangle m (n + 1) (y.1, (Fin.snoc y.2.1 b, Fin.snoc y.2.2 w))).1, _) = _
      rw [he]
      dsimp only [sweepRectangle, y, r]
      simp only [Fin.cons_snoc_eq_snoc_cons]

/-- Reflect all cell and boundary arrays through a half-turn. -/
def reflectRectangle (m n : ℕ) (x : Rectangle m n) : Rectangle m n :=
  (x.1 ∘ Fin.rev, (x.2.1 ∘ Fin.rev, fun j => x.2.2 j.rev ∘ Fin.rev))

theorem reflectRectangle_involutive (m n : ℕ) : Function.Involutive (reflectRectangle m n) := by
  intro x
  change ((fun i => x.1 i.rev.rev), ((fun j => x.2.1 j.rev.rev),
    (fun j i => x.2.2 j.rev.rev i.rev.rev))) = x
  simp only [Fin.rev_rev, Prod.mk.eta]

def reflectRectangleEquiv (m n : ℕ) : Rectangle m n ≃ Rectangle m n :=
  (reflectRectangle_involutive m n).toPerm _

private theorem reverseRow_cons {m n : ℕ} (w : Fin m → ℕ) (W : Fin n → Fin m → ℕ) :
    (fun j => (Fin.cons (α := fun _ => Fin m → ℕ) w W) j ∘ Fin.rev) =
      Fin.cons (α := fun _ => Fin m → ℕ) (w ∘ Fin.rev) (fun j => W j ∘ Fin.rev) := by
  funext j
  cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]

theorem sweepRectangle_reflectRectangle (m n : ℕ) (x : Rectangle m n) :
    sweepRectangle m n (reflectRectangle m n x) =
      reflectRectangle m n ((rectangleBurkeEquiv m n).symm x) := by
  change sweepRectangle m n (reflectRectangle m n x) = reflectRectangle m n (unsweepRectangle m n x)
  induction n with
  | zero => rfl
  | succ n ih =>
      let xt : Rectangle m n := (x.1, (fun i => x.2.1 i.succ, fun i => x.2.2 i.succ))
      let s := unsweepRectangle m n xt
      let r := (rowBurkeEquiv m).symm (s.1, (x.2.1 0, x.2.2 0))
      have he : reflectRectangle m (n + 1) x =
          ((reflectRectangle m n xt).1, (Fin.snoc (reflectRectangle m n xt).2.1 (x.2.1 0),
            Fin.snoc (reflectRectangle m n xt).2.2 (x.2.2 0 ∘ Fin.rev))) := by
        unfold reflectRectangle
        rw [tuple_reflect_snoc x.2.1]
        have hm := tuple_reflect_snoc (fun j : Fin (n + 1) => x.2.2 j ∘ Fin.rev)
        change (_, _, (fun j => x.2.2 j ∘ Fin.rev) ∘ Fin.rev) = _
        rw [hm]
        rfl
      rw [he, sweepRectangle_snoc m n (reflectRectangle m n xt) (x.2.1 0) (x.2.2 0 ∘ Fin.rev)]
      have hih : sweepRectangle m n (reflectRectangle m n xt) = reflectRectangle m n s := ih xt
      rw [hih]
      have hr := sweepRow_reflectRow m (s.1, (x.2.1 0, x.2.2 0))
      change sweepRow m ((reflectRectangle m n s).1, (x.2.1 0, x.2.2 0 ∘ Fin.rev)) =
        reflectRow m r at hr
      rw [hr]
      change ((reflectRow m r).1, (Fin.snoc (reflectRectangle m n s).2.1 (reflectRow m r).2.1,
        Fin.snoc (reflectRectangle m n s).2.2 (reflectRow m r).2.2)) =
        reflectRectangle m (n + 1) (r.1, (Fin.cons r.2.1 s.2.1, Fin.cons r.2.2 s.2.2))
      unfold reflectRow reflectRectangle
      dsimp only
      rw [Fin.cons_comp_rev]
      change (_, _, _) = (_, _, (fun j => Fin.cons (α := fun _ => Fin m → ℕ) r.2.2 s.2.2 j ∘ Fin.rev) ∘ Fin.rev)
      rw [reverseRow_cons, Fin.cons_comp_rev]
      rfl

end

end SixVertexJams.GeometricLPP

import Mathlib.Data.ENNReal.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Finite geometric Burke transformations

The local max-plus update includes the unused minimum. This makes it
invertible and preserves the product weight when the interior geometric
parameter is the product of the two boundary parameters.
-/

namespace SixVertexJams.GeometricLPP

open scoped ENNReal

noncomputable section

/-- The geometric mass with continuation parameter `p`. -/
def geometricWeight (p : ℝ≥0∞) (k : ℕ) : ℝ≥0∞ := (1 - p) * p ^ k

/-- One rectangular last-passage update with horizontal and vertical
incoming increments and an independent cell weight. -/
def localBurke (a b w : ℕ) : ℕ × (ℕ × ℕ) :=
  (a - b + w, (b - a + w, min a b))

theorem localBurke_involutive : Function.Involutive
    (fun x : ℕ × (ℕ × ℕ) => localBurke x.1 x.2.1 x.2.2) := by
  rintro ⟨a, b, w⟩
  unfold localBurke
  simp only [Prod.mk.injEq]
  by_cases hab : a ≤ b
  · rw [min_eq_left hab, Nat.sub_eq_zero_of_le hab, zero_add]
    rw [min_eq_left (by omega : w ≤ b - a + w)]
    omega
  · have hba : b ≤ a := by omega
    rw [min_eq_right hba, Nat.sub_eq_zero_of_le hba, zero_add]
    rw [min_eq_right (by omega : w ≤ a - b + w)]
    omega

@[simp] theorem localBurke_localBurke (a b w : ℕ) :
    let z := localBurke a b w
    localBurke z.1 z.2.1 z.2.2 = (a, (b, w)) :=
  localBurke_involutive (a, b, w)

private theorem localBurke_added (a b w : ℕ) :
    (localBurke a b w).1 + (localBurke a b w).2.2 = a + w ∧
      (localBurke a b w).2.1 + (localBurke a b w).2.2 = b + w := by
  change a - b + w + min a b = a + w ∧ b - a + w + min a b = b + w
  omega

theorem localBurke_preserves_weight (p q : ℝ≥0∞) (a b w : ℕ) :
    let z := localBurke a b w
    geometricWeight p z.1 * (geometricWeight q z.2.1 * geometricWeight (p * q) z.2.2) =
      geometricWeight p a * (geometricWeight q b * geometricWeight (p * q) w) := by
  let z := localBurke a b w
  change geometricWeight p z.1 * (geometricWeight q z.2.1 * geometricWeight (p * q) z.2.2) = _
  have hz := localBurke_added a b w
  unfold geometricWeight
  rw [mul_pow, mul_pow]
  calc
    _ = ((1 - p) * (1 - q) * (1 - p * q)) *
          ((p ^ z.1 * p ^ z.2.2) * (q ^ z.2.1 * q ^ z.2.2)) := by ring
    _ = ((1 - p) * (1 - q) * (1 - p * q)) *
          ((p ^ a * p ^ w) * (q ^ b * q ^ w)) := by
      rw [← pow_add, ← pow_add, hz.1, hz.2, pow_add, pow_add]
    _ = _ := by ring

abbrev Row (m : ℕ) := (Fin m → ℕ) × (ℕ × (Fin m → ℕ))

/-- Sweep one row from left to right, returning the top increments,
the far-right increment, and the unused weights. -/
def sweepRow : (m : ℕ) → Row m → Row m
  | 0, x => x
  | m + 1, x =>
      let z := localBurke (x.1 0) x.2.1 (x.2.2 0)
      let r := sweepRow m (fun i => x.1 i.succ, (z.2.1, fun i => x.2.2 i.succ))
      (Fin.cons z.1 r.1, (r.2.1, Fin.cons z.2.2 r.2.2))

private def unsweepRow : (m : ℕ) → Row m → Row m
  | 0, x => x
  | m + 1, x =>
      let r := unsweepRow m (fun i => x.1 i.succ, (x.2.1, fun i => x.2.2 i.succ))
      let z := localBurke (x.1 0) r.2.1 (x.2.2 0)
      (Fin.cons z.1 r.1, (z.2.1, Fin.cons z.2.2 r.2.2))

private theorem cons_nat_self_tail {m : ℕ} (f : Fin (m + 1) → ℕ) :
    Fin.cons (α := fun _ => ℕ) (f 0) (fun i => f i.succ) = f := Fin.cons_self_tail f

private theorem unsweepRow_sweepRow (m : ℕ) (x : Row m) :
    unsweepRow m (sweepRow m x) = x := by
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp only [sweepRow, unsweepRow]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [ih]
      simp only [localBurke_localBurke, cons_nat_self_tail, Prod.mk.eta]

private theorem sweepRow_unsweepRow (m : ℕ) (x : Row m) :
    sweepRow m (unsweepRow m x) = x := by
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp only [sweepRow, unsweepRow]
      simp only [Fin.cons_zero, Fin.cons_succ, localBurke_localBurke, Prod.mk.eta, ih,
        cons_nat_self_tail]

/-- One complete row update is a bijection. -/
def rowBurkeEquiv (m : ℕ) : Row m ≃ Row m :=
  ⟨sweepRow m, unsweepRow m, unsweepRow_sweepRow m, sweepRow_unsweepRow m⟩

def rowWeight (m : ℕ) (p q : ℝ≥0∞) (x : Row m) : ℝ≥0∞ :=
  (∏ i, geometricWeight p (x.1 i)) *
    (geometricWeight q x.2.1 * ∏ i, geometricWeight (p * q) (x.2.2 i))

theorem sweepRow_preserves_weight (m : ℕ) (p q : ℝ≥0∞) (x : Row m) :
    rowWeight m p q (sweepRow m x) = rowWeight m p q x := by
  induction m with
  | zero => rfl
  | succ m ih =>
      let z := localBurke (x.1 0) x.2.1 (x.2.2 0)
      let v : Row m := (fun i => x.1 i.succ, (z.2.1, fun i => x.2.2 i.succ))
      let r := sweepRow m v
      have hc := localBurke_preserves_weight p q (x.1 0) x.2.1 (x.2.2 0)
      change geometricWeight p z.1 * (geometricWeight q z.2.1 * geometricWeight (p * q) z.2.2) = _ at hc
      unfold rowWeight
      change (∏ i, geometricWeight p (Fin.cons (α := fun _ => ℕ) z.1 r.1 i)) *
        (geometricWeight q r.2.1 * ∏ i,
          geometricWeight (p * q) (Fin.cons (α := fun _ => ℕ) z.2.2 r.2.2 i)) = _
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      calc
        _ = geometricWeight p z.1 * (geometricWeight (p * q) z.2.2 * rowWeight m p q r) := by
          unfold rowWeight
          ring
        _ = geometricWeight p z.1 * (geometricWeight (p * q) z.2.2 * rowWeight m p q v) := by
          rw [show rowWeight m p q r = rowWeight m p q v from ih v]
        _ = (geometricWeight p z.1 * (geometricWeight q z.2.1 * geometricWeight (p * q) z.2.2)) *
              ((∏ i : Fin m, geometricWeight p (x.1 i.succ)) *
                ∏ i : Fin m, geometricWeight (p * q) (x.2.2 i.succ)) := by
          unfold rowWeight
          dsimp only [v]
          ring
        _ = _ := by rw [hc]; ring

theorem tuple_snoc_tail {m : ℕ} {X : Type*} (x : Fin (m + 1) → X) (z : X) :
    (fun i : Fin (m + 1) => (Fin.snoc (α := fun _ => X) x z) i.succ) =
      Fin.snoc (α := fun _ => X) (fun i => x i.succ) z := by
  funext i
  cases i using Fin.lastCases with
  | last => rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
  | cast j => rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]

theorem sweepRow_snoc (m : ℕ) (x : Row m) (a w : ℕ) :
    let r := sweepRow m x
    let z := localBurke a r.2.1 w
    sweepRow (m + 1) (Fin.snoc x.1 a, (x.2.1, Fin.snoc x.2.2 w)) =
      (Fin.snoc r.1 z.1, (z.2.1, Fin.snoc r.2.2 z.2.2)) := by
  induction m with
  | zero =>
      have hSnoc (f : Fin 0 → ℕ) (c : ℕ) : (Fin.snoc (α := fun _ => ℕ) f c) 0 = c := by
        rw [show (0 : Fin 1) = Fin.last 0 from Subsingleton.elim _ _, Fin.snoc_last]
      have he (f g : Fin 0 → ℕ) (c : ℕ) :
          Fin.cons (α := fun _ => ℕ) c f = Fin.snoc (α := fun _ => ℕ) g c := by
        funext i
        have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
        rw [hi, Fin.cons_zero, hSnoc]
      dsimp only [sweepRow]
      simp only [hSnoc]
      rw [he _ x.1, he _ x.2.2]
  | succ m ih =>
      dsimp only
      nth_rw 1 [sweepRow]
      simp only [Fin.snoc_apply_zero, tuple_snoc_tail]
      change
        (Fin.cons (α := fun _ => ℕ) (localBurke (x.1 0) x.2.1 (x.2.2 0)).1
          (sweepRow (m + 1) (Fin.snoc (fun i => x.1 i.succ) a,
            ((localBurke (x.1 0) x.2.1 (x.2.2 0)).2.1, Fin.snoc (fun i => x.2.2 i.succ) w))).1, _) = _
      rw [ih ((fun i => x.1 i.succ),
        ((localBurke (x.1 0) x.2.1 (x.2.2 0)).2.1, fun i => x.2.2 i.succ))]
      dsimp only [sweepRow]
      simp only [Fin.cons_snoc_eq_snoc_cons]

theorem tuple_reflect_snoc {m : ℕ} {X : Type*} (f : Fin (m + 1) → X) :
    f ∘ Fin.rev = Fin.snoc (α := fun _ => X) ((fun i : Fin m => f i.succ) ∘ Fin.rev) (f 0) := by
  calc
    _ = Fin.cons (α := fun _ => X) (f 0) (fun i => f i.succ) ∘ Fin.rev :=
      congrArg (fun g => g ∘ Fin.rev) (Fin.cons_self_tail f).symm
    _ = _ := Fin.cons_comp_rev _ _

def reflectRow (m : ℕ) (x : Row m) : Row m :=
  (x.1 ∘ Fin.rev, (x.2.1, x.2.2 ∘ Fin.rev))

/-- Sweeping the reflected row applies the inverse cell sweep from the
opposite end. -/
theorem sweepRow_reflectRow (m : ℕ) (x : Row m) :
    sweepRow m (reflectRow m x) = reflectRow m ((rowBurkeEquiv m).symm x) := by
  change sweepRow m (reflectRow m x) = reflectRow m (unsweepRow m x)
  induction m with
  | zero => rfl
  | succ m ih =>
      let xt : Row m := (fun i => x.1 i.succ, (x.2.1, fun i => x.2.2 i.succ))
      let r := unsweepRow m xt
      let z := localBurke (x.1 0) r.2.1 (x.2.2 0)
      have he : reflectRow (m + 1) x =
          (Fin.snoc (reflectRow m xt).1 (x.1 0), ((reflectRow m xt).2.1,
            Fin.snoc (reflectRow m xt).2.2 (x.2.2 0))) := by
        unfold reflectRow
        simp only [tuple_reflect_snoc]
        rfl
      rw [he, sweepRow_snoc m (reflectRow m xt) (x.1 0) (x.2.2 0)]
      have hih : sweepRow m (reflectRow m xt) = reflectRow m r := ih xt
      change
        (Fin.snoc (α := fun _ => ℕ) (sweepRow m (reflectRow m xt)).1
            (localBurke (x.1 0) (sweepRow m (reflectRow m xt)).2.1 (x.2.2 0)).1, _) = _
      rw [hih]
      change (Fin.snoc (α := fun _ => ℕ) (r.1 ∘ Fin.rev) z.1,
        (z.2.1, Fin.snoc (α := fun _ => ℕ) (r.2.2 ∘ Fin.rev) z.2.2)) =
        reflectRow (m + 1) (Fin.cons z.1 r.1, (z.2.1, Fin.cons z.2.2 r.2.2))
      simp only [reflectRow, Fin.cons_comp_rev]

end

end SixVertexJams.GeometricLPP

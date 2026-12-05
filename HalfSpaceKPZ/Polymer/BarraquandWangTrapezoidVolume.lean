module

public import HalfSpaceKPZ.Polymer.BarraquandWangTrapezoidGeometry
public import HalfSpaceKPZ.Polymer.GeometricRSKSymmetricVolume
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Logarithmic volume in the independent coordinates of the reflected trapezoid -/

noncomputable section

public section

open MeasureTheory

namespace HalfSpaceKPZ.Polymer

private theorem grskLocalMove_eqOn_of_orderIdeal {n : ℕ} (D : Finset (Fin n × Fin n))
    (hD : ∀ ⦃p q⦄, p ∈ D → q ≤ p → q ∈ D) {p : Fin n × Fin n} (hp : p ∈ D)
    {w v : GRSKRectangle n n} (h : ∀ q ∈ D, w q = v q) :
    ∀ q ∈ D, grskLocalMove p.1 p.2 w q = grskLocalMove p.1 p.2 v q := by
  obtain ⟨i,j⟩ := p
  have hN : (previousIndex i,j) ∈ D := hD hp ⟨Nat.sub_le .., le_rfl⟩
  have hW : (i,previousIndex j) ∈ D := hD hp ⟨le_rfl, Nat.sub_le ..⟩
  have hNW : (previousIndex i, previousIndex j) ∈ D := hD hp ⟨Nat.sub_le .., Nat.sub_le ..⟩
  have hin : grskIncoming w i j = grskIncoming v i j := by simp [grskIncoming,h _ hN,h _ hW]
  intro q hq
  by_cases hse : q = (i,j)
  · subst q
    apply Subtype.ext
    rw [grskLocalMove_se, grskLocalMove_se, h _ hp, hin]
  by_cases hnw : q = (previousIndex i,previousIndex j)
  · subst q
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · simp [grskLocalMove,hi,hj,h _ hNW]
    · simp [grskLocalMove,boundaryArrayMove,hi,hj,hse,h _ hNW]
    · simp [grskLocalMove,boundaryArrayMove,hi,hj,hse,h _ hNW]
    · apply Subtype.ext
      rw [grskLocalMove_nw _ _ _ hi hj, grskLocalMove_nw _ _ _ hi hj,
        h _ hN, h _ hW, h _ hNW, hin]
  · rw [grskLocalMove_of_ne _ _ _ _ hse hnw, grskLocalMove_of_ne _ _ _ _ hse hnw, h _ hq]

private theorem grskInsert_eqOn_of_orderIdeal {n : ℕ} (D : Finset (Fin n × Fin n))
    (hD : ∀ ⦃p q⦄, p ∈ D → q ≤ p → q ∈ D) {p : Fin n × Fin n} (hp : p ∈ D)
    {w v : GRSKRectangle n n} (h : ∀ q ∈ D, w q = v q) :
    ∀ q ∈ D, grskInsert p.1 p.2 w q = grskInsert p.1 p.2 v q := by
  unfold grskInsert
  let L := List.range (min p.1.val p.2.val+1)
  let move (k : ℕ) := grskLocalMove (grskDiagonalCell p.1 p.2 k).1 (grskDiagonalCell p.1 p.2 k).2
  change ∀ q ∈ D, ((L.foldl (fun A k => A.trans (move k)) (Equiv.refl _)) w) q =
    ((L.foldl (fun A k => A.trans (move k)) (Equiv.refl _)) v) q
  suffices hs : ∀ (K : List ℕ) (A : GRSKRectangle n n ≃ GRSKRectangle n n),
      (∀ q ∈ D, A w q = A v q) → ∀ q ∈ D,
        ((K.foldl (fun B k => B.trans (move k)) A) w) q =
          ((K.foldl (fun B k => B.trans (move k)) A) v) q from hs L (Equiv.refl _) h
  intro K
  induction K with
  | nil => intro A hA; exact hA
  | cons k K ih =>
    intro A hA
    simp only [List.foldl_cons]
    apply ih
    exact grskLocalMove_eqOn_of_orderIdeal D hD (p := grskDiagonalCell p.1 p.2 k)
      (hD hp ⟨Nat.sub_le ..,Nat.sub_le ..⟩) hA

/-- A sweep within an order ideal depends on the input only inside the same ideal. -/
theorem grskSweep_eqOn_of_orderIdeal {n : ℕ} (D : Finset (Fin n × Fin n))
    (hD : ∀ ⦃p q⦄, p ∈ D → q ≤ p → q ∈ D) (L : List (Fin n × Fin n))
    (hL : ∀ p ∈ L, p ∈ D) {w v : GRSKRectangle n n} (h : ∀ q ∈ D, w q = v q) :
    ∀ q ∈ D, grskSweep L w q = grskSweep L v q := by
  induction L generalizing w v with
  | nil => exact h
  | cons p L ih =>
    simp only [grskSweep, List.foldl_cons]
    exact ih (fun q hq => hL q (List.mem_cons_of_mem p hq))
      (grskInsert_eqOn_of_orderIdeal D hD (hL p (List.mem_cons_self ..)) h)

/-- The independent coordinates of the reflected trapezoid. -/
abbrev GRSKTrapezoidLowerIndex (T m : ℤ) :=
  {p : GRSKLowerIndex ((2*T).toNat+1) // p.val ∈ grskReflectedTrapezoid m}

/-- Restrict a symmetric square to the independent reflected trapezoid entries. -/
@[expose] def grskRestrictTrapezoidLower {T m : ℤ}
    (w : GRSKRectangle ((2*T).toNat+1) ((2*T).toNat+1)) (p : GRSKTrapezoidLowerIndex T m) :
    PositiveWeight := w p.val.val

/-- Extend independent log coordinates by zero, reflect, then run the ideal sweep. -/
@[expose] def grskTrapezoidPadLogCoordinates (T m : ℤ) (x : GRSKTrapezoidLowerIndex T m → ℝ)
    (p : GRSKLowerIndex ((2*T).toNat+1)) : ℝ :=
  if hp : p.val ∈ grskReflectedTrapezoid m then x ⟨p,hp⟩ else 0

/-- Run the ideal sweep on independent log coordinates. -/
@[expose] def grskTrapezoidLogSweep (T m : ℤ) (x : GRSKTrapezoidLowerIndex T m → ℝ) :
    GRSKTrapezoidLowerIndex T m → ℝ :=
  logArray (grskRestrictTrapezoidLower (grskSweep (grskReflectedTrapezoidOrder T m)
    (grskReflectLower (expArray (grskTrapezoidPadLogCoordinates T m x)))))

/-- On the ideal, padding and reflecting the logs of a symmetric square reconstructs its entries. -/
theorem grskReflectLower_expArray_pad_log_eqOn {T m : ℤ}
    {w : GRSKRectangle ((2*T).toNat+1) ((2*T).toNat+1)} (hw : grskTranspose w = w)
    {p : Fin ((2*T).toNat+1) × Fin ((2*T).toNat+1)} (hp : p ∈ grskReflectedTrapezoid m) :
    grskReflectLower (expArray (grskTrapezoidPadLogCoordinates T m
      (logArray (grskRestrictTrapezoidLower w)))) p = w p := by
  have hr : (grskLowerRepresentative p).val ∈ grskReflectedTrapezoid m := by
    unfold grskLowerRepresentative
    split_ifs
    · exact hp
    · exact (mem_grskReflectedTrapezoid_swap p).mpr hp
  change expArray (grskTrapezoidPadLogCoordinates T m (logArray (grskRestrictTrapezoidLower w)))
    (grskLowerRepresentative p) = w p
  apply Subtype.ext
  simp only [expArray,grskTrapezoidPadLogCoordinates,dite_eq_left hr,logArray,
    grskRestrictTrapezoidLower, Real.exp_log (w _).property]
  unfold grskLowerRepresentative
  split_ifs
  · rfl
  · exact congrArg Subtype.val (congrFun hw p)

private theorem measurePreserving_of_first_prod_id {X J : Type*} [MeasureSpace X]
    [SigmaFinite (volume : Measure X)] [Fintype J] (f : X → X)
    (h : MeasurePreserving (fun z : X × (J → ℝ) => (f z.1,z.2)) volume volume) :
    MeasurePreserving f volume volume := by
  have hf : Measurable f := h.measurable.fst.comp
    (measurable_id.prodMk (measurable_const (a := (0 : J → ℝ))))
  refine ⟨hf, ?_⟩
  apply Measure.ext
  intro s hs
  let B : Set (J → ℝ) := Set.Icc 0 1
  have hB : MeasurableSet B := measurableSet_Icc
  have hBvol : volume B = 1 := by
    dsimp only [B]
    rw [Real.volume_Icc_pi]
    simp
  have he := congrArg (fun μ : Measure (X × (J → ℝ)) => μ (s ×ˢ B)) h.map_eq
  rw [Measure.map_apply h.measurable (hs.prod hB)] at he
  change (((volume : Measure X).prod (volume : Measure (J → ℝ))) ((f ⁻¹' s) ×ˢ B)) =
    ((volume : Measure X).prod (volume : Measure (J → ℝ))) (s ×ˢ B) at he
  rw [Measure.prod_prod,Measure.prod_prod,hBvol,mul_one,mul_one] at he
  rw [Measure.map_apply hf hs]
  exact he

/-- Symmetric geometric RSK on the reflected trapezoid preserves Lebesgue measure in exactly
its independent logarithmic coordinates. -/
theorem measurePreserving_log_grskReflectedTrapezoid (T m : ℤ) :
    MeasurePreserving (grskTrapezoidLogSweep T m) volume volume := by
  let D := @grskReflectedTrapezoid T m
  let S := grskReflectedTrapezoidOrder T m
  let I := GRSKLowerIndex ((2*T).toNat+1)
  let A := GRSKTrapezoidLowerIndex T m → ℝ
  let B := {p : I // p.val ∉ D} → ℝ
  let e : (I → ℝ) ≃ᵐ A × B := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => ℝ) (fun p => p.val ∈ D)
  have he : MeasurePreserving e volume volume := volume_preserving_piEquivPiSubtypeProd _ _
  let F (x : I → ℝ) := logArray (grskRestrictLower
    (grskSweep S (grskReflectLower (expArray x))))
  have hF : MeasurePreserving F volume volume :=
    measurePreserving_log_grskSymmetricFilteredSweep D mem_grskReflectedTrapezoid_swap
  apply measurePreserving_of_first_prod_id (J := {p : I // p.val ∉ D})
  have hprod := he.comp (hF.comp (he.symm e))
  convert hprod using 1
  funext z
  have he₀ (x : I → ℝ) : e x = ((fun q : GRSKTrapezoidLowerIndex T m => x q.val),
      (fun q : {p : I // p.val ∉ D} => x q.val)) := rfl
  change (grskTrapezoidLogSweep T m z.1,z.2) = e (F (e.symm z))
  apply Prod.ext
  · let padded (q : I) := if hq : q.val ∈ D then z.1 ⟨q,hq⟩ else 0
    have hinput (q : Fin ((2*T).toNat+1) × Fin ((2*T).toNat+1)) (hq : q ∈ D) :
        grskReflectLower (expArray padded) q = grskReflectLower (expArray (e.symm z)) q := by
      let p := grskLowerRepresentative q
      have hp : p.val ∈ D := by
        unfold p grskLowerRepresentative
        split_ifs
        · exact hq
        · exact (mem_grskReflectedTrapezoid_swap q).mpr hq
      have hcoord := congrArg (fun z : A × B => z.1 ⟨p,hp⟩) (e.apply_symm_apply z)
      change (e.symm z) p = z.1 ⟨p,hp⟩ at hcoord
      change expArray padded p = expArray (e.symm z) p
      simp [expArray,padded,hp,hcoord]
    have hh := grskSweep_eqOn_of_orderIdeal D (fun _ _ => grskReflectedTrapezoid_downward) S
      (fun q hq => (mem_grskReflectedTrapezoidOrder q).mp hq) hinput
    funext q
    change Real.log ((grskSweep S (grskReflectLower (expArray padded))) q.val.val).val =
      Real.log ((grskSweep S (grskReflectLower (expArray (e.symm z)))) q.val.val).val
    rw [hh _ q.property]
  · funext q
    have heval := congrArg (fun z : A × B => z.2 q) (e.apply_symm_apply z)
    change (e.symm z) q.val = z.2 q at heval
    rw [he₀]
    change z.2 q = Real.log ((grskSweep S (grskReflectLower (expArray (e.symm z)))) q.val.val).val
    rw [grskSweep_of_outside S q.val.val (fun p hp hpq =>
      q.property (grskReflectedTrapezoid_downward ((mem_grskReflectedTrapezoidOrder p).mp hp) hpq))]
    have hq : grskLowerRepresentative q.val.val = q.val := dite_eq_left q.val.property
    rw [grskReflectLower,hq]
    simpa only [expArray, Real.log_exp] using heval.symm

end HalfSpaceKPZ.Polymer

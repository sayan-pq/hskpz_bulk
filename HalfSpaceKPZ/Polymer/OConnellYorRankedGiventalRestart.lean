module

public import HalfSpaceKPZ.Polymer.OConnellYorRankedGiventalRates
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalFiniteInsertion

/-! # The actual OY shape restarts by finite-start geometric insertion -/

noncomputable section
public section

open MeasureTheory Real Set
open scoped Interval

namespace HalfSpaceKPZ.Polymer

/-- The ranked row observed after a strictly positive restart time.
The negative-time extension uses the starting value. -/
@[expose] def oyRankedRestartedRow (n : ℕ) (f : ℕ → C(ℝ,ℝ)) {a : ℝ} (ha : 0 < a)
    (i : Fin (n+1)) : C(ℝ,ℝ) :=
  ⟨fun u ↦ oyRankedLogPartition n 1 f i (a+max 0 u),by
    let r (u : ℝ) : Ioi (0:ℝ) := ⟨a+max 0 u,add_pos_of_pos_of_nonneg ha (le_max_left _ _)⟩
    have hr : Continuous r := (continuous_const.add (continuous_const.max continuous_id)).subtype_mk _
    exact (continuous_oyRankedLogPartition n 1 i).comp (continuous_const.prodMk hr)⟩

theorem oyRankedRestartedRow_apply_of_nonneg (n : ℕ) (f : ℕ → C(ℝ,ℝ)) {a : ℝ} (ha : 0 < a)
    (i : Fin (n+1)) {u : ℝ} (hu : 0 ≤ u) :
    oyRankedRestartedRow n f ha i u = oyRankedLogPartition n 1 f i (a+u) := by
  rw [oyRankedRestartedRow,ContinuousMap.coe_mk,max_eq_right hu]

/-- The actual ranked OY shape after a positive time is exactly the
finite-start insertion driven by the shifted lower row and shifted
fresh input path. -/
theorem oyRankedRestartedRow_eq_finiteInsertion (n : ℕ) (f : ℕ → C(ℝ,ℝ))
    (h₀ : ∀ j, f j 0 = 0) {a : ℝ} (ha : 0 < a) (t : ℝ) (ht : 0 ≤ t) (i : Fin (n+2)) :
    let X := oyRankedRestartedRow (n+1) f ha
    let Y := oyRankedRestartedRow n (fun k ↦ f (k+1)) ha
    let w := (f 0).comp ⟨fun u ↦ a+u,continuous_const.add continuous_id⟩
    X i t = oyGiventalFiniteInsertion (n+1) (fun j ↦ X j 0) Y w i t := by
  let X := oyRankedRestartedRow (n+1) f ha
  let Y := oyRankedRestartedRow n (fun k ↦ f (k+1)) ha
  let w := (f 0).comp ⟨fun u ↦ a+u,continuous_const.add continuous_id⟩
  let x (j : Fin (n+2)) := X j 0
  change X i t = oyGiventalFiniteInsertion (n+1) x Y w i t
  refine oyGiventalFiniteInsertion_unique (n+1) x Y w X ?_ t ht i
  intro u hu j
  let D (q : ℝ) (k : Fin (n+1)) := oyGiventalEdgeA (fun l ↦ oyRankedLogPartition (n+1) 1 f l q)
    (fun l ↦ oyRankedLogPartition n 1 (fun k ↦ f (k+1)) l q) k
  let R (k : Fin (n+1)) := ∫ q in 0..u, oyGiventalEdgeA (fun l ↦ X l q) (fun l ↦ Y l q) k
  let r (k : Fin (n+1)) := ∫ q in a..a+u, D q k
  have hR (k : Fin (n+1)) : R k = r k := by
    unfold R r
    calc
      _ = ∫ q in 0..u, D (a+q) k := by
        apply intervalIntegral.integral_congr
        intro q hq
        rw [uIcc_of_le hu] at hq
        change exp (oyRankedRestartedRow n (fun l ↦ f (l+1)) ha k q-
          oyRankedRestartedRow (n+1) f ha k.castSucc q) =
            exp (oyRankedLogPartition n 1 (fun l ↦ f (l+1)) k (a+q)-
              oyRankedLogPartition (n+1) 1 f k.castSucc (a+q))
        rw [oyRankedRestartedRow_apply_of_nonneg _ _ ha _ hq.1,oyRankedRestartedRow_apply_of_nonneg _ _ ha _ hq.1]
      _ = _ := by
        simpa only [zero_add,add_comm a] using
          (intervalIntegral.integral_comp_add_right (a := 0) (b := u) (fun q ↦ D q k) a)
  let v := Fin.cons (α := fun _ ↦ C(ℝ,ℝ)) w Y
  let V (q : ℝ) := Fin.cons (α := fun _ ↦ ℝ) (f 0 q)
    (fun k ↦ oyRankedLogPartition n 1 (fun l ↦ f (l+1)) k q)
  have hv (q : ℝ) (hq : 0 ≤ q) (k : Fin (n+2)) : v k q = V (a+q) k := by
    refine Fin.cases ?_ (fun l ↦ ?_) k
    · rfl
    · exact oyRankedRestartedRow_apply_of_nonneg _ _ ha _ hq
  have hX (q : ℝ) (hq : 0 ≤ q) (k : Fin (n+2)) : X k q = oyRankedLogPartition (n+1) 1 f k (a+q) :=
    oyRankedRestartedRow_apply_of_nonneg _ _ ha _ hq
  have hStep := oyRankedLogPartition_giventalPath_eq n f h₀ ha (le_add_of_nonneg_right hu) j
  change oyRankedLogPartition (n+1) 1 f j (a+u)-oyRankedLogPartition (n+1) 1 f j a =
    V (a+u) j-V a j+Fin.snoc (α := fun _ ↦ ℝ) r 0 j-Fin.cons (α := fun _ ↦ ℝ) 0 r j at hStep
  change X j u = X j 0+(v j u-v j 0)+Fin.snoc (α := fun _ ↦ ℝ) R 0 j-Fin.cons (α := fun _ ↦ ℝ) 0 R j
  rw [hX u hu,hX 0 le_rfl,hv u hu,hv 0 le_rfl,add_zero,show R = r from funext hR]
  linarith

end HalfSpaceKPZ.Polymer

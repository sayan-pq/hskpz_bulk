module

public import HalfSpaceKPZ.Polymer.BarraquandWangTrapezoidCharacters

/-! # The tapered boundary character on independent output coordinates -/

noncomputable section

public section

open Finset MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

@[expose] def bwTrapezoidPaddedOutput {T m : ℕ}
    (x : GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) → ℝ) : BWTrapezoidArray T :=
  grskReflectLower (expArray (grskTrapezoidPadLogCoordinates (T:ℤ) (m:ℤ) x))

@[expose] def bwTrapezoidTypeCharacter {T : ℕ} (m : ℕ) (X : BWTrapezoidArray T) : ℝ :=
  2*((∑ k ∈ range (T-m+1), bwTrapezoidDiagonalLogSum X (2*m+2*k) (T-m-k+1)) -
    (∑ k ∈ range (T-m), bwTrapezoidDiagonalLogSum X (2*m+2*k+1) (T-m-k))) -
    bwTrapezoidDiagonalLogSum X 0 (T-m+1)

private theorem bwTrapezoidTypeCharacter_congr {T m : ℕ} (hm : m ≤ T)
    {X Y : BWTrapezoidArray T} (h : ∀ p ∈ grskReflectedTrapezoid (m:ℤ), X p = Y p) :
    bwTrapezoidTypeCharacter m X = bwTrapezoidTypeCharacter m Y := by
  have hD (e : ℕ) :
      bwTrapezoidDiagonalLogSum X e (grskTrapezoidDiagonalLength T m e) =
        bwTrapezoidDiagonalLogSum Y e (grskTrapezoidDiagonalLength T m e) := by
    apply sum_congr rfl
    intro j _
    unfold bwTrapezoidDiagonalLog bwTrapezoidValue
    rw [h _ (bwTrapezoidSite_mem hm j.isLt)]
  unfold bwTrapezoidTypeCharacter
  have he : (∑ k ∈ range (T-m+1), bwTrapezoidDiagonalLogSum X (2*m+2*k) (T-m-k+1)) =
      ∑ k ∈ range (T-m+1), bwTrapezoidDiagonalLogSum Y (2*m+2*k) (T-m-k+1) := by
    refine sum_congr rfl (fun k hk ↦ ?_)
    rw [← grskTrapezoidDiagonalLength_tail_even hm (Nat.le_of_lt_succ (mem_range.mp hk)),hD]
  have ho : (∑ k ∈ range (T-m), bwTrapezoidDiagonalLogSum X (2*m+2*k+1) (T-m-k)) =
      ∑ k ∈ range (T-m), bwTrapezoidDiagonalLogSum Y (2*m+2*k+1) (T-m-k) := by
    refine sum_congr rfl (fun k hk ↦ ?_)
    rw [← grskTrapezoidDiagonalLength_tail_odd hm (mem_range.mp hk),hD]
  rw [he,ho,← (grsk_lowerDiagonal_common_width (e := 0) hm (by omega)).1,hD]

private theorem grskTrapezoidLogType_congr {T m : ℕ} (hm : m ≤ T)
    {X Y : BWTrapezoidArray T} (h : ∀ p ∈ grskReflectedTrapezoid (m:ℤ), X p = Y p) :
    grskTrapezoidLogType (T:ℤ) (m:ℤ) X = grskTrapezoidLogType (T:ℤ) (m:ℤ) Y := by
  have hP (p : Fin ((2*(T:ℤ)).toNat+1) × Fin ((2*(T:ℤ)).toNat+1))
      (hp : p ∈ grskReflectedTrapezoid (m:ℤ)) (k : ℕ) :
      grskDiagonalProduct X p.1 p.2 k = grskDiagonalProduct Y p.1 p.2 k := by
    unfold grskDiagonalProduct
    exact prod_congr rfl fun j _ ↦
      congrArg Subtype.val (h _ (grskReflectedTrapezoid_downward hp ⟨Nat.sub_le ..,Nat.sub_le ..⟩))
  unfold grskTrapezoidLogType
  refine sum_congr rfl (fun i _ ↦ ?_)
  let j := grskTrapezoidRowFrontier (T:ℤ) (m:ℤ) i
  have hp : (i,j) ∈ grskReflectedTrapezoid (m:ℤ) :=
    (mem_grskReflectedTrapezoid_iff_le_frontier (Int.natCast_nonneg m)
      (by exact_mod_cast hm) i j).mpr le_rfl
  have hp' := grskReflectedTrapezoid_downward hp
    (show (previousIndex i,j) ≤ (i,j) from ⟨Nat.sub_le ..,le_rfl⟩)
  unfold grskTrapezoidRowType
  dsimp only
  rw [hP (i,j) hp,hP (previousIndex i,j) hp']

theorem measurable_bwTrapezoidPaddedOutput_val {T m : ℕ}
    (p : Fin ((2*(T:ℤ)).toNat+1) × Fin ((2*(T:ℤ)).toNat+1)) :
    Measurable (fun x : GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) → ℝ ↦ (bwTrapezoidPaddedOutput x p).val) := by
  unfold bwTrapezoidPaddedOutput
  change Measurable (fun x : GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) → ℝ ↦
    exp (grskTrapezoidPadLogCoordinates (T:ℤ) (m:ℤ) x (grskLowerRepresentative p)))
  unfold grskTrapezoidPadLogCoordinates
  split_ifs
  · exact (measurable_pi_apply _).exp
  · exact measurable_const

private theorem measurable_bwTrapezoidLogType {T m : ℕ} :
    Measurable (fun x : GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) → ℝ ↦
      grskTrapezoidLogType (T:ℤ) (m:ℤ) (bwTrapezoidPaddedOutput x)) := by
  have hp (i j : Fin ((2*(T:ℤ)).toNat+1)) (k : ℕ) :
      Measurable (fun x : GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) → ℝ ↦
        grskDiagonalProduct (bwTrapezoidPaddedOutput x) i j k) :=
    Finset.measurable_prod _ (fun _ _ ↦ measurable_bwTrapezoidPaddedOutput_val _)
  unfold grskTrapezoidLogType
  apply Finset.measurable_sum
  intro i _
  unfold grskTrapezoidRowType
  apply Measurable.log
  split_ifs
  · exact (hp _ _ _).div measurable_const
  · exact (hp _ _ _).div (hp _ _ _)

private theorem measurable_bwTrapezoidTypeCharacter {T m : ℕ} :
    Measurable (fun x : GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) → ℝ ↦
      bwTrapezoidTypeCharacter m (bwTrapezoidPaddedOutput x)) := by
  have hD (e w : ℕ) : Measurable (fun x : GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) → ℝ ↦
      bwTrapezoidDiagonalLogSum (bwTrapezoidPaddedOutput x) e w) :=
    Finset.measurable_sum _ (fun _ _ ↦ (measurable_bwTrapezoidPaddedOutput_val _).log)
  unfold bwTrapezoidTypeCharacter
  exact ((Measurable.sub (Finset.measurable_sum _ fun _ _ ↦ hD _ _)
    (Finset.measurable_sum _ fun _ _ ↦ hD _ _)).const_mul _).sub (hD _ _)

/-- The swept type identity holds almost everywhere in the independent
Lebesgue output coordinates, as the logged sweep preserves volume. -/
theorem ae_grskTrapezoidLogType_eq_bwTrapezoidTypeCharacter {T m : ℕ} (hm : m ≤ T) :
    ∀ᵐ x ∂(volume : Measure (GRSKTrapezoidLowerIndex (T:ℤ) (m:ℤ) → ℝ)),
      grskTrapezoidLogType (T:ℤ) (m:ℤ) (bwTrapezoidPaddedOutput x) =
        bwTrapezoidTypeCharacter m (bwTrapezoidPaddedOutput x) := by
  have hmG := measurePreserving_log_grskReflectedTrapezoid (T:ℤ) (m:ℤ)
  have mType := measurable_bwTrapezoidLogType (T := T) (m := m)
  have mChar := measurable_bwTrapezoidTypeCharacter (T := T) (m := m)
  rw [← hmG.map_eq,ae_map_iff hmG.measurable.aemeasurable (measurableSet_eq_fun mType mChar)]
  refine ae_of_all _ (fun x ↦ ?_)
  let W := bwTrapezoidPaddedOutput x
  let X := grskSweep (grskReflectedTrapezoidOrder (T:ℤ) (m:ℤ)) W
  have hW : grskTranspose W = W := grskTranspose_reflectLower _
  have hX : grskTranspose X = X := grskReflectedTrapezoidSweep_symmetric (T:ℤ) (m:ℤ) W hW
  have hG : grskTrapezoidLogSweep (T:ℤ) (m:ℤ) x = logArray (grskRestrictTrapezoidLower X) := rfl
  rw [hG]
  have hEq (p : Fin ((2*(T:ℤ)).toNat+1) × Fin ((2*(T:ℤ)).toNat+1))
      (hp : p ∈ grskReflectedTrapezoid (m:ℤ)) :
      bwTrapezoidPaddedOutput (logArray (grskRestrictTrapezoidLower X)) p = X p :=
    grskReflectLower_expArray_pad_log_eqOn hX hp
  rw [grskTrapezoidLogType_congr hm hEq,bwTrapezoidTypeCharacter_congr hm hEq]
  exact grskTrapezoidLogType_eq_bwDiagonalLogSum hm W hW

end HalfSpaceKPZ.Polymer

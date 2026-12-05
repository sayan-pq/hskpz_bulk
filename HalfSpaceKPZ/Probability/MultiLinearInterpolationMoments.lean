module

public import HalfSpaceKPZ.Probability.LinearInterpolationMoments
public import HalfSpaceKPZ.Probability.LinearInterpolationParameters

/-! # Coordinate moment bounds for multilinear interpolants -/

public section

open MeasureTheory
open scoped ENNReal

namespace HalfSpaceKPZ

/-- Iterated affine interpolation on an integer grid, in coordinate order. -/
@[expose] noncomputable def multilinearInterpolate : (d : ℕ) →
    ((Fin d → ℤ) → ℝ) → (Fin d → ℝ) → ℝ
  | 0, f, _ => f Fin.elim0
  | d+1, f, x => linearInterpolate
      (fun i ↦ multilinearInterpolate d (fun z ↦ f (Fin.cons i z)) (Fin.tail x)) (x 0)

private theorem hasLpIncrement_multilinearInterpolate_parameter
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {d : ℕ} (F G : (Fin d → ℤ) → Ω → ℝ) (x : Fin d → ℝ) {B : ℝ}
    (h : ∀ z : Fin d → ℤ, (∀ i, ⌊x i⌋ ≤ z i ∧ z i ≤ ⌊x i⌋+1) → HasLpIncrement μ p (F z) (G z) B) :
    HasLpIncrement μ p (fun ω ↦ multilinearInterpolate d (fun z ↦ F z ω) x)
      (fun ω ↦ multilinearInterpolate d (fun z ↦ G z ω) x) B := by
  induction d with
  | zero =>
    exact h Fin.elim0 (fun i ↦ Fin.elim0 i)
  | succ d ih =>
    unfold multilinearInterpolate
    refine hasLpIncrement_linearInterpolate_parameter (ih _ _ _ ?_) (ih _ _ _ ?_)
    · intro z hz
      apply h
      intro i
      refine Fin.cases ?_ (fun j ↦ hz j) i
      simp [Fin.cons_zero]
    · intro z hz
      apply h
      intro i
      refine Fin.cases ?_ (fun j ↦ hz j) i
      simp [Fin.cons_zero]

/-- A grid Hölder estimate in one coordinate survives multilinear
interpolation. The estimate in the other coordinates is not needed. -/
theorem hasLpIncrement_multilinearInterpolate_coordinate
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {d : ℕ} (F : (Fin d → ℤ) → Ω → ℝ) (x y : Fin d → ℝ) (i : Fin d)
    {B θ h : ℝ} (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hh : 0 ≤ h)
    (hxy : x i ≤ y i) (hsame : ∀ j, j ≠ i → x j = y j)
    (hF : ∀ s t : Fin d → ℤ, (∀ j, ⌊x j⌋ ≤ s j ∧ s j ≤ ⌊y j⌋+1) →
      (∀ j, ⌊x j⌋ ≤ t j ∧ t j ≤ ⌊y j⌋+1) → (∀ j, j ≠ i → s j = t j) →
      HasLpIncrement μ p (F s) (F t) (B*(h*|(s i:ℝ)-(t i:ℝ)|)^θ)) :
    HasLpIncrement μ p (fun ω ↦ multilinearInterpolate d (fun z ↦ F z ω) y)
      (fun ω ↦ multilinearInterpolate d (fun z ↦ F z ω) x) (3*B*(h*(y i-x i))^θ) := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    revert hxy hsame hF
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · intro hxy hsame hF
      have he : Fin.tail y = Fin.tail x := funext fun j ↦ (hsame j.succ (Fin.succ_ne_zero _)).symm
      unfold multilinearInterpolate
      rw [he]
      refine hasLpIncrement_linearInterpolate
        (fun j ω ↦ multilinearInterpolate d (fun z ↦ F (Fin.cons j z) ω) (Fin.tail x))
        hB hθ hθ' hh hxy ?_
      intro a b ha ha' hb hb'
      apply hasLpIncrement_multilinearInterpolate_parameter
      intro z hz
      apply hF
      · intro j
        refine Fin.cases ⟨ha,ha'⟩ (fun l ↦ ?_) j
        exact ⟨(hz l).1,by simpa only [Fin.tail,Fin.cons_succ,← hsame l.succ (Fin.succ_ne_zero _)] using (hz l).2⟩
      · intro j
        refine Fin.cases ⟨hb,hb'⟩ (fun l ↦ ?_) j
        exact ⟨(hz l).1,by simpa only [Fin.tail,Fin.cons_succ,← hsame l.succ (Fin.succ_ne_zero _)] using (hz l).2⟩
      · intro j hj
        refine Fin.cases (fun h ↦ (h rfl).elim) (fun _ _ ↦ rfl) j hj
    · intro hxy hsame hF
      have he : x 0 = y 0 := hsame 0 (Fin.succ_ne_zero j).symm
      unfold multilinearInterpolate
      rw [← he]
      refine hasLpIncrement_linearInterpolate_parameter ?_ ?_
      · refine ih (fun z ↦ F (Fin.cons ⌊x 0⌋ z)) (Fin.tail x) (Fin.tail y) j hxy ?_ ?_
        · intro l hl
          exact hsame l.succ (fun h ↦ hl (Fin.succ_injective _ h))
        · intro s t hs ht hst
          apply hF
          · intro l
            refine Fin.cases ?_ (fun l ↦ hs l) l
            simp [← he]
          · intro l
            refine Fin.cases ?_ (fun l ↦ ht l) l
            simp [← he]
          · intro l
            refine Fin.cases (fun _ ↦ rfl) (fun l hl ↦ hst l (fun h ↦ hl (congrArg Fin.succ h))) l
      · refine ih (fun z ↦ F (Fin.cons (⌊x 0⌋+1) z)) (Fin.tail x) (Fin.tail y) j hxy ?_ ?_
        · intro l hl
          exact hsame l.succ (fun h ↦ hl (Fin.succ_injective _ h))
        · intro s t hs ht hst
          apply hF
          · intro l
            refine Fin.cases ?_ (fun l ↦ hs l) l
            simp [← he]
          · intro l
            refine Fin.cases ?_ (fun l ↦ ht l) l
            simp [← he]
          · intro l
            refine Fin.cases (fun _ ↦ rfl) (fun l hl ↦ hst l (fun h ↦ hl (congrArg Fin.succ h))) l

end HalfSpaceKPZ

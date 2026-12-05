module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalPairInverse

/-! # Reverse the two adjacent insertions in a three-line window -/

noncomputable section
public section

open MeasureTheory Set Real
open scoped NNReal Interval

namespace HalfSpaceKPZ.Polymer

/-- Recover the intermediate second path after reversing the last
adjacent insertion. -/
@[expose] def oyGiventalRankThreeIntermediate (T : ℝ≥0) (X : Fin 3 → C(ℝ,ℝ))
    (y : Fin 2 → ℝ) : C(ℝ,ℝ) :=
  oyGiventalPairRecoverFresh T (X 1) (X 2) (y 1)

/-- Recover both lower paths by reversing the adjacent corrections
from right to left. -/
@[expose] def oyGiventalRankThreeRecoverLower (T : ℝ≥0) (X : Fin 3 → C(ℝ,ℝ))
    (y : Fin 2 → ℝ) : Fin 2 → C(ℝ,ℝ) :=
  ![oyGiventalPairRecoverLower T (X 0) (oyGiventalRankThreeIntermediate T X y) (y 0),
    oyGiventalPairRecoverLower T (X 1) (X 2) (y 1)]

private theorem oyGiventalPairRecoverFresh_zero (T : ℝ≥0) (u v : C(ℝ,ℝ)) (y : ℝ) :
    oyGiventalPairRecoverFresh T u v y 0 = u 0 := by
  change u 0-log (oyGiventalPairInverseMass T u v y 0/oyGiventalPairInverseMass T u v y 0) = u 0
  rw [div_self (oyGiventalPairInverseMass_pos T u v y 0).ne',log_one,sub_zero]

private theorem finiteInsertionCorrection_eqOn {T : ℝ} (d d' y : C(ℝ,ℝ))
    (h : EqOn d d' (Icc 0 T)) : EqOn (finiteInsertionCorrection d y) (finiteInsertionCorrection d' y) (Icc 0 T) := by
  intro s hs
  rw [finiteInsertionCorrection_apply,finiteInsertionCorrection_apply,max_eq_right hs.1]
  congr 2
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hs.1] at hr
  change exp (y r-d r) = exp (y r-d' r)
  rw [h ⟨hr.1,hr.2.trans hs.2⟩]

/-- Starting from three observed paths and a lower terminal row, the
backward substitutions reconstruct a valid original insertion and
all of its initial and terminal left-link and Toda energies. -/
theorem oyGiventalRankThreeRecover_leftAction (T : ℝ≥0) (X : Fin 3 → C(ℝ,ℝ)) (y : Fin 2 → ℝ) :
    let Y := oyGiventalRankThreeRecoverLower T X y
    (∀ i, Y i T = y i) ∧
      exp (X 1 0-Y 0 0)+exp (X 2 0-Y 1 0)+(∫ s in 0..(T:ℝ), exp (Y 1 s-Y 0 s)) =
        exp (X 1 T-y 0)+exp (X 2 T-y 1)+
          (∫ s in 0..(T:ℝ), exp (X 1 s-X 0 s))+(∫ s in 0..(T:ℝ), exp (X 2 s-X 1 s)) := by
  intro Y
  let U₂ := oyGiventalRankThreeIntermediate T X y
  let d := oyGiventalPairRecoverFresh T (X 0) U₂ (y 0)
  let L₁ := finiteInsertionCorrection d (Y 0)
  let U₂' := finiteInsertionDriver (X 1 0) (Y 0-L₁)
  let L₂ := finiteInsertionCorrection U₂ (Y 1)
  let L₂' := finiteInsertionCorrection U₂' (Y 1)
  let init (i : Fin 3) := X i 0
  let W := oyGiventalFiniteInsertion 2 init Y d
  have hu : U₂ 0 = X 1 0 := oyGiventalPairRecoverFresh_zero _ _ _ _
  have hd : finiteInsertionDriver (X 0 0) d = d := by
    ext s
    rw [finiteInsertionDriver_apply]
    have hd₀ : d 0 = X 0 0 := oyGiventalPairRecoverFresh_zero _ _ _ _
    rw [hd₀]
    ring
  have h₁ (s : ℝ) (hs : s ∈ Icc 0 (T:ℝ)) : (d+L₁) s = X 0 s ∧ U₂' s = U₂ s ∧ Y 0 T = y 0 := by
    have h := oyGiventalPairRecover_backward T (X 0) U₂ (y 0) hs
    rw [hu] at h
    exact h
  have h₂ (s : ℝ) (hs : s ∈ Icc 0 (T:ℝ)) :
      (U₂+L₂) s = X 1 s ∧ (finiteInsertionDriver (X 2 0) (Y 1-L₂)) s = X 2 s ∧ Y 1 T = y 1 :=
    oyGiventalPairRecover_backward T (X 1) (X 2) (y 1) hs
  have hL₂ : EqOn L₂' L₂ (Icc 0 (T:ℝ)) :=
    finiteInsertionCorrection_eqOn U₂' U₂ (Y 1) (fun s hs ↦ (h₁ s hs).2.1)
  have hW :
      W 0 = d+L₁ ∧ W 1 = U₂'+L₂' ∧ W 2 = finiteInsertionDriver (X 2 0) (Y 1-L₂') := by
    have h := oyGiventalFiniteInsertion_rankThree_paths init Y d
    change W 0 = finiteInsertionDriver (X 0 0) d +
          finiteInsertionCorrection (finiteInsertionDriver (X 0 0) d) (Y 0) ∧
        _ at h
    rw [hd] at h
    exact h
  have hsT : (T:ℝ) ∈ Icc 0 (T:ℝ) := ⟨T.coe_nonneg,le_rfl⟩
  have hy (i : Fin 2) : Y i T = y i := by
    fin_cases i
    · exact (h₁ T hsT).2.2
    · exact (h₂ T hsT).2.2
  have hEq (i : Fin 3) : EqOn (W i) (X i) (Icc 0 (T:ℝ)) := by
    intro s hs
    fin_cases i
    · change W 0 s = X 0 s
      rw [hW.1]
      exact (h₁ s hs).1
    · change W 1 s = X 1 s
      rw [hW.2.1,add_apply,(h₁ s hs).2.1,hL₂ hs]
      exact (h₂ s hs).1
    · change W 2 s = X 2 s
      rw [hW.2.2,finiteInsertionDriver_apply]
      simp only [sub_apply,finiteInsertionCorrection_zero,L₂',sub_zero]
      rw [hL₂ hs]
      have h := (h₂ s hs).2.1
      rw [finiteInsertionDriver_apply] at h
      simp only [sub_apply,finiteInsertionCorrection_zero,L₂,sub_zero] at h
      exact h
  refine ⟨hy,?_⟩
  have hLeft := oyGiventalFiniteInsertion_rankThree_leftAction init Y d T.coe_nonneg
  change exp (X 1 0-Y 0 0)+exp (X 2 0-Y 1 0)+(∫ s in 0..(T:ℝ), exp (Y 1 s-Y 0 s)) =
      exp (W 1 T-Y 0 T)+exp (W 2 T-Y 1 T)+
        (∫ s in 0..(T:ℝ), exp (W 1 s-W 0 s))+(∫ s in 0..(T:ℝ), exp (W 2 s-W 1 s)) at hLeft
  rw [hEq 1 hsT,hEq 2 hsT,hy 0,hy 1] at hLeft
  have hAct (i j : Fin 3) : (∫ s in 0..(T:ℝ), exp (W i s-W j s)) =
      ∫ s in 0..(T:ℝ), exp (X i s-X j s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le T.coe_nonneg] at hs
    change exp (W i s-W j s) = exp (X i s-X j s)
    rw [hEq i hs,hEq j hs]
  rwa [hAct 1 0,hAct 2 1] at hLeft

end HalfSpaceKPZ.Polymer

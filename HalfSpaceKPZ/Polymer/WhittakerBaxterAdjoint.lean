module

public import HalfSpaceKPZ.Polymer.WhittakerOddBoundary
import Mathlib.MeasureTheory.Integral.Pi

/-! # The adjoint Baxter intertwiner by a reflection of the positive rows -/

noncomputable section

public section

open MeasureTheory

namespace HalfSpaceKPZ.Polymer

@[expose] def whittakerLogReflect {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun i ↦ -x i.rev

@[expose] def whittakerLogReflectEquiv (n : ℕ) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) Fin.revPerm.symm).trans (MeasurableEquiv.neg _)

theorem whittakerLogReflectEquiv_apply {n : ℕ} (x : Fin n → ℝ) :
    whittakerLogReflectEquiv n x = whittakerLogReflect x := by
  funext i
  have h := MeasurableEquiv.piCongrLeft_apply_apply
    (Fin.revPerm (n := n)).symm (β := fun _ ↦ ℝ) x (Fin.revPerm i)
  change -((MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) Fin.revPerm.symm) x i) = -x i.rev
  exact congrArg Neg.neg (by
    simpa only [Fin.revPerm_symm,Fin.revPerm_apply,Fin.rev_rev] using h)

theorem measurePreserving_whittakerLogReflectEquiv (n : ℕ) :
    MeasurePreserving (whittakerLogReflectEquiv n) volume volume := by
  unfold whittakerLogReflectEquiv
  exact (Measure.measurePreserving_neg _).comp
    (volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) Fin.revPerm.symm)

private theorem rev_castSucc' {n : ℕ} (i : Fin n) : i.castSucc.rev = i.rev.succ := by
  apply Fin.ext
  simp only [Fin.val_rev,Fin.val_castSucc,Fin.val_succ]
  omega

private theorem rev_succ' {n : ℕ} (i : Fin n) : i.succ.rev = i.rev.castSucc := by
  apply Fin.ext
  simp only [Fin.val_rev,Fin.val_castSucc,Fin.val_succ]
  omega

private theorem sum_log_reflect {n : ℕ} (x : Fin n → ℝ) :
    (∑ i, whittakerLogReflect x i) = -(∑ i, x i) := by
  unfold whittakerLogReflect
  rw [Finset.sum_neg_distrib]
  congr 1
  exact Equiv.sum_comp Fin.revPerm x

private theorem giventalEnergy_reflect {n : ℕ} (x : Fin (n+1) → ℝ) (y : Fin n → ℝ) :
    (∑ i : Fin n, ((Real.exp (whittakerLogReflect y i))/Real.exp (whittakerLogReflect x i.castSucc)+
      Real.exp (whittakerLogReflect x i.succ)/Real.exp (whittakerLogReflect y i))) =
    ∑ i : Fin n, (Real.exp (y i)/Real.exp (x i.castSucc)+Real.exp (x i.succ)/Real.exp (y i)) := by
  simp only [whittakerLogReflect,rev_castSucc',rev_succ',← Real.exp_sub]
  simp_rw [show ∀ a b : ℝ, -a - -b = b-a by intros; ring]
  calc
    _ = ∑ i : Fin n, (Real.exp (y i.rev-x i.rev.castSucc)+Real.exp (x i.rev.succ-y i.rev)) :=
      Finset.sum_congr rfl fun _ _ ↦ add_comm _ _
    _ = _ := by
      simpa only [Fin.revPerm_apply] using Equiv.sum_comp (Fin.revPerm (n := n))
        (fun i ↦ Real.exp (y i-x i.castSucc)+Real.exp (x i.succ-y i))

theorem whittakerGiventalLink_log_reflect {n : ℕ} (p : ℂ)
    (x : Fin (n+1) → ℝ) (y : Fin n → ℝ) :
    whittakerGiventalLink p (whittakerLogCoordinates (whittakerLogReflect x))
        (whittakerLogCoordinates (whittakerLogReflect y)) =
      whittakerGiventalLink (-p) (whittakerLogCoordinates x) (whittakerLogCoordinates y) := by
  simp only [whittakerGiventalLink,whittakerLogCoordinates,Real.log_exp,sum_log_reflect,
    giventalEnergy_reflect,Complex.ofReal_sub,Complex.ofReal_neg]
  congr 1
  ring

private theorem baxter_energy_sum {n : ℕ} (x z : Fin (n+1) → ℝ) :
    (∑ i, (Real.exp (z i)/Real.exp (x i)+if i.val = 0 then 0 else
      Real.exp (x i)/Real.exp (z (previousIndex i)))) =
      (∑ i, Real.exp (z i)/Real.exp (x i))+(∑ i : Fin n, Real.exp (x i.succ)/Real.exp (z i.castSucc)) := by
  rw [Finset.sum_add_distrib,Fin.sum_univ_succ (fun i => if i.val = 0 then (0:ℝ) else
      Real.exp (x i)/Real.exp (z (previousIndex i)))]
  have hpred (i : Fin n) : previousIndex i.succ = i.castSucc := Fin.ext (by simp [previousIndex])
  simp [hpred]

theorem whittakerBaxterKernel_log_reflect {n : ℕ} (p : ℂ) (x z : Fin (n+1) → ℝ) :
    whittakerBaxterKernel p (whittakerLogCoordinates (whittakerLogReflect z))
        (whittakerLogCoordinates (whittakerLogReflect x)) =
      whittakerBaxterKernel p (whittakerLogCoordinates x) (whittakerLogCoordinates z) := by
  simp only [whittakerBaxterKernel,whittakerLogCoordinates,Real.log_exp,sum_log_reflect,baxter_energy_sum,
    Complex.ofReal_sub,Complex.ofReal_neg]
  congr 1
  have h₁ :
      (∑ i, Real.exp (whittakerLogReflect x i)/Real.exp (whittakerLogReflect z i)) =
        ∑ i, Real.exp (z i)/Real.exp (x i) := by
    simp only [whittakerLogReflect,← Real.exp_sub]
    simp_rw [show ∀ a b : ℝ, -a - -b = b-a by intros; ring]
    simpa only [Fin.revPerm_apply] using Equiv.sum_comp (Fin.revPerm (n := n+1))
      (fun i ↦ Real.exp (z i-x i))
  have h₂ :
      (∑ i : Fin n, Real.exp (whittakerLogReflect z i.succ)/Real.exp (whittakerLogReflect x i.castSucc)) =
        ∑ i : Fin n, Real.exp (x i.succ)/Real.exp (z i.castSucc) := by
    simp only [whittakerLogReflect,rev_castSucc',rev_succ',← Real.exp_sub]
    simp_rw [show ∀ a b : ℝ, -a - -b = b-a by intros; ring]
    simpa only [Fin.revPerm_apply] using Equiv.sum_comp (Fin.revPerm (n := n))
      (fun i ↦ Real.exp (x i.succ-z i.castSucc))
  rw [h₁,h₂]
  ring

/-- Transpose the Baxter rank intertwiner by reversing and inverting all
positive coordinates. Its Gamma factor is the difference of characters
because the Givental character changes sign. -/
theorem integral_whittakerBaxter_adjoint_mul_GiventalLink {n : ℕ}
    (p q : ℂ) (hpq : 0 < (p-q).re) (z : Fin (n+2) → ℝ) (y : Fin (n+1) → ℝ) :
    (∫ x : Fin (n+2) → ℝ, whittakerBaxterKernel p (whittakerLogCoordinates x) (whittakerLogCoordinates z) *
      whittakerGiventalLink q (whittakerLogCoordinates x) (whittakerLogCoordinates y)) =
      Complex.Gamma (p-q) *
        ∫ u : Fin (n+1) → ℝ, whittakerGiventalLink q (whittakerLogCoordinates z) (whittakerLogCoordinates u) *
          whittakerBaxterKernel p (whittakerLogCoordinates y) (whittakerLogCoordinates u) := by
  have h := integral_whittakerBaxter_mul_GiventalLink p (-q) (by simpa only [sub_eq_add_neg] using hpq)
    (whittakerLogCoordinates (whittakerLogReflect z)) (whittakerLogCoordinates (whittakerLogReflect y))
    (fun _ ↦ Real.exp_pos _) (fun _ ↦ Real.exp_pos _)
  let L (x : Fin (n+2) → ℝ) :=
    whittakerBaxterKernel p (whittakerLogCoordinates (whittakerLogReflect z)) (whittakerLogCoordinates x) *
      whittakerGiventalLink (-q) (whittakerLogCoordinates x) (whittakerLogCoordinates (whittakerLogReflect y))
  let R (u : Fin (n+1) → ℝ) :=
    whittakerGiventalLink (-q) (whittakerLogCoordinates (whittakerLogReflect z)) (whittakerLogCoordinates u) *
      whittakerBaxterKernel p (whittakerLogCoordinates u) (whittakerLogCoordinates (whittakerLogReflect y))
  change (∫ x, L x) = Complex.Gamma (p+-q)*(∫ u, R u) at h
  rw [← (measurePreserving_whittakerLogReflectEquiv (n+2)).integral_comp' L,
    ← (measurePreserving_whittakerLogReflectEquiv (n+1)).integral_comp' R] at h
  simpa only [L,R,whittakerLogReflectEquiv_apply,whittakerBaxterKernel_log_reflect,
    whittakerGiventalLink_log_reflect,neg_neg,sub_eq_add_neg] using h

end HalfSpaceKPZ.Polymer

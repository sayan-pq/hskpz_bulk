module

public import HalfSpaceKPZ.Polymer.HermiteUnboundedPropagation
public import HalfSpaceKPZ.Polymer.HermiteOrnsteinUhlenbeck

/-! # Closed extended Hermite kernel from the unbounded pairing -/

noncomputable section

public section

open MeasureTheory Real Set Matrix

namespace HalfSpaceKPZ.Polymer

/-- The unshifted extended Hermite kernel on physical observation coordinates. -/
@[expose] def unshiftedExtendedHermiteKernel {k : ℕ} (n : ℕ) (t : Fin (k+1) → ℝ)
    (p q : Fin (k+1) × ℝ) : ℝ :=
  (∑ i : Fin n, exp ((i.val:ℝ)*(t p.1-t q.1)) *
    gaussianHermiteFunction i.val p.2 * gaussianHermiteFunction i.val q.2) -
      if p.1 < q.1 then symmetricMehlerKernel (t q.1-t p.1) p.2 q.2 else 0

private theorem symmetricMehlerKernel_symm_pos {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    symmetricMehlerKernel h x y = symmetricMehlerKernel h y x := by
  rw [symmetricMehlerKernel_eq_gaussian hh x y, symmetricMehlerKernel_eq_gaussian hh y x]
  congr 2
  ring

section Times

variable {k : ℕ} (t : Fin (k+1) → ℝ) (ht : StrictMono t) (r : ℕ → Ioo (0:ℝ) 1)
  (hStep : ∀ p q : Fin (k+1), q.val = p.val+1 → -Real.log (r p.val) = t q-t p)

include ht hStep in
private theorem propagatedTerminal_hermite (n : ℕ) (i : Fin n) (p : Fin (k+1) × ℝ) :
    propagatedTerminal (hermiteObservationMeasure k) (labelledStepKernel (ouMehlerPropagator r)) k
      (fun j : Fin n ↦ labelledMode k (gaussianHermiteFunction j.val)) i p =
      exp (-(i.val:ℝ)*(t (Fin.last k)-t p.1))*gaussianHermiteFunction i.val p.2 := by
  let e := Fin.last k
  let ψ := gaussianHermiteFunction i.val
  let f (q : Fin (k+1) × ℝ) :=
    (if p.1 < q.1 then symmetricMehlerKernel (t q.1-t p.1) p.2 q.2 else 0)*labelledMode k ψ q
  have hf (q : Fin (k+1) × ℝ) (hq : q.1 ≠ e) : f q = 0 := by
    have hn : q.1.val ≠ k := fun he ↦ hq (Fin.ext he)
    simp only [f,labelledMode,ite_eq_right hn,mul_zero]
  unfold propagatedTerminal
  simp_rw [propagationSum_hermiteObservationMeasure_eq_mehler t ht r hStep]
  change labelledMode k ψ p + (∫ q, f q ∂hermiteObservationMeasure k) = _
  rw [integral_hermiteObservationMeasure_single e f hf]
  by_cases hp : p.1 < e
  · have hpn : p.1.val ≠ k := fun he ↦ hp.ne (Fin.ext he)
    simp only [labelledMode,ite_eq_right hpn,zero_add,f,hp,ite_true,e,Fin.val_last]
    rw [integral_symmetricMehlerKernel_mul_gaussianHermiteFunction i.val (sub_pos.mpr (ht hp)) p.2]
    simp only [neg_mul,e]
  · have he : p.1 = e := le_antisymm (Fin.le_last _) (le_of_not_gt hp)
    simp [labelledMode, f, he, e, ψ]

include ht hStep in
private theorem propagatedInitial_hermite (n : ℕ) (i : Fin n) (p : Fin (k+1) × ℝ) :
    propagatedInitial (hermiteObservationMeasure k) (labelledStepKernel (ouMehlerPropagator r)) k
      (fun j : Fin n ↦ labelledMode 0 (gaussianHermiteFunction j.val)) i p =
      exp (-(i.val:ℝ)*(t p.1-t 0))*gaussianHermiteFunction i.val p.2 := by
  let ψ := gaussianHermiteFunction i.val
  let f (q : Fin (k+1) × ℝ) :=
    labelledMode 0 ψ q*(if q.1 < p.1 then symmetricMehlerKernel (t p.1-t q.1) q.2 p.2 else 0)
  have hf (q : Fin (k+1) × ℝ) (hq : q.1 ≠ 0) : f q = 0 := by
    have hn : q.1.val ≠ 0 := fun he ↦ hq (Fin.ext he)
    simp only [f,labelledMode,ite_eq_right hn,zero_mul]
  unfold propagatedInitial
  simp_rw [propagationSum_hermiteObservationMeasure_eq_mehler t ht r hStep]
  change labelledMode 0 ψ p + (∫ q, f q ∂hermiteObservationMeasure k) = _
  rw [integral_hermiteObservationMeasure_single 0 f hf]
  by_cases hp : (0 : Fin (k+1)) < p.1
  · have hpn : p.1.val ≠ 0 := fun he ↦ hp.ne' (Fin.ext he)
    have hT := sub_pos.mpr (ht hp)
    simp only [labelledMode,ite_eq_right hpn,zero_add,f,hp,ite_true,Fin.val_zero]
    simp_rw [symmetricMehlerKernel_symm_pos hT _ p.2, mul_comm (ψ _)]
    rw [integral_symmetricMehlerKernel_mul_gaussianHermiteFunction i.val hT p.2]
    simp only [neg_mul]
  · have he : p.1 = 0 := le_antisymm (le_of_not_gt hp) (Fin.zero_le _)
    simp [f,labelledMode,he]
    rfl

include ht hStep in
private theorem propagationPairing_hermite_diagonal (n : ℕ) :
    propagationPairing (hermiteObservationMeasure k) (labelledStepKernel (ouMehlerPropagator r)) k
      (fun j : Fin n ↦ labelledMode 0 (gaussianHermiteFunction j.val))
      (fun j : Fin n ↦ labelledMode k (gaussianHermiteFunction j.val)) =
      diagonal (fun i : Fin n ↦ exp (-(i.val:ℝ)*(t (Fin.last k)-t 0))) := by
  ext i j
  simp only [propagationPairing,Matrix.of_apply,propagatedTerminal_hermite t ht r hStep]
  let f (p : Fin (k+1) × ℝ) := labelledMode 0 (gaussianHermiteFunction i.val) p *
    (exp (-(j.val:ℝ)*(t (Fin.last k)-t p.1))*gaussianHermiteFunction j.val p.2)
  have hf (p : Fin (k+1) × ℝ) (hp : p.1 ≠ 0) : f p = 0 := by
    have hn : p.1.val ≠ 0 := fun he ↦ hp (Fin.ext he)
    simp only [f,labelledMode,ite_eq_right hn,zero_mul]
  change (∫ p, f p ∂hermiteObservationMeasure k) = _
  rw [integral_hermiteObservationMeasure_single 0 f hf]
  simp only [f,labelledMode,Fin.val_zero,ite_true]
  simp_rw [mul_left_comm (gaussianHermiteFunction i.val _) _, integral_const_mul,
    integral_gaussianHermiteFunction_mul]
  by_cases h : i = j
  · subst j
    simp
  · have hVal : i.val ≠ j.val := fun he ↦ h (Fin.ext he)
    simp [h,hVal]

include ht hStep in
/-- Removing the symmetric cutoff recovers the closed unshifted extended
Hermite kernel from the two propagated endpoint modes. -/
theorem hermiteUnboundedWindowKernel_eq_unshifted (n : ℕ) :
    hermiteUnboundedWindowKernel n k r = unshiftedExtendedHermiteKernel n t := by
  funext p q
  unfold hermiteUnboundedWindowKernel compactExtendedKernel unshiftedExtendedHermiteKernel
  simp only [propagatedTerminal_hermite t ht r hStep, propagatedInitial_hermite t ht r hStep,
    propagationPairing_hermite_diagonal t ht r hStep, propagationSum_hermiteObservationMeasure_eq_mehler t ht r hStep]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.inv_diagonal, Finset.sum_eq_single i]
  · let a (i : Fin n) := exp (-(i.val:ℝ)*(t (Fin.last k)-t 0))
    let b (i : Fin n) := exp (-(-(i.val:ℝ)*(t (Fin.last k)-t 0)))
    let u := Units.mkOfMulEqOne a b (by funext i; simp [a,b,← exp_add])
    have hInv : Ring.inverse a = b := Ring.inverse_unit u
    rw [Matrix.diagonal_apply_eq,show Ring.inverse (fun i : Fin n ↦
      exp (-(i.val:ℝ)*(t (Fin.last k)-t 0))) = b from hInv]
    unfold b
    calc
      _ = exp ((-(i.val:ℝ)*(t (Fin.last k)-t p.1)) +
          -(-(i.val:ℝ)*(t (Fin.last k)-t 0)) + (-(i.val:ℝ)*(t q.1-t 0))) *
          gaussianHermiteFunction i.val p.2 * gaussianHermiteFunction i.val q.2 := by
        simp only [exp_add]
        ring
      _ = _ := by
        congr 3
        ring
  · intro j _ hj
    rw [Matrix.diagonal_apply_ne _ hj.symm,zero_mul]
  · simp

end Times

end HalfSpaceKPZ.Polymer

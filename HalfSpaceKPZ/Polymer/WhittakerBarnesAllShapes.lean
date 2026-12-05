module

public import HalfSpaceKPZ.Polymer.WhittakerBarnesContinuity
import Mathlib.Algebra.Order.Floor.Semiring

/-! # The Barnes evaluation for all positive shapes -/

public section

open Finset Matrix MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

private noncomputable def whittakerBarnesDetValue {n : ℕ} (a b : Fin (n+1) → ℝ) (t : ℝ) : ℂ :=
  (2*(π:ℂ)*Complex.I)^(spectrumPairs (n+1)).card *
    (∏ i : Fin (n+1), ∏ j : Fin (n+1), Complex.Gamma ((a j:ℂ)+(b i:ℂ))) *
    Complex.exp (whittakerBarnesAbelExponent a b t:ℂ)

private theorem whittakerBarnesDetValue_update_right {n : ℕ} (a b : Fin (n+1) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (i : Fin (n+1)) (t : ℝ) :
    whittakerBarnesDetValue a (Function.update b i (b i+1)) t = whittakerBarnesDetValue a b t*
      (((exp t:ℂ)/(1+(exp t:ℂ)))*∏ j, ((b i:ℂ)+(a j:ℂ))) := by
  let B := Function.update b i (b i+1)
  let G (q : ℝ) := ∏ j, Complex.Gamma ((a j:ℂ)+(q:ℂ))
  let F := G ∘ b
  have hInc : G (b i+1) = (∏ j, ((b i:ℂ)+(a j:ℂ)))*G (b i) := by
    have hΓ (j : Fin (n+1)) : Complex.Gamma ((a j:ℂ)+((b i+1:ℝ):ℂ)) =
        ((b i:ℂ)+(a j:ℂ))*Complex.Gamma ((a j:ℂ)+(b i:ℂ)) := by
      have hn : (a j:ℂ)+(b i:ℂ) ≠ 0 := by
        exact_mod_cast (show a j+b i ≠ 0 from (add_pos (ha j) (hb i)).ne')
      rw [Complex.ofReal_add,Complex.ofReal_one,← add_assoc,Complex.Gamma_add_one _ hn,add_comm (a j:ℂ)]
    simp only [G,hΓ,prod_mul_distrib]
  have hFun : (fun j ↦ G (B j)) = Function.update F i (G (b i+1)) := by
    funext j
    by_cases h : j=i <;> simp [B,F,h]
  have hP : (∏ j, G (B j)) = (∏ j, ((b i:ℂ)+(a j:ℂ)))*∏ j, G (b j) := by
    rw [hFun,prod_update_of_mem (mem_univ i),Finset.sdiff_singleton_eq_erase,hInc,mul_assoc]
    have h := mul_prod_erase (Finset.univ : Finset (Fin (n+1))) (fun j ↦ G (b j)) (mem_univ i)
    exact congrArg ((∏ j, ((b i:ℂ)+(a j:ℂ)))*·) h
  have hS : ∑ j, B j = (∑ j, b j)+1 := by
    dsimp only [B]
    rw [sum_update_of_mem (mem_univ i),Finset.sdiff_singleton_eq_erase,add_right_comm,
      Finset.add_sum_erase _ _ (mem_univ i)]
  have hAbel : whittakerBarnesAbelExponent a B t =
      whittakerBarnesAbelExponent a b t+(t-log (1+exp t)) := by
    unfold whittakerBarnesAbelExponent
    rw [hS]
    ring
  change (2*(π:ℂ)*Complex.I)^_*(∏ j, G (B j))*Complex.exp (whittakerBarnesAbelExponent a B t:ℂ) = _
  rw [hP,hAbel,← Complex.ofReal_exp,Real.exp_add,Real.exp_sub,Real.exp_log (by positivity : 0 < 1+exp t)]
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_exp]
  unfold whittakerBarnesDetValue G
  ring

private theorem det_whittakerBarnesMomentMatrix_eq_of_nat_increment {n : ℕ}
    (a b₀ : Fin (n+1) → ℝ) (ha : ∀ i, 0 < a i) (hb₀ : ∀ i, 0 < b₀ i)
    (hWidth : ∀ i j, b₀ i-b₀ j < 1) (t : ℝ) (k : Fin (n+1) → ℕ) :
    let b (i : Fin (n+1)) := b₀ i+(k i:ℝ)
    (whittakerBarnesMomentMatrix a b t).det = whittakerBarnesDetValue a b t := by
  dsimp only
  generalize hN : ∑ i, k i = N
  induction N using Nat.strong_induction_on generalizing k with
  | ind N ih =>
    by_cases hK : ∀ i, k i = 0
    · have hEq : (fun i ↦ b₀ i+(k i:ℝ)) = b₀ := by funext i; simp [hK i]
      rw [hEq]
      exact det_whittakerBarnesMomentMatrix_eq_of_width a b₀ ha hb₀ hWidth t
    · push Not at hK
      obtain ⟨i,hi⟩ := hK
      let l := Function.update k i (k i-1)
      let b (j : Fin (n+1)) := b₀ j+(l j:ℝ)
      have hSum : (∑ j, l j)+1 = ∑ j, k j := by
        dsimp only [l]
        rw [Finset.sum_update_of_mem (mem_univ i),Finset.sdiff_singleton_eq_erase,add_right_comm]
        rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi),Finset.add_sum_erase _ _ (mem_univ i)]
      have hEq : (fun j ↦ b₀ j+(k j:ℝ)) = Function.update b i (b i+1) := by
        funext j
        by_cases hj : j=i
        · subst j
          simp only [Function.update_self,b,l,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hi),Nat.cast_one]
          ring
        · simp [b,l,Function.update_of_ne hj]
      have hL : (∑ j, l j) < N := by omega
      have hb (j : Fin (n+1)) : 0 < b j := add_pos_of_pos_of_nonneg (hb₀ j) (Nat.cast_nonneg _)
      have hB : (whittakerBarnesMomentMatrix a b t).det = whittakerBarnesDetValue a b t := ih _ hL l rfl
      rw [hEq,det_whittakerBarnesMomentMatrix_update_right a b ha hb i t,
        whittakerBarnesDetValue_update_right a b ha hb i t,hB]

/-- The Barnes determinant evaluation for arbitrary positive shapes. -/
theorem det_whittakerBarnesMomentMatrix_eq_of_pos {n : ℕ} (a b : Fin (n+1) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (t : ℝ) :
    (whittakerBarnesMomentMatrix a b t).det =
      (2*(π:ℂ)*Complex.I)^(spectrumPairs (n+1)).card *
        (∏ i : Fin (n+1), ∏ j : Fin (n+1), Complex.Gamma ((a j:ℂ)+(b i:ℂ))) *
      Complex.exp (whittakerBarnesAbelExponent a b t:ℂ) := by
  let k (i : Fin (n+1)) := ⌈b i⌉₊-1
  let b₀ (i : Fin (n+1)) := b i-(k i:ℝ)
  have hK (i : Fin (n+1)) : (k i:ℝ) = (⌈b i⌉₊:ℝ)-1 := by
    simp [k,Nat.cast_sub (Nat.one_le_ceil_iff.mpr (hb i))]
  have hB (i : Fin (n+1)) : 0 < b₀ i ∧ b₀ i ≤ 1 := by
    dsimp only [b₀]
    rw [hK i]
    exact ⟨by linarith [Nat.ceil_lt_add_one (hb i).le],by linarith [Nat.le_ceil (b i)]⟩
  have hWidth (i j : Fin (n+1)) : b₀ i-b₀ j < 1 := by linarith [(hB i).2,(hB j).1]
  have h := det_whittakerBarnesMomentMatrix_eq_of_nat_increment a b₀ ha (fun i ↦ (hB i).1) hWidth t k
  simpa only [b₀,sub_add_cancel,whittakerBarnesDetValue] using h

/-- Barnes' integral under the Sklyanin measure for all positive shapes. -/
theorem integral_whittakerBarnes_eq_of_pos {n : ℕ} (a b : Fin (n+1) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (t : ℝ) :
    (∫ ξ : Fin (n+1) → ℝ, (∏ i, Complex.exp ((t:ℂ)*(ξ i:ℂ)*Complex.I)*
        whittakerBarnesGammaProduct a b ((ξ i:ℂ)*Complex.I)) ∂whittakerSklyaninMeasure n) =
      (∏ i : Fin (n+1), ∏ j : Fin (n+1), Complex.Gamma ((a j:ℂ)+(b i:ℂ))) *
        Complex.exp (whittakerBarnesAbelExponent a b t:ℂ) := by
  rw [integral_whittakerBarnes_eq_moment_det a b ha hb,det_whittakerBarnesMomentMatrix_eq_of_pos a b ha hb]
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  apply (div_eq_iff (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num) hπ) Complex.I_ne_zero))).mpr
  ring

end HalfSpaceKPZ.Polymer

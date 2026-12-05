module

public import HalfSpaceKPZ.Polymer.WhittakerBarnesODE
public import HalfSpaceKPZ.Polymer.WhittakerBarnesResidues
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-! # Evaluation of the Whittaker Barnes moment determinant -/

public section

open Finset Filter Matrix MeasureTheory Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem exists_whittakerBarnes_right_line {n : ℕ} (b : Fin (n+1) → ℝ)
    (hWidth : ∀ i j, b i-b j < 1) : ∃ c, (∀ i, b i < c) ∧ (∀ i, c < b i+1) := by
  let L := Finset.univ.sup' univ_nonempty b
  let U := Finset.univ.inf' univ_nonempty (fun i ↦ b i+1)
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (n+1))) b
  obtain ⟨j,_,hj⟩ := exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin (n+1))) (fun j ↦ b j+1)
  have hLU : L < U := by
    change L = b i at hi
    change U = b j+1 at hj
    rw [hi,hj]
    linarith [hWidth i j]
  obtain ⟨c,hLc,hcU⟩ := exists_between hLU
  exact ⟨c,fun i ↦ (le_sup' b (mem_univ i)).trans_lt hLc,
    fun i ↦ hcU.trans_le (inf'_le (fun j ↦ b j+1) (mem_univ i))⟩

private theorem tendsto_whittakerBarnesMomentAt_mul_residue_scale {n : ℕ}
    (a b : Fin (n+1) → ℝ) (k : ℕ) {θ c q : ℝ} (ha : ∀ i, 0 < a i+c)
    (hb : ∀ i, c < b i+1) (hc : ∀ i, b i < c) (hθ : |θ| ≤ n*π) (hq : q < c) :
    Tendsto (fun t : ℝ ↦ whittakerBarnesMomentAt a b k t θ c*Complex.exp (-(t:ℂ)*(q:ℂ))) atBot (𝓝 0) := by
  obtain ⟨C,hC,hB⟩ := exists_norm_whittakerBarnesMomentAt_first_strip_le a b k ha hb (fun i ↦ (hc i).ne') hθ
  have hT : Tendsto (fun t : ℝ ↦ exp (t*(c-q))) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const (sub_pos.mpr hq))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) (by simpa only [mul_zero] using hT.const_mul C)
  rw [norm_mul,Complex.norm_exp]
  have hE : (-(t:ℂ)*(q:ℂ)).re = -t*q := by simp [Complex.mul_re,Complex.neg_re]
  rw [hE]
  refine (mul_le_mul_of_nonneg_right (hB t) (exp_nonneg _)).trans_eq ?_
  rw [mul_assoc,← exp_add]
  congr 1
  congr 1
  ring

/-- Entrywise convergence of finite matrices gives convergence of their determinants. -/
theorem tendsto_det_of_entrywise {α ι : Type*} [Fintype ι] [DecidableEq ι]
    {l : Filter α} {M : α → Matrix ι ι ℂ} {A : Matrix ι ι ℂ}
    (h : ∀ i j, Tendsto (fun t ↦ M t i j) l (𝓝 (A i j))) :
    Tendsto (fun t ↦ (M t).det) l (𝓝 A.det) := by
  simp_rw [Matrix.det_apply']
  exact tendsto_finsetSum _ fun σ _ ↦ (tendsto_finsetProd _ fun i _ ↦ h (σ i) i).const_mul _

/-- The rotated Barnes determinant equals the product of the cross Gamma
factors times the Abel factor, with the first-pole normalization. -/
theorem det_whittakerBarnesMomentMatrix_eq {n : ℕ} (a b : Fin (n+1) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hInj : Function.Injective b)
    (hWidth : ∀ i j, b i-b j < 1) (t : ℝ) :
    (whittakerBarnesMomentMatrix a b t).det =
      (2*(π:ℂ)*Complex.I)^(spectrumPairs (n+1)).card *
        (∏ i : Fin (n+1), ∏ j : Fin (n+1), Complex.Gamma ((a j:ℂ)+(b i:ℂ))) *
      Complex.exp (whittakerBarnesAbelExponent a b t:ℂ) := by
  obtain ⟨C,hC⟩ := exists_det_whittakerBarnesMomentMatrix_eq a b ha hb
  obtain ⟨c,hc,hc'⟩ := exists_whittakerBarnes_right_line b hWidth
  have hc₀ : 0 < c := (hb 0).trans (hc 0)
  let M := whittakerBarnesMomentMatrix a b
  let T (s : ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := Matrix.of fun i j ↦
    whittakerBarnesMomentAt a b j.val s (whittakerBarnesRotation i) c
  let V := Matrix.vandermonde (fun j ↦ (b j:ℂ))
  let P (s : ℝ) := Matrix.diagonal (fun j ↦ Complex.exp ((s:ℂ)*(b j:ℂ)))
  let N (s : ℝ) := Matrix.diagonal (fun j ↦ Complex.exp (-(s:ℂ)*(b j:ℂ)))
  let E : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := Matrix.of fun i j ↦
    Complex.exp ((whittakerBarnesRotation i:ℂ)*(b j:ℂ)*Complex.I)*
      ((∏ k, Complex.Gamma ((a k:ℂ)+(b j:ℂ)))*whittakerBarnesNodeGamma b j)
  let R (s : ℝ) := (M s*V⁻¹)*N s
  have hV : IsUnit V.det := isUnit_iff_ne_zero.mpr <|
    Matrix.det_vandermonde_ne_zero_iff.mpr (Complex.ofReal_injective.comp hInj)
  have hPN (s : ℝ) : P s*N s = 1 := by
    simp only [P,N,Matrix.diagonal_mul_diagonal,← Complex.exp_add,neg_mul,add_neg_cancel,
      Complex.exp_zero,Matrix.diagonal_one]
  have hM (s : ℝ) : M s = E*P s*V+T s := by
    ext i j
    simp only [M,T,whittakerBarnesMomentMatrix,Matrix.of_apply,Matrix.add_apply]
    rw [Matrix.mul_apply]
    simp only [P,Matrix.mul_diagonal,V,Matrix.vandermonde_apply]
    rw [whittakerBarnesMomentAt_eq_add_firstResidues a b _ s _ ha hb hInj hc hc'
      (abs_whittakerBarnesRotation_le i),add_comm]
    congr 1
    apply sum_congr rfl
    intro k _
    simp only [E,Matrix.of_apply]
    rw [show ((s:ℂ)+(whittakerBarnesRotation i:ℂ)*Complex.I)*(b k:ℂ) =
      ((whittakerBarnesRotation i:ℂ)*(b k:ℂ)*Complex.I)+(s:ℂ)*(b k:ℂ) by ring,Complex.exp_add]
    ring
  have hR (s : ℝ) : R s = E+(T s*V⁻¹)*N s := by
    dsimp only [R]
    rw [hM s,Matrix.add_mul,Matrix.add_mul,Matrix.mul_nonsing_inv_cancel_right V (E*P s) hV,
      Matrix.mul_assoc E,hPN,Matrix.mul_one]
  have hEntry (i j : Fin (n+1)) : Tendsto (fun s ↦ ((T s*V⁻¹)*N s) i j) atBot (𝓝 0) := by
    simp only [N,Matrix.mul_diagonal]
    simp only [Matrix.mul_apply,Finset.sum_mul]
    convert (tendsto_finsetSum (Finset.univ : Finset (Fin (n+1))) fun k _ ↦
      ((tendsto_whittakerBarnesMomentAt_mul_residue_scale a b k.val (fun l ↦ by linarith [ha l])
        hc' hc (abs_whittakerBarnesRotation_le i) (hc j)).mul_const (V⁻¹ k j))) using 1
    · funext s
      refine sum_congr rfl fun k _ ↦ ?_
      dsimp only [T,Matrix.of_apply]
      ring
    · simp
  have hRlim (i j : Fin (n+1)) : Tendsto (fun s ↦ R s i j) atBot (𝓝 (E i j)) := by
    simp_rw [hR,Matrix.add_apply]
    simpa only [add_zero] using (hEntry i j).const_add (E i j)
  have hDetE := tendsto_det_of_entrywise hRlim
  have hFactor (s : ℝ) : (R s).det = C*V⁻¹.det*Complex.exp
      (-((((∑ i, a i)+∑ i, b i):ℝ):ℂ)*(log (1+exp s):ℂ)) := by
    dsimp only [R]
    rw [Matrix.det_mul,Matrix.det_mul,hC s]
    simp only [N,Matrix.det_diagonal,← Complex.exp_sum,← mul_sum]
    rw [show ∀ w x y z : ℂ, w*x*y*z = w*y*(x*z) from fun w x y z ↦ by ring,← Complex.exp_add]
    congr 2
    unfold whittakerBarnesAbelExponent
    push_cast
    ring
  have hLog : Tendsto (fun s : ℝ ↦ log (1+exp s)) atBot (𝓝 0) := by
    have h : Tendsto (fun s : ℝ ↦ 1+exp s) atBot (𝓝 1) := by
      simpa only [add_zero] using Real.tendsto_exp_atBot.const_add 1
    have h' := (continuousAt_log one_ne_zero).tendsto.comp h
    change Tendsto (fun s : ℝ ↦ log (1+exp s)) atBot (𝓝 (log 1)) at h'
    simpa only [log_one] using h'
  have hDetC : Tendsto (fun s ↦ (R s).det) atBot (𝓝 (C*V⁻¹.det)) := by
    simp_rw [hFactor]
    have h := ((Complex.continuous_ofReal.continuousAt.tendsto.comp hLog).const_mul
      (-((((∑ i, a i)+∑ i, b i):ℝ):ℂ)))
    simpa only [Function.comp_apply,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one] using
      ((Complex.continuous_exp.continuousAt.tendsto.comp h).const_mul (C*V⁻¹.det))
  have hDet : E.det = C*V⁻¹.det := tendsto_nhds_unique hDetE hDetC
  have hNorm : E.det*V.det = C := by
    rw [hDet,mul_assoc,Matrix.det_nonsing_inv_mul_det V hV,mul_one]
  have hEV : E*V = Matrix.of fun k p : Fin (n+1) ↦ ∑ i : Fin (n+1),
      Complex.exp ((whittakerBarnesRotation k:ℂ)*(b i:ℂ)*Complex.I)*(b i:ℂ)^p.val*
        ((∏ j, Complex.Gamma ((a j:ℂ)+(b i:ℂ)))*whittakerBarnesNodeGamma b i) := by
    ext k p
    simp only [Matrix.mul_apply,Matrix.of_apply,E,V,Matrix.vandermonde_apply]
    exact sum_congr rfl fun i _ ↦ by ring
  have hEval := det_whittakerBarnes_firstResidues a b hInj hWidth
  rw [← hEV,Matrix.det_mul,hNorm] at hEval
  rw [hC t,hEval]

/-- Barnes' integral under the Sklyanin measure, for distinct right
parameters lying in an interval of width less than one. -/
theorem integral_whittakerBarnes_eq {n : ℕ} (a b : Fin (n+1) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hInj : Function.Injective b)
    (hWidth : ∀ i j, b i-b j < 1) (t : ℝ) :
    (∫ ξ : Fin (n+1) → ℝ, (∏ i, Complex.exp ((t:ℂ)*(ξ i:ℂ)*Complex.I)*
        whittakerBarnesGammaProduct a b ((ξ i:ℂ)*Complex.I)) ∂whittakerSklyaninMeasure n) =
      (∏ i : Fin (n+1), ∏ j : Fin (n+1), Complex.Gamma ((a j:ℂ)+(b i:ℂ))) *
        Complex.exp (whittakerBarnesAbelExponent a b t:ℂ) := by
  rw [integral_whittakerBarnes_eq_moment_det a b ha hb,
    det_whittakerBarnesMomentMatrix_eq a b ha hb hInj hWidth]
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  apply (div_eq_iff (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num) hπ) Complex.I_ne_zero))).mpr
  ring

end HalfSpaceKPZ.Polymer

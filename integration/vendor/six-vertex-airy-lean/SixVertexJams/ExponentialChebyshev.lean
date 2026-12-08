import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Nonsingularity of a strictly ordered exponential matrix

Rolle's theorem eliminates the smallest exponential in each induction step.
-/

namespace SixVertexJams.Newton

open Matrix Set Finset
open scoped BigOperators

noncomputable section

private theorem expCombination_deriv {n : ℕ} (c b : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun z => ∑ j, c j * Real.exp (b j * z))
      (∑ j, (b j * c j) * Real.exp (b j * t)) t := by
  apply HasDerivAt.fun_sum
  intro j _
  have h := (((hasDerivAt_id t).const_mul (b j)).exp).const_mul (c j)
  simp only [id_eq, mul_one] at h
  convert h using 1 <;> ring

/-- An exponential sum with increasing exponents that vanishes at as
many distinct real points as it has exponents must have zero coefficients. -/
theorem expCombination_eq_zero {n : ℕ} (x b c : Fin n → ℝ)
    (hx : StrictMono x) (hb : StrictMono b)
    (hz : ∀ i, (∑ j, c j * Real.exp (b j * x i)) = 0) :
    ∀ j, c j = 0 := by
  induction n with
  | zero => intro j; exact Fin.elim0 j
  | succ n ih =>
    let b₀ := b 0
    let r (j : Fin (n + 1)) := b j - b₀
    let F (t : ℝ) := ∑ j, c j * Real.exp (r j * t)
    let G (t : ℝ) := ∑ j, (r j * c j) * Real.exp (r j * t)
    have hF (i : Fin (n + 1)) : F (x i) = 0 := by
      calc
        F (x i) = Real.exp (-b₀ * x i) * (∑ j, c j * Real.exp (b j * x i)) := by
          unfold F
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [← mul_assoc, mul_comm (Real.exp _) (c j), mul_assoc, ← Real.exp_add]
          congr 2
          unfold r
          ring
        _ = 0 := by rw [hz i, mul_zero]
    have hD (t : ℝ) : HasDerivAt F (G t) t := expCombination_deriv c r t
    have hRolle (i : Fin n) : ∃ t ∈ Ioo (x i.castSucc) (x i.succ), G t = 0 := by
      apply exists_hasDerivAt_eq_zero (hx (show i.castSucc < i.succ by change i.val < i.val + 1; omega))
      · exact fun z _ => (hD z).continuousAt.continuousWithinAt
      · rw [hF, hF]
      · exact fun z _ => hD z
    choose t ht hg using hRolle
    have htMono : StrictMono t := by
      intro i j hij
      have h : i.succ ≤ j.castSucc := by
        change i.val + 1 ≤ j.val
        omega
      exact (ht i).2.trans_le ((hx.monotone h).trans (ht j).1.le)
    let B (j : Fin n) := r j.succ
    let C (j : Fin n) := r j.succ * c j.succ
    have hB : StrictMono B := by
      intro i j hij
      exact sub_lt_sub_right (hb (Fin.succ_lt_succ_iff.mpr hij)) _
    have hCG (i : Fin n) : (∑ j, C j * Real.exp (B j * t i)) = 0 := by
      have h := hg i
      unfold G at h
      rw [Fin.sum_univ_succ] at h
      simpa only [r, b₀, sub_self, zero_mul, zero_add] using h
    have hC := ih t B C htMono hB hCG
    have hsucc (j : Fin n) : c j.succ = 0 := by
      have hr : 0 < r j.succ := sub_pos.mpr (hb (Fin.succ_pos j))
      exact (mul_eq_zero.mp (hC j)).resolve_left hr.ne'
    have hzero : c 0 = 0 := by
      have h := hz 0
      rw [Fin.sum_univ_succ] at h
      simp only [hsucc, zero_mul, Finset.sum_const_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right (Real.exp_pos _).ne'
    exact Fin.cases hzero hsucc

theorem det_exp_mul_ne_zero {n : ℕ} (x y : Fin n → ℝ) (hx : StrictMono x)
    (hy : StrictMono y) :
    Matrix.det (of fun i j => Real.exp (x i * y j) : Matrix (Fin n) (Fin n) ℝ) ≠ 0 := by
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j => Real.exp (x i * y j)
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det A).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro c d h
  have hz (i : Fin n) : (∑ j, (c j - d j) * Real.exp (y j * x i)) = 0 := by
    have hi := congrFun h i
    change (∑ j, Real.exp (x i * y j) * c j) = ∑ j, Real.exp (x i * y j) * d j at hi
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_comm (y _), mul_comm (c _), mul_comm (d _)]
    exact sub_eq_zero.mpr hi
  exact funext fun j => sub_eq_zero.mp (expCombination_eq_zero x y (fun j => c j - d j) hx hy hz j)

end

end SixVertexJams.Newton

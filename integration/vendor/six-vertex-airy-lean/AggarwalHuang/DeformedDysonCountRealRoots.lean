import AggarwalHuang.HeatHalflinePencil
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Real roots of the deformed count compression
-/

namespace AggarwalHuang

open Set MeasureTheory Matrix Polynomial
open SixVertexJams.Dyson

noncomputable section

/-- A vector of coefficients in the dual basis as an actual polynomial. -/
def dysonDualLinearPolynomial {n : ℕ} (t : ℝ) (x b : Fin n → ℝ) : Polynomial ℝ :=
  ∑ k : Fin n, Polynomial.monomial k.val (∑ j : Fin n, (dysonMomentMatrix t x)⁻¹ k j*b j)

theorem eval_dysonDualLinearPolynomial {n : ℕ} (t : ℝ) (x b : Fin n → ℝ) (y : ℝ) :
    (dysonDualLinearPolynomial t x b).eval y = ∑ j : Fin n, dysonDualPolynomial t x j y*b j := by
  simp only [dysonDualLinearPolynomial,eval_finsetSum,eval_monomial,dysonDualPolynomial,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem integral_heat_mul_dysonDualLinearPolynomial {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x : Fin n → ℝ} (hx : StrictMono x) (b : Fin n → ℝ) (i : Fin n) :
    Integrable (fun y => heatDensity t (y-x i)*(dysonDualLinearPolynomial t x b).eval y) volume ∧
      (∫ y, heatDensity t (y-x i)*(dysonDualLinearPolynomial t x b).eval y) = b i := by
  have he (y : ℝ) : heatDensity t (y-x i)*(dysonDualLinearPolynomial t x b).eval y =
      ∑ j : Fin n, (heatDensity t (y-x i)*dysonDualPolynomial t x j y)*b j := by
    rw [eval_dysonDualLinearPolynomial,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  have hI (j : Fin n) := (integrable_heatDensity_mul_dysonDual ht x i j).mul_const (b j)
  refine ⟨integrable_finsetSum _ (fun j _ => hI j),?_⟩
  rw [integral_finsetSum _ (fun j _ => hI j)]
  simp_rw [integral_mul_const,dysonDeformed_biorthogonal ht hx]
  exact congrFun (Matrix.one_mulVec b) i

theorem integral_heat_mul_dysonDualLinearPolynomial_Ioi {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x b : Fin n → ℝ) (s : ℝ) (i : Fin n) :
    (∫ y in Ioi s, heatDensity t (y-x i)*(dysonDualLinearPolynomial t x b).eval y) =
      (dysonCountCompression t x s *ᵥ b) i := by
  have he (y : ℝ) : heatDensity t (y-x i)*(dysonDualLinearPolynomial t x b).eval y =
      ∑ j : Fin n, (heatDensity t (y-x i)*dysonDualPolynomial t x j y)*b j := by
    rw [eval_dysonDualLinearPolynomial,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => ((integrable_heatDensity_mul_dysonDual ht x i j).mul_const (b j)).restrict)]
  simp_rw [integral_mul_const]
  rfl

/-- Real roots of the compression characteristic polynomial are strictly
between zero and one. Their dual-polynomial representatives have full
degree and simple real zeros off the threshold. -/
theorem dysonCountCompression_real_root {n : ℕ} {t : ℝ} (ht : 0 < t)
    {x : Fin n → ℝ} (hx : StrictMono x) (s lam : ℝ)
    (hroot : ((dysonCountCompression t x s).charpoly).IsRoot lam) :
    lam ∈ Ioo (0:ℝ) 1 ∧
      ∃ b : Fin n → ℝ, b ≠ 0 ∧
        dysonCountCompression t x s *ᵥ b = lam • b ∧
        let p := dysonDualLinearPolynomial t x b
        p.natDegree+1=n ∧ p.roots.card=p.natDegree ∧ p.roots.Nodup ∧ p.eval s ≠ 0 := by
  let C := dysonCountCompression t x s
  change C.charpoly.eval lam = 0 at hroot
  rw [Matrix.eval_charpoly] at hroot
  obtain ⟨b,hb,hbEq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hroot
  have hE : C *ᵥ b = lam • b := by
    change ((Matrix.diagonal fun _ : Fin n => lam)-C) *ᵥ b = 0 at hbEq
    rw [Matrix.sub_mulVec,Matrix.diagonal_const_mulVec,sub_eq_zero] at hbEq
    exact hbEq.symm
  let p := dysonDualLinearPolynomial t x b
  have hp (i : Fin n) := integral_heat_mul_dysonDualLinearPolynomial ht hx b i
  have hp₀ : p ≠ 0 := by
    intro h
    apply hb
    funext i
    have hEq := (hp i).2
    change (∫ y, heatDensity t (y-x i)*p.eval y) = b i at hEq
    change b i = 0
    simpa only [h,eval_zero,mul_zero,integral_zero] using hEq.symm
  have hDeg : p.natDegree < n := by
    refine (Polynomial.natDegree_lt_iff_degree_lt hp₀).mpr
      ((Polynomial.degree_lt_iff_coeff_zero _ _).mpr (fun k hk => ?_))
    unfold p dysonDualLinearPolynomial
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j _
    have hj : j.val ≠ k := ne_of_lt (j.isLt.trans_le hk)
    simp [Polynomial.coeff_monomial,hj,Ne.symm hj]
  have hFold (i : Fin n) : (fun y => heatDensity t (y-x i)*(heatHalflinePencilWeight s lam y*p.eval y)) =
      (Ioi s).indicator (fun y => heatDensity t (y-x i)*p.eval y) -
        (fun y => lam*(heatDensity t (y-x i)*p.eval y)) := by
    funext y
    unfold heatHalflinePencilWeight
    by_cases hy : s < y
    · simp only [hy,if_true,Pi.sub_apply,indicator_of_mem (mem_Ioi.mpr hy)]
      ring
    · rw [if_neg hy,Pi.sub_apply,indicator_of_notMem (show y ∉ Ioi s from hy)]
      ring
  have hI (i : Fin n) : Integrable (fun y => heatDensity t (y-x i)*(heatHalflinePencilWeight s lam y*p.eval y))
      volume := by
    rw [hFold]
    exact ((hp i).1.indicator measurableSet_Ioi).sub ((hp i).1.const_mul lam)
  have hZero (i : Fin n) :
      (∫ y, heatDensity t (y-x i)*(heatHalflinePencilWeight s lam y*p.eval y)) = 0 := by
    rw [hFold]
    change (∫ y, (Ioi s).indicator (fun y => heatDensity t (y-x i)*p.eval y) y-
      lam*(heatDensity t (y-x i)*p.eval y)) = 0
    rw [integral_sub ((hp i).1.indicator measurableSet_Ioi) ((hp i).1.const_mul lam),
      integral_indicator measurableSet_Ioi,integral_const_mul]
    change (∫ y in Ioi s, heatDensity t (y-x i)*(dysonDualLinearPolynomial t x b).eval y)-
      lam*(∫ y, heatDensity t (y-x i)*(dysonDualLinearPolynomial t x b).eval y) = _
    rw [integral_heat_mul_dysonDualLinearPolynomial_Ioi ht,(hp i).2]
    exact sub_eq_zero.mpr (congrFun hE i)
  obtain ⟨hLam,hP⟩ := heatHalflinePencil_nullPolynomial_roots ht hx hp₀ hDeg s lam hI hZero
  exact ⟨hLam,b,hb,hE,hP⟩

end
end AggarwalHuang

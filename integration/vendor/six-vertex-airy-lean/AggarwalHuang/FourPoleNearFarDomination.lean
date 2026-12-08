import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Algebraic four-pole bounds in the near--far strata

Multiplying the relevant scaled pair inequalities controls the square
of the cycle. Local velocity caps supply the remaining factors when
two or three vertices belong to a local chart.
-/
namespace AggarwalHuang
noncomputable section

theorem fourPole_one_local_bound {A B C D a b c d r S2 S3 S4 L : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hr : 0 < r) (hS2 : 0 < S2) (hS3 : 0 < S3) (hS4 : 0 < S4) (hL : 0 ≤ L)
    (h11 : r*S3*A*C ≤ L^2*a^2) (h12 : r*S4*A*D ≤ L^2*b^2)
    (h21 : S2*S3*B*C ≤ L^2*c^2) (h22 : S2*S4*B*D ≤ L^2*d^2) :
    A*B*C*D/(a*b*c*d) ≤ L^4/(r*S2*S3*S4) := by
  have hProd := mul_le_mul
    (mul_le_mul h11 h12 (by positivity) (by positivity))
    (mul_le_mul h21 h22 (by positivity) (by positivity)) (by positivity) (by positivity)
  have hSq : (r*S2*S3*S4*(A*B*C*D))^2 ≤ (L^4*(a*b*c*d))^2 := by
    convert hProd using 1 <;> ring
  have hLinear := (sq_le_sq₀ (by positivity : 0 ≤ r*S2*S3*S4*(A*B*C*D))
    (mul_nonneg (pow_nonneg hL 4) (by positivity : 0 ≤ a*b*c*d))).mp hSq
  apply (div_le_div_iff₀ (by positivity : 0 < a*b*c*d) (by positivity : 0 < r*S2*S3*S4)).mpr
  nlinarith only [hLinear]

theorem fourPole_two_same_side_local_bound {A B C D a b c d r S3 S4 L : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hr : 0 < r) (hS3 : 0 < S3) (hS4 : 0 < S4) (hL : 0 ≤ L)
    (h11 : r*S3*A*C ≤ L^2*a^2) (h12 : r*S4*A*D ≤ L^2*b^2)
    (h21 : r*S3*B*C ≤ L^2*c^2) (h22 : r*S4*B*D ≤ L^2*d^2) :
    A*B*C*D/(a*b*c*d) ≤ L^4/(r^2*S3*S4) := by
  simpa only [pow_two] using fourPole_one_local_bound
    hA hB hC hD ha hb hc hd hr hr hS3 hS4 hL h11 h12 h21 h22

theorem fourPole_two_adjacent_local_bound {A B C D a b c d r S2 S4 L V : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hr : 0 < r) (hS2 : 0 < S2) (hS4 : 0 < S4) (hL : 0 ≤ L) (hV : 0 ≤ V)
    (hAV : A ≤ V) (hCV : C ≤ V)
    (h12 : r*S4*A*D ≤ L^2*b^2)
    (h21 : S2*r*B*C ≤ L^2*c^2) (h22 : S2*S4*B*D ≤ L^2*d^2) :
    A*B*C*D/(a*b*c*d) ≤ V*L^3/(r*S2*S4*a) := by
  have hProd := mul_le_mul (mul_le_mul h12 h21 (by positivity) (by positivity))
    h22 (by positivity) (by positivity)
  have hAC : A*C ≤ V^2 := by
    have h := mul_le_mul hAV hCV hC hV
    nlinarith only [h]
  have hMul := mul_le_mul hProd hAC (by positivity) (by positivity)
  have hSq : (r*S2*S4*(A*B*C*D))^2 ≤ (V*L^3*(b*c*d))^2 := by
    convert hMul using 1 <;> ring
  have hLinear := (sq_le_sq₀ (by positivity : 0 ≤ r*S2*S4*(A*B*C*D))
    (by positivity : 0 ≤ V*L^3*(b*c*d))).mp hSq
  have hTimesA := mul_le_mul_of_nonneg_right hLinear ha.le
  apply (div_le_div_iff₀ (by positivity : 0 < a*b*c*d) (by positivity : 0 < r*S2*S4*a)).mpr
  nlinarith only [hTimesA]

theorem fourPole_three_local_bound {A B C D a b c d r S4 L V : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hr : 0 < r) (hS4 : 0 < S4) (hL : 0 ≤ L) (hV : 0 ≤ V)
    (hAV : A ≤ V) (hBV : B ≤ V) (hCV : C ≤ V)
    (h12 : r*S4*A*D ≤ L^2*b^2) (h22 : r*S4*B*D ≤ L^2*d^2) :
    A*B*C*D/(a*b*c*d) ≤ V^2*L^2/(r*S4*a*c) := by
  have hProd := mul_le_mul h12 h22 (by positivity) (by positivity)
  have hAB : A*B ≤ V^2 := by
    have h := mul_le_mul hAV hBV hB hV
    nlinarith only [h]
  have hC2 : C^2 ≤ V^2 := (sq_le_sq₀ hC hV).mpr hCV
  have hLocal : A*B*C^2 ≤ V^4 := by
    have h := mul_le_mul hAB hC2 (sq_nonneg C) (sq_nonneg V)
    nlinarith only [h]
  have hMul := mul_le_mul hProd hLocal (by positivity) (by positivity)
  have hSq : (r*S4*(A*B*C*D))^2 ≤ (V^2*L^2*(b*d))^2 := by
    convert hMul using 1 <;> ring
  have hLinear := (sq_le_sq₀ (by positivity : 0 ≤ r*S4*(A*B*C*D))
    (mul_nonneg (mul_nonneg (sq_nonneg V) (pow_nonneg hL 2))
      (by positivity : 0 ≤ b*d))).mp hSq
  have hTimesAC := mul_le_mul_of_nonneg_right hLinear (mul_pos ha hc).le
  apply (div_le_div_iff₀ (by positivity : 0 < a*b*c*d) (by positivity : 0 < r*S4*a*c)).mpr
  nlinarith only [hTimesAC]

end
end AggarwalHuang

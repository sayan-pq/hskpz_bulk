import AggarwalHuang.TallRectangleCouplingGoodEvent
import AggarwalHuang.TimeScaleGibbs

/-!
# Brownian normalization of the two Hölder allowances
-/

namespace AggarwalHuang

open Set SixVertexJams.LineEnsemble

noncomputable section

theorem tallFirstHolderBound_brownian_rescale {q L V D t : ℝ}
    (hq : 1 ≤ q) (hLinear : q*L^tallRectangleChi ≤ V^tallRectangleChi) (k i : ℕ) :
    q⁻¹*tallFirstHolderBound k i L D (q^2*t) ≤ tallFirstHolderBound k i V D t := by
  have hqp : 0 < q := zero_lt_one.trans_le hq
  have hqi : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
  have hRoot : Real.sqrt (q^2*|t|)=q*Real.sqrt |t| := by
    rw [Real.sqrt_mul (sq_nonneg q),Real.sqrt_sq hqp.le]
  let r := ((max (i+1) k:ℕ):ℝ)/(k:ℝ)
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hLin := mul_le_mul_of_nonneg_right hLinear
    (mul_nonneg (Real.rpow_nonneg hr (1/3:ℝ)) (abs_nonneg t))
  have hPad := mul_le_mul_of_nonneg_right hqi (Real.rpow_nonneg (Nat.cast_nonneg k : (0:ℝ)≤k) (-D))
  dsimp only [tallFirstHolderBound]
  rw [abs_mul,abs_of_nonneg (sq_nonneg q),hRoot]
  have hEq : q⁻¹*(L^tallRectangleChi*r^(1/3:ℝ)*(q^2*|t|)+
      4*Real.sqrt r*(q*Real.sqrt |t|)+(k:ℝ)^(-D)) =
      q*L^tallRectangleChi*r^(1/3:ℝ)*|t| +4*Real.sqrt r*Real.sqrt |t| +q⁻¹*(k:ℝ)^(-D) := by
    field_simp
    <;> ring
  change q⁻¹*(L^tallRectangleChi*r^(1/3:ℝ)*(q^2*|t|)+
      4*Real.sqrt r*(q*Real.sqrt |t|)+(k:ℝ)^(-D)) ≤ _
  rw [hEq]
  nlinarith only [hLin,hPad]

private theorem rescaled_log_square_le {q R u : ℝ}
    (hq : 1 ≤ q) (hq' : q ≤ 2) (hR : 4 ≤ R) (hu : 0 < u) (hu' : u ≤ 4) :
    (Real.log (R/(q^2*u)))^2 ≤ (Real.log ((16*R^2)/u))^2 := by
  have hqp : 0 < q := zero_lt_one.trans_le hq
  have hRp : 0 < R := (by norm_num : (0:ℝ)<4).trans_le hR
  have hQ : 1 ≤ q^2 := one_le_pow₀ hq
  have hQ' : q^2 ≤ 4 := by
    have h₁ : 0 ≤ 2-q := by linarith only [hq']
    have h₂ : 0 ≤ 2+q := by linarith only [hq]
    nlinarith only [mul_nonneg h₁ h₂]
  have hU : u^2 ≤ 16 := by
    have h₁ : 0 ≤ 4-u := by linarith only [hu']
    have h₂ : 0 ≤ 4+u := by linarith only [hu]
    nlinarith only [mul_nonneg h₁ h₂]
  let z := R/(q^2*u)
  let Z := (16*R^2)/u
  have hz : 0 < z := by dsimp only [z]; positivity
  have hZ : 0 < Z := by dsimp only [Z]; positivity
  have hZ₁ : 1 ≤ Z := by
    apply (le_div_iff₀ hu).mpr
    have hRSq : 16 ≤ R^2 := by nlinarith only [hR,sq_nonneg (R-4)]
    nlinarith only [hRSq,hu']
  have hUp : z ≤ Z := by
    dsimp only [z,Z]
    apply (div_le_div_iff₀ (mul_pos (sq_pos_of_pos hqp) hu) hu).mpr
    have hRSq : R ≤ 16*R^2 := by nlinarith only [hR,sq_nonneg (R-1)]
    have hTerm := mul_le_mul_of_nonneg_left hQ (show 0 ≤ 16*R^2 by positivity)
    have hTerm' : 16*R^2 ≤ 16*R^2*q^2 := by simpa only [mul_one] using hTerm
    have hMul := mul_le_mul_of_nonneg_right (hRSq.trans hTerm') hu.le
    nlinarith only [hMul]
  have hInv : z⁻¹ ≤ Z := by
    dsimp only [z,Z]
    rw [inv_div]
    apply (div_le_div_iff₀ hRp hu).mpr
    have hProduct := mul_le_mul hQ' hU (sq_nonneg u) (by norm_num : (0:ℝ)≤4)
    have hRSq : 16 ≤ R^2 := by nlinarith only [hR,sq_nonneg (R-4)]
    have hBig := mul_le_mul (show (16:ℝ) ≤ 16*R^2 by nlinarith only [hRSq]) hR
      (by norm_num : (0:ℝ)≤4) (by positivity : 0 ≤ 16*R^2)
    nlinarith only [hProduct,hBig]
  have hLogUp := Real.log_le_log hz hUp
  have hLogLo := Real.log_le_log (inv_pos.mpr hz) hInv
  rw [Real.log_inv] at hLogLo
  have hNonneg := Real.log_nonneg hZ₁
  have hProd := mul_nonneg (show 0 ≤ Real.log Z-Real.log z by linarith only [hLogUp])
    (show 0 ≤ Real.log Z+Real.log z by linarith only [hLogLo])
  nlinarith only [hProd]

theorem tallSecondHolderBound_brownian_rescale {q β R D t : ℝ}
    (hq : 1 ≤ q) (hq' : q ≤ 2) (hR : 4 ≤ R) (ht : |t| ≤ 4) (k i : ℕ) :
    q⁻¹*tallSecondHolderBound k i β R D (q^2*t) ≤
      tallSecondHolderBound k i β (16*R^2) D t := by
  have hqp : 0 < q := zero_lt_one.trans_le hq
  have hqi : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
  have hRp : 0 < R := (by norm_num : (0:ℝ)<4).trans_le hR
  have hRbig : R ≤ 16*R^2 := by nlinarith only [hR,sq_nonneg (R-1)]
  have hQRbig : q*R ≤ 16*R^2 := by
    have hqR := mul_le_mul_of_nonneg_right hq' hRp.le
    nlinarith only [hqR,hR,sq_nonneg (R-1)]
  have hRoot : Real.sqrt (q^2*|t|)=q*Real.sqrt |t| := by
    rw [Real.sqrt_mul (sq_nonneg q),Real.sqrt_sq hqp.le]
  let r := ((i:ℝ)+1)/(k:ℝ)
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hLog : (Real.log (R/(q^2*|t|)))^2 ≤ (Real.log ((16*R^2)/|t|))^2 := by
    by_cases ht0 : t=0
    · simp only [ht0,abs_zero,mul_zero,div_zero,Real.log_zero,zero_pow,le_refl]
    · exact rescaled_log_square_le hq hq' hR (abs_pos.mpr ht0) ht
  have hLogTerm := mul_le_mul hQRbig hLog (sq_nonneg _) (by positivity : 0 ≤ 16*R^2)
  have hLogTerm' := mul_le_mul_of_nonneg_right hLogTerm
    (mul_nonneg (Real.sqrt_nonneg r) (abs_nonneg t))
  have hRootTerm := mul_le_mul_of_nonneg_right hRbig
    (mul_nonneg (Real.rpow_nonneg hr (2*β/3:ℝ)) (Real.sqrt_nonneg |t|))
  have hPad := mul_le_mul_of_nonneg_right (mul_le_mul hqi hRbig hRp.le zero_le_one)
    (Real.rpow_nonneg (Nat.cast_nonneg k : (0:ℝ)≤k) (-D))
  dsimp only [tallSecondHolderBound]
  rw [abs_mul,abs_of_nonneg (sq_nonneg q),hRoot]
  have hEq : q⁻¹*(R*(Real.sqrt r*(q^2*|t|)*(Real.log (R/(q^2*|t|)))^2+
      r^(2*β/3:ℝ)*(q*Real.sqrt |t|)+(k:ℝ)^(-D))) =
      q*R*Real.sqrt r*|t| *(Real.log (R/(q^2*|t|)))^2+
      R*r^(2*β/3:ℝ)*Real.sqrt |t| +q⁻¹*R*(k:ℝ)^(-D) := by
    field_simp
    <;> ring
  change q⁻¹*(R*(Real.sqrt r*(q^2*|t|)*(Real.log (R/(q^2*|t|)))^2+
      r^(2*β/3:ℝ)*(q*Real.sqrt |t|)+(k:ℝ)^(-D))) ≤ _
  rw [hEq]
  nlinarith only [hLogTerm',hRootTerm,hPad]

end
end AggarwalHuang

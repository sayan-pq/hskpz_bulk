import AggarwalHuang.DysonGlobalSteepPairLogBounds
import AggarwalHuang.DysonSaddlePhaseCap

/-!
# Logarithmic constants from actual polynomially bounded saddle data
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

theorem dysonPhasePairRadiusBase_le_commonCap_cube {n : ℕ} {t E A P : ℝ} {c : ℂ}
    (hP : 1 ≤ P) (hN : (n:ℝ) ≤ P) (hT : t ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hE : |E| ≤ P) (hc : ‖c‖ ≤ 32*P^3) :
    dysonPhasePairRadiusBase n t E A c ≤ 256*P^3 := by
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hN₀ : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hP₂ : P ≤ P^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hP) hP₀]
  have hP₃ : P^2 ≤ P^3 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hP) (sq_nonneg P)]
  have hFirst := mul_le_mul hT (show (n:ℝ)+1 ≤ 2*P by linarith only [hN,hP])
    (add_nonneg hN₀ zero_le_one) hP₀
  have hTN := mul_le_mul hT hN hN₀ hP₀
  have hSecond := mul_le_mul (show t*(n:ℝ) ≤ P^2 by nlinarith only [hTN])
    (show A+Real.pi ≤ 5*P by linarith only [hAP,hP,Real.pi_lt_four])
    (by positivity : 0 ≤ A+Real.pi) (sq_nonneg P)
  unfold dysonPhasePairRadiusBase
  nlinarith only [hFirst,hSecond,hc,hAP,hE,hP₂,hP₃,hP,pow_nonneg hP₀ 3]

theorem inv_sqrt_time_quarter_le_four_commonCap {t P : ℝ}
    (hP : 1 ≤ P) (hInvT : t⁻¹ ≤ P) :
    (Real.sqrt t/4)⁻¹ ≤ 4*P := by
  rw [inv_div,div_eq_mul_inv,← Real.sqrt_inv]
  have h := Real.sqrt_le_sqrt hInvT
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hSqrt : Real.sqrt P ≤ P := by
    have hSq := Real.sq_sqrt hP₀
    have hPow : P ≤ P^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hP) hP₀]
    nlinarith only [hSq,hPow,Real.sqrt_nonneg P,hP₀]
  exact mul_le_mul_of_nonneg_left (h.trans hSqrt) (by norm_num)

theorem dyson_saddle_log_prefactors_le_commonCap {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v E A P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hP : 1 ≤ P) (hN : criticalCount m ≤ P)
    (hT : t ≤ P) (hInvT : t⁻¹ ≤ P) (hA : 0 ≤ A) (hAP : A ≤ P)
    (hX : ∀ i, |x i| ≤ A) (hE : |E| ≤ P) :
    let B := dysonPhasePairRadiusBase (m+1) t E A
      (finiteDysonPhase t E x (stieltjesSpectralPoint u v))
    let H := Real.sqrt t/4
    max (Real.log (2*B)) (Real.log (2*B/t+((m+1:ℕ):ℝ)/H)) ≤ Real.log 768+6*Real.log P ∧
      max (Real.log (2*B)) (-Real.log H) ≤ Real.log 768+6*Real.log P := by
  intro B H
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hN' : ((m+1:ℕ):ℝ) ≤ P := by simpa only [criticalCount,Nat.cast_add,Nat.cast_one] using hN
  have hP₂ : P ≤ P^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hP) hP₀]
  have hP₃ : P^2 ≤ P^3 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hP) (sq_nonneg P)]
  have hPtoCube : P ≤ P^(3:ℝ) := by norm_num; exact hP₂.trans hP₃
  have hB := (dysonPhasePairRadiusBase_bounds (n := m+1) (E := E) ht.le hA
    (finiteDysonPhase t E x (stieltjesSpectralPoint u v))).1
  have hPhase := norm_dysonSaddlePhase_le_commonCap x ht hv hMass hP hN hT hInvT hA hAP hX hE
  have hRadius := dysonPhasePairRadiusBase_le_commonCap_cube hP hN' hT hA hAP hE hPhase
  have hHeight := inv_sqrt_time_quarter_le_four_commonCap hP hInvT
  have hHeight' : H⁻¹ ≤ 256*P^(3:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hPtoCube (by norm_num : (0:ℝ)≤4)
    dsimp only [H] at *
    nlinarith only [hHeight,h,Real.rpow_nonneg hP₀ (3:ℝ)]
  have h := dyson_phase_log_prefactors_le hP (by norm_num : (1:ℝ)≤256)
    (by norm_num : (0:ℝ)≤3) hB ht (by dsimp only [H]; positivity)
    (hN'.trans hPtoCube) (by convert hRadius using 1 <;> norm_num)
    (hInvT.trans hPtoCube) hHeight'
  simpa only [show (3:ℝ)*256=768 by norm_num,show (2:ℝ)*3=6 by norm_num,
    Nat.cast_add,Nat.cast_one] using h

end

end AggarwalHuang

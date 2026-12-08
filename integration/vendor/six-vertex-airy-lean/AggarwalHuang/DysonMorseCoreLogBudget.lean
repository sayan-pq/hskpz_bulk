import AggarwalHuang.DysonMorseQuantitativeCore

/-!
# Logarithmic scale budget for the constructed observation core
-/

namespace AggarwalHuang

theorem log_one_add_div_dysonMorse_core_radius_le {t N : ℝ}
    (ht : 0 < t) (hN : 2 ≤ N) :
    let δ := Real.sqrt t/(128000*N)
    0 ≤ Real.log (1+Real.sqrt t/δ) ∧
      Real.log (1+Real.sqrt t/δ) ≤ 18*Real.log N := by
  intro δ
  have hNp : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hSqrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hRatio : Real.sqrt t/δ=128000*N := by
    dsimp only [δ]
    field_simp
  rw [hRatio]
  have hPow : (2:ℝ)^17 ≤ N^17 := by gcongr
  have hMul := mul_le_mul_of_nonneg_right hPow hNp.le
  have hPoly : 1+128000*N ≤ N^18 := by
    rw [show N^18=N^17*N by ring]
    norm_num at hMul
    nlinarith only [hMul,hN]
  refine ⟨Real.log_nonneg (by linarith only [hN]),?_⟩
  have h := Real.log_le_log (by positivity : 0 < 1+128000*N) hPoly
  simpa only [Real.log_pow,Nat.cast_ofNat] using h

end AggarwalHuang

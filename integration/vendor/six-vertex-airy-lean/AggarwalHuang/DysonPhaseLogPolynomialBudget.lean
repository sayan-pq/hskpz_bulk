import AggarwalHuang.DysonPhasePairSourceLogBudget

/-!
# Polynomial source bounds give logarithmic contour constants
-/

namespace AggarwalHuang

open Set

noncomputable section

theorem dyson_phase_log_prefactors_le {n : ℕ} {P C D B t H : ℝ}
    (hP : 1 ≤ P) (hC : 1 ≤ C) (hD : 0 ≤ D) (hB : 1 ≤ B)
    (ht : 0 < t) (hH : 0 < H)
    (hRank : (n:ℝ) ≤ P^D) (hBcap : B ≤ C*P^D)
    (htCap : t⁻¹ ≤ P^D) (hHcap : H⁻¹ ≤ C*P^D) :
    max (Real.log (2*B)) (Real.log (2*B/t+(n:ℝ)/H)) ≤
        Real.log (3*C)+2*D*Real.log P ∧
      max (Real.log (2*B)) (-Real.log H) ≤ Real.log (3*C)+2*D*Real.log P := by
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hPow : 1 ≤ P^D := Real.one_le_rpow hP hD
  have hPower : P^D*P^D = P^(2*D) := by
    rw [← Real.rpow_add hP₀]
    congr 1
    ring
  have hFirst : 2*B/t ≤ 2*C*P^(2*D) := by
    have h := mul_le_mul hBcap htCap (inv_nonneg.mpr ht.le)
      (mul_nonneg hC₀.le (Real.rpow_nonneg hP₀.le D))
    have h' := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2)
    calc
      _ ≤ 2*((C*P^D)*P^D) := by simpa only [div_eq_mul_inv,mul_assoc] using h'
      _ = _ := by rw [mul_assoc,hPower]; ring
  have hSecond : (n:ℝ)/H ≤ C*P^(2*D) := by
    have h := mul_le_mul hRank hHcap (inv_nonneg.mpr hH.le) (Real.rpow_nonneg hP₀.le D)
    calc
      _ ≤ P^D*(C*P^D) := by simpa only [div_eq_mul_inv] using h
      _ = _ := by rw [show P^D*(C*P^D)=C*(P^D*P^D) by ring,hPower]
  have hRadius : 2*B ≤ 3*C*P^(2*D) := by
    have hSquare := mul_le_mul_of_nonneg_right hPow (Real.rpow_nonneg hP₀.le D)
    rw [one_mul,hPower] at hSquare
    have h := mul_le_mul_of_nonneg_left hSquare (by positivity : 0 ≤ C)
    have hNonneg : 0 ≤ C*P^(2*D) := by positivity
    nlinarith only [hBcap,h,hNonneg]
  have hHeight : H⁻¹ ≤ 3*C*P^(2*D) := by
    have hSquare := mul_le_mul_of_nonneg_right hPow (Real.rpow_nonneg hP₀.le D)
    rw [one_mul,hPower] at hSquare
    have h := mul_le_mul_of_nonneg_left hSquare hC₀.le
    have hNonneg : 0 ≤ C*P^(2*D) := by positivity
    nlinarith only [hHcap,h,hNonneg]
  have hLogTarget : Real.log (3*C*P^(2*D)) = Real.log (3*C)+2*D*Real.log P := by
    rw [Real.log_mul (by positivity : 3*C ≠ 0) (Real.rpow_pos_of_pos hP₀ _).ne',
      Real.log_rpow hP₀]
  have hLogRadius := Real.log_le_log (by positivity : 0 < 2*B) hRadius
  rw [hLogTarget] at hLogRadius
  have hLogCoefficient := Real.log_le_log
    (show 0 < 2*B/t+(n:ℝ)/H from add_pos_of_pos_of_nonneg (by positivity)
      (div_nonneg (Nat.cast_nonneg n) hH.le))
    (show 2*B/t+(n:ℝ)/H ≤ 3*C*P^(2*D) by nlinarith only [hFirst,hSecond])
  rw [hLogTarget] at hLogCoefficient
  have hLogHeight := Real.log_le_log (inv_pos.mpr hH) hHeight
  rw [Real.log_inv,hLogTarget] at hLogHeight
  exact ⟨max_le hLogRadius hLogCoefficient,max_le hLogRadius hLogHeight⟩

theorem neg_log_phase_cutoff_le {P D ε : ℝ} (hP : 0 < P)
    (hBound : P^(-D) ≤ ε) : -Real.log ε ≤ D*Real.log P := by
  have h := Real.log_le_log (Real.rpow_pos_of_pos hP _) hBound
  rw [Real.log_rpow hP] at h
  linarith only [h]

theorem dyson_steep_pair_log_distance_polynomial_budget {n : ℕ} (x : Fin n → ℝ)
    {P C D Dε t E B H a q r ε : ℝ}
    (hP : 1 ≤ P) (hC : 1 ≤ C) (hD : 0 ≤ D) (hB : 1 ≤ B)
    (ht : 0 < t) (hH : 0 < H) (ha : 0 ≤ a)
    (hRank : (n:ℝ) ≤ P^D) (hBcap : B ≤ C*P^D)
    (htCap : t⁻¹ ≤ P^D) (hHcap : H⁻¹ ≤ C*P^D)
    (hE : |E| ≤ B) {w z : ℂ}
    (hw : ‖w‖ ≤ B+(q+r)) (hz : ‖z‖ ≤ B+(q+r))
    (hwIm : H*Real.exp (-a*(q+r)) ≤ w.im)
    (hzIm : H*Real.exp (-a*(q+r)) ≤ z.im)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hCutoff : P^(-Dε) ≤ ε) (hqr : ε ≤ q+r)
    {c : ℂ} (hW : finiteDysonPhase t E x w=c-(q:ℂ))
    (hZ : finiteDysonPhase t E x z=c+(r:ℂ)) :
    |Real.log ‖w-z‖| ≤ Real.log (3*C)+(2*D+Dε)*Real.log P+(a+2)*(q+r) := by
  have hPair := dyson_steep_pair_log_distance_budget_of_cutoff x ht hB hH ha hE hw hz hwIm hzIm
    hε hε₁ hqr hW hZ
  have hLog := (dyson_phase_log_prefactors_le hP hC hD hB ht hH hRank hBcap htCap hHcap).1
  have hCut := neg_log_phase_cutoff_le (zero_lt_one.trans_le hP) hCutoff
  nlinarith only [hPair,hLog,hCut]

end

end AggarwalHuang

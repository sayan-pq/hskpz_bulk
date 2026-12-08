import AggarwalHuang.DysonGlobalVerticalDescent
import AggarwalHuang.CriticalGapDiagonal
import AggarwalHuang.VerticalGraphEntire

/-!
# Vertical Gaussian descent at the critical inverse-time normalization
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

theorem criticalCount_le_dysonHeightMassSq {m : ℕ} (x : Fin (m+1) → ℝ)
    {u v : ℝ} (hMass : dysonHeightMass x u v=criticalCount m) :
    criticalCount m≤dysonHeightMassSq x u v := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (m+1)))
    (fun _ => (1:ℝ)) (fun i => (dysonDistanceSq (u-x i) v)⁻¹)
  have hC : (dysonHeightMass x u v)^2≤criticalCount m*dysonHeightMassSq x u v := by
    simpa only [dysonHeightMass,dysonHeightMassSq,one_mul,one_pow,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one,inv_pow,
      criticalCount] using h
  rw [hMass] at hC
  nlinarith only [hC,criticalCount_pos m]

theorem critical_dysonHeightPhase_vertical_gaussian_le {m : ℕ} (x : Fin (m+1) → ℝ)
    {u v q : ℝ} (hv : 0<v) (hMass : dysonHeightMass x u v=criticalCount m)
    (hq : q≠0) (E : ℝ) :
    dysonHeightPhase (criticalCount m)⁻¹ E x u q-
      dysonHeightPhase (criticalCount m)⁻¹ E x u v≤
        -(criticalCount m*v^2/64)*(|q|-v)^2 := by
  have ht : 0<(criticalCount m)⁻¹ := inv_pos.mpr (criticalCount_pos m)
  have hM : dysonHeightMass x u v=((criticalCount m)⁻¹)⁻¹ := by rw [inv_inv]; exact hMass
  have h := dysonHeightPhase_vertical_gaussian_le (E:=E) x ht hv hM (abs_pos.mpr hq)
  have hEven : dysonHeightPhase (criticalCount m)⁻¹ E x u |q|=
      dysonHeightPhase (criticalCount m)⁻¹ E x u q := by
    simp only [dysonHeightPhase,dysonDistanceSq,sq_abs]
  rw [hEven] at h
  have hJ := criticalCount_le_dysonHeightMassSq x hMass
  have hScale := mul_le_mul_of_nonneg_right hJ (show 0≤v^2/64*(|q|-v)^2 by positivity)
  nlinarith only [h,hScale]

theorem critical_finiteDysonPhase_vertical_gaussian_le {m : ℕ} (x : Fin (m+1) → ℝ)
    {u v q : ℝ} (hv : 0<v) (hMass : dysonHeightMass x u v=criticalCount m)
    (hq : q≠0) (E : ℝ) :
    (finiteDysonPhase (criticalCount m)⁻¹ E x (verticalLinePoint u q)).re-
      (finiteDysonPhase (criticalCount m)⁻¹ E x (verticalLinePoint u v)).re≤
        -(criticalCount m*v^2/64)*(|q|-v)^2 := by
  have h := critical_dysonHeightPhase_vertical_gaussian_le x hv hMass hq E
  simpa only [dysonHeightPhase_eq_phase_re,verticalLinePoint,mul_comm Complex.I] using h

end
end AggarwalHuang

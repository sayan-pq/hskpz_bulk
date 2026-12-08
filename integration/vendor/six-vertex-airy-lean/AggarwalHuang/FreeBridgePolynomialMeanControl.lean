import AggarwalHuang.DysonCountMeanProfileNormalization

/-! # The proved general mean bound in the Section 11 bridge coordinates -/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Dyson

noncomputable section

theorem abs_freeBridge_profile_countMean_le_log_sq {m k : ℕ}
    (hk : 0 < k) (hkn : k ≤ m+1) {B L u : ℝ} (hB : 1 ≤ B)
    (hN : 2 ≤ criticalCount m) (hBN : 4*B ≤ criticalCount m)
    (hLN : L ≤ criticalCount m) (hu : 0 < u)
    (huLower : B⁻¹ ≤ u) (huUpper : u ≤ B) (hLog : 1 ≤ Real.log (criticalCount m))
    (x : closedChamber (m+1)) (hX : ∀ i,x.val i ∈ Icc (-4*B*L) 0) :
    let hMass := div_pos (criticalCount_pos m) (Nat.cast_pos.mpr hk)
    let ν := semicircleFreeConvolutionMeasure
      ((criticalCount m/(k:ℝ)).toNNReal • (dysonEmpiricalLaw x.val : Measure ℝ))
      (smul_dysonEmpiricalLaw_ne_zero x.val hMass) hu
    ∀ s : ℝ,|closedDysonCountMean ((k:ℝ)⁻¹*u) x s-(k:ℝ)*ν.real (Ici s)| ≤
      8192*Real.log (criticalCount m)^2 := by
  intro hMass ν s
  have hkR : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hkOne : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hK : (k:ℝ) ≤ criticalCount m := by
    simpa only [criticalCount,Nat.cast_add,Nat.cast_one] using (show (k:ℝ) ≤ ((m+1:ℕ):ℝ) by exact_mod_cast hkn)
  have hNO : 1 ≤ criticalCount m := by linarith only [hN]
  have hN0 := criticalCount_pos m
  have hTime : 0 < (k:ℝ)⁻¹*u := mul_pos (inv_pos.mpr hkR) hu
  have hXPoly (i : Fin (m+1)) : |x.val i| ≤ criticalCount m^(2:ℝ) := by
    rw [abs_of_nonpos (hX i).2,Real.rpow_two]
    have h1 : -x.val i ≤ 4*B*L := by linarith only [(hX i).1]
    have h2 : 4*B*L ≤ 4*B*criticalCount m := mul_le_mul_of_nonneg_left hLN (by positivity)
    nlinarith only [h1,h2,hBN,hN0]
  have hTimePoly : (k:ℝ)⁻¹*u ≤ criticalCount m^(2:ℝ) := by
    rw [Real.rpow_two]
    have hKInv : (k:ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hkR).mpr hkOne
    have hTimeB : (k:ℝ)⁻¹*u ≤ B :=
      (mul_le_mul_of_nonneg_right hKInv hu.le).trans (by simpa using huUpper)
    nlinarith only [hTimeB,hBN,hNO]
  have hInvPoly : ((k:ℝ)⁻¹*u)⁻¹ ≤ criticalCount m^(2:ℝ) := by
    rw [mul_inv,inv_inv,Real.rpow_two]
    have hUInv : u⁻¹ ≤ B := by
      simpa only [inv_inv] using (inv_le_inv₀ hu (inv_pos.mpr hB0)).mpr huLower
    have hUB : (k:ℝ)*u⁻¹ ≤ criticalCount m*B :=
      mul_le_mul hK hUInv (inv_nonneg.mpr hu.le) hN0.le
    nlinarith only [hUB,hBN,hN0]
  have h := abs_closedDysonCountMean_profile_error_le_polynomial_sources hTime hk x
    hN (by norm_num : (1:ℝ) ≤ 2) hXPoly hTimePoly hInvPoly s
  have hTimeEq : ((k:ℝ)⁻¹*u)*(k:ℝ) = u := by field_simp
  simp only [hTimeEq] at h
  change |closedDysonCountMean ((k:ℝ)⁻¹*u) x s-(k:ℝ)*ν.real (Ici s)| ≤ _ at h
  refine h.trans ?_
  nlinarith only [hLog]

end
end AggarwalHuang

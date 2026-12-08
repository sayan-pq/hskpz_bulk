import AggarwalHuang.FourPoleUnsquaredDomination
import AggarwalHuang.FourPoleBoxIntegralPermutation

/-! # The actual unsquared cycle bound against translated planar kernels -/

namespace AggarwalHuang
open Complex Set
noncomputable section

theorem inv_norm_le_planar_pole {w z : ℂ} {p q a b K : ℝ}
    (hK : 0 < K) (hp : p ≠ a)
    (hPole : Real.sqrt ((p-a)^2+(q-b)^2) ≤ K*‖w-z‖) :
    w ≠ z ∧ ‖w-z‖⁻¹ ≤ K*verticalPoleSlice (p-a) (q-b) := by
  have hS : 0 < Real.sqrt ((p-a)^2+(q-b)^2) :=
    Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hp)) (sq_nonneg _))
  have hD : 0 < ‖w-z‖ := by nlinarith only [hPole,hS,hK]
  refine ⟨sub_ne_zero.mp (norm_ne_zero_iff.mp hD.ne'),?_⟩
  unfold verticalPoleSlice
  rw [←div_eq_mul_inv]
  apply (le_div_iff₀ hS).mpr
  have h := (div_le_iff₀ hD).mpr hPole
  simpa only [div_eq_mul_inv,mul_comm] using h

set_option maxHeartbeats 800000 in
theorem norm_fourPole_cycle_le_planar_six_pairs
    (a₁ a₂ b₁ b₂ w₁ w₂ z₁ z₂ : ℂ) (p : FourPoleBoxPoint)
    (a11 b11 a12 b12 a21 b21 a22 b22 : ℝ)
    {r : ℝ} (hr : 0 < r) (hScale : r ≤ fourCyclePoleScale w₁ w₂ z₁ z₂)
    (hV₁ : ‖a₁‖ ≤ 3) (hV₂ : ‖a₂‖ ≤ 3) (hV₃ : ‖b₁‖ ≤ 3) (hV₄ : ‖b₂‖ ≤ 3)
    (hNe11 : p.1.1 ≠ a11) (hNe12 : p.1.1 ≠ a12)
    (hNe21 : p.2.1 ≠ a21) (hNe22 : p.2.1 ≠ a22)
    (h11 : Real.sqrt ((p.1.1-a11)^2+(p.1.2-b11)^2) ≤ 15*‖w₁-z₁‖)
    (h12 : Real.sqrt ((p.1.1-a12)^2+(p.2.2-b12)^2) ≤ 15*‖w₁-z₂‖)
    (h21 : Real.sqrt ((p.2.1-a21)^2+(p.1.2-b21)^2) ≤ 15*‖w₂-z₁‖)
    (h22 : Real.sqrt ((p.2.1-a22)^2+(p.2.2-b22)^2) ≤ 15*‖w₂-z₂‖) :
    ‖a₁*a₂*b₁*b₂/((w₁-z₁)*(w₁-z₂)*(w₂-z₁)*(w₂-z₂))‖ ≤
      (18225/r^2)*fourPoleBoxSixPairs a11 b11 a12 b12 a21 b21 a22 b22 p := by
  obtain ⟨h11N,h11B⟩ := inv_norm_le_planar_pole (by norm_num : (0:ℝ) < 15) hNe11 h11
  obtain ⟨h12N,h12B⟩ := inv_norm_le_planar_pole (by norm_num : (0:ℝ) < 15) hNe12 h12
  obtain ⟨h21N,h21B⟩ := inv_norm_le_planar_pole (by norm_num : (0:ℝ) < 15) hNe21 h21
  obtain ⟨h22N,h22B⟩ := inv_norm_le_planar_pole (by norm_num : (0:ℝ) < 15) hNe22 h22
  let A := fourPoleBoxK11 a11 b11 p
  let B := fourPoleBoxK12 a12 b12 p
  let C := fourPoleBoxK21 a21 b21 p
  let D := fourPoleBoxK22 a22 b22 p
  change ‖w₁-z₁‖⁻¹ ≤ 15*A at h11B
  change ‖w₁-z₂‖⁻¹ ≤ 15*B at h12B
  change ‖w₂-z₁‖⁻¹ ≤ 15*C at h21B
  change ‖w₂-z₂‖⁻¹ ≤ 15*D at h22B
  have hAN : 0 ≤ A := by unfold A fourPoleBoxK11 simplePoleBoxKernel verticalPoleSlice;positivity
  have hBN : 0 ≤ B := by unfold B fourPoleBoxK12 simplePoleBoxKernel verticalPoleSlice;positivity
  have hCN : 0 ≤ C := by unfold C fourPoleBoxK21 simplePoleBoxKernel verticalPoleSlice;positivity
  have hDN : 0 ≤ D := by unfold D fourPoleBoxK22 simplePoleBoxKernel verticalPoleSlice;positivity
  have hAB := mul_le_mul h11B h12B (by positivity : 0 ≤ ‖w₁-z₂‖⁻¹) (by positivity : 0 ≤ 15*A)
  have hAC := mul_le_mul h11B h21B (by positivity : 0 ≤ ‖w₂-z₁‖⁻¹) (by positivity : 0 ≤ 15*A)
  have hAD := mul_le_mul h11B h22B (by positivity : 0 ≤ ‖w₂-z₂‖⁻¹) (by positivity : 0 ≤ 15*A)
  have hBC := mul_le_mul h12B h21B (by positivity : 0 ≤ ‖w₂-z₁‖⁻¹) (by positivity : 0 ≤ 15*B)
  have hBD := mul_le_mul h12B h22B (by positivity : 0 ≤ ‖w₂-z₂‖⁻¹) (by positivity : 0 ≤ 15*B)
  have hCD := mul_le_mul h21B h22B (by positivity : 0 ≤ ‖w₂-z₂‖⁻¹) (by positivity : 0 ≤ 15*C)
  have hU : fourCycleUnsquaredPairs w₁ w₂ z₁ z₂ ≤
      225*fourPoleBoxSixPairs a11 b11 a12 b12 a21 b21 a22 b22 p := by
    simp only [fourCycleUnsquaredPairs,mul_inv]
    change _ ≤ 225*(A*B+A*C+A*D+B*C+B*D+C*D)
    nlinarith only [hAB,hAC,hAD,hBC,hBD,hCD]
  have hUN : 0 ≤ fourCycleUnsquaredPairs w₁ w₂ z₁ z₂ := by
    unfold fourCycleUnsquaredPairs;positivity
  have hVV : ‖a₁‖*‖a₂‖*‖b₁‖*‖b₂‖ ≤ 81 := by
    calc
      ‖a₁‖*‖a₂‖*‖b₁‖*‖b₂‖ ≤ (3:ℝ)*3*3*3 := by gcongr
      _ = 81 := by norm_num
  have h := norm_fourPole_cycle_le_unsquared_pairs_of_scale_lower a₁ a₂ b₁ b₂ w₁ w₂ z₁ z₂
    h11N h12N h21N h22N hr hScale
  apply h.trans
  apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
  have hA := mul_le_mul_of_nonneg_right hVV hUN
  have hB := mul_le_mul_of_nonneg_left hU (by norm_num : (0:ℝ) ≤ 81)
  have hEq : (18225/r^2)*fourPoleBoxSixPairs a11 b11 a12 b12 a21 b21 a22 b22 p*r^2=
      18225*fourPoleBoxSixPairs a11 b11 a12 b12 a21 b21 a22 b22 p := by field_simp
  rw [hEq]
  linarith only [hA,hB]

end
end AggarwalHuang

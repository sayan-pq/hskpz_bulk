import AggarwalHuang.HermiteDiagonalSemicircle
import AggarwalHuang.HermiteWaveProjection
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Pointwise oscillatory-zone Hermite wave bounds
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

theorem hermiteWave_sq_envelope (n : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hp : 0 < hermiteWaveFrequencySq n x) (hA : hermiteWaveAction n x ≤ 1) :
    let ρ := Real.sqrt (hermiteWaveFrequencySq n x)
    hermiteWave n x ^ 2 ≤ 9/ρ ∧ (deriv (hermiteWave n) x)^2 ≤ 36*ρ := by
  intro ρ
  let p := hermiteWaveFrequencySq n x
  let q := hermiteWaveCorrectedDerivative n x
  let b := x/(8*p)
  let E := hermiteWaveEnergy n x
  let v := hermiteWave n x
  let w := deriv (hermiteWave n) x
  have hp' : 0 < p := hp
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hp
  have hρ₂ : ρ^2 = p := Real.sq_sqrt hp.le
  have hE : 0 ≤ E := hermiteWaveEnergy_nonneg n x hp
  have hpπ : 1 ≤ Real.pi := (by norm_num : (1:ℝ) ≤ 3).trans Real.pi_gt_three.le
  have hEB : E ≤ 9 := by
    refine (le_mul_of_one_le_left hE hpπ).trans ?_
    exact hermiteWaveEnergy_scaled_le n hx hp hA
  have hId : E*ρ = q^2+p*v^2 := by change ((q^2+p*v^2)/ρ)*ρ = _; field_simp
  have hv : v^2 ≤ E/ρ := by
    apply (le_div_iff₀ hρ).mpr
    apply le_of_mul_le_mul_right _ hρ
    rw [hId,mul_assoc,← pow_two,hρ₂]
    nlinarith only [sq_nonneg q]
  have hq : q^2 ≤ E*ρ := by
    rw [hId]
    exact le_add_of_nonneg_right (mul_nonneg hp.le (sq_nonneg _))
  have hw : w = q+b*v := by
    change w = w+(-x/(8*p))*v+x/(8*p)*v
    ring
  have hb : 0 ≤ b := by unfold b; positivity
  have hbρ : b ≤ ρ := (div_le_one hρ).mp (show b/ρ ≤ 1 from
    (show b/ρ = hermiteWaveAction n x by unfold b hermiteWaveAction; rw [div_div]).le.trans hA)
  have hbv : (b*v)^2 ≤ E*ρ := by
    rw [mul_pow]
    have h := mul_le_mul (pow_le_pow_left₀ hb hbρ 2) hv (sq_nonneg _) (sq_nonneg _)
    refine h.trans_eq ?_
    field_simp
  have hwB : w^2 ≤ 4*(E*ρ) := by
    rw [hw]
    nlinarith only [hq,hbv,sq_nonneg (q-b*v)]
  exact ⟨hv.trans (div_le_div_of_nonneg_right hEB hρ.le),
    hwB.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hEB hρ.le)
      (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))⟩

theorem hermiteWaveRawEnergy_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hp : 0 < hermiteWaveFrequencySq n x) (hA : hermiteWaveAction n x ≤ 1) :
    hermiteWaveRawEnergy n x ≤ 45*Real.sqrt (hermiteWaveFrequencySq n x) := by
  let p := hermiteWaveFrequencySq n x
  let ρ := Real.sqrt p
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hp
  have hρ₂ : ρ^2 = p := Real.sq_sqrt hp.le
  obtain ⟨hV,hW⟩ := hermiteWave_sq_envelope n hx hp hA
  have hpV := mul_le_mul_of_nonneg_left hV hp.le
  have hEq : p*(9/ρ) = 9*ρ := by rw [← hρ₂]; field_simp
  have h := add_le_add hW (hpV.trans_eq hEq)
  exact h.trans_eq (by ring)

theorem abs_hermiteWave_mul_deriv_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hp : 0 < hermiteWaveFrequencySq n x) (hA : hermiteWaveAction n x ≤ 1) :
    |hermiteWave n x*deriv (hermiteWave n) x| ≤ 18 := by
  let ρ := Real.sqrt (hermiteWaveFrequencySq n x)
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hp
  obtain ⟨hV,hW⟩ := hermiteWave_sq_envelope n hx hp hA
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 18)).mp
  rw [sq_abs,mul_pow]
  refine (mul_le_mul hV hW (sq_nonneg _) (by positivity : 0 ≤ 9/ρ)).trans_eq ?_
  change 9/ρ*(36*ρ) = _
  field_simp
  norm_num

theorem integral_sq_hermiteWave (n : ℕ) : (∫ x, hermiteWave n x ^ 2) = 1 := by
  simpa [pow_two] using integral_hermiteWave_mul n n

end
end AggarwalHuang

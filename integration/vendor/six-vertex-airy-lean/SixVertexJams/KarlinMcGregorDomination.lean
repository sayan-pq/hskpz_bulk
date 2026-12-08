import SixVertexJams.KarlinMcGregorKernel
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Gaussian domination of the normalized heat kernel
-/

namespace SixVertexJams.Dyson

open Matrix Finset MeasureTheory
open scoped BigOperators

noncomputable section

private theorem abs_det_le_factorial_mul_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {B : ℝ} (h : ∀ i j, |M i j| ≤ B) :
    |M.det| ≤ (n.factorial : ℝ) * B ^ n := by
  classical
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin n), B ^ n := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, abs_unit_intCast, one_mul, Finset.abs_prod]
      calc
        _ ≤ ∏ _ : Fin n, B := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => h _ _)
        _ = B ^ n := by simp
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

private theorem abs_exponentialMatrix_apply_le {n : ℕ} (a : ℝ) (x y : Fin n → ℝ)
    {R : ℝ} (hR : ‖x‖ ≤ R) (i j : Fin n) :
    |Newton.exponentialMatrix a x y i j| ≤ Real.exp (|a| * (R + 1) * (‖y‖ + 1)) := by
  let A := |a| * (R + 1) * (‖y‖ + 1)
  let f (d : ℕ) := Newton.exponentialTerm a x y d i j
  let b (d : ℕ) := A ^ d / (d.factorial : ℝ)
  have hR₀ : 0 ≤ R := (norm_nonneg _).trans hR
  have hB (d : ℕ) : ‖f d‖ ≤ b d := by
    unfold f Newton.exponentialTerm b A
    simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, mul_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left (Newton.abs_monomialCoeff_le hR₀
        (fun i => (norm_le_pi_norm _ i).trans hR) d i) (pow_nonneg (abs_nonneg _) _))
      (Newton.abs_monomialCoeff_le (norm_nonneg _) (fun j => norm_le_pi_norm y j) d j)
      (abs_nonneg _) (by positivity)) (by positivity)
  have hb : Summable b := Real.summable_pow_div_factorial A
  have hf : Summable (fun d => ‖f d‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hB hb
  change ‖∑' d, f d‖ ≤ Real.exp A
  refine (norm_tsum_le_tsum_norm hf).trans ((hf.tsum_le_tsum hB hb).trans_eq ?_)
  rw [Real.exp_eq_exp_ℝ]
  exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) A).symm

private theorem norm_le_sum_abs {n : ℕ} (z : Fin n → ℝ) :
    ‖z‖ ≤ ∑ i, |z i| := by
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr
  exact fun i => Finset.single_le_sum (fun j _ => abs_nonneg (z j)) (Finset.mem_univ i)

/-- The linear coefficient in the Gaussian bound when one endpoint is in a fixed ball. -/
def heatDominationRate (n : ℕ) (t R : ℝ) : ℝ := n * (t⁻¹ * (R + 1))

def heatDominationConstant (n : ℕ) (t R : ℝ) : ℝ :=
  heatCommon t ^ n * (n.factorial : ℝ) * Real.exp (heatDominationRate n t R)

theorem abs_normalizedHeatKernel_le {n : ℕ} {t : ℝ} (ht : 0 < t) (x z : Fin n → ℝ)
    {R : ℝ} (hR : ‖x‖ ≤ R) :
    |normalizedHeatKernel t x z| ≤ heatDominationConstant n t R *
      Real.exp (-(1 / (2 * t)) * (∑ i, (z i) ^ 2) +
        heatDominationRate n t R * (∑ i, |z i|)) := by
  let C := heatDominationRate n t R
  have hR₀ : 0 ≤ R := (norm_nonneg _).trans hR
  have hC : 0 ≤ C := by unfold C heatDominationRate; positivity
  have hHeat : 0 < heatCommon t := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hG (u : ℝ) : 0 < heatGauge t u := Real.exp_pos _
  have hGX : (∏ i, heatCommon t * heatGauge t (x i)) ≤ heatCommon t ^ n := by
    calc
      _ ≤ ∏ _ : Fin n, heatCommon t := by
        apply Finset.prod_le_prod₀ (fun _ _ => mul_nonneg hHeat.le (hG _).le)
        intro i _
        apply mul_le_of_le_one_right hHeat.le
        unfold heatGauge
        apply Real.exp_le_one_iff.mpr
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
      _ = _ := by simp
  have hB : |(Newton.exponentialMatrix t⁻¹ x z).det| ≤
      (n.factorial : ℝ) * Real.exp (C * (‖z‖ + 1)) := by
    have he := abs_det_le_factorial_mul_pow (Newton.exponentialMatrix t⁻¹ x z)
      (abs_exponentialMatrix_apply_le t⁻¹ x z hR)
    rw [← Real.exp_natCast_mul, abs_of_pos (inv_pos.mpr ht)] at he
    unfold C heatDominationRate
    simpa only [mul_assoc] using he
  have hZ : (∏ i, heatGauge t (z i)) = Real.exp (-(1 / (2 * t)) * (∑ i, (z i) ^ 2)) := by
    unfold heatGauge
    rw [← Real.exp_sum, Finset.mul_sum]
    apply congrArg Real.exp
    exact Finset.sum_congr rfl (fun i _ => by ring)
  unfold normalizedHeatKernel
  rw [abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg hHeat.le (hG _).le),
    abs_of_nonneg (Finset.prod_nonneg fun _ _ => (hG _).le), hZ]
  calc
    _ ≤ (heatCommon t ^ n * ((n.factorial : ℝ) * Real.exp (C * (‖z‖ + 1)))) *
        Real.exp (-(1 / (2 * t)) * (∑ i, (z i) ^ 2)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hGX hB (abs_nonneg _) (by positivity)) (Real.exp_nonneg _)
    _ = heatDominationConstant n t R * Real.exp
        (-(1 / (2 * t)) * (∑ i, (z i) ^ 2) + C * ‖z‖) := by
      have he : Real.exp (C * (‖z‖ + 1)) = Real.exp C * Real.exp (C * ‖z‖) := by
        rw [← Real.exp_add]
        congr 1
        ring
      change _ = (heatCommon t ^ n * (n.factorial : ℝ) * Real.exp C) * _
      rw [he, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add_right
      (mul_le_mul_of_nonneg_left (norm_le_sum_abs z) hC) _)) (by unfold heatDominationConstant; positivity)

theorem abs_vandermonde_det_le {n : ℕ} (z : Fin n → ℝ) :
    |(Matrix.vandermonde z).det| ≤ (n.factorial : ℝ) *
      Real.exp ((n : ℝ) ^ 2 * (∑ i, |z i|)) := by
  have hNorm (i : Fin n) : |z i| ≤ Real.exp ‖z‖ := by
    have h := norm_le_pi_norm z i
    have hE := Real.add_one_le_exp ‖z‖
    change |z i| ≤ ‖z‖ at h
    linarith only [h, hE]
  have h (i j : Fin n) : |Matrix.vandermonde z i j| ≤ Real.exp ((n : ℝ) * ‖z‖) := by
    change |z i ^ j.val| ≤ _
    rw [abs_pow, Real.exp_natCast_mul n ‖z‖]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hNorm i) _).trans
      (pow_le_pow_right₀ (Real.one_le_exp_iff.mpr (norm_nonneg _)) j.isLt.le)
  have he := abs_det_le_factorial_mul_pow (Matrix.vandermonde z) h
  rw [← Real.exp_natCast_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    rw [pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_le_sum_abs z) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _))) (Nat.cast_nonneg _))

end

end SixVertexJams.Dyson

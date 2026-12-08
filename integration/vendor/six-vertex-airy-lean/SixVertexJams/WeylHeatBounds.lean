import SixVertexJams.KarlinMcGregorDomination
import SixVertexJams.WeylChamberIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace SixVertexJams.Dyson

open Set MeasureTheory Matrix Finset Filter
open scoped BigOperators Topology

noncomputable section

private theorem integrable_exp_quadratic_abs {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Integrable (fun z : ℝ => Real.exp (-a * z ^ 2 + b * |z|)) volume := by
  refine ((integrable_exp_neg_mul_sq (half_pos ha)).const_mul (Real.exp (b ^ 2 / (2 * a)))).mono'
    (by fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  apply le_of_mul_le_mul_left _ (show 0 < 2 * a by positivity)
  have hx : (2 * a) * (b ^ 2 / (2 * a)) = b ^ 2 := by field_simp
  simp only [mul_add, hx]
  nlinarith only [sq_nonneg (a * |z| - b), congrArg (fun v => a ^ 2 * v) (sq_abs z)]

private theorem integrable_exp_sum_quadratic_abs {n : ℕ} {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Integrable (fun z : Fin n → ℝ => Real.exp (-a * (∑ i, (z i) ^ 2) + b * ∑ i, |z i|)) volume := by
  have he (z : Fin n → ℝ) : Real.exp (-a * (∑ i, (z i) ^ 2) + b * ∑ i, |z i|) =
      ∏ i, Real.exp (-a * (z i) ^ 2 + b * |z i|) := by
    rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp_rw [he]
  rw [volume_pi]
  let g (_ : Fin n) (x : ℝ) := Real.exp (-a * x ^ 2 + b * |x|)
  have hg (i : Fin n) : Integrable (g i) (volume : Measure ℝ) :=
    integrable_exp_quadratic_abs ha b
  change Integrable (fun z : Fin n → ℝ => ∏ i, g i (z i)) (Measure.pi fun _ => volume)
  exact Integrable.fintype_prod hg

private theorem norm_le_sum_coordinate_abs {n : ℕ} (z : Fin n → ℝ) :
    ‖z‖ ≤ ∑ i, |z i| := by
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr
  intro i
  simpa only [Real.norm_eq_abs] using
    (Finset.single_le_sum (fun j _ => abs_nonneg (z j)) (Finset.mem_univ i))

/-- A Gaussian envelope for chamber heat transitions with any linear
exponential weight, uniform in initial data from a bounded set. -/
theorem exists_chamberHeat_exponential_envelope {n : ℕ} {t : ℝ} (ht : 0 < t) (R c : ℝ) (hc : 0 ≤ c) :
    ∃ D : (Fin n → ℝ) → ℝ, Integrable D volume ∧
      ∀ x : Fin n → ℝ, ‖x‖ ≤ R → ∀ z : Fin n → ℝ,
        ‖normalizedHeatKernel t x z * (Matrix.vandermonde z).det ^ 2 * Real.exp (c * ‖z‖)‖ ≤ D z := by
  let a := 1 / (2 * t)
  let b := heatDominationRate n t R + 2 * (n : ℝ) ^ 2 + c
  let C := heatDominationConstant n t R * (n.factorial : ℝ) ^ 2
  let D (z : Fin n → ℝ) := C * Real.exp (-a * (∑ i, (z i) ^ 2) + b * ∑ i, |z i|)
  have ha : 0 < a := by dsimp [a]; positivity
  have hC : 0 ≤ heatDominationConstant n t R := by
    unfold heatDominationConstant heatCommon
    positivity
  refine ⟨D, (integrable_exp_sum_quadratic_abs (n := n) ha b).const_mul C, ?_⟩
  intro x hx z
  let Z₁ := ∑ i, |z i|
  let Z₂ := ∑ i, (z i) ^ 2
  let A := heatDominationConstant n t R * Real.exp (-a * Z₂ + heatDominationRate n t R * Z₁)
  let B := (n.factorial : ℝ) * Real.exp ((n : ℝ) ^ 2 * Z₁)
  have hA : |normalizedHeatKernel t x z| ≤ A := abs_normalizedHeatKernel_le ht x z hx
  have hA₀ : 0 ≤ A := mul_nonneg hC (Real.exp_nonneg _)
  have hB : |(Matrix.vandermonde z).det| ^ 2 ≤ B ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_vandermonde_det_le z) _
  have hE : Real.exp (c * ‖z‖) ≤ Real.exp (c * Z₁) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (norm_le_sum_coordinate_abs z) hc)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ A * B ^ 2 * Real.exp (c * Z₁) := mul_le_mul (mul_le_mul hA hB (sq_nonneg _) hA₀) hE
      (Real.exp_nonneg _) (mul_nonneg hA₀ (sq_nonneg _))
    _ = D z := by
      unfold A B D C b
      rw [mul_pow, ← Real.exp_nat_mul]
      let u := -a * Z₂ + heatDominationRate n t R * Z₁
      let v := (2 : ℝ) * ((n : ℝ) ^ 2 * Z₁)
      have he : Real.exp u * Real.exp v * Real.exp (c * Z₁) =
          Real.exp (-a * Z₂ + (heatDominationRate n t R + 2 * (n : ℝ) ^ 2 + c) * Z₁) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp only [u, v]
        ring
      rw [← he]
      dsimp only [u, v]
      push_cast
      ring

/-- The one-step chamber integrals vary continuously through endpoint
collisions for measurable tests with at most exponential growth. -/
theorem continuous_chamberHeat_integral {n : ℕ} {t : ℝ} (ht : 0 < t)
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hB : ∀ z, ‖f z‖ ≤ C * Real.exp (c * ‖z‖)) :
    Continuous (fun x : Fin n → ℝ => ∫ z in strictChamber n,
      normalizedHeatKernel t x z * (Matrix.vandermonde z).det ^ 2 * f z) := by
  apply continuous_iff_seqContinuous.mpr
  intro x y hx
  let R := ‖y‖ + 1
  have hR : ∀ᶠ i in atTop, ‖x i‖ ≤ R := hx.norm (Iic_mem_nhds (lt_add_of_pos_right _ zero_lt_one))
  obtain ⟨D, hD, hK⟩ := exists_chamberHeat_exponential_envelope (n := n) ht R c hc
  apply tendsto_integral_filter_of_dominated_convergence (fun z => D z * C)
  · exact Eventually.of_forall fun i =>
      ((((continuous_normalizedHeatKernel_endpoints ht).comp (continuous_const.prodMk continuous_id)).mul
        (continuous_vandermonde_det.pow _)).measurable.mul hf).aestronglyMeasurable
  · filter_upwards [hR] with i hi
    apply ae_of_all
    intro z
    let q := normalizedHeatKernel t (x i) z * (Matrix.vandermonde z).det ^ 2
    change ‖q * f z‖ ≤ D z * C
    rw [norm_mul]
    calc
      _ ≤ ‖q‖ * (C * Real.exp (c * ‖z‖)) := mul_le_mul_of_nonneg_left (hB z) (norm_nonneg _)
      _ = ‖q * Real.exp (c * ‖z‖)‖ * C := by
        dsimp only [q]
        simp only [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hK (x i) hi z) hC
  · exact (hD.mul_const C).restrict
  · apply ae_of_all
    intro z
    exact ((tendsto_normalizedHeatKernel_endpoints ht hx tendsto_const_nhds).mul_const _).mul_const _

end

end SixVertexJams.Dyson

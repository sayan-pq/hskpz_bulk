import AggarwalHuang.HermiteWaveKernel
import AggarwalHuang.HermiteWaveTail

/-!
# Orthonormal Hermite waves and a projection bound for the variance
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

private theorem hermiteWave_mul_eq (i j : ℕ) (x : ℝ) :
    hermiteWave i x*hermiteWave j x =
      gaussianPDFReal 0 1 x*(gaussianHermite i x*gaussianHermite j x) := by
  rw [hermiteWave,hermiteWave,← hermiteWaveScale_sq]
  ring

theorem integrable_hermiteWave_mul (i j : ℕ) :
    Integrable (fun x => hermiteWave i x*hermiteWave j x) volume := by
  simp_rw [hermiteWave_mul_eq]
  have h := integrable_gaussianHermite_mul i j
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero] at h
  have hM := (integrable_withDensity_iff_integrable_smul' (μ := volume)
    (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp h
  simpa only [gaussianPDF_def,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),smul_eq_mul] using hM

theorem integral_hermiteWave_mul (i j : ℕ) :
    (∫ x, hermiteWave i x*hermiteWave j x) = if i = j then 1 else 0 := by
  simp_rw [hermiteWave_mul_eq]
  have h := integral_gaussianHermite_mul i j
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  simpa only [gaussianPDF_def,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),smul_eq_mul] using h

private theorem hermiteWaveKernel_sq_eq_sum (n : ℕ) (x y : ℝ) :
    hermiteWaveKernel n x y^2 = ∑ i : Fin n, ∑ j : Fin n,
      (hermiteWave i.val x*hermiteWave j.val x)*(hermiteWave i.val y*hermiteWave j.val y) := by
  unfold hermiteWaveKernel
  rw [pow_two,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem integrable_sq_hermiteWaveKernel_right (n : ℕ) (x : ℝ) :
    Integrable (fun y => hermiteWaveKernel n x y^2) volume := by
  simp_rw [hermiteWaveKernel_sq_eq_sum]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_hermiteWave_mul i.val j.val).const_mul _

theorem integral_sq_hermiteWaveKernel_right_set (n : ℕ) (x : ℝ) (S : Set ℝ) :
    (∫ y in S, hermiteWaveKernel n x y^2) = ∑ i : Fin n, ∑ j : Fin n,
      (hermiteWave i.val x*hermiteWave j.val x)*(∫ y in S, hermiteWave i.val y*hermiteWave j.val y) := by
  simp_rw [hermiteWaveKernel_sq_eq_sum]
  have h (i j : Fin n) : IntegrableOn (fun y =>
      (hermiteWave i.val x*hermiteWave j.val x)*(hermiteWave i.val y*hermiteWave j.val y)) S volume :=
    ((integrable_hermiteWave_mul i.val j.val).const_mul _).restrict
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => h i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => h i j)]
  simp_rw [integral_const_mul]

theorem integrable_integral_sq_hermiteWaveKernel (n : ℕ) (S : Set ℝ) :
    Integrable (fun x => ∫ y in S, hermiteWaveKernel n x y^2) volume := by
  simp_rw [integral_sq_hermiteWaveKernel_right_set]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_hermiteWave_mul i.val j.val).mul_const _

/-- The square integral of the projection kernel over one variable is its diagonal. -/
theorem integral_sq_hermiteWaveKernel_right (n : ℕ) (x : ℝ) :
    (∫ y, hermiteWaveKernel n x y^2) = hermiteWaveKernel n x x := by
  rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)),integral_sq_hermiteWaveKernel_right_set]
  simp only [Measure.restrict_univ,integral_hermiteWave_mul]
  unfold hermiteWaveKernel
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_ite,mul_one,mul_zero,← Fin.ext_iff,Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem integralOn_sq_hermiteWaveKernel_right_le_diag (n : ℕ) (x : ℝ) (S : Set ℝ) :
    (∫ y in S, hermiteWaveKernel n x y^2) ≤ hermiteWaveKernel n x x := by
  rw [← integral_sq_hermiteWaveKernel_right]
  exact setIntegral_le_integral (integrable_sq_hermiteWaveKernel_right n x)
    (ae_of_all _ fun _ => sq_nonneg _)

end
end AggarwalHuang

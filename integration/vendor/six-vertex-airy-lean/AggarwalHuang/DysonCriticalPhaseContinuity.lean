import AggarwalHuang.DysonFreeConvolutionPhase
import AggarwalHuang.StieltjesConvolutionSharpSupport
import AggarwalHuang.FreeConvolutionClassicalLocations
import AggarwalHuang.RandomProfileCountApproximation

/-!
# Global quantitative continuity of the actual critical phase

The exact boundary phase is the actual free-convolution upper tail.
The sharp subordination bound supplies the global density cap, so the
phase estimate holds across all support components and zero-height gaps.
-/
namespace AggarwalHuang
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem semicircleConvolutionDensity_le_sqrt_mass
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    semicircleConvolutionDensity μ hμ hτ y ≤ Real.sqrt (μ.real univ*τ⁻¹)/Real.pi := by
  unfold semicircleConvolutionDensity
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  exact (Complex.im_le_norm _).trans (norm_semicircleSubordinationTransform_le_sqrt_mass μ hμ hτ _)

lemma count_mul_sqrt_inverse_time_count {N t : ℝ} (hN : 0 < N) (ht : 0 < t) :
    N*Real.sqrt ((t*N)⁻¹)=Real.sqrt (N/t) := by
  have hLeft : 0 ≤ N*Real.sqrt ((t*N)⁻¹) := mul_nonneg hN.le (Real.sqrt_nonneg _)
  apply (sq_eq_sq₀ hLeft (Real.sqrt_nonneg _)).mp
  rw [mul_pow,Real.sq_sqrt (inv_nonneg.mpr (mul_pos ht hN).le),
    Real.sq_sqrt (div_nonneg hN.le ht.le)]
  field_simp

/-- The critical imaginary phase at the genuine boundary
subordination point, for an arbitrary finite source configuration. -/
def dysonCriticalImaginaryPhase {m : ℕ} (x : Fin (m+1) → ℝ) {t : ℝ} (ht : 0 < t) (y : ℝ) : ℝ :=
  (finiteDysonPhase t y x
    (stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)) (y:ℂ))).im

theorem dysonCriticalImaginaryPhase_abs_sub_le {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    |dysonCriticalImaginaryPhase x ht a-dysonCriticalImaginaryPhase x ht b| ≤
      Real.sqrt (criticalCount m/t)*|a-b| := by
  let μ : Measure ℝ := dysonEmpiricalLaw x
  let τ := t*criticalCount m
  have hμ : μ ≠ 0 := dysonEmpiricalLaw_ne_zero x
  have hτ : 0 < τ := mul_pos ht (criticalCount_pos m)
  let ν := semicircleFreeConvolutionMeasure μ hμ hτ
  let ρ := semicircleConvolutionDensity μ hμ hτ
  let D := Real.sqrt (τ⁻¹)/Real.pi
  let R := ∑ i,|x i|
  have hR : ∀ i,|x i| ≤ R := fun i =>
    Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
  have hSupport := ae_bound_dysonEmpiricalLaw hR
  letI : IsFiniteMeasure ν := isFiniteMeasure_semicircleFreeConvolutionMeasure μ hμ hτ hSupport
  letI : NullSingletonClass ν := noAtoms_semicircleFreeConvolutionMeasure μ hμ hτ
  have hDensity (y : ℝ) : ρ y ≤ D := by
    have h := semicircleConvolutionDensity_le_sqrt_mass μ hμ hτ y
    simpa only [show μ.real univ=1 by simp [μ],one_mul] using h
  have hTail := boundedDensity_tail_abs_sub_le (ν := ν) (ρ := ρ) rfl
    (div_nonneg (Real.sqrt_nonneg _) Real.pi_pos.le) hDensity a b
  have hIoi (y : ℝ) : ν.real (Ioi y)=ν.real (Ici y) := by
    change (ν (Ioi y)).toReal=(ν (Ici y)).toReal
    rw [measure_congr (Ioi_ae_eq_Ici (μ := ν) (a := y))]
  have hPhase (y : ℝ) : dysonCriticalImaginaryPhase x ht y=Real.pi*criticalCount m*ν.real (Ici y) := by
    have h := im_finiteDysonPhase_eq_semicircleConvolution_tail x ht hR y
    change dysonCriticalImaginaryPhase x ht y=Real.pi*criticalCount m*ν.real (Ioi y) at h
    rwa [hIoi y] at h
  rw [hPhase a,hPhase b,←mul_sub,abs_mul,abs_of_pos (mul_pos Real.pi_pos (criticalCount_pos m))]
  calc
    _ ≤ (Real.pi*criticalCount m)*(D*|a-b|) :=
      mul_le_mul_of_nonneg_left hTail (mul_pos Real.pi_pos (criticalCount_pos m)).le
    _ = (criticalCount m*Real.sqrt (τ⁻¹))*|a-b| := by dsimp [D];field_simp
    _ = _ := by rw [show τ=t*criticalCount m from rfl,count_mul_sqrt_inverse_time_count (criticalCount_pos m) ht]

theorem lipschitzWith_dysonCriticalImaginaryPhase {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) :
    LipschitzWith ⟨Real.sqrt (criticalCount m/t),Real.sqrt_nonneg _⟩ (dysonCriticalImaginaryPhase x ht) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  change dist (dysonCriticalImaginaryPhase x ht a) (dysonCriticalImaginaryPhase x ht b) ≤
    Real.sqrt (criticalCount m/t) * dist a b
  simpa only [Real.dist_eq] using dysonCriticalImaginaryPhase_abs_sub_le x ht a b

theorem continuous_dysonCriticalImaginaryPhase {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) : Continuous (dysonCriticalImaginaryPhase x ht) :=
  (lipschitzWith_dysonCriticalImaginaryPhase x ht).continuous

theorem dysonCriticalImaginaryPhase_abs_sub_le_commonCap {m : ℕ} (x : Fin (m+1) → ℝ)
    {t P : ℝ} (ht : 0 < t) (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hInv : t⁻¹ ≤ P)
    (a b : ℝ) :
    |dysonCriticalImaginaryPhase x ht a-dysonCriticalImaginaryPhase x ht b| ≤ P*|a-b| := by
  have hPN : 0 ≤ P := zero_le_one.trans hP
  have hNt : criticalCount m/t ≤ P^2 := by
    have h := mul_le_mul hN hInv (inv_nonneg.mpr ht.le) hPN
    simpa only [div_eq_mul_inv,pow_two] using h
  have hS : Real.sqrt (criticalCount m/t) ≤ P := by
    have hSq := Real.sq_sqrt (div_nonneg (criticalCount_pos m).le ht.le)
    have hPos := Real.sqrt_nonneg (criticalCount m/t)
    nlinarith
  exact (dysonCriticalImaginaryPhase_abs_sub_le x ht a b).trans
    (mul_le_mul_of_nonneg_right hS (abs_nonneg _))


/-- The polynomial observation window used near a half-quantile stays
inside a fixed quarter-unit imaginary-phase band. -/
theorem dysonCriticalImaginaryPhase_small_shift {m : ℕ} (x : Fin (m+1) → ℝ)
    {t P a b : ℝ} (ht : 0 < t) (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hInv : t⁻¹ ≤ P)
    (hShift : |a-b| ≤ 1/(24*P^4)) :
    |dysonCriticalImaginaryPhase x ht a-dysonCriticalImaginaryPhase x ht b| ≤ (1/4:ℝ) := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hP3 : 1 ≤ P^3 := one_le_pow₀ hP
  calc
    _ ≤ P*|a-b| := dysonCriticalImaginaryPhase_abs_sub_le_commonCap x ht hP hN hInv a b
    _ ≤ P*(1/(24*P^4)) := mul_le_mul_of_nonneg_left hShift hP0.le
    _ = 1/(24*P^3) := by field_simp [hP0.ne']
    _ ≤ 1/24 := one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hP3])
    _ ≤ _ := by norm_num

end
end AggarwalHuang

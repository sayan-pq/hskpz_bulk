import AggarwalHuang.DysonEmpiricalBoundaryContinuity
import AggarwalHuang.StieltjesConvolutionScaling

/-!
# The concrete random empirical semicircle-convolution profile

A measurable empirical source gives a jointly measurable random density.
The normalization below has mass `M` and is exactly the semicircle
convolution at variance `τ` of the empirical measure with mass `M`.
-/

namespace AggarwalHuang

open Set MeasureTheory Function
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

/-- The actual maximum absolute height of the finite empirical source. -/
def empiricalSourceRadius {m : ℕ} (x : Fin (m+1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |x i|)

theorem abs_le_empiricalSourceRadius {m : ℕ} (x : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    |x i| ≤ empiricalSourceRadius x :=
  Finset.le_sup' (fun j => |x j|) (Finset.mem_univ i)

/-- The probability-normalized convolution is multiplied by its desired
mass. Its variance is adjusted by that same mass. -/
def randomEmpiricalConvolutionProfile {Ω : Type*} {m : ℕ}
    (A : Ω → Fin (m+1) → ℝ) {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ)
    (ω : Ω) (z : ℝ) : ℝ :=
  M*semicircleConvolutionDensity (dysonEmpiricalLaw (A ω) : Measure ℝ)
    (dysonEmpiricalLaw_ne_zero (A ω)) (mul_pos hτ hM) z

/-- Joint measurability follows from the concrete empirical-source
density, so no measurable choice of density witnesses is required. -/
theorem measurable_randomEmpiricalConvolutionProfile
    {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (A : Ω → Fin (m+1) → ℝ)
    (hA : Measurable A) {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) :
    Measurable (uncurry (randomEmpiricalConvolutionProfile A hM hτ)) := by
  change Measurable (fun p : Ω × ℝ => M*semicircleConvolutionDensity
    (dysonEmpiricalLaw (A p.1) : Measure ℝ) (dysonEmpiricalLaw_ne_zero (A p.1))
      (mul_pos hτ hM) p.2)
  exact ((measurable_empirical_semicircleConvolutionDensity (mul_pos hτ hM)).comp
    ((hA.comp measurable_fst).prodMk measurable_snd)).const_mul M

theorem continuous_randomEmpiricalConvolutionProfile
    {Ω : Type*} {m : ℕ} (A : Ω → Fin (m+1) → ℝ)
    {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) (ω : Ω) :
    Continuous (randomEmpiricalConvolutionProfile A hM hτ ω) :=
  continuous_const.mul
    (continuous_semicircleConvolutionDensity (dysonEmpiricalLaw (A ω) : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero (A ω)) (mul_pos hτ hM))

theorem randomEmpiricalConvolutionProfile_nonneg
    {Ω : Type*} {m : ℕ} (A : Ω → Fin (m+1) → ℝ)
    {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) (ω : Ω) (z : ℝ) :
    0 ≤ randomEmpiricalConvolutionProfile A hM hτ ω z :=
  mul_nonneg hM.le (semicircleConvolutionDensity_nonneg (dysonEmpiricalLaw (A ω) : Measure ℝ)
    (dysonEmpiricalLaw_ne_zero (A ω)) (mul_pos hτ hM) z)

theorem hasCompactSupport_randomEmpiricalConvolutionProfile
    {Ω : Type*} {m : ℕ} (A : Ω → Fin (m+1) → ℝ)
    {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) (ω : Ω) :
    HasCompactSupport (randomEmpiricalConvolutionProfile A hM hτ ω) := by
  exact HasCompactSupport.mul_left
    (hasCompactSupport_semicircleConvolutionDensity (dysonEmpiricalLaw (A ω) : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero (A ω)) (mul_pos hτ hM)
        (ae_bound_dysonEmpiricalLaw (abs_le_empiricalSourceRadius (A ω))))

theorem integrable_randomEmpiricalConvolutionProfile
    {Ω : Type*} {m : ℕ} (A : Ω → Fin (m+1) → ℝ)
    {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) (ω : Ω) :
    Integrable (randomEmpiricalConvolutionProfile A hM hτ ω) volume :=
  (continuous_randomEmpiricalConvolutionProfile A hM hτ ω).integrable_of_hasCompactSupport
    (hasCompactSupport_randomEmpiricalConvolutionProfile A hM hτ ω)

/-- The measure of the random density is the mass multiple of the
probability-normalized semicircle convolution. -/
theorem randomEmpiricalConvolutionProfile_measure_eq_smul
    {Ω : Type*} {m : ℕ} (A : Ω → Fin (m+1) → ℝ)
    {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) (ω : Ω) :
    volume.withDensity (fun z => ENNReal.ofReal (randomEmpiricalConvolutionProfile A hM hτ ω z))=
      M.toNNReal • semicircleFreeConvolutionMeasure
        (dysonEmpiricalLaw (A ω) : Measure ℝ) (dysonEmpiricalLaw_ne_zero (A ω)) (mul_pos hτ hM) := by
  ext S hS
  rw [withDensity_apply _ hS,Measure.coe_nnreal_smul_apply,semicircleFreeConvolutionMeasure,
    withDensity_apply _ hS]
  simp_rw [randomEmpiricalConvolutionProfile,ENNReal.ofReal_mul hM.le]
  rw [lintegral_const_mul' (ENNReal.ofReal M) _ ENNReal.ofReal_ne_top,
    show ENNReal.ofReal M=(M.toNNReal:ℝ≥0∞) from rfl]

theorem randomEmpiricalConvolutionProfile_measure_univ
    {Ω : Type*} {m : ℕ} (A : Ω → Fin (m+1) → ℝ)
    {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) (ω : Ω) :
    volume.withDensity (fun z => ENNReal.ofReal (randomEmpiricalConvolutionProfile A hM hτ ω z)) univ=
      ENNReal.ofReal M := by
  rw [randomEmpiricalConvolutionProfile_measure_eq_smul,Measure.coe_nnreal_smul_apply,
    semicircleFreeConvolutionMeasure_univ _ _ (mul_pos hτ hM)
      (ae_bound_dysonEmpiricalLaw (abs_le_empiricalSourceRadius (A ω))),measure_univ,mul_one]
  rfl

/-- The constructed real density has exactly the prescribed total mass. -/
theorem integral_randomEmpiricalConvolutionProfile
    {Ω : Type*} {m : ℕ} (A : Ω → Fin (m+1) → ℝ)
    {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) (ω : Ω) :
    (∫ z,randomEmpiricalConvolutionProfile A hM hτ ω z)=M := by
  have h := randomEmpiricalConvolutionProfile_measure_univ A hM hτ ω
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_randomEmpiricalConvolutionProfile A hM hτ ω)
      (ae_of_all _ (randomEmpiricalConvolutionProfile_nonneg A hM hτ ω))] at h
  have hReal := congrArg ENNReal.toReal h
  simpa only [ENNReal.toReal_ofReal
    (integral_nonneg (randomEmpiricalConvolutionProfile_nonneg A hM hτ ω)),
      ENNReal.toReal_ofReal hM.le] using hReal

theorem smul_dysonEmpiricalLaw_ne_zero {m : ℕ} (x : Fin (m+1) → ℝ)
    {M : ℝ} (hM : 0 < M) :
    M.toNNReal • (dysonEmpiricalLaw x : Measure ℝ) ≠ 0 := by
  apply Measure.measure_univ_ne_zero.mp
  rw [Measure.coe_nnreal_smul_apply,measure_univ,mul_one]
  apply ENNReal.coe_ne_zero.mpr
  have hPos : (0:ℝ≥0) < M.toNNReal := Real.toNNReal_pos.mpr hM
  exact hPos.ne'

/-- The density is exactly that of `M` times the empirical source
convolved with a semicircle at variance `τ`. -/
theorem randomEmpiricalConvolutionProfile_measure_eq
    {Ω : Type*} {m : ℕ} (A : Ω → Fin (m+1) → ℝ)
    {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) (ω : Ω) :
    volume.withDensity (fun z => ENNReal.ofReal (randomEmpiricalConvolutionProfile A hM hτ ω z))=
      semicircleFreeConvolutionMeasure (M.toNNReal • (dysonEmpiricalLaw (A ω) : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero (A ω) hM) hτ := by
  let a : ℝ≥0 := M.toNNReal
  have ha : 0 < a := Real.toNNReal_pos.mpr hM
  have h := semicircleFreeConvolutionMeasure_smul_map_mul
    (dysonEmpiricalLaw (A ω) : Measure ℝ) (dysonEmpiricalLaw_ne_zero (A ω))
    (mul_pos hτ hM) (ae_bound_dysonEmpiricalLaw (abs_le_empiricalSourceRadius (A ω)))
    (a := a) (b := 1) ha (by norm_num)
  have hTime : τ*M/M=τ := mul_div_cancel_right₀ τ hM.ne'
  dsimp only [a] at h
  have hScaling : semicircleFreeConvolutionMeasure
      (M.toNNReal • (dysonEmpiricalLaw (A ω) : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero (A ω) hM) hτ=
      M.toNNReal • semicircleFreeConvolutionMeasure
        (dysonEmpiricalLaw (A ω) : Measure ℝ) (dysonEmpiricalLaw_ne_zero (A ω)) (mul_pos hτ hM) := by
    simpa only [one_pow,mul_one,one_mul,Measure.map_id',Real.coe_toNNReal M hM.le,hTime] using h
  rw [hScaling]
  exact randomEmpiricalConvolutionProfile_measure_eq_smul A hM hτ ω

end
end AggarwalHuang

import AggarwalHuang.DysonGraphProductDoubleCap
import AggarwalHuang.GaussianPoleStripNorm

/-! # Actual Gaussian residue core-cap products are integrable and vanish with cap height -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

def gaussianResidueCoreCapKernel {n : ℕ} (x : Fin n → ℝ) (t E : ℝ)
    (S V τ : ℝ → ℂ) (e : Bool) (U : ℝ) (p : ℝ × ℝ) : ℂ :=
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  τ p.1*V p.1*poleStripReflection e I*
    (F (S p.1)/F (poleStripReflection e (verticalLinePoint U p.2)))/
      (S p.1-poleStripReflection e (verticalLinePoint U p.2))^2

theorem dyson_gaussian_residue_core_cap_integrable_bound {n : ℕ} (x : Fin n → ℝ)
    {t E A U h a b B : ℝ} (ht : 0 < t) (hh : 0 < h)
    (hSource : ∀ i,|x i| ≤ A) (hFar : A+Real.sqrt ((n:ℝ)*t)+1 ≤ |U|)
    (hPhase : 0 ≤ (finiteDysonPhase t E x (verticalLinePoint U h)).re)
    (S V τ : ℝ → ℂ) (hS : Continuous S) (hV : Continuous V) (hτ : Measurable τ)
    (hτBound : ∀ r,‖τ r‖ ≤ 1) (hCore : ∀ r ∈ Icc a b,|(S r).re| ≤ B)
    (hSep : B+1 ≤ |U|) (e : Bool) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    IntegrableOn (gaussianResidueCoreCapKernel x t E S V τ e U)
      (Icc a b ×ˢ Icc (0:ℝ) h) ((volume : Measure ℝ).prod volume) ∧
      (∫ p in Icc a b ×ˢ Icc (0:ℝ) h,‖gaussianResidueCoreCapKernel x t E S V τ e U p‖
        ∂((volume : Measure ℝ).prod volume)) ≤ (∫ r in Icc a b,‖V r‖*‖F (S r)‖)*h := by
  intro F
  let T := Icc a b ×ˢ Icc (0:ℝ) h
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let ν := (volume : Measure ℝ).restrict (Icc (0:ℝ) h)
  let f := fun r => ‖V r‖*‖F (S r)‖
  have hFC : Continuous F := (differentiable_gaussianInverseHeatIntegrand _ t E).continuous
  have hFI : Integrable f μ :=
    ((hV.norm.mul (hFC.comp hS).norm).continuousOn.integrableOn_compact isCompact_Icc)
  have hOne : Integrable (fun _ : ℝ => (1:ℝ)) ν := integrableOn_const isCompact_Icc.measure_ne_top
  have hEnv : Integrable (fun p : ℝ × ℝ => f p.1*(1:ℝ)) (μ.prod ν) := hFI.mul_prod hOne
  have hEnvT : IntegrableOn (fun p : ℝ × ℝ => f p.1*(1:ℝ)) T ((volume : Measure ℝ).prod volume) := by
    simpa only [μ,ν,T,Measure.prod_restrict,IntegrableOn] using hEnv
  have hRefNorm (z : ℂ) : ‖poleStripReflection e z‖=‖z‖ := by cases e <;> simp [poleStripReflection]
  have hDom (p : ℝ × ℝ) (hp : p ∈ T) :
      ‖gaussianResidueCoreCapKernel x t E S V τ e U p‖ ≤ f p.1*(1:ℝ) := by
    have hTri : |U| ≤ |U-(S p.1).re|+|(S p.1).re| := by
      simpa only [sub_add_cancel] using abs_add_le (U-(S p.1).re) (S p.1).re
    have hGap : 1 ≤ |U-(S p.1).re| := by linarith only [hTri,hSep,hCore p.1 hp.1]
    have hDR : (S p.1-poleStripReflection e (verticalLinePoint U p.2)).re=(S p.1).re-U := by
      cases e <;> simp [poleStripReflection,verticalLinePoint]
    have hD : 1 ≤ ‖S p.1-poleStripReflection e (verticalLinePoint U p.2)‖ := by
      have h := Complex.abs_re_le_norm (S p.1-poleStripReflection e (verticalLinePoint U p.2))
      rw [hDR,abs_sub_comm] at h
      exact hGap.trans h
    have hD2 : 1 ≤ ‖S p.1-poleStripReflection e (verticalLinePoint U p.2)‖^2 := by nlinarith only [hD]
    have hInv : ‖(F (poleStripReflection e (verticalLinePoint U p.2)))⁻¹‖ ≤ 1 := by
      have h := norm_inverseGaussian_dyson_reflected_cap_le_one x ht E U A h hSource hFar hh hPhase e hp.2
      cases e <;> simpa only [F,poleStripReflection,dysonConjugateIf,Bool.false_eq_true,↓reduceIte] using h
    calc
      _ = (‖τ p.1‖*‖V p.1‖*1*(‖F (S p.1)‖*‖(F (poleStripReflection e (verticalLinePoint U p.2)))⁻¹‖))/
          ‖S p.1-poleStripReflection e (verticalLinePoint U p.2)‖^2 := by
        simp only [gaussianResidueCoreCapKernel,F,norm_mul,norm_pow,hRefNorm,norm_I,
          div_eq_mul_inv,norm_inv]
      _ ≤ (1*‖V p.1‖*1*(‖F (S p.1)‖*1))/1 := by
        apply div_le_div₀ (by positivity) ?_ (by norm_num) hD2
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hτBound p.1)
          (norm_nonneg _)) zero_le_one) (mul_le_mul_of_nonneg_left hInv (norm_nonneg _))
            (by positivity) (by positivity)
      _ = _ := by simp only [f,one_mul,mul_one,div_one]
  have hSM := hS.measurable
  have hVM := hV.measurable
  have hFM := hFC.measurable
  have hConjM := Complex.continuous_conj.measurable
  have hKM : Measurable (gaussianResidueCoreCapKernel x t E S V τ e U) := by
    change Measurable (fun p : ℝ × ℝ => τ p.1*V p.1*poleStripReflection e I*
      (F (S p.1)/F (poleStripReflection e (verticalLinePoint U p.2)))/
        (S p.1-poleStripReflection e (verticalLinePoint U p.2))^2)
    cases e <;> simp only [poleStripReflection,verticalLinePoint,Bool.false_eq_true,↓reduceIte] <;> fun_prop
  have hDomAE : ∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict T,
      ‖gaussianResidueCoreCapKernel x t E S V τ e U p‖ ≤ f p.1*(1:ℝ) :=
    (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono hDom
  have hI := hEnvT.mono' hKM.aestronglyMeasurable hDomAE
  refine ⟨hI,?_⟩
  calc
    _ ≤ ∫ p in T,f p.1*(1:ℝ) ∂((volume : Measure ℝ).prod volume) :=
      integral_mono_ae hI.norm hEnvT hDomAE
    _ = (∫ r in Icc a b,f r)*h := by
      rw [show ((volume : Measure ℝ).prod volume).restrict T=μ.prod ν by
        simp only [μ,ν,T,Measure.prod_restrict]]
      rw [integral_prod_mul f (fun _ : ℝ => (1:ℝ))]
      simp [μ,ν,Measure.real,hh.le]
    _ = _ := rfl

end
end AggarwalHuang

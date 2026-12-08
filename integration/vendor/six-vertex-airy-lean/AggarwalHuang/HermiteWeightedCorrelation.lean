import AggarwalHuang.HermiteGapLimit

/-!
# Correlation convergence with bounded spatial tests

The right-half-line Hadamard estimate controls any bounded
measurable multiplier supported in that half-line.
-/

namespace AggarwalHuang

open Set MeasureTheory Filter
open SixVertexJams.Airy SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal Topology

noncomputable section

def verticalRegionAbove (T : Finset ℝ) (a : ℝ) : Set (T × ℝ) :=
  {z | a ≤ z.2}

theorem integrable_and_tendsto_weightedHermiteCorrelation {T : Finset ℝ} {k : ℕ}
    {g : (Fin k → T × ℝ) → ℝ} (hg : Measurable g) {B a : ℝ} (hB : 0 ≤ B)
    (hNorm : ∀ z, ‖g z‖ ≤ B)
    (hSupport : ∀ z, z ∉ Set.univ.pi (fun _ : Fin k => verticalRegionAbove T a) → g z = 0) :
    let ν := Measure.pi (fun _ : Fin k => finiteTimeIntensity T)
    Integrable (fun z => g z*correlationDensity T k z) ν ∧
    Tendsto (fun n : ℕ => ∫ z, g z*finiteHermiteCorrelationDensity T n k z ∂ν)
      atTop (𝓝 (∫ z, g z*correlationDensity T k z ∂ν)) := by
  let A : Set (T × ℝ) := verticalRegionAbove T a
  let D := Set.univ.pi (fun _ : Fin k => A)
  let I := finiteTimeIntensity T
  let ν := Measure.pi (fun _ : Fin k => I)
  have hA : MeasurableSet A := measurableSet_le measurable_const measurable_snd
  have hD : MeasurableSet D := MeasurableSet.univ_pi fun _ => hA
  have hAbove : ∀ z ∈ A, a ≤ z.2 := fun _ h => h
  letI : SigmaFinite I := by unfold I finiteTimeIntensity; infer_instance
  obtain ⟨c,K,hc,hK,hKernel⟩ := exists_rescaledHermiteKernel_finiteTime_bound T a
  let w := A.indicator (fun z => Real.exp (-(2*c)*z.2))
  let G (z : Fin k → T × ℝ) := B*((Real.sqrt k*K)^k * ∏ i, w (z i))
  have hW : Integrable w I := integrable_region_exponential T hA hAbove hc
  have hG : Integrable G ν :=
    ((Integrable.fintype_prod (fun _ : Fin k => hW)).const_mul _).const_mul _
  have hGnonneg (z : Fin k → T × ℝ) : 0 ≤ G z := mul_nonneg hB
    (mul_nonneg (pow_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK) _)
      (Finset.prod_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) _))
  have hBound : ∀ᶠ n : ℕ in atTop, ∀ z, ‖g z*finiteHermiteCorrelationDensity T n k z‖ ≤ G z := by
    filter_upwards [hKernel,eventually_ge_atTop k] with n hn hk z
    by_cases hz : z ∈ D
    · rw [finiteHermiteCorrelationDensity_eq_of_le T hk,norm_mul,Real.norm_eq_abs
        (rescaledHermiteCorrelationDensity T n k z)]
      have h := abs_indicator_rescaledHermiteCorrelationDensity_le hK hAbove hn k z
      rw [indicator_of_mem hz] at h
      exact mul_le_mul (hNorm z) h (abs_nonneg _) hB
    · simp only [hSupport z hz,zero_mul,norm_zero]
      exact hGnonneg z
  have hLimit (z : Fin k → T × ℝ) :
      Tendsto (fun n => g z*finiteHermiteCorrelationDensity T n k z)
        atTop (𝓝 (g z*correlationDensity T k z)) := by
    apply ((tendsto_rescaledHermiteCorrelationDensity T k z).const_mul _).congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [finiteHermiteCorrelationDensity_eq_of_le T hn]
  refine ⟨hG.mono' (hg.mul (measurable_correlationDensity T k)).aestronglyMeasurable
    (ae_of_all _ fun z => le_of_tendsto (hLimit z).norm (hBound.mono fun n hn => hn z)),?_⟩
  apply tendsto_integral_filter_of_dominated_convergence (μ := ν) G
  · exact Eventually.of_forall fun n =>
      (hg.mul (measurable_finiteHermiteCorrelationDensity T n k)).aestronglyMeasurable
  · exact hBound.mono fun _ hn => ae_of_all _ hn
  · exact hG
  · exact ae_of_all _ hLimit

end

end AggarwalHuang

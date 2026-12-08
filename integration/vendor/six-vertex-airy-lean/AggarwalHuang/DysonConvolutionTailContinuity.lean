import AHMeasureCompat
import AggarwalHuang.RandomEmpiricalConvolutionDensity
import AggarwalHuang.StieltjesConvolutionSharpSupport

/-!
# Continuity of actual empirical semicircle-convolution tails

Near any finite source configuration the sharp support theorem gives a
common compact density support.  Joint density continuity and the
global density bound then give dominated continuity of each actual
half-line mass.  Coincident source coordinates are permitted.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory Function
open SixVertexJams.Dyson
open scoped Topology

noncomputable section

theorem empiricalConvolution_tail_eq_profile_integral {m : ℕ} {M τ : ℝ}
    (hM : 0 < M) (hτ : 0 < τ) (x : Fin (m+1) → ℝ) (s : ℝ) :
    (semicircleFreeConvolutionMeasure (M.toNNReal • (dysonEmpiricalLaw x : Measure ℝ))
      (smul_dysonEmpiricalLaw_ne_zero x hM) hτ).real (Ici s) =
        ∫ z in Ici s,randomEmpiricalConvolutionProfile id hM hτ x z := by
  have hMeasure := randomEmpiricalConvolutionProfile_measure_eq id hM hτ x
  dsimp only [id_eq] at hMeasure
  rw [← hMeasure,measureReal_def,
    withDensity_apply _ measurableSet_Ici,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_randomEmpiricalConvolutionProfile id hM hτ x).integrableOn
      (ae_of_all _ fun z => randomEmpiricalConvolutionProfile_nonneg id hM hτ x z),
    ENNReal.toReal_ofReal (integral_nonneg fun z =>
      randomEmpiricalConvolutionProfile_nonneg id hM hτ x z)]

set_option maxHeartbeats 1000000 in
theorem continuous_empiricalConvolution_profileTail {m : ℕ} {M τ : ℝ}
    (hM : 0 < M) (hτ : 0 < τ) (s : ℝ) :
    Continuous (fun x : Fin (m+1) → ℝ =>
      ∫ z in Ici s,randomEmpiricalConvolutionProfile id hM hτ x z) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let R := empiricalSourceRadius x+1
  let S := R+2*Real.sqrt (τ*M)
  let C := M*(((τ*M)⁻¹+1)/2/Real.pi)
  let bound : ℝ → ℝ := (Icc (-S) S).indicator (fun _ => C)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hNear : ∀ᶠ v in 𝓝 x,∀ i,|v i| ≤ R := by
    apply eventually_all.mpr
    intro i
    have hi : |x i| < R := by
      have hi := abs_le_empiricalSourceRadius x i
      dsimp only [R]
      linarith only [hi]
    exact ((continuous_abs.comp (continuous_apply i)).continuousAt.eventually
      (Iio_mem_nhds hi)).mono fun _ hv => hv.le
  have hNorm (v : Fin (m+1) → ℝ) (z : ℝ) :
      ‖randomEmpiricalConvolutionProfile id hM hτ v z‖ ≤ C := by
    have h := norm_semicircleConvolutionDensity_le
      (dysonEmpiricalLaw v : Measure ℝ) (dysonEmpiricalLaw_ne_zero v) (mul_pos hτ hM) z
    simp only [measureReal_univ_eq_one] at h
    simpa only [randomEmpiricalConvolutionProfile,id_eq,norm_mul,Real.norm_of_nonneg hM.le,C]
      using mul_le_mul_of_nonneg_left h hM.le
  have hZero (v : Fin (m+1) → ℝ) (hv : ∀ i,|v i| ≤ R) (z : ℝ)
      (hz : z ∉ Icc (-S) S) : randomEmpiricalConvolutionProfile id hM hτ v z=0 := by
    have hSource : ∀ᵐ a ∂(dysonEmpiricalLaw v : Measure ℝ),a ∈ Icc (-R) R :=
      (ae_bound_dysonEmpiricalLaw hv).mono fun _ ha => abs_le.mp ha
    have hNot : z ∉ Icc (-R-2*Real.sqrt ((τ*M)*(dysonEmpiricalLaw v : Measure ℝ).real univ))
        (R+2*Real.sqrt ((τ*M)*(dysonEmpiricalLaw v : Measure ℝ).real univ)) := by
      simpa only [measureReal_univ_eq_one,mul_one,S,neg_add_rev,sub_eq_add_neg,add_comm] using hz
    change M*semicircleConvolutionDensity (dysonEmpiricalLaw v : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero v) (mul_pos hτ hM) z=0
    rw [semicircleConvolutionDensity_eq_zero_of_not_mem_sharpSupport _ _ _ hSource hNot,mul_zero]
  have hInt : Integrable bound (volume : Measure ℝ) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (isCompact_Icc.measure_ne_top))
  have hDom : ∀ᶠ v in 𝓝 x,∀ᵐ z ∂(volume.restrict (Ici s)),
      ‖randomEmpiricalConvolutionProfile id hM hτ v z‖ ≤ bound z := by
    filter_upwards [hNear] with v hv
    apply ae_of_all
    intro z
    by_cases hz : z ∈ Icc (-S) S
    · simpa only [bound,Set.indicator_of_mem hz] using hNorm v z
    · simp only [hZero v hv z hz,norm_zero,bound,Set.indicator_of_notMem hz,le_refl]
  have hContinuous (z : ℝ) :
      Continuous (fun v : Fin (m+1) → ℝ => randomEmpiricalConvolutionProfile id hM hτ v z) := by
    change Continuous (fun v : Fin (m+1) → ℝ => M*semicircleConvolutionDensity
      (dysonEmpiricalLaw v : Measure ℝ) (dysonEmpiricalLaw_ne_zero v) (mul_pos hτ hM) z)
    have hPair : Continuous (fun v : Fin (m+1) → ℝ => (v, z)) :=
      continuous_id.prodMk continuous_const
    have hDensity : Continuous (fun v : Fin (m+1) → ℝ => semicircleConvolutionDensity
        (dysonEmpiricalLaw v : Measure ℝ) (dysonEmpiricalLaw_ne_zero v) (mul_pos hτ hM) z) :=
      by
        have h := (continuous_empirical_semicircleConvolutionDensity (m := m) (mul_pos hτ hM)).comp hPair
        exact h
    exact (continuous_const : Continuous (fun _ : Fin (m+1) → ℝ => M)).mul hDensity
  have hBound : Integrable bound (volume.restrict (Ici s)) := hInt.integrableOn
  exact continuousAt_of_dominated (μ := volume.restrict (Ici s))
    (F := fun v : Fin (m+1) → ℝ => randomEmpiricalConvolutionProfile id hM hτ v)
    (Eventually.of_forall fun v =>
      (continuous_randomEmpiricalConvolutionProfile id hM hτ v).aestronglyMeasurable)
    hDom hBound (ae_of_all _ fun z => (hContinuous z).continuousAt)

theorem continuous_empiricalConvolution_tail {m : ℕ} {M τ : ℝ}
    (hM : 0 < M) (hτ : 0 < τ) (s : ℝ) :
    Continuous (fun x : Fin (m+1) → ℝ =>
      (semicircleFreeConvolutionMeasure (M.toNNReal • (dysonEmpiricalLaw x : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero x hM) hτ).real (Ici s)) := by
  simp_rw [empiricalConvolution_tail_eq_profile_integral hM hτ]
  exact continuous_empiricalConvolution_profileTail hM hτ s

theorem tendsto_empiricalConvolution_tail {m : ℕ} {M τ : ℝ}
    (hM : 0 < M) (hτ : 0 < τ) (X : ℕ → Fin (m+1) → ℝ) {x : Fin (m+1) → ℝ}
    (hX : Tendsto X atTop (𝓝 x)) (s : ℝ) :
    Tendsto (fun j =>
      (semicircleFreeConvolutionMeasure (M.toNNReal • (dysonEmpiricalLaw (X j) : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero (X j) hM) hτ).real (Ici s)) atTop
      (𝓝 ((semicircleFreeConvolutionMeasure (M.toNNReal • (dysonEmpiricalLaw x : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero x hM) hτ).real (Ici s))) :=
  (continuous_empiricalConvolution_tail hM hτ s).continuousAt.tendsto.comp hX

theorem continuous_closedEmpiricalConvolution_tail {m : ℕ} {M τ : ℝ}
    (hM : 0 < M) (hτ : 0 < τ) (s : ℝ) :
    Continuous (fun x : closedChamber (m+1) =>
      (semicircleFreeConvolutionMeasure (M.toNNReal • (dysonEmpiricalLaw x.val : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero x.val hM) hτ).real (Ici s)) :=
  (continuous_empiricalConvolution_tail hM hτ s).comp continuous_subtype_val

theorem semicircleFreeConvolutionMeasure_real_Ioi_eq_Ici
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (s : ℝ) :
    (semicircleFreeConvolutionMeasure μ hμ hτ).real (Ioi s)=
      (semicircleFreeConvolutionMeasure μ hμ hτ).real (Ici s) := by
  haveI : NullSingletonClass (semicircleFreeConvolutionMeasure μ hμ hτ) :=
    inferInstanceAs (NullSingletonClass (volume.withDensity (fun z => ENNReal.ofReal (semicircleConvolutionDensity μ hμ hτ z))))
  exact congrArg ENNReal.toReal (measure_congr (Ioi_ae_eq_Ici
    (μ:=semicircleFreeConvolutionMeasure μ hμ hτ) (a:=s)))

theorem continuous_empiricalConvolution_openTail {m : ℕ} {M τ : ℝ}
    (hM : 0 < M) (hτ : 0 < τ) (s : ℝ) :
    Continuous (fun x : Fin (m+1) → ℝ =>
      (semicircleFreeConvolutionMeasure (M.toNNReal • (dysonEmpiricalLaw x : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero x hM) hτ).real (Ioi s)) := by
  simp_rw [semicircleFreeConvolutionMeasure_real_Ioi_eq_Ici]
  exact continuous_empiricalConvolution_tail hM hτ s

theorem continuous_closedEmpiricalConvolution_openTail {m : ℕ} {M τ : ℝ}
    (hM : 0 < M) (hτ : 0 < τ) (s : ℝ) :
    Continuous (fun x : closedChamber (m+1) =>
      (semicircleFreeConvolutionMeasure (M.toNNReal • (dysonEmpiricalLaw x.val : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero x.val hM) hτ).real (Ioi s)) :=
  (continuous_empiricalConvolution_openTail hM hτ s).comp continuous_subtype_val

end
end AggarwalHuang

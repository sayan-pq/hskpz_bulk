module

public import HalfSpaceKPZ.Polymer.WhittakerHalfSquareComplex
public import HalfSpaceKPZ.Polymer.FourierPlancherelIntegral
import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # The scalar Gamma regularization used in Whittaker orthogonality -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped FourierTransform InnerProductSpace SchwartzMap Topology

namespace HalfSpaceKPZ.Polymer

private def logGammaRegulator (ε x : ℝ) : ℂ :=
  Real.exp (-ε*Real.exp (-x)-ε*x)

private theorem logGammaRegulator_eq (ε x : ℝ) :
    logGammaRegulator ε x = complexScaledLogInverseGammaWeight (ε:ℂ) ε x := by
  simp only [logGammaRegulator, complexScaledLogInverseGammaWeight, Complex.ofReal_exp,
    Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_mul, neg_mul]

private theorem integrable_logGammaRegulator {ε : ℝ} (hε : 0 < ε) :
    Integrable (logGammaRegulator ε) := by
  rw [show logGammaRegulator ε = complexScaledLogInverseGammaWeight (ε:ℂ) ε from
    funext (logGammaRegulator_eq ε)]
  exact integrable_complexScaledLogInverseGammaWeight (by simpa only [Complex.ofReal_re] using hε) hε

/-- The scalar spectral regulator is Euler's Gamma integral in Fourier coordinates. -/
@[expose] def whittakerGammaRegulator (ε t : ℝ) : ℂ :=
  let z : ℂ := (ε:ℂ)+((2*Real.pi*t:ℝ):ℂ)*Complex.I
  Complex.exp (-z*(Real.log ε:ℂ))*Complex.Gamma z

private theorem fourier_logGammaRegulator_eq {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    𝓕 (logGammaRegulator ε) t = whittakerGammaRegulator ε t := by
  let z : ℂ := (ε:ℂ)+((2*Real.pi*t:ℝ):ℂ)*Complex.I
  have hz : 0 < z.re := by simpa [z,Complex.mul_re] using hε
  change _ = Complex.exp (-z*(Real.log ε:ℂ))*Complex.Gamma z
  rw [← integral_complexScaledLogInverseGammaWeight hz hε, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul,logGammaRegulator_eq,complexScaledLogInverseGammaWeight,
    complexScaledLogInverseGammaWeight,← Complex.exp_add]
  congr 1
  simp only [z,Complex.ofReal_mul,Complex.ofReal_neg]
  ring

private theorem norm_logGammaRegulator_le_one {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    ‖logGammaRegulator ε x‖ ≤ 1 := by
  have hx : 0 ≤ Real.exp (-x)+x := by linarith [Real.add_one_le_exp (-x)]
  have hp := mul_nonneg hε hx
  rw [logGammaRegulator,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr (by linarith only [hp])

private def logGammaRegulatorProduct {ι : Type*} [Fintype ι] (ε : ℝ) (x : EuclideanSpace ℝ ι) : ℂ :=
  ∏ i, logGammaRegulator ε (x i)

private theorem integrable_logGammaRegulatorProduct {ι : Type*} [Fintype ι] {ε : ℝ} (hε : 0 < ε) :
    Integrable (logGammaRegulatorProduct (ι := ι) ε) :=
  (PiLp.volume_preserving_ofLp ι).integrable_comp_of_integrable
    (Integrable.fintype_prod (fun _ : ι => integrable_logGammaRegulator hε))

private theorem fourier_logGammaRegulatorProduct_eq {ι : Type*} [Fintype ι] {ε : ℝ} (hε : 0 < ε)
    (t : EuclideanSpace ℝ ι) :
    𝓕 (logGammaRegulatorProduct (ι := ι) ε) t = ∏ i, whittakerGammaRegulator ε (t i) := by
  let e := MeasurableEquiv.toLp 2 (ι → ℝ)
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp ι
  rw [Real.fourier_eq', ← he.integral_comp']
  have hp (x : ι → ℝ) :
      Complex.exp ((↑(-2*Real.pi*⟪e x,t⟫_ℝ):ℂ)*Complex.I) • logGammaRegulatorProduct ε (e x) =
      ∏ i, Complex.exp ((↑(-2*Real.pi*x i*t i):ℂ)*Complex.I) • logGammaRegulator ε (x i) := by
    simp only [logGammaRegulatorProduct, smul_eq_mul, Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 2
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, PiLp.inner_apply, Finset.mul_sum]
    congr 1
    apply congrArg Complex.ofReal
    apply Finset.sum_congr rfl
    intro i _
    change -2*Real.pi*(t i*x i) = -2*Real.pi*x i*t i
    ring
  change (∫ x : ι → ℝ,
    Complex.exp ((↑(-2*Real.pi*⟪e x,t⟫_ℝ):ℂ)*Complex.I) • logGammaRegulatorProduct ε (e x)) = _
  simp_rw [hp]
  rw [integral_fintype_prod_volume_eq_prod (fun (i : ι) (y : ℝ) =>
    Complex.exp ((↑(-2*Real.pi*y*t i):ℂ)*Complex.I) • logGammaRegulator ε y)]
  exact Finset.prod_congr rfl fun i _ => (Real.fourier_real_eq_integral_exp_smul _ _).symm.trans
    (fourier_logGammaRegulator_eq hε (t i))

private theorem integral_prod_whittakerGammaRegulator_eq {ι : Type*} [Fintype ι] {ε : ℝ}
    (hε : 0 < ε) {φ : EuclideanSpace ℝ ι → ℂ} (hφ : Integrable φ) :
    (∫ t : EuclideanSpace ℝ ι, (∏ i, whittakerGammaRegulator ε (t i)) * φ t) =
      ∫ x, logGammaRegulatorProduct ε x*𝓕 φ x := by
  have hg := integrable_logGammaRegulatorProduct (ι := ι) hε
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (EuclideanSpace ℝ ι))
    Real.continuous_fourierChar (continuous_inner (𝕜 := ℝ)) hg hφ
  rw [flip_innerₗ] at h
  change (∫ t, 𝓕 (logGammaRegulatorProduct (ι := ι) ε) t * φ t) =
    ∫ x, logGammaRegulatorProduct ε x * 𝓕 φ x at h
  simpa only [fourier_logGammaRegulatorProduct_eq hε] using h

private theorem norm_logGammaRegulatorProduct_le_one {ι : Type*} [Fintype ι] {ε : ℝ}
    (hε : 0 ≤ ε) (x : EuclideanSpace ℝ ι) : ‖logGammaRegulatorProduct ε x‖ ≤ 1 := by
  rw [logGammaRegulatorProduct, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => norm_logGammaRegulator_le_one hε _)

/-- The regularized Fourier pairing is uniformly controlled by the Fourier `L¹` norm. -/
theorem norm_integral_prod_whittakerGammaRegulator_le {ι : Type*} [Fintype ι] {ε : ℝ}
    (hε : 0 < ε) {φ : EuclideanSpace ℝ ι → ℂ} (hφ : Integrable φ) (hFφ : Integrable (𝓕 φ)) :
    ‖∫ t : EuclideanSpace ℝ ι, (∏ i, whittakerGammaRegulator ε (t i)) * φ t‖ ≤ ∫ x, ‖𝓕 φ x‖ := by
  rw [integral_prod_whittakerGammaRegulator_eq hε hφ]
  apply norm_integral_le_of_norm_le hFφ.norm
  exact ae_of_all _ fun x => by
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (norm_logGammaRegulatorProduct_le_one hε.le x) (norm_nonneg (𝓕 φ x))

/-- The product of matched Gamma factors converges to a point mass on the full
diagonal in the Euclidean Fourier coordinates. -/
theorem tendsto_integral_prod_whittakerGammaRegulator {ι : Type*} [Fintype ι]
    {φ : EuclideanSpace ℝ ι → ℂ} (hφ : Integrable φ) (hFφ : Integrable (𝓕 φ))
    (hφ₀ : ContinuousAt φ 0) :
    Tendsto (fun ε : ℝ => ∫ t : EuclideanSpace ℝ ι, (∏ i, whittakerGammaRegulator ε (t i)) * φ t)
      (𝓝[>] (0:ℝ)) (𝓝 (φ 0)) := by
  have hEq : (fun ε : ℝ => ∫ t : EuclideanSpace ℝ ι, (∏ i, whittakerGammaRegulator ε (t i)) * φ t)
      =ᶠ[𝓝[>] (0:ℝ)] (fun ε : ℝ => ∫ x, logGammaRegulatorProduct ε x*𝓕 φ x) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact integral_prod_whittakerGammaRegulator_eq hε hφ
  apply Tendsto.congr' hEq.symm
  have htarget : (∫ x, 𝓕 φ x) = φ 0 := by
    simpa [Real.fourierInv_eq] using hφ.fourierInv_fourier_eq hFφ hφ₀
  rw [← htarget]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖𝓕 φ x‖)
  · exact Eventually.of_forall fun ε => (Continuous.aestronglyMeasurable (by
      unfold logGammaRegulatorProduct logGammaRegulator
      exact continuous_finsetProd _ (fun _ _ => by fun_prop) :
      Continuous (logGammaRegulatorProduct (ι := ι) ε))).mul hFφ.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ae_of_all _ fun x => by
      change ‖logGammaRegulatorProduct ε x*𝓕 φ x‖ ≤ ‖𝓕 φ x‖
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (norm_logGammaRegulatorProduct_le_one (le_of_lt hε) x) (norm_nonneg (𝓕 φ x))
  · exact hFφ.norm
  · exact ae_of_all _ fun x => by
      have h : ContinuousAt (fun ε : ℝ => logGammaRegulatorProduct ε x*𝓕 φ x) 0 := by
        apply Continuous.continuousAt
        refine (continuous_finsetProd _ (fun _ _ => ?_)).mul continuous_const
        unfold logGammaRegulator
        fun_prop
      simpa [logGammaRegulatorProduct,logGammaRegulator] using h.tendsto.mono_left nhdsWithin_le_nhds

/-- The matched Gamma factors also converge against a family of tests
that converges in Schwartz space. The uniform error is bounded by the
Fourier `L¹` norm of the test difference. -/
theorem tendsto_integral_prod_whittakerGammaRegulator_schwartz {ι : Type*} [Fintype ι]
    {φ : ℝ → 𝓢(EuclideanSpace ℝ ι, ℂ)} {ψ : 𝓢(EuclideanSpace ℝ ι, ℂ)}
    (hφ : Tendsto φ (𝓝[>] (0:ℝ)) (𝓝 ψ)) :
    Tendsto (fun ε : ℝ ↦ ∫ t : EuclideanSpace ℝ ι, (∏ i, whittakerGammaRegulator ε (t i))*φ ε t)
      (𝓝[>] (0:ℝ)) (𝓝 (ψ 0)) := by
  let L (ε : ℝ) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) : ℂ :=
    ∫ t : EuclideanSpace ℝ ι, (∏ i, whittakerGammaRegulator ε (t i))*f t
  have hmain : Tendsto (fun ε ↦ L ε ψ) (𝓝[>] (0:ℝ)) (𝓝 (ψ 0)) := by
    apply tendsto_integral_prod_whittakerGammaRegulator ψ.integrable _ ψ.continuous.continuousAt
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 ψ).integrable
  have hFourier : Tendsto (fun ε ↦ 𝓕 (φ ε-ψ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    let F := FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ ι, ℂ))
    change Tendsto (⇑F ∘ fun ε : ℝ ↦ φ ε-ψ) (𝓝[>] (0:ℝ)) (𝓝 0)
    simpa only [sub_self,map_zero] using
      F.continuous.continuousAt.tendsto.comp (hφ.sub_const ψ)
  have hL₁ : Tendsto (fun ε ↦ ‖(𝓕 (φ ε-ψ)).toLp 1‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    let T := SchwartzMap.toLpCLM ℝ ℂ 1 (volume : Measure (EuclideanSpace ℝ ι))
    have h := (T.continuous.continuousAt.tendsto.comp hFourier).norm
    rw [map_zero,norm_zero] at h
    exact h
  have hErr : Tendsto (fun ε ↦ L ε (φ ε-ψ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hL₁
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hI : Integrable (𝓕 (⇑(φ ε-ψ))) := by
      rw [← SchwartzMap.fourier_coe]
      exact (𝓕 (φ ε-ψ)).integrable
    simpa only [L,← SchwartzMap.fourier_coe,SchwartzMap.norm_toLp_one] using
      norm_integral_prod_whittakerGammaRegulator_le hε (φ ε-ψ).integrable hI
  have hSplit : (fun ε ↦ L ε (φ ε-ψ)+L ε ψ) =ᶠ[𝓝[>] (0:ℝ)] (fun ε ↦ L ε (φ ε)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hI (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
        Integrable (fun t : EuclideanSpace ℝ ι ↦ (∏ i, whittakerGammaRegulator ε (t i))*f t) := by
      have hB (t : EuclideanSpace ℝ ι) : ‖∏ i, whittakerGammaRegulator ε (t i)‖ ≤
          ∫ x : EuclideanSpace ℝ ι, ‖logGammaRegulatorProduct ε x‖ := by
        rw [← fourier_logGammaRegulatorProduct_eq hε]
        exact Real.norm_fourier_le_integral_norm _ _
      have hm : AEStronglyMeasurable (fun t : EuclideanSpace ℝ ι ↦ ∏ i, whittakerGammaRegulator ε (t i)) := by
        simp_rw [← fourier_logGammaRegulatorProduct_eq hε]
        exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ (integrable_logGammaRegulatorProduct hε)).aestronglyMeasurable
      exact f.integrable.bdd_mul hm (ae_of_all _ hB)
    unfold L
    rw [← integral_add (hI (φ ε-ψ)) (hI ψ)]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    simp only [sub_apply,← mul_add,sub_add_cancel]
  simpa only [L,zero_add] using (hErr.add hmain).congr' hSplit

/-- Convergence of the matched regulators survives integration over a
compact set of the remaining spectral coordinates. Joint Schwartz
continuity supplies the common bound for the outer integral. -/
theorem tendsto_integral_prod_whittakerGammaRegulator_compact {ι X : Type*} [Fintype ι]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {K : Set X} (hK : IsCompact K)
    (φ : ℝ × X → 𝓢(EuclideanSpace ℝ ι, ℂ))
    (hφ : ContinuousOn φ ((Icc 0 1).prod K))
    (hm : ∀ ε ∈ Ioc (0:ℝ) 1, AEStronglyMeasurable
      (fun x ↦ ∫ t : EuclideanSpace ℝ ι, (∏ i, whittakerGammaRegulator ε (t i))*φ (ε,x) t)
      (μ.restrict K)) :
    Tendsto (fun ε : ℝ ↦ ∫ x in K, (∫ t : EuclideanSpace ℝ ι,
        (∏ i, whittakerGammaRegulator ε (t i))*φ (ε,x) t) ∂μ)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x in K, φ (0,x) 0 ∂μ)) := by
  let l := 𝓝[>] (0:ℝ)
  let ν := μ.restrict K
  let L (ε : ℝ) (x : X) := ∫ t : EuclideanSpace ℝ ι,
    (∏ i, whittakerGammaRegulator ε (t i))*φ (ε,x) t
  let : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  let B (p : ℝ × X) := ‖(𝓕 (φ p)).toLp 1‖
  have hB : ContinuousOn B ((Icc 0 1).prod K) := by
    let F := FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ ι, ℂ))
    let T := SchwartzMap.toLpCLM ℝ ℂ 1 (volume : Measure (EuclideanSpace ℝ ι))
    exact (T.continuous.comp F.continuous).norm.comp_continuousOn hφ
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod hK).bddAbove_image hB
  have hε₀ : ∀ᶠ ε : ℝ in l, 0 < ε := self_mem_nhdsWithin
  have hε₁ : ∀ᶠ ε : ℝ in l, ε < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  have hε : ∀ᶠ ε : ℝ in l, ε ∈ Ioc (0:ℝ) 1 :=
    (hε₀.and hε₁).mono fun _ h ↦ ⟨h.1,h.2.le⟩
  change Tendsto (fun ε ↦ ∫ x, L ε x ∂ν) l (𝓝 (∫ x, φ (0,x) 0 ∂ν))
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C) (hε.mono hm) ?_ (integrable_const _) ?_
  · filter_upwards [hε] with ε hε'
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx
    have hI : Integrable (𝓕 (⇑(φ (ε,x)))) := by
      rw [← SchwartzMap.fourier_coe]
      exact (𝓕 (φ (ε,x))).integrable
    have hb : ‖L ε x‖ ≤ B (ε,x) := by
      simpa only [L,B,← SchwartzMap.fourier_coe,SchwartzMap.norm_toLp_one] using
        norm_integral_prod_whittakerGammaRegulator_le hε'.1 (φ (ε,x)).integrable hI
    exact hb.trans (hC (mem_image_of_mem _ ⟨⟨hε'.1.le,hε'.2⟩,hx⟩))
  · filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx
    apply tendsto_integral_prod_whittakerGammaRegulator_schwartz
    have ht : Tendsto (fun ε : ℝ ↦ (ε,x)) l (𝓝[((Icc 0 1).prod K)] (0,x)) := by
      apply tendsto_nhdsWithin_iff.mpr
      have hId : Tendsto (fun ε : ℝ ↦ ε) l (𝓝 0) := nhdsWithin_le_nhds
      exact ⟨hId.prodMk_nhds tendsto_const_nhds,
        hε.mono fun _ he ↦ ⟨⟨he.1.le,he.2⟩,hx⟩⟩
    exact (hφ (0,x) ⟨⟨le_rfl,zero_le_one⟩,hx⟩).tendsto.comp ht

end HalfSpaceKPZ.Polymer

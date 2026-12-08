import AggarwalHuang.GaussianEuclideanMoments
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Jensen

/-!
# Dimension-free moments of increments under Gaussian rotation

A fine equal subdivision and convexity bound each moment of a
rotation increment by the moment of its infinitesimal increment.
At a differentiability point of a Lipschitz function, that derivative
is a scalar Gaussian whose variance is bounded by the squared
Lipschitz constant.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

noncomputable section

variable {ι : Type*} [Fintype ι]

private abbrev GPair (ι : Type*) := EuclideanSpace ℝ ι × EuclideanSpace ℝ ι

private def rotationIncrement (f : EuclideanSpace ℝ ι → ℝ) (θ : ℝ) (z : GPair ι) : ℝ :=
  θ⁻¹*(f (gaussianPairRotation θ z).1-f z.1)

private theorem continuous_rotationIncrement {f : EuclideanSpace ℝ ι → ℝ}
    (hf : Continuous f) (θ : ℝ) : Continuous (rotationIncrement f θ) :=
  continuous_const.mul ((hf.comp (continuous_fst.comp (continuous_gaussianPairRotation θ))).sub
    (hf.comp continuous_fst))

private theorem norm_rotationIncrement_le {f : EuclideanSpace ℝ ι → ℝ}
    (hf : LipschitzWith 1 f) (θ : ℝ) (z : GPair ι) :
    ‖rotationIncrement f θ z‖ ≤ ‖z.1‖+‖z.2‖ := by
  have hCos : LipschitzWith 1 Real.cos :=
    lipschitzWith_of_nnnorm_deriv_le Real.differentiable_cos fun x => by
      exact_mod_cast (show ‖deriv Real.cos x‖ ≤ 1 by
        rw [Real.deriv_cos,norm_neg,Real.norm_eq_abs]
        exact Real.abs_sin_le_one _)
  have h₁ : |Real.cos θ-1| ≤ |θ| := by
    simpa [Real.dist_eq] using hCos.dist_le_mul θ 0
  have h₂ : |Real.sin θ| ≤ |θ| := Real.abs_sin_le_abs
  have hLip : ‖f (gaussianPairRotation θ z).1-f z.1‖ ≤
      ‖(gaussianPairRotation θ z).1-z.1‖ := by
    simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using
      hf.dist_le_mul (gaussianPairRotation θ z).1 z.1
  have hVec : ‖(gaussianPairRotation θ z).1-z.1‖ ≤ |θ| * (‖z.1‖+‖z.2‖) := by
    have hEq : (gaussianPairRotation θ z).1-z.1 =
        (Real.cos θ-1) • z.1 + Real.sin θ • z.2 := by
      simp only [gaussianPairRotation,sub_smul,one_smul]
      abel
    rw [hEq]
    calc
      _ ≤ ‖(Real.cos θ-1) • z.1‖+‖Real.sin θ • z.2‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
          (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
  by_cases h : θ = 0
  · simp [h,rotationIncrement,add_nonneg (norm_nonneg _) (norm_nonneg _)]
  unfold rotationIncrement
  rw [norm_mul, Real.norm_eq_abs θ⁻¹,abs_inv]
  calc
    _ ≤ |θ|⁻¹ * (|θ| * (‖z.1‖+‖z.2‖)) := mul_le_mul_of_nonneg_left (hLip.trans hVec) (by positivity)
    _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ (abs_ne_zero.mpr h),one_mul]

private theorem integrable_gaussianPair_normSum_pow (p : ℕ) :
    Integrable (fun z : GPair ι => (‖z.1‖+‖z.2‖)^p)
      ((standardGaussianEuclidean ι).prod (standardGaussianEuclidean ι)) := by
  let μ := standardGaussianEuclidean ι
  have h := memLp_id_standardGaussianEuclidean (ι := ι) (p : ℝ≥0)
  have h₁ : MemLp (fun z : GPair ι => ‖z.1‖) (p:ℝ≥0∞) (μ.prod μ) :=
    ((h.comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := μ))).norm : _)
  have h₂ : MemLp (fun z : GPair ι => ‖z.2‖) (p:ℝ≥0∞) (μ.prod μ) :=
    ((h.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := μ))).norm : _)
  have hI := (h₁.add h₂).integrable_norm_pow'
  simpa only [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    using hI

private theorem integrable_rotationIncrement_pow {f : EuclideanSpace ℝ ι → ℝ}
    (hf : LipschitzWith 1 f) (θ : ℝ) (p : ℕ) :
    Integrable (fun z => (rotationIncrement f θ z)^p)
      ((standardGaussianEuclidean ι).prod (standardGaussianEuclidean ι)) := by
  refine (integrable_gaussianPair_normSum_pow p).mono'
    (((continuous_rotationIncrement hf.continuous θ).pow p).aestronglyMeasurable) ?_
  exact ae_of_all _ fun z => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_rotationIncrement_le hf θ z) _

private theorem tendsto_integral_rotationIncrement_pow {f : EuclideanSpace ℝ ι → ℝ}
    (hf : LipschitzWith 1 f) {θ : ℝ} (hθ : θ ≠ 0) (p : ℕ) :
    Tendsto (fun n : ℕ => ∫ z : GPair ι, (rotationIncrement f (θ/((n:ℝ)+1)) z)^p
        ∂(standardGaussianEuclidean ι).prod (standardGaussianEuclidean ι)) atTop
      (𝓝 (∫ z : GPair ι, (fderiv ℝ f z.1 z.2)^p
        ∂(standardGaussianEuclidean ι).prod (standardGaussianEuclidean ι))) := by
  let μ := standardGaussianEuclidean ι
  have hN : Tendsto (fun n : ℕ => θ/((n:ℝ)+1)) atTop (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => ?_⟩
    · simpa [Function.comp_def] using
        (tendsto_const_div_atTop_nhds_zero_nat θ).comp (tendsto_add_atTop_nat 1)
    · exact div_ne_zero hθ (by positivity)
  refine tendsto_integral_of_dominated_convergence
    (fun z : GPair ι => (‖z.1‖+‖z.2‖)^p)
    (fun n => ((continuous_rotationIncrement hf.continuous _).pow p).aestronglyMeasurable)
    (integrable_gaussianPair_normSum_pow p)
    (fun n => ae_of_all _ (fun z => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_rotationIncrement_le hf _ z) _)) ?_
  have hD : ∀ᵐ x ∂μ, DifferentiableAt ℝ f x :=
    standardGaussianEuclidean_absolutelyContinuous.ae_le
      (hf.ae_differentiableAt (μ := volume))
  have hDP : ∀ᵐ z ∂μ.prod μ, DifferentiableAt ℝ f z.1 :=
    (measurePreserving_fst (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hD
  filter_upwards [hDP] with z hz
  let g (s : ℝ) := (gaussianPairRotation s z).1
  have hg : HasDerivAt g z.2 0 := by
    change HasDerivAt ((fun s => Real.cos s • z.1) + (fun s => Real.sin s • z.2)) _ _
    simpa only [Real.cos_zero, Real.sin_zero, neg_zero, zero_smul, one_smul, zero_add] using
      (((Real.hasDerivAt_cos 0).smul_const z.1).add ((Real.hasDerivAt_sin 0).smul_const z.2))
  have hFg : HasFDerivAt f (fderiv ℝ f z.1) (g 0) := by simpa [g] using hz.hasFDerivAt
  have hF := hFg.comp_hasDerivAt (0:ℝ) hg
  have hT := hF.tendsto_slope_zero.comp hN
  simpa only [Function.comp_def,zero_add,g,gaussianPairRotation_zero,smul_eq_mul,rotationIncrement] using hT.pow p

private theorem integral_fderiv_pow_le_moment {f : EuclideanSpace ℝ ι → ℝ}
    (hf : LipschitzWith 1 f) {p : ℕ} (hp : Even p) :
    (∫ z : GPair ι, (fderiv ℝ f z.1 z.2)^p
      ∂(standardGaussianEuclidean ι).prod (standardGaussianEuclidean ι)) ≤
      standardGaussianMoment p := by
  let μ := standardGaussianEuclidean ι
  let D (z : GPair ι) := fderiv ℝ f z.1 z.2
  have hEval : Continuous (fun p : (EuclideanSpace ℝ ι →L[ℝ] ℝ) × EuclideanSpace ℝ ι =>
      p.1 p.2) := isBoundedBilinearMap_apply.continuous
  have hD : Measurable D := hEval.measurable.comp
    (((measurable_fderiv ℝ f).comp measurable_fst).prodMk measurable_snd)
  have hLip (x : EuclideanSpace ℝ ι) : ‖fderiv ℝ f x‖ ≤ (1:ℝ) := by
    simpa only [NNReal.coe_one] using norm_fderiv_le_of_lipschitz ℝ hf (x₀ := x)
  have hDom (z : GPair ι) : ‖D z‖ ≤ ‖z.1‖+‖z.2‖ := calc
    _ ≤ ‖fderiv ℝ f z.1‖*‖z.2‖ := (fderiv ℝ f z.1).le_opNorm z.2
    _ ≤ 1*‖z.2‖ := mul_le_mul_of_nonneg_right (hLip _) (norm_nonneg _)
    _ ≤ _ := by simp [norm_nonneg z.1]
  have hInt : Integrable (fun z : GPair ι => (D z)^p) (μ.prod μ) :=
    (integrable_gaussianPair_normSum_pow p).mono' (hD.pow_const p).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hDom z) _)
  change (∫ z, (D z)^p ∂μ.prod μ) ≤ _
  rw [integral_prod _ hInt]
  have hStep (x : EuclideanSpace ℝ ι) :
      (∫ y, (D (x,y))^p ∂μ) ≤ standardGaussianMoment p := by
    have hEq (y : EuclideanSpace ℝ ι) : (D (x,y))^p = ‖fderiv ℝ f x y‖^p := by
      rw [Real.norm_eq_abs,← abs_pow,abs_of_nonneg (hp.pow_nonneg _)]
    simp_rw [hEq]
    rw [integral_standardGaussianEuclidean_linearTest_norm_pow]
    simpa only [one_pow,one_mul] using mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hLip x) p) (standardGaussianMoment_nonneg p)
  exact (integral_mono_ae hInt.integral_prod_left (integrable_const _) (ae_of_all _ hStep)).trans_eq (by simp)

private theorem integral_rotationIncrement_pow_le_subdivision
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith 1 f) {θ : ℝ} (hθ : θ ≠ 0)
    {p : ℕ} (hp : Even p) (n : ℕ) :
    (∫ z : GPair ι, (rotationIncrement f θ z)^p
      ∂(standardGaussianEuclidean ι).prod (standardGaussianEuclidean ι)) ≤
      ∫ z : GPair ι, (rotationIncrement f (θ/((n:ℝ)+1)) z)^p
        ∂(standardGaussianEuclidean ι).prod (standardGaussianEuclidean ι) := by
  let μ := standardGaussianEuclidean ι
  let ν := μ.prod μ
  let m : ℝ := (n:ℝ)+1
  let h := θ/m
  let F (z : GPair ι) (i : ℕ) := rotationIncrement f h (gaussianPairRotation ((i:ℝ)*h) z)
  have hm : 0 < m := by unfold m; positivity
  have hh : h ≠ 0 := div_ne_zero hθ hm.ne'
  have hTotal (z : GPair ι) : (∑ i ∈ Finset.range (n+1), m⁻¹ * F z i) =
      rotationIncrement f θ z := by
    let Q (i : ℕ) := f (gaussianPairRotation ((i:ℝ)*h) z).1
    have hF (i : ℕ) : F z i = h⁻¹*(Q (i+1)-Q i) := by
      unfold F rotationIncrement Q
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,gaussianPairRotation_add]
    simp_rw [hF,← mul_assoc]
    rw [← Finset.mul_sum,Finset.sum_range_sub]
    have hProd : ((n+1:ℕ):ℝ)*h = θ := by
      change ((n+1:ℕ):ℝ)*(θ/m) = θ
      rw [Nat.cast_add,Nat.cast_one,show (n:ℝ)+1 = m from rfl]
      field_simp
    have hW : m⁻¹*h⁻¹ = θ⁻¹ := by
      unfold h
      field_simp
    change (m⁻¹*h⁻¹) *
      (f (gaussianPairRotation (((n+1:ℕ):ℝ)*h) z).1 -
        f (gaussianPairRotation (((0:ℕ):ℝ)*h) z).1) = _
    rw [hProd,hW]
    simp [rotationIncrement]
  have hWeights : (∑ _i ∈ Finset.range (n+1), m⁻¹) = 1 := by
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    change m*m⁻¹ = 1
    exact mul_inv_cancel₀ hm.ne'
  have hJensen (z : GPair ι) :
      (rotationIncrement f θ z)^p ≤ ∑ i ∈ Finset.range (n+1), m⁻¹*(F z i)^p := by
    have h := (hp.convexOn_pow (𝕜 := ℝ)).map_sum_le
      (fun i (_ : i ∈ Finset.range (n+1)) => inv_nonneg.mpr hm.le)
      hWeights (fun i _ => (Set.mem_univ (F z i)))
    simpa only [smul_eq_mul,hTotal z] using h
  have hTerm (i : ℕ) : Integrable (fun z : GPair ι => m⁻¹*(F z i)^p) ν :=
    ((measurePreserving_gaussianEuclideanRotation ((i:ℝ)*h)).integrable_comp_of_integrable
      (integrable_rotationIncrement_pow hf h p)).const_mul _
  have hInt := (integrable_finsetSum (Finset.range (n+1)) (fun i _ => hTerm i))
  refine (integral_mono_ae (integrable_rotationIncrement_pow hf θ p) hInt
    (ae_of_all _ hJensen)).trans_eq ?_
  rw [integral_finsetSum _ (fun i _ => hTerm i)]
  have hInvariance (i : ℕ) :
      (∫ z : GPair ι, m⁻¹*(F z i)^p ∂ν) =
        m⁻¹*(∫ z : GPair ι, (rotationIncrement f h z)^p ∂ν) := by
    rw [integral_const_mul]
    congr 1
    have hR := measurePreserving_gaussianEuclideanRotation (ι := ι) ((i:ℝ)*h)
    have hE : ν.map (gaussianPairRotation ((i:ℝ)*h)) = ν := hR.map_eq
    have hA := integral_map (μ := ν) hR.measurable.aemeasurable
      (((continuous_rotationIncrement hf.continuous h).pow p).aestronglyMeasurable)
    rw [hE] at hA
    exact hA.symm
  simp_rw [hInvariance,← Finset.sum_mul,hWeights,one_mul]
  rfl

/-- A Gaussian rotation increment of a 1-Lipschitz function has the
dimension-free even moment bound given by the angle and a standard
one-dimensional Gaussian. -/
theorem integral_gaussianRotation_sub_pow_le {f : EuclideanSpace ℝ ι → ℝ}
    (hf : LipschitzWith 1 f) {p : ℕ} (hp : Even p) (θ : ℝ) :
    (∫ z : GPair ι, (f (gaussianPairRotation θ z).1-f z.1)^p
      ∂(standardGaussianEuclidean ι).prod (standardGaussianEuclidean ι)) ≤
      θ^p*standardGaussianMoment p := by
  by_cases hθ : θ = 0
  · subst θ
    by_cases h : p = 0
    · simp [h,standardGaussianMoment]
    · simp [zero_pow h]
  · have hLim := tendsto_integral_rotationIncrement_pow hf hθ p
    have hSub := le_of_tendsto_of_tendsto tendsto_const_nhds hLim
      (Eventually.of_forall (integral_rotationIncrement_pow_le_subdivision hf hθ hp))
    have h := hSub.trans (integral_fderiv_pow_le_moment hf hp)
    simp only [rotationIncrement,mul_pow,integral_const_mul,inv_pow] at h
    have hθP := hp.pow_pos hθ
    rwa [← div_eq_inv_mul,div_le_iff₀ hθP,mul_comm] at h

theorem integrable_gaussianRotation_sub_pow {f : EuclideanSpace ℝ ι → ℝ}
    (hf : LipschitzWith 1 f) (p : ℕ) (θ : ℝ) :
    Integrable (fun z : GPair ι => (f (gaussianPairRotation θ z).1-f z.1)^p)
      ((standardGaussianEuclidean ι).prod (standardGaussianEuclidean ι)) := by
  by_cases hθ : θ = 0
  · subst θ
    simpa [gaussianPairRotation_zero] using
      (integrable_const ((0:ℝ)^p) : Integrable (fun _ : GPair ι => (0:ℝ)^p)
        ((standardGaussianEuclidean ι).prod (standardGaussianEuclidean ι)))
  have h := (integrable_rotationIncrement_pow hf θ p).const_mul (θ^p)
  refine h.congr (ae_of_all _ fun z => ?_)
  change θ^p * (θ⁻¹*(f (gaussianPairRotation θ z).1-f z.1))^p = _
  rw [← mul_pow,← mul_assoc,mul_inv_cancel₀ hθ,one_mul]

end

end AggarwalHuang

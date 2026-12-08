import AggarwalHuang.DysonMixedCutoffRadiusComparison
import AggarwalHuang.DysonRadialCoreProjection
import AggarwalHuang.DysonRadialCoreVerticalCountBound

/-! # A genuine straight upper cross-core joins the two intrinsic cutoff endpoints -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000

def straightDysonContourArc (z₀ z₁ : ℂ) : DysonContourArc 0 1 where
  path := fun q => z₀+(q:ℂ)*(z₁-z₀)
  velocity := fun _ => z₁-z₀
  continuousOn_path := by fun_prop
  hasDerivWithinAt_path := fun q _ => by
    have h := ((hasDerivAt_id q).ofReal_comp.mul_const (z₁-z₀)).const_add z₀
    simpa only [id_eq,Complex.ofReal_one,one_mul] using h.hasDerivWithinAt
  intervalIntegrable_velocity := intervalIntegrable_const

@[simp] theorem straightDysonContourArc_start (z₀ z₁ : ℂ) :
    (straightDysonContourArc z₀ z₁).path 0=z₀ := by simp [straightDysonContourArc]
@[simp] theorem straightDysonContourArc_end (z₀ z₁ : ℂ) :
    (straightDysonContourArc z₀ z₁).path 1=z₁ := by simp [straightDysonContourArc]

theorem straightDysonContourArc_length (z₀ z₁ : ℂ) :
    (∫ q in (0:ℝ)..1,‖(straightDysonContourArc z₀ z₁).velocity q‖)=‖z₁-z₀‖ := by
  simp only [straightDysonContourArc,intervalIntegral.integral_const,sub_zero,one_smul]

private theorem straight_norm_sub_le {z₀ z₁ s : ℂ} {M q : ℝ}
    (hq : q ∈ Icc (0:ℝ) 1) (h₀ : ‖z₀-s‖ ≤ M) (h₁ : ‖z₁-s‖ ≤ M) :
    ‖(straightDysonContourArc z₀ z₁).path q-s‖ ≤ M := by
  have hEq : (straightDysonContourArc z₀ z₁).path q-s=
      ((1-q:ℝ):ℂ)*(z₀-s)+(q:ℂ)*(z₁-s) := by dsimp only [straightDysonContourArc];push_cast;ring
  rw [hEq]
  calc
    _ ≤ ‖((1-q:ℝ):ℂ)*(z₀-s)‖+‖(q:ℂ)*(z₁-s)‖ := norm_add_le _ _
    _ = (1-q)*‖z₀-s‖+q*‖z₁-s‖ := by
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hq.2),abs_of_nonneg hq.1]
    _ ≤ (1-q)*M+q*M := add_le_add
      (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hq.2)) (mul_le_mul_of_nonneg_left h₁ hq.1)
    _ = M := by ring

theorem dyson_straight_cross_core_source_geometry {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (D₁ : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (D₂ : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hInv : t⁻¹ ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Continuous S₁) (hS₂ : Continuous S₂)
    (hZero₁ : S₁ 0=stieltjesSpectralPoint u₁ v₁) (hZero₂ : S₂ 0=stieltjesSpectralPoint u₂ v₂)
    (hUpper₁ : ∀ p,0 < (S₁ p).im) (hUpper₂ : ∀ p,0 < (S₂ p).im)
    (hPhase₁ : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ p)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*p^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ p)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*p^2/2:ℝ):ℂ))
    (hOwn₁ : ∀ p,(D₁.graph.path (S₁ p).im).re<(S₁ p).re ↔ 0 < p)
    (hOwn₂ : ∀ p,(D₂.graph.path (S₂ p).im).re<(S₂ p).re ↔ 0 < p) :
    let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
    let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
    let K := straightDysonContourArc (S₂ (-r₂)) (S₁ r₁)
    (∀ q ∈ Icc (0:ℝ) 1,0 < (K.path q).im ∧
      ‖K.path q-stieltjesSpectralPoint u₁ v₁‖ ≤ 3*r₁ ∧
      ‖K.path q-stieltjesSpectralPoint u₂ v₂‖ ≤ 3*r₂) ∧
    ‖S₁ r₁-S₂ (-r₂)‖ ≤ 5*r₁ ∧ ‖S₁ r₁-S₂ (-r₂)‖ ≤ 5*r₂ ∧
    (r₁+r₂)/5 ≤ (S₁ r₁).re-(S₂ (-r₂)).re ∧
    StrictMonoOn (fun q => (K.path q).re) (Icc (0:ℝ) 1) := by
  intro r₁ r₂ K
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr₁,hScale₁⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  obtain ⟨hr₂,hScale₂⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < r₁ at hr₁
  change 0 < r₂ at hr₂
  have hGeom := dyson_mixed_intrinsic_cutoff_radii_comparable x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
    hBand₁ hBand₂ hP hInv hShift hCenters
  obtain ⟨hNear₁,hNear₂,hRatio₁,hRatio₂,-,-⟩ := hGeom
  change ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ r₁/100 at hNear₁
  change ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ r₂/100 at hNear₂
  change r₁ ≤ (4/3:ℝ)*r₂ at hRatio₁
  change r₂ ≤ (4/3:ℝ)*r₁ at hRatio₂
  have hA := (D₁.radial_core_vertical_count_point_bound (c := (S₁ r₁).re+1) k₁ hBand₁ hP
    S₁ hUpper₁ hPhase₁ (by rw [abs_of_pos hr₁]) (lt_add_one _)).1
  have hB := (D₂.radial_core_vertical_count_point_bound (c := (S₂ (-r₂)).re+1) k₂ hBand₂ hP
    S₂ hUpper₂ hPhase₂ (by rw [abs_neg,abs_of_pos hr₂]) (lt_add_one _)).1
  change ‖S₁ r₁-stieltjesSpectralPoint u₁ v₁‖ ≤ 2*r₁ at hA
  change ‖S₂ (-r₂)-stieltjesSpectralPoint u₂ v₂‖ ≤ 2*r₂ at hB
  have hBA := (norm_sub_le_norm_sub_add_norm_sub (S₂ (-r₂)) (stieltjesSpectralPoint u₂ v₂) (stieltjesSpectralPoint u₁ v₁)).trans
    (add_le_add hB hNear₁)
  have hNearR : ‖stieltjesSpectralPoint u₁ v₁-stieltjesSpectralPoint u₂ v₂‖ ≤ r₂/100 := by
    simpa only [norm_sub_rev] using hNear₂
  have hAB := (norm_sub_le_norm_sub_add_norm_sub (S₁ r₁) (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)).trans
    (add_le_add hA hNearR)
  have hVelA : ‖S₁ r₁-S₂ (-r₂)‖ ≤ 5*r₁ := by
    have h := norm_sub_le_norm_sub_add_norm_sub (S₁ r₁) (stieltjesSpectralPoint u₁ v₁) (S₂ (-r₂))
    rw [norm_sub_rev (stieltjesSpectralPoint u₁ v₁) (S₂ (-r₂))] at h
    linarith only [h,hA,hBA,hRatio₂,hr₁]
  have hVelB : ‖S₁ r₁-S₂ (-r₂)‖ ≤ 5*r₂ := by
    have h := norm_sub_le_norm_sub_add_norm_sub (S₁ r₁) (stieltjesSpectralPoint u₂ v₂) (S₂ (-r₂))
    rw [norm_sub_rev (stieltjesSpectralPoint u₂ v₂) (S₂ (-r₂))] at h
    linarith only [h,hB,hAB,hRatio₁,hr₂]
  have hDispA := (D₁.radial_core_real_growth k₁ hBand₁ hP S₁ hS₁ hZero₁ hUpper₁ hPhase₁ hOwn₁
    0 ⟨by linarith only [hr₁],hr₁.le⟩ r₁ ⟨by linarith only [hr₁],le_rfl⟩ hr₁.le)
  have hDispB := (D₂.radial_core_real_growth k₂ hBand₂ hP S₂ hS₂ hZero₂ hUpper₂ hPhase₂ hOwn₂
    (-r₂) ⟨le_rfl,by linarith only [hr₂]⟩ 0 ⟨by linarith only [hr₂],hr₂.le⟩ (by linarith only [hr₂]))
  rw [hZero₁,stieltjesSpectralPoint_re,sub_zero] at hDispA
  rw [hZero₂,stieltjesSpectralPoint_re] at hDispB
  have hReCenters := (Complex.abs_re_le_norm (stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁)).trans hNear₁
  rw [Complex.sub_re,stieltjesSpectralPoint_re,stieltjesSpectralPoint_re] at hReCenters
  have hGap : (r₁+r₂)/5 ≤ (S₁ r₁).re-(S₂ (-r₂)).re := by
    linarith only [hDispA,hDispB,(abs_le.mp hReCenters).2,hr₁,hr₂]
  refine ⟨?_,hVelA,hVelB,hGap,?_⟩
  · intro q hq
    have hUpper : 0 < (K.path q).im := by
      change 0 < ((S₂ (-r₂))+(q:ℂ)*(S₁ r₁-S₂ (-r₂))).im
      simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,Complex.sub_im]
      have h₁ := hUpper₁ r₁
      have h₂ := hUpper₂ (-r₂)
      by_cases hqOne : q=1
      · simp only [hqOne,one_mul] at *
        linarith only [h₁]
      · have hFirst : 0 ≤ q*(S₁ r₁).im := mul_nonneg hq.1 h₁.le
        have hSecond : 0 < (1-q)*(S₂ (-r₂)).im := mul_pos
          (sub_pos.mpr (lt_of_le_of_ne hq.2 hqOne)) h₂
        nlinarith only [hFirst,hSecond]
    exact ⟨hUpper,straight_norm_sub_le hq (by linarith only [hBA,hRatio₂,hr₁]) (by linarith only [hA,hr₁]),
      straight_norm_sub_le hq (by linarith only [hB,hr₂]) (by linarith only [hAB,hRatio₁,hr₂])⟩
  · intro q _ p _ hqp
    change ((S₂ (-r₂))+(q:ℂ)*(S₁ r₁-S₂ (-r₂))).re <
      ((S₂ (-r₂))+(p:ℂ)*(S₁ r₁-S₂ (-r₂))).re
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re]
    nlinarith only [hGap,hr₁,hr₂,hqp]

end
end AggarwalHuang

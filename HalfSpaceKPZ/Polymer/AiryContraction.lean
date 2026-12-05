module

public import HalfSpaceKPZ.Polymer.AiryContour
public import HalfSpaceKPZ.Polymer.FourierPlancherelIntegral

/-! # The Airy feature map gives a positive contraction -/

public section

open Filter MeasureTheory Real Set
open scoped FourierTransform InnerProductSpace RealInnerProductSpace Topology

namespace HalfSpaceKPZ.Polymer

private noncomputable abbrev μ₀ : Measure ℝ := volume.restrict (Ioi 0)

/-- An Airy integral with a real input function on the feature variable. -/
@[expose] noncomputable def airySynthesis (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u, airyAi (x+u)*v u

/-- The exponential input weight appearing in the displaced Airy contour. -/
@[expose] noncomputable def airyTiltedInput (a : ℝ) (v : ℝ → ℝ) (u : ℝ) : ℂ :=
  ((exp (-a*u)*v u : ℝ):ℂ)

private noncomputable def weightedAiryInput (a : ℝ) (z : Lp ℝ 2 μ₀) : ℝ → ℂ :=
  (Ioi (0:ℝ)).indicator (fun u ↦ ((exp (-a*u)*z u : ℝ):ℂ))

private theorem integrable_weightedAiryInput {a : ℝ} (ha : 0 < a) (z : Lp ℝ 2 μ₀) :
    Integrable (weightedAiryInput a z) := by
  have hExp : MemLp (fun u : ℝ ↦ exp (-a*u)) 2 μ₀ := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    have hx (u : ℝ) : exp (-a*u)^2 = exp ((-2*a)*u) := by
      rw [← exp_natCast_mul]
      push_cast
      ring_nf
    change IntegrableOn (fun u : ℝ ↦ exp (-a*u)^2) (Ioi 0)
    simp_rw [hx]
    exact integrableOn_exp_mul_Ioi (a := -2*a) (by linarith) 0
  have hReal : Integrable (fun u : ℝ ↦ exp (-a*u)*z u) μ₀ :=
    memLp_one_iff_integrable.mp (hExp.mul (Lp.memLp z))
  unfold weightedAiryInput
  exact (integrable_indicator_iff measurableSet_Ioi).mpr (Complex.ofRealCLM.integrable_comp hReal)

private theorem weightedAiryInput_energy {a : ℝ} (ha : 0 < a) (z : Lp ℝ 2 μ₀) :
    MemLp (weightedAiryInput a z) 2 ∧ (∫ u, ‖weightedAiryInput a z u‖^2) ≤ ‖z‖^2 := by
  let g (u : ℝ) : ℂ := ((exp (-a*u)*z u : ℝ):ℂ)
  have hgM : AEStronglyMeasurable g μ₀ :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((by fun_prop : Continuous (fun u : ℝ ↦ exp (-a*u))).aestronglyMeasurable.mul (Lp.aestronglyMeasurable z)))
  have hP (u : ℝ) (hu : u ∈ Ioi (0:ℝ)) : ‖g u‖ ≤ ‖z u‖ := by
    change 0 < u at hu
    simp only [g,Complex.norm_real,norm_mul,Real.norm_of_nonneg (exp_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [mul_pos ha hu]))
  have hg : MemLp g 2 μ₀ := (Lp.memLp z).of_le hgM
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hP))
  unfold weightedAiryInput
  refine ⟨(memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr hg, ?_⟩
  change (∫ u, ‖(Ioi (0:ℝ)).indicator g u‖^2) ≤ ‖z‖^2
  have hI (u : ℝ) : ‖(Ioi (0:ℝ)).indicator g u‖^2 = (Ioi (0:ℝ)).indicator (fun u ↦ ‖g u‖^2) u := by
    by_cases hu : u ∈ Ioi (0:ℝ) <;> simp [hu]
  simp_rw [hI]
  rw [integral_indicator measurableSet_Ioi,norm_sq_L2_eq_integral_sq]
  apply integral_mono_ae ((memLp_two_iff_integrable_sq_norm hgM).mp hg) (Lp.memLp z).integrable_sq
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  exact Eventually.of_forall fun u hu ↦ by
    simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hP u hu) 2

private theorem integrable_airyFourierMultiplier {a : ℝ} (ha : 0 < a) :
    Integrable (airyFourierMultiplier a) := by
  have hG := (integrable_exp_neg_mul_sq (show 0 < a*(2*π)^2 by positivity)).const_mul (exp (a^3/3))
  refine hG.mono' (continuous_airyFourierMultiplier a).aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_airyFourierMultiplier]
  have he : -a*(2*π*ξ)^2 = -(a*(2*π)^2)*ξ^2 := by ring
  rw [he]

private theorem norm_airyFourierMultiplier_le {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    ‖airyFourierMultiplier a ξ‖ ≤ exp (a^3/3) := by
  rw [norm_airyFourierMultiplier]
  exact mul_le_of_le_one_right (exp_nonneg _) (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _)))

private theorem ofReal_airySynthesis_eq {a : ℝ} (ha : 0 < a) (v : ℝ → ℝ)
    (hg : Integrable (airyTiltedInput a v)) (x : ℝ) :
    (airySynthesis v x : ℂ) = (exp (-a*x):ℂ) *
      𝓕 (fun ξ ↦ airyFourierMultiplier a ξ * 𝓕 (airyTiltedInput a v) ξ) x := by
  rw [airySynthesis,← integral_complex_ofReal,
    fourier_mul_fourier_eq_integral (integrable_airyFourierMultiplier ha) hg,← integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  unfold airyTiltedInput
  rw [Complex.ofReal_mul,ofReal_airyAi_eq_fourier ha,Complex.ofReal_mul]
  push_cast
  have he : Complex.exp (-(a:ℂ)*x) * Complex.exp (-(a:ℂ)*u) = Complex.exp (-(a:ℂ)*((x:ℂ)+u)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [← he]
  ring

private theorem integral_sq_airySynthesis_le {a : ℝ} (ha : 0 < a) (s C : ℝ) (v : ℝ → ℝ)
    (hg : Integrable (airyTiltedInput a v)) (hg₂ : MemLp (airyTiltedInput a v) 2)
    (hC : (∫ u, ‖airyTiltedInput a v u‖^2) ≤ C) :
    (∫ x in Ioi s, airySynthesis v x^2) ≤ exp (-a*s)^2 * exp (a^3/3)^2 * C := by
  let g := airyTiltedInput a v
  let w := airyFourierMultiplier a
  let H (ξ : ℝ) := w ξ * 𝓕 g ξ
  have hc := (continuous_airyFourierMultiplier a).mul (continuous_fourier_of_integrable hg)
  have hw := integrable_airyFourierMultiplier ha
  have hH : Integrable H := by
    refine (hw.norm.mul_const (∫ u, ‖g u‖)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
    exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (norm_fourier_le_integral_norm g ξ) (norm_nonneg _))
  have hG : MemLp (𝓕 g) 2 := memLp_fourier_integral hg hg₂
  have hn (ξ : ℝ) : ‖H ξ‖ ≤ exp (a^3/3)*‖𝓕 g ξ‖ :=
    (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right (norm_airyFourierMultiplier_le ha ξ) (norm_nonneg _))
  have hH₂ : MemLp H 2 := (hG.const_mul (exp (a^3/3):ℂ)).of_le hc.aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ by
      refine (hn ξ).trans_eq ?_
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_nonneg _)])
  have hEnergy : (∫ ξ, ‖H ξ‖^2) ≤ exp (a^3/3)^2 * C := by
    calc
      _ ≤ ∫ ξ, exp (a^3/3)^2 * ‖𝓕 g ξ‖^2 := by
        apply integral_mono ((memLp_two_iff_integrable_sq_norm hH₂.aestronglyMeasurable).mp hH₂)
          (((memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp hG).const_mul _)
        intro ξ
        change ‖H ξ‖^2 ≤ exp (a^3/3)^2 * ‖𝓕 g ξ‖^2
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hn ξ) 2
      _ = exp (a^3/3)^2 * ∫ u, ‖g u‖^2 := by
        rw [integral_const_mul,integral_norm_sq_fourier_eq hg hg₂]
      _ ≤ _ := mul_le_mul_of_nonneg_left hC (sq_nonneg _)
  have hfH := memLp_fourier_integral hH hH₂
  have hiH := (memLp_two_iff_integrable_sq_norm hfH.aestronglyMeasurable).mp hfH
  calc
    _ ≤ ∫ x in Ioi s, exp (-a*s)^2 * ‖𝓕 H x‖^2 := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        ((hiH.const_mul _).integrableOn)
      apply (ae_restrict_iff' measurableSet_Ioi).mpr
      exact Eventually.of_forall fun x hx ↦ by
        have hX : exp (-a*x) ≤ exp (-a*s) := exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (le_of_lt (show s < x from hx)) (neg_nonpos.mpr ha.le))
        have h := congrArg (fun y : ℂ ↦ ‖y‖^2) (ofReal_airySynthesis_eq ha v hg x)
        simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,norm_mul,mul_pow,abs_of_nonneg (exp_nonneg _)] at h
        change airySynthesis v x^2 ≤ _
        rw [h]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_nonneg _) hX 2) (sq_nonneg _)
    _ ≤ ∫ x, exp (-a*s)^2 * ‖𝓕 H x‖^2 :=
      setIntegral_le_integral (hiH.const_mul _) (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = exp (-a*s)^2 * ∫ ξ, ‖H ξ‖^2 := by rw [integral_const_mul,integral_norm_sq_fourier_eq hH hH₂]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hEnergy (sq_nonneg _)

/-- Bounds on the weighted input energy for arbitrarily small positive
contour heights bound the Airy synthesis energy on any upper half-line. -/
theorem integral_sq_airySynthesis_le_of_tilt_bound (s C : ℝ) (v : ℝ → ℝ)
    (h : ∀ᶠ a : ℝ in 𝓝[>] 0, Integrable (airyTiltedInput a v) ∧ MemLp (airyTiltedInput a v) 2 ∧
      (∫ u, ‖airyTiltedInput a v u‖^2) ≤ C) :
    (∫ x in Ioi s, airySynthesis v x^2) ≤ C := by
  let Q (a : ℝ) := exp (-a*s)^2 * exp (a^3/3)^2 * C
  have hQ : Continuous Q := by unfold Q; fun_prop
  have hT : Tendsto Q (𝓝[>] 0) (𝓝 C) := by
    have h := (hQ.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
    simpa [ContinuousWithinAt,Q] using h
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  apply ge_of_tendsto hT
  filter_upwards [hpos,h] with a ha hA
  exact integral_sq_airySynthesis_le ha s C v hA.1 hA.2.1 hA.2.2

/-- The exact Airy feature operator on the upper half-line is contractive. -/
theorem integral_sq_airyFeature_le_norm_sq (s : ℝ) (z : Lp ℝ 2 (volume.restrict (Ioi (0:ℝ)))) :
    (∫ x in Ioi s, ⟪airyFeature x,z⟫_ℝ^2) ≤ ‖z‖^2 := by
  let v := (Ioi (0:ℝ)).indicator (fun u ↦ z u)
  have he (x : ℝ) : ⟪airyFeature x,z⟫_ℝ = airySynthesis v x := by
    rw [L2.inner_def,airySynthesis]
    have hi (u : ℝ) : airyAi (x+u)*v u = (Ioi (0:ℝ)).indicator (fun u ↦ airyAi (x+u)*z u) u := by
      by_cases hu : u ∈ Ioi (0:ℝ) <;> simp [v,hu]
    simp_rw [hi]
    rw [integral_indicator measurableSet_Ioi]
    exact integral_congr_ae ((coeFn_airyFeature x).mono fun u hu ↦ by simp [hu,mul_comm])
  simp_rw [he]
  apply integral_sq_airySynthesis_le_of_tilt_bound
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  filter_upwards [hpos] with a ha
  have htilt : airyTiltedInput a v = weightedAiryInput a z := by
    funext u
    by_cases hu : u ∈ Ioi (0:ℝ) <;> simp [airyTiltedInput,weightedAiryInput,v,hu]
  rw [htilt]
  exact ⟨integrable_weightedAiryInput ha z,weightedAiryInput_energy ha z⟩

end HalfSpaceKPZ.Polymer

module

public import HalfSpaceKPZ.Polymer.BarraquandWangVirtualLeftL2

/-! # The regularized trapezoid spectral pairing and its spectral limit -/

noncomputable section

public section

open Finset Filter MeasureTheory Real
open scoped ComplexConjugate Topology

set_option maxHeartbeats 500000

namespace HalfSpaceKPZ.Polymer

theorem measurable_bwBareLeftProfile {n : ℕ} (c : Fin (n+1) → ℝ) :
    Measurable (bwBareLeftProfile c) := by
  unfold bwBareLeftProfile
  exact Complex.continuous_exp.measurable.comp (Complex.continuous_ofReal.measurable.comp
    ((by fun_prop : Measurable (fun x : GRSKAnchorDiag (n+1) ↦ -1/(2*exp (x 0)))).sub
      (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).const_mul _)))

theorem measurable_bwTrapezoidLeftProfile' {n : ℕ} (θ α ρ : ℝ) :
    Measurable (bwTrapezoidLeftProfile (n := n) θ α ρ) := by
  rw [funext (bwTrapezoidLeftProfile_eq_bare θ α ρ)]
  exact measurable_bwBareLeftProfile _

/-- The spectral integrand with the ordinary strip multiplier, before any
virtual smoothing factor is inserted. -/
@[expose] def bwTrapezoidSpectralIntegrand {n : ℕ} (h : ℕ) (θ α ρ u : ℝ)
    (ξ : Fin (n+1) → ℝ) : ℂ :=
  bwStripSpectralMultiplier h θ ρ ξ *
    (grskWhittakerTransform (bwTrapezoidLeftProfile θ α ρ) ξ *
      conj (grskWhittakerTransform (bwTrapezoidRightProfile θ ρ u) ξ))

@[expose] def bwTrapezoidSmoothedPairing (n h : ℕ) (θ α ρ u p : ℝ) : ℂ :=
  ∫ d : GRSKAnchorDiag (n+1), bwBaxterSmoothLeft p (bwTrapezoidLeftProfile θ α ρ) d *
    conj (bwStripRightIterate (ρ+2*θ) h (bwTrapezoidRightProfile θ ρ u) d)

/-- The actual left profile, after one normalized virtual Baxter step,
and the right profile after the ordinary strip have an exact spectral
pairing in every rank. -/
theorem bwTrapezoidSmoothedPairing_eq_spectral {n h : ℕ} {θ α ρ u p : ℝ}
    (hθ : 0 < θ) (hρ : 0 < ρ) (hu : 0 < u) (hp : 1 < p)
    (hGauge : 1+|α| < ρ+θ) :
    bwTrapezoidSmoothedPairing n h θ α ρ u p =
      ∫ ξ, bwTrapezoidSpectralIntegrand h θ α ρ u ξ * bwVirtualBaxterMultiplier p ξ ∂whittakerSklyaninMeasure n := by
  let A := bwTrapezoidLeftProfile (n := n) θ α ρ
  let B := bwTrapezoidRightProfile (n := n) θ ρ u
  let L := bwBaxterSmoothLeft p A
  let R := bwStripRightIterate (ρ+2*θ) h B
  have mA : Measurable A := measurable_bwTrapezoidLeftProfile' θ α ρ
  have mB : Measurable B := measurable_bwTrapezoidRightProfile θ ρ u
  have hL : MemLp L 2 volume := memLp_bwBaxterSmoothLeft_trapezoid hp hGauge
  have hB : MemLp B 2 volume := memLp_bwTrapezoidRightProfile hθ hρ hu
  have hOrd : 0 < ρ+2*θ := by positivity
  have hR : MemLp R 2 volume := memLp_bwStripRightIterate hOrd mB hB
  have hAE : Integrable (fun d ↦ ‖A d‖*‖grskImaginaryWhittaker (fun _ ↦ 0) d‖) := by
    have h₁ : 0 < ρ+θ := by positivity
    have h₂ : 0 < (ρ+θ)+α := by linarith [neg_abs_le α]
    have he := (grskWhittakerTransform_trapezoidLeftProfile (n := n) h₁ h₂ (fun _ ↦ 0)).1.norm
    simpa only [A,bwTrapezoidLeftProfile,grskImaginaryWhittaker,norm_mul,Complex.norm_conj] using he
  have hBE : Integrable (fun d ↦ ‖B d‖*‖grskImaginaryWhittaker (fun _ ↦ 0) d‖) := by
    have he := (integrable_bwTrapezoidRightProfile_imaginary (n := n) hθ hρ hu (fun _ ↦ 0)).norm
    simpa only [B,grskImaginaryWhittaker,norm_mul,Complex.norm_conj] using he
  have hLspec := bwBaxterSmoothLeft_envelope_transform (by linarith : 0 < p) mA hAE
  have hRspec := bwStripRightIterate_envelope_transform (h := h) hOrd mB hBE
  have hDomain : ∀ᵐ ξ ∂whittakerSklyaninMeasure n,
      Integrable (fun d ↦ L d*conj (grskImaginaryWhittaker ξ d)) ∧
        Integrable (fun d ↦ R d*conj (grskImaginaryWhittaker ξ d)) :=
    ae_of_all _ fun ξ ↦
      ⟨integrable_grskImaginaryWhittaker_mul_of_envelope (measurable_bwBaxterSmoothLeft p mA) hLspec.1 ξ,
       integrable_grskImaginaryWhittaker_mul_of_envelope (measurable_bwStripRightIterate (ρ+2*θ) mB) hRspec.1 ξ⟩
  change (∫ d, L d*conj (R d)) = _
  rw [grskWhittakerPlancherel n L R hL hR hDomain]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  change grskWhittakerTransform L ξ*conj (grskWhittakerTransform R ξ) =
    bwTrapezoidSpectralIntegrand h θ α ρ u ξ*bwVirtualBaxterMultiplier p ξ
  unfold L R
  rw [hLspec.2,conj_bwStripRightIterate_transform hOrd mB hBE]
  unfold bwTrapezoidSpectralIntegrand A B
  ring

private theorem tendsto_integral_bwVirtualBaxterMultiplier {n : ℕ}
    {μ : Measure (Fin (n+1) → ℝ)} {f : (Fin (n+1) → ℝ) → ℂ} (hf : Integrable f μ) :
    Tendsto (fun N : ℕ ↦ ∫ ξ, f ξ*bwVirtualBaxterMultiplier ((N:ℝ)+1) ξ ∂μ)
      atTop (𝓝 (∫ ξ, f ξ ∂μ)) := by
  let X := Fin (n+1) → ℝ
  let E := MeasurableEquiv.neg X
  let ν := μ.map E
  let F : X → ℂ := f ∘ E.symm
  have hE : MeasurePreserving E μ ν := ⟨E.measurable,rfl⟩
  have hF : Integrable F ν := (hE.symm E).integrable_comp_of_integrable hf
  have h := tendsto_integral_whittakerNormalizedBaxterMultiplier hF
  have hFcomp (ξ : X) : F (E ξ) = f ξ := by
    change f (E.symm (E ξ)) = _
    rw [MeasurableEquiv.symm_apply_apply]
  rw [← hE.integral_comp' F] at h
  simp_rw [hFcomp] at h
  have hm (N : ℕ) :
      (∫ x, F x*(∏ i, Complex.exp (-(log ((N:ℝ)+1):ℂ)*((x i:ℂ)*Complex.I)) *
        Complex.Gamma ((N:ℂ)+1+(x i:ℂ)*Complex.I)/Complex.Gamma ((N:ℂ)+1)) ∂ν) =
        ∫ ξ, f ξ*bwVirtualBaxterMultiplier ((N:ℝ)+1) ξ ∂μ := by
    rw [← hE.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    change F (E ξ)*(∏ i, Complex.exp (-(log ((N:ℝ)+1):ℂ)*(((E ξ) i:ℂ)*Complex.I)) *
          Complex.Gamma ((N:ℂ)+1+((E ξ) i:ℂ)*Complex.I)/Complex.Gamma ((N:ℂ)+1)) = _
    rw [hFcomp]
    unfold bwVirtualBaxterMultiplier
    have he (i : Fin (n+1)) : ((E ξ) i:ℂ) = -(ξ i:ℂ) := by
      change ((-ξ i:ℝ):ℂ) = _
      exact Complex.ofReal_neg _
    simp only [he,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,
      neg_mul,mul_neg,sub_eq_add_neg,neg_neg]
  exact h.congr' (Eventually.of_forall hm)

/-- If the unsmoothed spectral product is absolutely integrable, the
regularized physical pairings converge to its spectral integral. -/
theorem tendsto_bwTrapezoidSmoothedPairing_of_integrableSpectral {n h : ℕ} {θ α ρ u : ℝ}
    (hθ : 0 < θ) (hρ : 0 < ρ) (hu : 0 < u) (hGauge : 1+|α| < ρ+θ)
    (hI : Integrable (bwTrapezoidSpectralIntegrand (n := n) h θ α ρ u) (whittakerSklyaninMeasure n)) :
    Tendsto (fun N : ℕ ↦ bwTrapezoidSmoothedPairing n h θ α ρ u ((N:ℝ)+1)) atTop
      (𝓝 (∫ ξ, bwTrapezoidSpectralIntegrand h θ α ρ u ξ ∂whittakerSklyaninMeasure n)) := by
  refine (tendsto_integral_bwVirtualBaxterMultiplier hI).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  exact (bwTrapezoidSmoothedPairing_eq_spectral hθ hρ hu (by linarith) hGauge).symm

end HalfSpaceKPZ.Polymer

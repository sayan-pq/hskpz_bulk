import AggarwalHuang.RadialFarEndpointLogTransfer
import AggarwalHuang.DysonGraphCountPhaseIdentity

/-! # Bare count transforms from genuine phase integrals to either far radial arm -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

def radialFarCountPhaseKernel {n : ℕ} (x : Fin n → ℝ) (t b : ℝ)
    (Z : C(Ioi (0:ℝ),ℂ)) (s₂ : ℂ) (H : ℂ → ℂ) (f : Bool) (q : ℝ) : ℂ :=
  let z := positiveCurveExtension Z s₂ q;
  dysonConjugateIf f ((deriv (finiteDysonPhase t b x) z)⁻¹)*H (dysonConjugateIf f z)

def radialFarCountNativeKernel (S : ℝ → ℂ) (H : ℂ → ℂ) (f : Bool) (r : ℝ) : ℂ :=
  dysonConjugateIf f (deriv S r)*H (dysonConjugateIf f (S r))

def radialGraphCountKernel {n : ℕ} (x : Fin n → ℝ) (t E : ℝ) (G : VerticalGraph)
    (S : ℝ → ℂ) (f : Bool) (r : ℝ) : ℂ :=
  radialFarCountNativeKernel S (dysonGraphCountIntegrand x t E G) f r

theorem radial_far_count_phase_transfer {n : ℕ} (x : Fin n → ℝ)
    {t κ R Q : ℝ} (ht : 0 < t) (hκ : 0 < κ) (hR : 0 < R) (hScale : κ*R^2/2=Q)
    (b : ℝ) (offset : ℂ) (S : ℝ → ℂ) (hDiff : Differentiable ℝ S)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t b x (S r)=offset+((κ*r^2/2:ℝ):ℂ))
    (Z : C(Ioi (0:ℝ),ℂ)) (s₂ : ℂ) (left : Bool)
    (hAgree : ∀ r ∈ radialFarArm R left,
      positiveCurveExtension Z s₂ (dysonRadialPhaseParameter κ r)=S r)
    (H : ℂ → ℂ) (f : Bool)
    (hI : IntegrableOn (radialFarCountPhaseKernel x t b Z s₂ H f) (Ioi Q)) :
    IntegrableOn (radialFarCountNativeKernel S H f) (radialFarArm R left) ∧
      (∫ r in radialFarArm R left,‖radialFarCountNativeKernel S H f r‖)=
        ∫ q in Ioi Q,‖radialFarCountPhaseKernel x t b Z s₂ H f q‖ := by
  let F := radialFarCountPhaseKernel x t b Z s₂ H f
  let K := radialFarCountNativeKernel S H f
  let L := fun r => |κ*r| • F (dysonRadialPhaseParameter κ r)
  let σ : ℝ := if left then -1 else 1
  have hImage : dysonRadialPhaseParameter κ '' radialFarArm R left=Ioi Q := by
    rw [image_dysonRadialPhaseParameter_far hκ hR,hScale]
  have hL : IntegrableOn L (radialFarArm R left) := by
    have h := integrableOn_image_iff_integrableOn_abs_deriv_smul
      (measurableSet_radialFarArm R left)
      (fun r _ => (hasDerivAt_dysonRadialPhaseParameter κ r).hasDerivWithinAt)
      (injOn_dysonRadialPhaseParameter_far hκ hR left) F
    rw [hImage] at h
    exact h.mp hI
  have hSign (r : ℝ) (hr : r ∈ radialFarArm R left) : κ*r=σ*|κ*r| := by
    cases left
    · change R < r at hr
      simp only [σ,Bool.false_eq_true,if_false,one_mul,abs_of_pos (mul_pos hκ (hR.trans hr))]
    · change r < -R at hr
      have hr0 : r < 0 := by linarith only [hr,hR]
      simp only [σ,if_true,abs_of_neg (mul_neg_of_pos_of_neg hκ hr0),neg_mul,one_mul,neg_neg]
  have hEq (r : ℝ) (hr : r ∈ radialFarArm R left) : K r=σ • L r := by
    have hVel := deriv_quadratic_ascent_eq_inverse_phase x ht hκ b offset S hDiff hUpper hPhase
      (radialFarArm_ne_zero hR left hr)
    dsimp only [K,radialFarCountNativeKernel,L,F,radialFarCountPhaseKernel]
    rw [hAgree r hr,hVel,dysonConjugateIf_real_mul]
    simp only [Complex.real_smul]
    have hSignC : ((κ*r:ℝ):ℂ)=(σ:ℂ)*((|κ*r|:ℝ):ℂ) := by
      exact_mod_cast hSign r hr
    rw [hSignC]
    ring
  have hAE : K =ᵐ[volume.restrict (radialFarArm R left)] (fun r => σ • L r) :=
    (ae_restrict_mem (measurableSet_radialFarArm R left)).mono fun r hr => hEq r hr
  have hSigma : |σ|=1 := by cases left <;> norm_num [σ]
  refine ⟨(hL.smul σ).congr hAE.symm,?_⟩
  have hNorm : (∫ r in radialFarArm R left,‖K r‖)=
      ∫ r in radialFarArm R left,|κ*r| * ‖F (dysonRadialPhaseParameter κ r)‖ := by
    apply integral_congr_ae
    filter_upwards [hAE] with r hr
    rw [hr,norm_smul,Real.norm_eq_abs,hSigma,one_mul]
    simp only [L,norm_smul,Real.norm_eq_abs,abs_abs]
  have hJac := integral_image_eq_integral_abs_deriv_smul (measurableSet_radialFarArm R left)
    (fun r _ => (hasDerivAt_dysonRadialPhaseParameter κ r).hasDerivWithinAt)
    (injOn_dysonRadialPhaseParameter_far hκ hR left) (fun q => ‖F q‖)
  rw [hImage] at hJac
  exact hNorm.trans (by simpa only [smul_eq_mul] using hJac.symm)

theorem radial_far_count_phase_integrable_integral_norm_le {n : ℕ} (x : Fin n → ℝ)
    {t κ R Q : ℝ} (ht : 0 < t) (hκ : 0 < κ) (hR : 0 < R) (hScale : κ*R^2/2=Q)
    (b : ℝ) (offset : ℂ) (S : ℝ → ℂ) (hDiff : Differentiable ℝ S)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t b x (S r)=offset+((κ*r^2/2:ℝ):ℂ))
    (Z : C(Ioi (0:ℝ),ℂ)) (s₂ : ℂ) (left : Bool)
    (hAgree : ∀ r ∈ radialFarArm R left,
      positiveCurveExtension Z s₂ (dysonRadialPhaseParameter κ r)=S r)
    (H : ℂ → ℂ) (f : Bool)
    {B : ℝ} (hI : IntegrableOn (radialFarCountPhaseKernel x t b Z s₂ H f) (Ioi Q))
    (hB : (∫ q in Ioi Q,‖radialFarCountPhaseKernel x t b Z s₂ H f q‖) ≤ B) :
    IntegrableOn (radialFarCountNativeKernel S H f) (radialFarArm R left) ∧
      (∫ r in radialFarArm R left,‖radialFarCountNativeKernel S H f r‖) ≤ B := by
  obtain ⟨hNative,hEq⟩ := radial_far_count_phase_transfer x ht hκ hR hScale b offset S hDiff hUpper hPhase
    Z s₂ left hAgree H f hI
  exact ⟨hNative,hEq.trans_le hB⟩

theorem radial_graph_count_far_phase_transfer {n : ℕ} (x : Fin n → ℝ)
    {t κ R Q : ℝ} (ht : 0 < t) (hκ : 0 < κ) (hR : 0 < R) (hScale : κ*R^2/2=Q)
    (b E : ℝ) (G : VerticalGraph) (offset : ℂ) (S : ℝ → ℂ) (hDiff : Differentiable ℝ S)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t b x (S r)=offset+((κ*r^2/2:ℝ):ℂ))
    (Z : C(Ioi (0:ℝ),ℂ)) (s₂ : ℂ) (left : Bool)
    (hAgree : ∀ r ∈ radialFarArm R left,
      positiveCurveExtension Z s₂ (dysonRadialPhaseParameter κ r)=S r)
    (f : Bool)
    (hI : IntegrableOn (dysonGraphCountPhaseKernel x t b E G Z s₂ f) (Ioi Q)) :
    IntegrableOn (radialGraphCountKernel x t E G S f) (radialFarArm R left) ∧
      (∫ r in radialFarArm R left,‖radialGraphCountKernel x t E G S f r‖)=
        ∫ q in Ioi Q,‖dysonGraphCountPhaseKernel x t b E G Z s₂ f q‖ := by
  exact radial_far_count_phase_transfer x ht hκ hR hScale b offset S hDiff hUpper hPhase Z s₂ left hAgree
    (dysonGraphCountIntegrand x t E G) f hI

theorem radial_graph_count_far_phase_integrable_integral_norm_le {n : ℕ} (x : Fin n → ℝ)
    {t κ R Q : ℝ} (ht : 0 < t) (hκ : 0 < κ) (hR : 0 < R) (hScale : κ*R^2/2=Q)
    (b E : ℝ) (G : VerticalGraph) (offset : ℂ) (S : ℝ → ℂ) (hDiff : Differentiable ℝ S)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t b x (S r)=offset+((κ*r^2/2:ℝ):ℂ))
    (Z : C(Ioi (0:ℝ),ℂ)) (s₂ : ℂ) (left : Bool)
    (hAgree : ∀ r ∈ radialFarArm R left,
      positiveCurveExtension Z s₂ (dysonRadialPhaseParameter κ r)=S r)
    (f : Bool)
    {B : ℝ} (hI : IntegrableOn (dysonGraphCountPhaseKernel x t b E G Z s₂ f) (Ioi Q))
    (hB : (∫ q in Ioi Q,‖dysonGraphCountPhaseKernel x t b E G Z s₂ f q‖) ≤ B) :
    IntegrableOn (radialGraphCountKernel x t E G S f) (radialFarArm R left) ∧
      (∫ r in radialFarArm R left,‖radialGraphCountKernel x t E G S f r‖) ≤ B := by
  exact radial_far_count_phase_integrable_integral_norm_le x ht hκ hR hScale b offset S hDiff hUpper hPhase Z s₂ left hAgree
    (dysonGraphCountIntegrand x t E G) f hI hB

theorem radial_graph_count_far_canonical_phase_integrable_integral_norm_le {n : ℕ} (x : Fin n → ℝ)
    {t κ R Q : ℝ} (ht : 0 < t) (hκ : 0 < κ) (hR : 0 < R) (hScale : κ*R^2/2=Q)
    (b E : ℝ) (G : VerticalGraph) (offset : ℂ) (S : ℝ → ℂ) (hDiff : Differentiable ℝ S)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t b x (S r)=offset+((κ*r^2/2:ℝ):ℂ))
    (s₂ : ℂ) (left : Bool)
    (f : Bool)
    {B : ℝ} (hI : IntegrableOn (dysonGraphCountPhaseKernel x t b E G (radialFarArmPhaseBranch S hDiff.continuous κ left) s₂ f) (Ioi Q))
    (hB : (∫ q in Ioi Q,‖dysonGraphCountPhaseKernel x t b E G (radialFarArmPhaseBranch S hDiff.continuous κ left) s₂ f q‖) ≤ B) :
    IntegrableOn (radialGraphCountKernel x t E G S f) (radialFarArm R left) ∧
      (∫ r in radialFarArm R left,‖radialGraphCountKernel x t E G S f r‖) ≤ B := by
  exact radial_graph_count_far_phase_integrable_integral_norm_le x ht hκ hR hScale b E G offset S hDiff hUpper hPhase
    (radialFarArmPhaseBranch S hDiff.continuous κ left) s₂ left
    (radialFarArmPhaseBranch_agrees S hDiff.continuous hκ hR left s₂) f hI hB

end
end AggarwalHuang

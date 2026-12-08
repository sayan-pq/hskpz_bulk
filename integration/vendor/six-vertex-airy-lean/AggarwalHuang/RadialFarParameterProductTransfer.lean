import AggarwalHuang.RadialFarCountTransfer
import AggarwalHuang.TwoParameterJacobian

/-! # A radial far-arm substitution with an independent real parameter -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

def radialFarParameterPhaseKernel {n : ℕ} (x : Fin n → ℝ) (t b : ℝ)
    (Z : C(Ioi (0:ℝ),ℂ)) (s : ℂ) (H : ℝ → ℂ → ℂ) (f : Bool) (p : ℝ×ℝ) : ℂ :=
  radialFarCountPhaseKernel x t b Z s (H p.1) f p.2

def radialFarParameterNativeKernel (S : ℝ → ℂ) (H : ℝ → ℂ → ℂ) (f : Bool) (p : ℝ×ℝ) : ℂ :=
  radialFarCountNativeKernel S (H p.1) f p.2

theorem radial_far_parameter_product_phase_transfer {n : ℕ} (x : Fin n → ℝ)
    {t κ R Q : ℝ} (ht : 0 < t) (hκ : 0 < κ) (hR : 0 < R) (hScale : κ*R^2/2=Q)
    (b : ℝ) (offset : ℂ) (S : ℝ → ℂ) (hDiff : Differentiable ℝ S)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t b x (S r)=offset+((κ*r^2/2:ℝ):ℂ))
    (Z : C(Ioi (0:ℝ),ℂ)) (s : ℂ) (left : Bool)
    (hAgree : ∀ r ∈ radialFarArm R left,
      positiveCurveExtension Z s (dysonRadialPhaseParameter κ r)=S r)
    (Y : Set ℝ) (hY : MeasurableSet Y) (H : ℝ → ℂ → ℂ) (f : Bool)
    (hI : IntegrableOn (radialFarParameterPhaseKernel x t b Z s H f) (Y ×ˢ Ioi Q) (volume.prod volume)) :
    IntegrableOn (radialFarParameterNativeKernel S H f) (Y ×ˢ radialFarArm R left) (volume.prod volume) ∧
      (∫ p in Y ×ˢ radialFarArm R left,‖radialFarParameterNativeKernel S H f p‖ ∂volume.prod volume)=
        ∫ p in Y ×ˢ Ioi Q,‖radialFarParameterPhaseKernel x t b Z s H f p‖ ∂volume.prod volume := by
  let F := radialFarParameterPhaseKernel x t b Z s H f
  let K := radialFarParameterNativeKernel S H f
  let L := fun p : ℝ×ℝ => |κ*p.2| • F (p.1,dysonRadialPhaseParameter κ p.2)
  let σ : ℝ := if left then -1 else 1
  have hImage : dysonRadialPhaseParameter κ '' radialFarArm R left=Ioi Q := by
    rw [image_dysonRadialPhaseParameter_far hκ hR,hScale]
  have hL : IntegrableOn L (Y ×ˢ radialFarArm R left) (volume.prod volume) := by
    have h := integrableOn_twoParameter_image_iff (S₁:=Y) (S₂:=radialFarArm R left)
      id (dysonRadialPhaseParameter κ) (fun _ => (1:ℝ)) (fun r => κ*r)
      hY (measurableSet_radialFarArm R left) (fun r _ => hasDerivAt_id r)
      (fun r _ => hasDerivAt_dysonRadialPhaseParameter κ r)
      (fun _ _ _ _ he => he) (injOn_dysonRadialPhaseParameter_far hκ hR left) F
    rw [image_id,hImage] at h
    simpa only [L,twoParameterMap,Prod.map_def,id_eq,one_mul] using h.mp hI
  have hSign (r : ℝ) (hr : r ∈ radialFarArm R left) : κ*r=σ*|κ*r| := by
    cases left
    · change R < r at hr
      simp only [σ,Bool.false_eq_true,if_false,one_mul,abs_of_pos (mul_pos hκ (hR.trans hr))]
    · change r < -R at hr
      have hr0 : r < 0 := by linarith only [hr,hR]
      simp only [σ,if_true,abs_of_neg (mul_neg_of_pos_of_neg hκ hr0),neg_mul,one_mul,neg_neg]
  have hEq (p : ℝ×ℝ) (hp : p ∈ Y ×ˢ radialFarArm R left) : K p=σ • L p := by
    have hVel := deriv_quadratic_ascent_eq_inverse_phase x ht hκ b offset S hDiff hUpper hPhase
      (radialFarArm_ne_zero hR left hp.2)
    dsimp only [K,radialFarParameterNativeKernel,radialFarCountNativeKernel,L,F,
      radialFarParameterPhaseKernel,radialFarCountPhaseKernel]
    rw [hAgree p.2 hp.2,hVel,dysonConjugateIf_real_mul]
    simp only [Complex.real_smul]
    have hSignC : ((κ*p.2:ℝ):ℂ)=(σ:ℂ)*((|κ*p.2|:ℝ):ℂ) := by exact_mod_cast hSign p.2 hp.2
    rw [hSignC]
    ring
  have hAE : K =ᵐ[(volume.prod volume).restrict (Y ×ˢ radialFarArm R left)] (fun p => σ • L p) :=
    (ae_restrict_mem (hY.prod (measurableSet_radialFarArm R left))).mono fun p hp => hEq p hp
  have hSigma : |σ|=1 := by cases left <;> norm_num [σ]
  refine ⟨(hL.smul σ).congr hAE.symm,?_⟩
  have hNorm : (∫ p in Y ×ˢ radialFarArm R left,‖K p‖ ∂volume.prod volume)=
      ∫ p in Y ×ˢ radialFarArm R left,|κ*p.2| *‖F (p.1,dysonRadialPhaseParameter κ p.2)‖ ∂volume.prod volume := by
    apply integral_congr_ae
    filter_upwards [hAE] with p hp
    rw [hp,norm_smul,Real.norm_eq_abs,hSigma,one_mul]
    simp only [L,norm_smul,Real.norm_eq_abs,abs_abs]
  have hJac := integral_twoParameter_image_eq (S₁:=Y) (S₂:=radialFarArm R left)
    id (dysonRadialPhaseParameter κ) (fun _ => (1:ℝ)) (fun r => κ*r)
    hY (measurableSet_radialFarArm R left) (fun r _ => hasDerivAt_id r)
    (fun r _ => hasDerivAt_dysonRadialPhaseParameter κ r)
    (fun _ _ _ _ he => he) (injOn_dysonRadialPhaseParameter_far hκ hR left) (fun p => ‖F p‖)
  rw [image_id,hImage] at hJac
  exact hNorm.trans (by
    simpa only [F,twoParameterMap,Prod.map_def,id_eq,one_mul,smul_eq_mul] using hJac.symm)

end
end AggarwalHuang

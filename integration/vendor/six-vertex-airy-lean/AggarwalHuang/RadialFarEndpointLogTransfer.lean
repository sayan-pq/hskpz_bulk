import AggarwalHuang.DysonPositiveRadialProductTransfer
import AggarwalHuang.DysonQuadraticAscentArclength

/-! # Far radial endpoint-log integrals inherit their genuine phase integrals -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

def radialFarArm (R : ℝ) (left : Bool) : Set ℝ :=
  if left then Iio (-R) else Ioi R

theorem measurableSet_radialFarArm (R : ℝ) (left : Bool) : MeasurableSet (radialFarArm R left) := by
  cases left
  · exact measurableSet_Ioi
  · exact measurableSet_Iio

theorem radialFarArm_ne_zero {R : ℝ} (hR : 0 < R) (left : Bool) {r : ℝ}
    (hr : r ∈ radialFarArm R left) : r ≠ 0 := by
  cases left
  · change R < r at hr
    exact (hR.trans hr).ne'
  · change r < -R at hr
    exact (hr.trans (neg_neg_of_pos hR)).ne

theorem injOn_dysonRadialPhaseParameter_far {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (left : Bool) : InjOn (dysonRadialPhaseParameter κ) (radialFarArm R left) := by
  intro a ha b hb he
  have hSq : a^2=b^2 := by
    apply mul_left_cancel₀ hκ.ne'
    dsimp only [dysonRadialPhaseParameter] at he
    linarith only [he]
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hSq with h|h
  · exact h
  · cases left
    · change R < a at ha
      change R < b at hb
      linarith only [h,ha,hb,hR]
    · change a < -R at ha
      change b < -R at hb
      linarith only [h,ha,hb,hR]

theorem image_dysonRadialPhaseParameter_far {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (left : Bool) : dysonRadialPhaseParameter κ '' radialFarArm R left=Ioi (κ*R^2/2) := by
  have hPositive : dysonRadialPhaseParameter κ '' Ioi R=Ioi (κ*R^2/2) := by
    ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      have hSq := (sq_lt_sq₀ hR.le (hR.le.trans hp.le)).mpr hp
      have h := mul_lt_mul_of_pos_left hSq hκ
      change κ*R^2/2 < κ*p^2/2
      linarith only [h]
    · intro hq
      change κ*R^2/2 < q at hq
      have hq0 : 0 < q := (by positivity : 0 < κ*R^2/2).trans hq
      let p := Real.sqrt (2*q/κ)
      have hp : 0 < p := Real.sqrt_pos.mpr (by positivity)
      have hSq : p^2=2*q/κ := Real.sq_sqrt (by positivity)
      have hParam : dysonRadialPhaseParameter κ p=q := by
        dsimp only [dysonRadialPhaseParameter]
        rw [hSq]
        field_simp
      have hMul : κ*p^2=2*q := by rw [hSq];field_simp
      have hLt : R^2 < p^2 := by
        apply (mul_lt_mul_iff_left₀ hκ).mp
        nlinarith only [hMul,hq]
      exact ⟨p,(sq_lt_sq₀ hR.le hp.le).mp hLt,hParam⟩
  cases left
  · exact hPositive
  · change dysonRadialPhaseParameter κ '' Iio (-R)=_
    rw [←hPositive]
    ext q
    constructor <;> rintro ⟨p,hp,rfl⟩
    · exact ⟨-p,show R < -p by change p < -R at hp;linarith only [hp],
        by simp only [dysonRadialPhaseParameter,neg_sq]⟩
    · exact ⟨-p,show -p < -R by change R < p at hp;linarith only [hp],
        by simp only [dysonRadialPhaseParameter,neg_sq]⟩

theorem deriv_quadratic_ascent_eq_inverse_phase {n : ℕ} (x : Fin n → ℝ)
    {t κ : ℝ} (ht : 0 < t) (hκ : 0 < κ) (b : ℝ) (offset : ℂ)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t b x (S r)=offset+((κ*r^2/2:ℝ):ℂ))
    {r : ℝ} (hr : r ≠ 0) :
    deriv S r=((κ*r:ℝ):ℂ)*(deriv (finiteDysonPhase t b x) (S r))⁻¹ := by
  have hSlit (i : Fin n) : S r-(x i:ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using (hUpper r).ne'))
  have hD := (hasDerivAt_finiteDysonPhase x ht b (S r) hSlit).deriv
  have hProd : deriv S r*deriv (finiteDysonPhase t b x) (S r)=((κ*r:ℝ):ℂ) := by
    rw [hD]
    exact dyson_quadratic_ascent_derivative_identity x ht b offset S hDiff hUpper hPhase r
  have hNonzero : deriv (finiteDysonPhase t b x) (S r) ≠ 0 := by
    intro h
    rw [h,mul_zero] at hProd
    exact (Complex.ofReal_ne_zero.mpr (mul_ne_zero hκ.ne' hr)) hProd.symm
  calc
    deriv S r=(deriv S r*deriv (finiteDysonPhase t b x) (S r))*
        (deriv (finiteDysonPhase t b x) (S r))⁻¹ := by
      rw [mul_assoc,mul_inv_cancel₀ hNonzero,mul_one]
    _ = _ := by rw [hProd]

def radialFarEndpointLogPhaseKernel {n : ℕ} (x : Fin n → ℝ) (t b : ℝ)
    (Z : C(Ioi (0:ℝ),ℂ)) (s₂ : ℂ) (H : ℂ → ℂ) (z₀ : ℂ) (f j : Bool) (q : ℝ) : ℂ :=
  let z := positiveCurveExtension Z s₂ q;
  dysonConjugateIf f ((deriv (finiteDysonPhase t b x) z)⁻¹)*
    H (dysonConjugateIf f z)*Complex.log (dysonConjugateIf f z-dysonConjugateIf j z₀)

def radialFarEndpointLogNativeKernel (S : ℝ → ℂ) (H : ℂ → ℂ)
    (z₀ : ℂ) (f j : Bool) (r : ℝ) : ℂ :=
  dysonConjugateIf f (deriv S r)*H (dysonConjugateIf f (S r))*
    Complex.log (dysonConjugateIf f (S r)-dysonConjugateIf j z₀)

def radialFarArmPhaseBranch (S : ℝ → ℂ) (hS : Continuous S) (κ : ℝ)
    (left : Bool) : C(Ioi (0:ℝ),ℂ) :=
  if left then dysonRadialPhaseBranch (fun r => S (-r)) (hS.comp continuous_neg) κ
  else dysonRadialPhaseBranch S hS κ

theorem radialFarArmPhaseBranch_agrees (S : ℝ → ℂ) (hS : Continuous S)
    {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (left : Bool) (s : ℂ) :
    ∀ r ∈ radialFarArm R left,
      positiveCurveExtension (radialFarArmPhaseBranch S hS κ left) s
        (dysonRadialPhaseParameter κ r)=S r := by
  intro r hr
  have hq := dysonRadialPhaseParameter_pos hκ (radialFarArm_ne_zero hR left hr)
  rw [positiveCurveExtension_of_pos _ _ hq]
  have hRoot : Real.sqrt (2*(κ*r^2/2)/κ)=|r| := by
    rw [show 2*(κ*r^2/2)/κ=r^2 by field_simp,Real.sqrt_sq_eq_abs]
  cases left
  · change R < r at hr
    change S (Real.sqrt (2*(κ*r^2/2)/κ))=S r
    rw [hRoot,abs_of_pos (hR.trans hr)]
  · change r < -R at hr
    have hr0 : r < 0 := by linarith only [hr,hR]
    change S (-Real.sqrt (2*(κ*r^2/2)/κ))=S r
    rw [hRoot,abs_of_neg hr0,neg_neg]

theorem radial_far_endpointLog_phase_transfer {n : ℕ} (x : Fin n → ℝ)
    {t κ R Q : ℝ} (ht : 0 < t) (hκ : 0 < κ) (hR : 0 < R) (hScale : κ*R^2/2=Q)
    (b : ℝ) (offset : ℂ) (S : ℝ → ℂ) (hDiff : Differentiable ℝ S)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t b x (S r)=offset+((κ*r^2/2:ℝ):ℂ))
    (Z : C(Ioi (0:ℝ),ℂ)) (s₂ : ℂ) (left : Bool)
    (hAgree : ∀ r ∈ radialFarArm R left,
      positiveCurveExtension Z s₂ (dysonRadialPhaseParameter κ r)=S r)
    (H : ℂ → ℂ) (z₀ : ℂ) (f j : Bool)
    (hI : IntegrableOn (radialFarEndpointLogPhaseKernel x t b Z s₂ H z₀ f j) (Ioi Q)) :
    IntegrableOn (radialFarEndpointLogNativeKernel S H z₀ f j) (radialFarArm R left) ∧
      (∫ r in radialFarArm R left,‖radialFarEndpointLogNativeKernel S H z₀ f j r‖)=
        ∫ q in Ioi Q,‖radialFarEndpointLogPhaseKernel x t b Z s₂ H z₀ f j q‖ := by
  let F := radialFarEndpointLogPhaseKernel x t b Z s₂ H z₀ f j
  let K := radialFarEndpointLogNativeKernel S H z₀ f j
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
    dsimp only [K,radialFarEndpointLogNativeKernel,L,F,radialFarEndpointLogPhaseKernel]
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

theorem radial_far_endpointLog_phase_integrable_integral_norm_le {n : ℕ} (x : Fin n → ℝ)
    {t κ R Q : ℝ} (ht : 0 < t) (hκ : 0 < κ) (hR : 0 < R) (hScale : κ*R^2/2=Q)
    (b : ℝ) (offset : ℂ) (S : ℝ → ℂ) (hDiff : Differentiable ℝ S)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t b x (S r)=offset+((κ*r^2/2:ℝ):ℂ))
    (Z : C(Ioi (0:ℝ),ℂ)) (s₂ : ℂ) (left : Bool)
    (hAgree : ∀ r ∈ radialFarArm R left,
      positiveCurveExtension Z s₂ (dysonRadialPhaseParameter κ r)=S r)
    (H : ℂ → ℂ) (z₀ : ℂ) (f j : Bool)
    {B : ℝ} (hI : IntegrableOn (radialFarEndpointLogPhaseKernel x t b Z s₂ H z₀ f j) (Ioi Q))
    (hB : (∫ q in Ioi Q,‖radialFarEndpointLogPhaseKernel x t b Z s₂ H z₀ f j q‖) ≤ B) :
    IntegrableOn (radialFarEndpointLogNativeKernel S H z₀ f j) (radialFarArm R left) ∧
      (∫ r in radialFarArm R left,‖radialFarEndpointLogNativeKernel S H z₀ f j r‖) ≤ B := by
  obtain ⟨hNative,hEq⟩ := radial_far_endpointLog_phase_transfer x ht hκ hR hScale b offset S hDiff hUpper hPhase
    Z s₂ left hAgree H z₀ f j hI
  exact ⟨hNative,hEq.trans_le hB⟩

end
end AggarwalHuang

import AggarwalHuang.DysonPositiveRadialProductTransfer
import AggarwalHuang.DysonGlobalSteepArcs
import AggarwalHuang.DysonRadialReflection
import AggarwalHuang.DysonArcAeReversalTransport

/-! # Exact radial-to-phase substitution for signed reflected integrals -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

theorem image_dysonRadialPhaseParameter_Ioo {κ a b : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hab : a ≤ b) :
    dysonRadialPhaseParameter κ '' Ioo a b = Ioo (κ*a^2/2) (κ*b^2/2) := by
  rcases hab.lt_or_eq with hab | rfl
  · ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      have hp0 := ha.trans hp.1
      have h₁ := mul_lt_mul_of_pos_left ((sq_lt_sq₀ ha.le hp0.le).mpr hp.1) hκ
      have h₂ := mul_lt_mul_of_pos_left ((sq_lt_sq₀ hp0.le (ha.trans hab).le).mpr hp.2) hκ
      exact ⟨div_lt_div_of_pos_right h₁ (by norm_num),div_lt_div_of_pos_right h₂ (by norm_num)⟩
    · intro hq
      let p := Real.sqrt (2*q/κ)
      have hc : 0 < κ*a^2/2 := by positivity
      have hq0 := hc.trans hq.1
      have hArg : 0 < 2*q/κ := by positivity
      have hp : 0 < p := Real.sqrt_pos.mpr hArg
      have hSq : p^2=2*q/κ := Real.sq_sqrt hArg.le
      have hMul : κ*p^2=2*q := by rw [hSq]; field_simp
      have h₁ : a^2 < p^2 := (mul_lt_mul_iff_left₀ hκ).mp (by linarith only [hMul,hq.1])
      have h₂ : p^2 < b^2 := (mul_lt_mul_iff_left₀ hκ).mp (by linarith only [hMul,hq.2])
      refine ⟨p,⟨(sq_lt_sq₀ ha.le hp.le).mp h₁,(sq_lt_sq₀ hp.le (ha.trans hab).le).mp h₂⟩,?_⟩
      change κ*p^2/2=q
      linarith only [hMul]
  · simp

theorem dyson_positive_radial_integral_eq_phase_all {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    let κ := ‖dysonSaddleHessian x u v‖
    let Z := dysonRadialPhaseBranch S hDiff.continuous κ
    let hZ := dysonRadialPhaseBranch_properties x hv S hDiff.continuous hUpper hPhase
    let c := κ*a^2/2
    let d := κ*b^2/2
    ∀ hc : 0 < c,∀ hcd : c ≤ d,∀ f : ℂ → ℂ,∀ e : Bool,
      let U := c1DysonContourArc S hDiff hDeriv a b
      let V := dysonGlobalAscentArc x ht hv hMass Z hZ.1 hZ.2 hc hcd
      (if e then U.conjugate else U).integral f = (if e then V.conjugate else V).integral f := by
  intro κ Z hZ c d hc hcd f e U V
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let A := if e then U.conjugate else U
  let B := if e then V.conjugate else V
  let K (q : ℝ) := B.velocity q*f (B.path q)
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hSub : Ioo a b ⊆ morseSignedOpenInterval b true := by
    intro p hp
    exact ⟨ha.trans hp.1,hp.2⟩
  have hInj : InjOn (dysonRadialPhaseParameter κ) (Ioo a b) :=
    (injOn_dysonRadialPhaseParameter_signed (R:=b) hκ true).mono hSub
  have hInt := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun p _ => (hasDerivAt_dysonRadialPhaseParameter κ p).hasDerivWithinAt) hInj K
  rw [image_dysonRadialPhaseParameter_Ioo hκ ha hab] at hInt
  change (∫ q in Ioo c d,K q) = ∫ p in Ioo a b,|(κ*p)| • K (dysonRadialPhaseParameter κ p) at hInt
  have hP (p : ℝ) (hp : p ∈ Ioo a b) : A.velocity p*f (A.path p) =
      |κ*p| • K (dysonRadialPhaseParameter κ p) := by
    let ρ := dysonRadialPhaseParameter κ p
    have hp0 : 0 < p := ha.trans hp.1
    have hρ : 0 < ρ := dysonRadialPhaseParameter_pos hκ hp0.ne'
    have hAt : V.path ρ = S p := by
      change positiveCurveExtension Z _ ρ = S p
      rw [positiveCurveExtension_of_pos Z _ hρ]
      exact dysonRadialPhaseBranch_at_quadratic S hDiff.continuous hκ hp0
    have hVel : V.velocity ρ=(deriv Φ (S p))⁻¹ := by
      change (↑(1:ℝ):ℂ)*(deriv Φ (V.path ρ))⁻¹ = _
      rw [hAt,Complex.ofReal_one,one_mul]
    have hD := deriv_dyson_positive_radial_ascent_eq_phase_velocity x ht hv hMass S hDiff hUpper hPhase hp0
    change deriv S p = ((κ*p:ℝ):ℂ)*(deriv Φ (S p))⁻¹ at hD
    rw [abs_of_pos (mul_pos hκ hp0),Complex.real_smul]
    change A.velocity p*f (A.path p) = ((κ*p:ℝ):ℂ)*(B.velocity ρ*f (B.path ρ))
    have hAV : A.velocity p=dysonConjugateIf e (deriv S p) := by cases e <;> rfl
    have hAP : A.path p=dysonConjugateIf e (S p) := by cases e <;> rfl
    have hBV : B.velocity ρ=dysonConjugateIf e (V.velocity ρ) := by cases e <;> rfl
    have hBP : B.path ρ=dysonConjugateIf e (V.path ρ) := by cases e <;> rfl
    rw [hAV,hAP,hBV,hBP]
    rw [hAt,hVel,hD,dysonConjugateIf_real_mul,mul_assoc]
  change A.integral f=B.integral f
  unfold DysonContourArc.integral
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  exact (setIntegral_congr_fun measurableSet_Ioo hP).trans hInt.symm

theorem integral_negParameter_conjugate_eq {S : ℝ → ℂ} (hDiff : Differentiable ℝ S)
    (hDeriv : Continuous (deriv S)) (a b : ℝ) (f : ℂ → ℂ) :
    (c1DysonContourArc (fun r : ℝ => S (-r)) (differentiable_negParameter S hDiff)
      (continuous_deriv_negParameter S hDiff hDeriv) a b).conjugate.integral f=
      -(c1DysonContourArc S hDiff hDeriv (-b) (-a)).conjugate.integral f := by
  change (∫ p in a..b,conj (deriv (fun r : ℝ => S (-r)) p)* f (conj (S (-p)))) =
    -(∫ p in (-b)..(-a),conj (deriv S p)*f (conj (S p)))
  simp_rw [deriv_negParameter S hDiff,map_neg,neg_mul]
  rw [intervalIntegral.integral_neg,neg_inj]
  exact intervalIntegral.integral_comp_neg (fun p => conj (deriv S p)*f (conj (S p)))

theorem dyson_negative_radial_integrals_eq_neg_phase {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    let κ := ‖dysonSaddleHessian x u v‖
    let R : ℝ → ℂ := fun p => S (-p)
    let hR := differentiable_negParameter S hDiff
    let Z := dysonRadialPhaseBranch R hR.continuous κ
    let hU := fun p => hUpper (-p)
    let hP : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (R p)=
        finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+((κ*p^2/2:ℝ):ℂ) :=
      fun p => by simpa only [R,neg_sq] using hPhase (-p)
    let hZ := dysonRadialPhaseBranch_properties x hv R hR.continuous hU hP
    let c := κ*a^2/2
    let d := κ*b^2/2
    ∀ hc : 0 < c,∀ hcd : c ≤ d,
      let U := c1DysonContourArc S hDiff hDeriv (-b) (-a)
      let V := dysonGlobalAscentArc x ht hv hMass Z hZ.1 hZ.2 hc hcd
      (∀ f,U.integral f= -V.integral f) ∧ (∀ f,U.conjugate.integral f= -V.conjugate.integral f) := by
  intro κ R hR Z hU hP hZ c d hc hcd U V
  let W := c1DysonContourArc R hR (continuous_deriv_negParameter S hDiff hDeriv) a b
  have hA (f : ℂ → ℂ) : U.integral f = -V.integral f := by
    have hNeg : W.integral f = -U.integral f := integral_negParameter_eq hDiff hDeriv a b f
    have hF : W.integral f = V.integral f :=
      dyson_positive_radial_integral_eq_phase_all x ht hv hMass R hR
        (continuous_deriv_negParameter S hDiff hDeriv) hU hP ha hab hc hcd f false
    rw [←hF,hNeg,neg_neg]
  have hB (f : ℂ → ℂ) : U.conjugate.integral f = -V.conjugate.integral f := by
    have hNeg : W.conjugate.integral f = -U.conjugate.integral f :=
      integral_negParameter_conjugate_eq hDiff hDeriv a b f
    have hF : W.conjugate.integral f = V.conjugate.integral f :=
      dyson_positive_radial_integral_eq_phase_all x ht hv hMass R hR
        (continuous_deriv_negParameter S hDiff hDeriv) hU hP ha hab hc hcd f true
    rw [←hF,hNeg,neg_neg]
  exact ⟨hA,hB⟩

theorem dyson_negative_radial_self_pair_eq_phase {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    let κ := ‖dysonSaddleHessian x u v‖
    let R : ℝ → ℂ := fun p => S (-p)
    let hR := differentiable_negParameter S hDiff
    let Z := dysonRadialPhaseBranch R hR.continuous κ
    let hU := fun p => hUpper (-p)
    let hP : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (R p)=
        finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+((κ*p^2/2:ℝ):ℂ) :=
      fun p => by simpa only [R,neg_sq] using hPhase (-p)
    let hZ := dysonRadialPhaseBranch_properties x hv R hR.continuous hU hP
    let c := κ*a^2/2
    let d := κ*b^2/2
    ∀ hc : 0 < c,∀ hcd : c ≤ d,∀ H : ℂ → ℂ,
      let U := c1DysonContourArc S hDiff hDeriv (-b) (-a)
      let V := dysonGlobalAscentArc x ht hv hMass Z hZ.1 hZ.2 hc hcd
      nativeReflectedDividedDifferencePair U U H=nativeReflectedDividedDifferencePair V V H := by
  intro κ R hR Z hU hP hZ c d hc hcd H U V
  obtain ⟨hA,hB⟩ := dyson_negative_radial_integrals_eq_neg_phase x ht hv hMass S hDiff hDeriv
    hUpper hPhase ha hab hc hcd
  exact nativeReflectedDividedDifferencePair_eq_of_negative_integrals U U V V hA hB hA hB H

end
end AggarwalHuang

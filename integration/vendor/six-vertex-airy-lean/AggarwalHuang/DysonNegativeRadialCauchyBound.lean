import AggarwalHuang.DysonRadialPhaseIntegral
import AggarwalHuang.DysonRadialReflection
import AggarwalHuang.DysonAscentCauchyPrefixIntegral
import AggarwalHuang.DysonReflectedPoleEndpointBound

/-! # Separated Cauchy integrals on native incoming radial subarcs -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2500000

theorem dyson_negative_radial_reflected_pole_bound {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v A P a b : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (k : ℕ) (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A) (ha : |dysonGraphEdge t x u v| ≤ P)
    (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    (hUpper : ∀ p, 0 < (S p).im)
    (hPhase : ∀ p, finiteDysonPhase t (dysonGraphEdge t x u v) x (S p) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v) +
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (ha0 : 0 < a) (hab : a ≤ b) (q : Ioi (0:ℝ)) :
    let κ := ‖dysonSaddleHessian x u v‖
    let Z := dysonRadialPhaseBranch (fun p => S (-p)) (hS.continuous.comp continuous_neg) κ
    let c := κ*a^2/2
    let d := κ*b^2/2
    (P^2)⁻¹ ≤ c → (∀ p ∈ Icc c d, dysonBandPhaseInverseRadius p/8 ≤ |p-q.val|) →
    ‖nativeReflectedPoleIntegral (c1DysonContourArc S hS hSD (-b) (-a)) (Z q)‖ ≤
      64*(2*Real.log 768+14*Real.log P+Real.log 32+10*(d+q.val))*(2*d+2*Real.log P)+4*Real.pi := by
  intro κ Z c d hCut hGap
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let R : ℝ → ℂ := fun p => S (-p)
  let U := c1DysonContourArc S hS hSD (-b) (-a)
  let W := positiveCurveExtension Z (stieltjesSpectralPoint u v)
  let K : ℂ → ℂ := fun w => (w-Z q)⁻¹-(w-conj (Z q))⁻¹
  let hR := differentiable_negParameter S hS
  let hRD := continuous_deriv_negParameter S hS hSD
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hcd : c ≤ d := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ ha0.le (ha0.le.trans hab)).mpr hab) hκ.le) (by norm_num)
  have hRP (p : ℝ) : Φ (R p)=Φ (stieltjesSpectralPoint u v)+((κ*p^2/2:ℝ):ℂ) := by
    simpa only [R,κ,neg_sq,Φ] using hPhase (-p)
  have hRU (p : ℝ) : 0 < (R p).im := hUpper _
  have hZ := dysonRadialPhaseBranch_properties x hv R hR.continuous hRU hRP
  change (∀ q, 0 < (Z q).im) ∧ (∀ q, Φ (Z q)=Φ (stieltjesSpectralPoint u v)+(q.val:ℂ)) at hZ
  let V := dysonGlobalAscentArc x ht hv hMass Z hZ.1 hZ.2 hc hcd
  have hPoint {p : ℝ} (hp : p ∈ Icc c d) : W p ≠ Z q := by
    have hp0 := hc.trans_le hp.1
    rw [show W p=Z ⟨p,hp0⟩ from positiveCurveExtension_of_pos Z _ hp0]
    intro he
    have hE := congrArg Φ he
    change Φ (Z ⟨p,hp0⟩)=Φ (Z q) at hE
    rw [hZ.2,hZ.2] at hE
    have hpq : p = q.val := Complex.ofReal_injective (add_left_cancel hE)
    have hL := hGap p hp
    have hZero : |p-q.val| = 0 := by rw [hpq,sub_self,abs_zero]
    rw [hZero] at hL
    exact (div_pos (dysonBandPhaseInverseRadius_pos hp0) (by norm_num)).not_ge hL
  have hK : ContinuousOn K (V.path '' Icc c d) := by
    apply ContinuousOn.sub
    · apply (continuousOn_id.sub continuousOn_const).inv₀
      rintro _ ⟨p,hp,rfl⟩
      exact sub_ne_zero.mpr (hPoint hp)
    · apply (continuousOn_id.sub continuousOn_const).inv₀
      rintro _ ⟨p,hp,rfl⟩ he
      have hp0 := hc.trans_le hp.1
      have hi := congrArg Complex.im he
      change (W p-conj (Z q)).im=0 at hi
      rw [Complex.sub_im,Complex.conj_im,show W p=Z ⟨p,hp0⟩ from positiveCurveExtension_of_pos Z _ hp0] at hi
      linarith only [hi,hZ.1 ⟨p,hp0⟩,hZ.1 q]
  have hInt : -U.integral K=V.integral K :=
    (integral_negParameter_eq hS hSD a b K).symm.trans
      (dysonRadial_positive_integral_eq_phase x ht hv hMass R hR hRD hRU hRP ha0 hab hc hcd K hK)
  have hNo : Z q ∉ U.path '' Icc (-b) (-a) := by
    rintro ⟨p,hp,he⟩
    have hp0 : 0 < -p := ha0.trans_le (by linarith only [hp.2])
    have hpa : a ≤ -p := by linarith only [hp.2]
    have hpb : -p ≤ b := by linarith only [hp.1]
    let e := κ*(-p)^2/2
    have he0 : 0 < e := by dsimp only [e]; positivity
    have hem : e ∈ Icc c d := ⟨div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ ha0.le hp0.le).mpr hpa) hκ.le) (by norm_num),
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ hp0.le (hp0.le.trans hpb)).mpr hpb) hκ.le) (by norm_num)⟩
    apply hPoint hem
    rw [show W e=Z ⟨e,he0⟩ from positiveCurveExtension_of_pos Z _ he0]
    change dysonRadialPhaseBranch R hR.continuous κ ⟨e,he0⟩=Z q
    rw [dysonRadialPhaseBranch_at_quadratic R hR.continuous hκ hp0]
    simpa only [R,neg_neg] using! he
  have hJ := U.norm_reflectedPoleIntegral_le_cauchy_difference (neg_le_neg hab) (hZ.1 q)
    (fun p _ => (hUpper p).le) hNo
  change ‖nativeReflectedPoleIntegral U (Z q)‖ ≤ ‖U.integral K‖+4*Real.pi at hJ
  rw [←norm_neg (U.integral K),hInt] at hJ
  have hMassBound := (dyson_ascent_separated_cauchy_difference_interval_bound x ht hv hMass k hBand
    hP hN hT hInv hA hAP hX ha Z hZ.1 hZ.2 q hCut hcd hGap).2
  have hB : ‖V.integral K‖ ≤ _ := (intervalIntegral.norm_integral_le_integral_norm hcd).trans (by
    change (∫ p in c..d, ‖((1:ℝ):ℂ)*(deriv Φ (W p))⁻¹*K (W p)‖) ≤ _
    simpa only [Complex.ofReal_one,one_mul,K,Φ,W] using hMassBound)
  exact hJ.trans (add_le_add_left hB _)

end
end AggarwalHuang

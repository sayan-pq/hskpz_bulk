import AggarwalHuang.TwoParameterJacobian
import AggarwalHuang.QuadraticPositivePhaseProduct

/-! # A quadratic change of the second coordinate on any positive-domain subset -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem second_quadratic_pullback_integrable_norm_le
    {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]
    {H B : ℝ} (hH : 0 < H) {S T : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hPositive : ∀ p ∈ S,0 < p.2) (F : ℝ × ℝ → 𝔼)
    (hF : IntegrableOn F T ((volume : Measure ℝ).prod volume))
    (hB : (∫ p in T,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ B)
    (hMap : MapsTo (fun p : ℝ × ℝ => (p.1,dysonRadialPhaseParameter H p.2)) S T) :
    IntegrableOn (fun p : ℝ × ℝ => |H*p.2| • F (p.1,dysonRadialPhaseParameter H p.2))
      S ((volume : Measure ℝ).prod volume) ∧
      (∫ p in S,‖|H*p.2| • F (p.1,dysonRadialPhaseParameter H p.2)‖
        ∂((volume : Measure ℝ).prod volume)) ≤ B := by
  let Q := fun p : ℝ × ℝ => (p.1,dysonRadialPhaseParameter H p.2)
  let D := fun p : ℝ × ℝ => twoParameterDerivative 1 (H*p.2)
  have hD (p : ℝ × ℝ) (hp : p ∈ S) : HasFDerivWithinAt Q (D p) S p := by
    simpa only [Q,D,twoParameterDerivative,id_eq,mul_one,Prod.map_def,
      ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] using
      (HasFDerivAt.prodMap p (hasDerivAt_id p.1).hasFDerivAt
        (hasDerivAt_dysonRadialPhaseParameter H p.2).hasFDerivAt).hasFDerivWithinAt (s:=S)
  have hInj : InjOn Q S := by
    intro p hp q hq heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    change H*p.2^2/2=H*q.2^2/2 at h2
    have hSq : p.2^2=q.2^2 := by nlinarith only [h2,hH]
    have hEq : p.2=q.2 := by nlinarith only [hSq,hPositive p hp,hPositive q hq]
    exact Prod.ext h1 hEq
  have hSub : Q '' S ⊆ T := image_subset_iff.mpr hMap
  have hImage := hF.mono_set hSub
  have hI := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    ((volume : Measure ℝ).prod volume) hS hD hInj F).mp hImage
  have hDet (p : ℝ × ℝ) : (D p).toLinearMap.det=H*p.2 := by
    simpa only [D,one_mul] using det_twoParameterDerivative 1 (H*p.2)
  simp only [hDet] at hI
  have hEq := integral_image_eq_integral_abs_det_fderiv_smul
    ((volume : Measure ℝ).prod volume) hS hD hInj (fun p => ‖F p‖)
  simp only [hDet] at hEq
  have hBound := (setIntegral_mono_set hF.norm (ae_of_all _ fun p => norm_nonneg (F p)) (ae_of_all _ fun _ hmem => hSub hmem)).trans hB
  refine ⟨hI,?_⟩
  rw [hEq] at hBound
  simpa only [Q,norm_smul,Real.norm_eq_abs,abs_abs,smul_eq_mul] using hBound

theorem linear_first_second_quadratic_pullback_integrable_norm_le
    {𝔼 : Type*} [NormedAddCommGroup 𝔼] [NormedSpace ℝ 𝔼]
    {c H B : ℝ} (hc : c ≠ 0) (hH : 0 < H) {S T : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hPositive : ∀ p ∈ S,0 < p.2) (F : ℝ × ℝ → 𝔼)
    (hF : IntegrableOn F T ((volume : Measure ℝ).prod volume))
    (hB : (∫ p in T,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ B)
    (hMap : MapsTo (fun p : ℝ × ℝ => (c*p.1,dysonRadialPhaseParameter H p.2)) S T) :
    IntegrableOn (fun p : ℝ × ℝ => |c*(H*p.2)| • F (c*p.1,dysonRadialPhaseParameter H p.2))
      S ((volume : Measure ℝ).prod volume) ∧
      (∫ p in S,‖|c*(H*p.2)| • F (c*p.1,dysonRadialPhaseParameter H p.2)‖
        ∂((volume : Measure ℝ).prod volume)) ≤ B := by
  let Q := fun p : ℝ × ℝ => (c*p.1,dysonRadialPhaseParameter H p.2)
  let D := fun p : ℝ × ℝ => twoParameterDerivative c (H*p.2)
  have hD (p : ℝ × ℝ) (hp : p ∈ S) : HasFDerivWithinAt Q (D p) S p := by
    simpa only [Q,D,twoParameterDerivative,id_eq,mul_one,Prod.map_def,
      ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] using
      (HasFDerivAt.prodMap p ((hasDerivAt_id p.1).const_mul c).hasFDerivAt
        (hasDerivAt_dysonRadialPhaseParameter H p.2).hasFDerivAt).hasFDerivWithinAt (s:=S)
  have hInj : InjOn Q S := by
    intro p hp q hq heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    change H*p.2^2/2=H*q.2^2/2 at h2
    have hSq : p.2^2=q.2^2 := by nlinarith only [h2,hH]
    have hEq : p.2=q.2 := by nlinarith only [hSq,hPositive p hp,hPositive q hq]
    exact Prod.ext (mul_left_cancel₀ hc h1) hEq
  have hSub : Q '' S ⊆ T := image_subset_iff.mpr hMap
  have hImage := hF.mono_set hSub
  have hI := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    ((volume : Measure ℝ).prod volume) hS hD hInj F).mp hImage
  have hDet (p : ℝ × ℝ) : (D p).toLinearMap.det=c*(H*p.2) := by
    simpa only [D,one_mul] using det_twoParameterDerivative c (H*p.2)
  simp only [hDet] at hI
  have hEq := integral_image_eq_integral_abs_det_fderiv_smul
    ((volume : Measure ℝ).prod volume) hS hD hInj (fun p => ‖F p‖)
  simp only [hDet] at hEq
  have hBound := (setIntegral_mono_set hF.norm (ae_of_all _ fun p => norm_nonneg (F p)) (ae_of_all _ fun _ hmem => hSub hmem)).trans hB
  refine ⟨hI,?_⟩
  rw [hEq] at hBound
  simpa only [Q,norm_smul,Real.norm_eq_abs,abs_abs,smul_eq_mul] using hBound

end
end AggarwalHuang

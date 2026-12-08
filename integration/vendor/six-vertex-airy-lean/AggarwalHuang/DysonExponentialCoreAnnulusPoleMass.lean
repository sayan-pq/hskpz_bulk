import AggarwalHuang.DysonExponentialCoreAnnulusGeometry
import AggarwalHuang.DysonMorseRayRegularityBounds
import Mathlib.MeasureTheory.Integral.Prod

/-! # The actual tiny-core versus foreign-annulus native single-pole mass -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
noncomputable section
set_option maxHeartbeats 3200000

def dysonMorseTinyAnnulusSinglePoleKernel (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ)
    (f g : Bool) (p : ℝ×ℝ) : ℂ :=
  dysonConjugateIf f (deriv (dysonMorseRay G₁ (I*d)) p.1)*
    dysonConjugateIf g (deriv (dysonMorseRay G₂ (I*e)) p.2)/
      (dysonConjugateIf f (dysonMorseRay G₁ (I*d) p.1)-dysonConjugateIf g (dysonMorseRay G₂ (I*e) p.2))

theorem dysonMorse_tiny_core_annulus_cauchy_integrable_integral_le {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ r : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source=ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hSrc₂ : G₂.source=ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₁ : closedBall 0 (v₁/1600) ⊆ G₁.target)
    (hTarget₂ : closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hr : 0 < r) (hSmall₁ : 10*r ≤ v₁/6400) (hSmall₂ : 10*r ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ r/100) (f g : Bool) :
    let J := Icc (-(r/30)) (r/30)
    let A := Icc (-(10*r)) (10*r) ∩ {q : ℝ | r ≤ |q|}
    let μ := ((volume : Measure ℝ).restrict J).prod (volume.restrict A)
    Integrable (dysonMorseTinyAnnulusSinglePoleKernel G₁ G₂ d e f g) μ ∧
      (∫ p,‖dysonMorseTinyAnnulusSinglePoleKernel G₁ G₂ d e f g p‖ ∂μ) ≤ 1000*r := by
  intro J A μ
  let T := J ×ˢ A
  let Box := J ×ˢ Icc (-(10*r)) (10*r)
  let K := dysonMorseTinyAnnulusSinglePoleKernel G₁ G₂ d e f g
  have hId : ‖I*d‖ ≤ (8/7:ℝ) := by rw [norm_mul,norm_I,hd,one_mul];norm_num
  have hIe : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have hJSub : J ⊆ Icc (-(10*r)) (10*r) := by
    intro s hs
    exact ⟨by linarith only [hs.1,hr],by linarith only [hs.2,hr]⟩
  have hASub : A ⊆ Icc (-(10*r)) (10*r) := fun _ h => h.1
  have hSub : T ⊆ Box := Set.prod_mono (Subset.refl J) hASub
  have hPath₁ := continuousOn_dysonMorseRay_comp x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hId hSmall₁
    id continuous_id (fun _ (hp : _ ∈ Icc (-(10*r)) (10*r)) => abs_le.mpr hp)
  have hPath₂ := continuousOn_dysonMorseRay_comp x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIe hSmall₂
    id continuous_id (fun _ (hp : _ ∈ Icc (-(10*r)) (10*r)) => abs_le.mpr hp)
  have hVel₁ := continuousOn_deriv_dysonMorseRay x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hId hSmall₁
  have hVel₂ := continuousOn_deriv_dysonMorseRay x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIe hSmall₂
  have hGap (p : ℝ×ℝ) (hp : p ∈ T) :
      r/10 ≤ ‖dysonConjugateIf f (dysonMorseRay G₁ (I*d) p.1)-dysonConjugateIf g (dysonMorseRay G₂ (I*e) p.2)‖ :=
    (dysonMorse_local_tiny_annulus_pole_bounds x ht hv₁ hv₂ hMass₁ hMass₂ G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂
      hTarget₁ hTarget₂ hd hNear he hr hSmall₁ hSmall₂ hCenters hp.2.2 (abs_le.mpr hp.2.1)).2 p.1 (abs_le.mpr hp.1) f g
  have hKC : ContinuousOn K T := by
    have hC : ContinuousOn (fun p : ℝ×ℝ => dysonConjugateIf f (dysonMorseRay G₁ (I*d) p.1)) T :=
      (continuous_dysonConjugateIf f).comp_continuousOn
      (hPath₁.comp continuousOn_fst (fun _ hp => hJSub hp.1))
    have hZ : ContinuousOn (fun p : ℝ×ℝ => dysonConjugateIf g (dysonMorseRay G₂ (I*e) p.2)) T :=
      (continuous_dysonConjugateIf g).comp_continuousOn
      (hPath₂.comp continuousOn_snd (fun _ hp => hASub hp.2))
    have hVC : ContinuousOn (fun p : ℝ×ℝ => dysonConjugateIf f (deriv (dysonMorseRay G₁ (I*d)) p.1)) T :=
      (continuous_dysonConjugateIf f).comp_continuousOn
      (hVel₁.comp continuousOn_fst (fun _ hp => hJSub hp.1))
    have hVZ : ContinuousOn (fun p : ℝ×ℝ => dysonConjugateIf g (deriv (dysonMorseRay G₂ (I*e)) p.2)) T :=
      (continuous_dysonConjugateIf g).comp_continuousOn
      (hVel₂.comp continuousOn_snd (fun _ hp => hASub hp.2))
    exact (hVC.mul hVZ).div (hC.sub hZ) (fun p hp => norm_pos_iff.mp ((by positivity : 0 < r/10).trans_le (hGap p hp)))
  have hCompactA : IsCompact A := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have hKI : IntegrableOn K T (volume.prod volume) := hKC.integrableOn_compact (isCompact_Icc.prod hCompactA)
  have hBound (p : ℝ×ℝ) (hp : p ∈ T) : ‖K p‖ ≤ 90/r := by
    obtain ⟨V₁,hD₁,hB₁⟩ := dysonMorseRay_derivative_bound x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hId hSmall₁
      (abs_le.mpr (hJSub hp.1))
    obtain ⟨V₂,hD₂,hB₂⟩ := dysonMorseRay_derivative_bound x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIe hSmall₂
      (abs_le.mpr hp.2.1)
    have hV₁ : ‖deriv (dysonMorseRay G₁ (I*d)) p.1‖ ≤ 3 := by rw [hD₁.deriv];exact hB₁
    have hV₂ : ‖deriv (dysonMorseRay G₂ (I*e)) p.2‖ ≤ 3 := by rw [hD₂.deriv];exact hB₂
    have hNumer := mul_le_mul hV₁ hV₂ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3)
    have hG := hGap p hp
    have hPole : 0 < ‖dysonConjugateIf f (dysonMorseRay G₁ (I*d) p.1)-dysonConjugateIf g (dysonMorseRay G₂ (I*e) p.2)‖ :=
      (by positivity : 0 < r/10).trans_le hG
    dsimp only [K,dysonMorseTinyAnnulusSinglePoleKernel]
    rw [norm_div,norm_mul,norm_dysonConjugateIf,norm_dysonConjugateIf]
    apply (div_le_div_iff₀ hPole hr).mpr
    nlinarith only [hNumer,hG,hr]
  have hConstBox : IntegrableOn (fun _ : ℝ×ℝ => (90/r:ℝ)) Box (volume.prod volume) :=
    continuousOn_const.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hConstA := hConstBox.mono_set hSub
  have hMeasT : MeasurableSet T := measurableSet_Icc.prod hCompactA.isClosed.measurableSet
  have hFirst := integral_mono_ae hKI.norm hConstA ((ae_restrict_mem hMeasT).mono hBound)
  have hSecond := setIntegral_mono_set hConstBox (ae_of_all _ fun _ => by positivity) (ae_of_all _ fun _ hmem => hSub hmem)
  have hBoxIntegral : (∫ _p in Box,(90/r:ℝ) ∂volume.prod volume)=120*r := by
    let μ₁ := (volume : Measure ℝ).restrict J
    let μ₂ := (volume : Measure ℝ).restrict (Icc (-(10*r)) (10*r))
    have hMass₁ : (∫ _ : ℝ,(1:ℝ) ∂μ₁)=r/15 := by
      rw [integral_const]
      simp only [μ₁,J,MeasurableSet.univ,measureReal_restrict_apply,univ_inter,smul_eq_mul,mul_one,
        Real.volume_real_Icc_of_le (by linarith only [hr] : -(r/30) ≤ r/30)]
      ring
    have hMass₂ : (∫ _ : ℝ,(1:ℝ) ∂μ₂)=20*r := by
      rw [integral_const]
      simp only [μ₂,MeasurableSet.univ,measureReal_restrict_apply,univ_inter,smul_eq_mul,mul_one,
        Real.volume_real_Icc_of_le (by linarith only [hr] : -(10*r) ≤ 10*r)]
      ring
    have hOne := integral_prod_mul (μ:=μ₁) (ν:=μ₂) (fun _ : ℝ => (1:ℝ)) (fun _ : ℝ => (1:ℝ))
    simp only [one_mul,hMass₁,hMass₂] at hOne
    change (∫ _p in J ×ˢ Icc (-(10*r)) (10*r),(90/r:ℝ) ∂volume.prod volume)=120*r
    rw [←Measure.prod_restrict]
    calc
      _ = (90/r)*(∫ _p : ℝ×ℝ,(1:ℝ) ∂μ₁.prod μ₂) := by rw [←integral_const_mul];simp only [mul_one];rfl
      _ = (90/r)*((r/15)*(20*r)) := by rw [hOne]
      _ = 120*r := by field_simp [hr.ne'];ring
  have hFinal : (∫ p in T,‖K p‖ ∂volume.prod volume) ≤ 1000*r := by
    have h := hFirst.trans hSecond
    rw [hBoxIntegral] at h
    linarith only [h,hr]
  simpa only [K,T,μ,IntegrableOn,Measure.prod_restrict] using And.intro hKI hFinal

end
end AggarwalHuang

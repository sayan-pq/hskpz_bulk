import AggarwalHuang.DysonMorseUnsquaredPoleBoxIntegral
import AggarwalHuang.DysonSignedGraphResidueAnalyticPointKernel

/-! # Actual same-chart local descent and tiny ascent Cauchy mass -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2000000

def dysonMorseSignedSinglePoleProductKernel (G : OpenPartialHomeomorph ℂ ℂ) (d : ℂ)
    (e f : Bool) (p : ℝ×ℝ) : ℂ :=
  let W := dysonMorseRay G d
  let Z := dysonMorseRay G (I*d)
  dysonConjugateIf e (deriv W p.1)*dysonConjugateIf f (deriv Z p.2)/
    (dysonConjugateIf e (W p.1)-dysonConjugateIf f (Z p.2))

theorem dysonMorse_same_chart_tiny_ascent_singlePole_integrable_integral_norm_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v r : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) {d : ℂ} (hd : ‖d‖=1)
    (hr : 0 < r) (hSmall : 10*r ≤ v/6400) (e f : Bool) :
    let T := Icc (-(10*r)) (10*r) ×ˢ Icc (-(r/30)) (r/30)
    let K := dysonMorseSignedSinglePoleProductKernel G d e f
    IntegrableOn K T (volume.prod volume) ∧
      (∫ p in T,‖K p‖ ∂volume.prod volume) ≤ 1000000*r := by
  intro T K
  let R := 10*r
  let J := Icc (-R) R
  let I₀ := Icc (-(r/30)) (r/30)
  let W := dysonMorseRay G d
  let Z := dysonMorseRay G (I*d)
  let P := curvedPoleBoxKernel W Z
  have hR : 0 < R := by dsimp only [R];positivity
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hdL : (6/7:ℝ) ≤ ‖d‖ := by rw [hd];norm_num
  have hIdU : ‖I*d‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hdU
  have hTiny : I₀ ⊆ J := by
    intro q hq
    dsimp only [I₀,J,R] at *
    exact ⟨by linarith only [hq.1,hr],by linarith only [hq.2,hr]⟩
  have hSub : T ⊆ J ×ˢ J := Set.prod_mono Subset.rfl hTiny
  obtain ⟨hFullI,hFullB⟩ := (dysonMorse_local_unsquared_poles_integrable_integral_le x ht hv hv hMass hMass
    G G hG hG hSrc hSrc hTarget hTarget hd (by simp) hdU hR hSmall hSmall (by simp;exact hR.le)).1
  have hPI : IntegrableOn P (J ×ˢ J) (volume.prod volume) := by
    simpa only [P,W,Z,J,Measure.prod_restrict,IntegrableOn] using hFullI
  have hPB : (∫ p in J ×ˢ J,P p ∂volume.prod volume) ≤ 750*R := by
    simpa only [P,W,Z,J,Measure.prod_restrict] using hFullB
  have hPoleI : IntegrableOn P T (volume.prod volume) := hPI.mono_set hSub
  have hPoleB : (∫ p in T,P p ∂volume.prod volume) ≤ 750*R :=
    (setIntegral_mono_set hPI (ae_of_all _ fun _ => by dsimp only [P,curvedPoleBoxKernel];positivity) (ae_of_all _ fun _ hmem => hSub hmem)).trans hPB
  have hWC : ContinuousOn W J := continuousOn_dysonMorseRay_comp x ht hv hMass G hG hSrc hTarget hdU hSmall
    id continuous_id (fun _ hp => abs_le.mpr hp)
  have hZC : ContinuousOn Z J := continuousOn_dysonMorseRay_comp x ht hv hMass G hG hSrc hTarget hIdU hSmall
    id continuous_id (fun _ hp => abs_le.mpr hp)
  let EW := J.piecewise W (fun _ => (0:ℂ))
  let EZ := J.piecewise Z (fun _ => (0:ℂ))
  have hEWM : Measurable EW := hWC.measurable_piecewise continuousOn_const measurableSet_Icc
  have hEZM : Measurable EZ := hZC.measurable_piecewise continuousOn_const measurableSet_Icc
  let K₀ := fun p : ℝ×ℝ =>
    dysonConjugateIf e (deriv W p.1)*dysonConjugateIf f (deriv Z p.2)/
      (dysonConjugateIf e (EW p.1)-dysonConjugateIf f (EZ p.2))
  have hK₀M : Measurable K₀ :=
    (((continuous_dysonConjugateIf e).measurable.comp ((measurable_deriv W).comp measurable_fst)).mul
      ((continuous_dysonConjugateIf f).measurable.comp ((measurable_deriv Z).comp measurable_snd))).div
      (((continuous_dysonConjugateIf e).measurable.comp (hEWM.comp measurable_fst)).sub
        ((continuous_dysonConjugateIf f).measurable.comp (hEZM.comp measurable_snd)))
  have hMem : ∀ᵐ p ∂(volume.prod volume).restrict T,p ∈ T :=
    ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have hKM : AEStronglyMeasurable K ((volume.prod volume).restrict T) := by
    apply hK₀M.aestronglyMeasurable.congr
    filter_upwards [hMem] with p hp
    dsimp only [K₀,EW,EZ,K,dysonMorseSignedSinglePoleProductKernel,W,Z]
    rw [Set.piecewise_eq_of_mem J _ _ hp.1,Set.piecewise_eq_of_mem J _ _ (hTiny hp.2)]
  have hZero : ∀ᵐ q : ℝ ∂volume,q ≠ 0 := ae_iff.mpr (by simp)
  have hPNe : ∀ᵐ p : ℝ×ℝ ∂(volume.prod volume).restrict T,p.1 ≠ 0 := by
    dsimp only [T]
    rw [←Measure.prod_restrict]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae hZero)
  have hDom : ∀ᵐ p ∂(volume.prod volume).restrict T,‖K p‖ ≤ 9*P p := by
    filter_upwards [hMem,hPNe] with p hp hpNe
    have hpW : |p.1| ≤ R := abs_le.mpr hp.1
    have hpZ : |p.2| ≤ R := abs_le.mpr (hTiny hp.2)
    have hWU := im_dysonMorseRay_pos x hv G hG hSrc hTarget hdU hSmall hpW
    have hZU := im_dysonMorseRay_pos x hv G hG hSrc hTarget hIdU hSmall hpZ
    have hOrd : W p.1 ≠ Z p.2 := by
      intro he
      have hControl := (dysonMorseRay_perpendicular_points_control x ht hv hMass G hG hSrc hTarget hdL hdU hSmall hpW hpZ).1
      change |p.1| ≤ 2*‖W p.1-Z p.2‖ at hControl
      rw [he,sub_self,norm_zero,mul_zero] at hControl
      exact hpNe (abs_eq_zero.mp (le_antisymm hControl (abs_nonneg _)))
    obtain ⟨vW,hDW,hVW⟩ := dysonMorseRay_derivative_bound x ht hv hMass G hG hSrc hTarget hdU hSmall hpW
    obtain ⟨vZ,hDZ,hVZ⟩ := dysonMorseRay_derivative_bound x ht hv hMass G hG hSrc hTarget hIdU hSmall hpZ
    have hVel : ‖deriv W p.1‖*‖deriv Z p.2‖ ≤ 9 := by
      rw [hDW.deriv,hDZ.deriv]
      exact (mul_le_mul hVW hVZ (norm_nonneg _) (by norm_num : (0:ℝ)≤3)).trans (by norm_num)
    have hInv := inv_norm_sub_dysonConjugateIf_le hWU.le hZU.le hOrd e f
    dsimp only [K,dysonMorseSignedSinglePoleProductKernel]
    simp only [div_eq_mul_inv,norm_mul,norm_inv,norm_dysonConjugateIf]
    exact mul_le_mul hVel hInv (by positivity) (by norm_num)
  have hMajorI : Integrable (fun p => 9*P p) ((volume.prod volume).restrict T) := hPoleI.const_mul 9
  have hKI : IntegrableOn K T (volume.prod volume) := hMajorI.mono' hKM hDom
  refine ⟨hKI,?_⟩
  calc
    _ ≤ ∫ p in T,9*P p ∂volume.prod volume := integral_mono_ae hKI.norm hMajorI hDom
    _ = 9*(∫ p in T,P p ∂volume.prod volume) := integral_const_mul _ _
    _ ≤ 9*(750*R) := mul_le_mul_of_nonneg_left hPoleB (by norm_num)
    _ ≤ _ := by dsimp only [R];nlinarith only [hr]

end
end AggarwalHuang

import AggarwalHuang.DysonRadialRealProjectionExceptional
import AggarwalHuang.DysonRadialDistinctAscentCauchy

/-! # Countable height levels and whole-arm avoidance for actual radial ascents -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000

theorem dyson_radial_ascent_height_level_countable {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v a b : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (S : ℝ → ℂ) (hS : Continuous S)
    (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (_hab : a ≤ b) (hSide : b < 0 ∨ 0 < a) (h : ℝ) :
    ({p ∈ Icc a b | (S p).im=h} : Set ℝ).Countable := by
  let H := fun p => (S p).im
  have hAnalytic (p : ℝ) (hp : p ≠ 0) : AnalyticAt ℝ H p :=
    (Complex.imCLM.analyticAt (S p)).comp
      (analyticAt_dyson_quadratic_phase_lift x ht hv hMass S hS.continuousAt (hUpper p) hp hPhase)
  have hResult (U : Set ℝ) (hConnected : IsPreconnected U)
      (hNZ : ∀ p ∈ U,p ≠ 0) (hSub : Icc a b ⊆ U) (hExists : ∃ p ∈ U,H p ≠ h) :
      ({p ∈ Icc a b | H p=h} : Set ℝ).Countable := by
    have hA : AnalyticOnNhd ℝ H U := fun p hp => hAnalytic p (hNZ p hp)
    have hC : AnalyticOnNhd ℝ (fun _ : ℝ => h) U := analyticOnNhd_const
    rcases hA.eqOn_or_eventually_ne_of_preconnected hC hConnected with hEq | hDisc
    · obtain ⟨p,hp,hn⟩ := hExists
      exact (hn (hEq hp)).elim
    · have hDisc' : ({p | H p ≠ h} : Set ℝ) ∈ Filter.codiscreteWithin U := hDisc
      haveI : DiscreteTopology ({p | H p ≠ h}ᶜ ∩ U : Set ℝ) :=
        isDiscrete_iff_discreteTopology.mp (isDiscrete_of_codiscreteWithin
          (s := ({p | H p ≠ h}ᶜ : Set ℝ)) (by simpa only [compl_compl] using hDisc'))
      have hCount : ({p | H p ≠ h}ᶜ ∩ U : Set ℝ).Countable :=
        TopologicalSpace.separableSpace_iff_countable.1 inferInstance
      apply hCount.mono
      intro p hp
      exact ⟨fun hn => hn hp.2,hSub hp.1⟩
  let κ := ‖dysonSaddleHessian x u v‖
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  rcases hSide with hl | hr
  · apply hResult (Iio 0) isPreconnected_Iio (fun p hp => (show p < 0 from hp).ne)
      (fun p hp => hp.2.trans_lt hl)
    let W := radialFarArmPhaseBranch S hS κ true
    have hW := radialFarArmPhaseBranch_ascent_properties x hv S hS hUpper hPhase true
    obtain ⟨q,hq⟩ := dyson_ascent_height_not_constant x ht (dysonGraphEdge t x u v)
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)) W hW.1 hW.2 h
    have hArg : 0 < 2*q.val/κ := div_pos (mul_pos (by norm_num) q.property) hκ
    refine ⟨-Real.sqrt (2*q.val/κ),neg_neg_of_pos (Real.sqrt_pos.mpr hArg),?_⟩
    exact hq
  · apply hResult (Ioi 0) isPreconnected_Ioi (fun p hp => (show 0 < p from hp).ne')
      (fun p hp => hr.trans_le hp.1)
    let W := radialFarArmPhaseBranch S hS κ false
    have hW := radialFarArmPhaseBranch_ascent_properties x hv S hS hUpper hPhase false
    obtain ⟨q,hq⟩ := dyson_ascent_height_not_constant x ht (dysonGraphEdge t x u v)
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)) W hW.1 hW.2 h
    have hArg : 0 < 2*q.val/κ := div_pos (mul_pos (by norm_num) q.property) hκ
    refine ⟨Real.sqrt (2*q.val/κ),Real.sqrt_pos.mpr hArg,?_⟩
    exact hq

theorem dyson_distinct_radial_ascent_ae_avoids_whole_curve {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ a b : ℝ}
    (ht : 0 < t) (hv₂ : 0 < v₂) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hObs : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (S₁ S₂ : ℝ → ℂ) (hS₂ : Continuous S₂) (hUpper₂ : ∀ p,0 < (S₂ p).im)
    (hPhase₁ : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ p)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*p^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ p)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*p^2/2:ℝ):ℂ))
    (hab : a ≤ b) (hSide : b < 0 ∨ 0 < a) :
    ∀ᵐ r ∂volume.restrict (Icc a b),∀ p : ℝ,S₁ p ≠ S₂ r := by
  let E₁ := dysonGraphEdge t x u₁ v₁
  let E₂ := dysonGraphEdge t x u₂ v₂
  let c₁ := (finiteDysonPhase t E₁ x (stieltjesSpectralPoint u₁ v₁)).im
  let c₂ := (finiteDysonPhase t E₂ x (stieltjesSpectralPoint u₂ v₂)).im
  let k := (E₂-E₁)/t
  have hk : k ≠ 0 := div_ne_zero (sub_ne_zero.mpr hObs.symm) ht.ne'
  have hCount := dyson_radial_ascent_height_level_countable x ht hv₂ hMass₂ S₂ hS₂ hUpper₂
    hPhase₂ hab hSide ((c₁-c₂)/k)
  filter_upwards [hCount.ae_notMem (volume.restrict (Icc a b)),
    ae_restrict_mem measurableSet_Icc] with r hr hrMem
  intro p he
  apply hr
  refine ⟨hrMem,?_⟩
  have h₁ := congrArg Complex.im (hPhase₁ p)
  have h₂ := congrArg Complex.im (hPhase₂ r)
  simp only [Complex.add_im,Complex.ofReal_im,add_zero] at h₁ h₂
  rw [he,im_finiteDysonPhase_cross_observation x t E₁ E₂ (S₂ r),h₂] at h₁
  apply (eq_div_iff hk).mpr
  change (S₂ r).im*k=c₁-c₂
  change c₂+k*(S₂ r).im=c₁ at h₁
  linarith only [h₁]

end
end AggarwalHuang

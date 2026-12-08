import AggarwalHuang.DysonGraphResidueLocalProjection
import AggarwalHuang.DysonFarGraphResiduePointBound

/-! # The actual two-ascent cut pole has a uniform box moment -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2000000

theorem dysonMorse_single_cut_ascent_pole_integrable_integral_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ ρ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hSrc₂ : G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₁ : Metric.closedBall 0 (v₁/1600) ⊆ G₁.target)
    (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hDir : dysonSaddleHessian x u₁ v₁*d^2= -(‖dysonSaddleHessian x u₁ v₁‖:ℂ))
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ)
    (G : VerticalGraph)
    (hGraph : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (G.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).re) :
    let J := Icc (-ρ) ρ
    let K := fun p : ℝ×ℝ => graphCutPoleWeight G
      (dysonMorseRay G₁ (I*d) p.1) (dysonMorseRay G₂ (I*e) p.2)
    IntegrableOn K (J ×ˢ J) (volume.prod volume) ∧
      (∫ p in J ×ˢ J,K p ∂volume.prod volume) ≤ 1250*ρ := by
  intro J K
  let Z₁ := dysonMorseRay G₁ (I*d)
  let Z₂ := dysonMorseRay G₂ (I*e)
  let Box := J ×ˢ J
  let μ : Measure (ℝ×ℝ) := (volume : Measure ℝ).prod volume
  have hJ : MeasurableSet J := measurableSet_Icc
  have hBox : MeasurableSet Box := hJ.prod hJ
  have hdI : ‖I*d‖ ≤ (8/7:ℝ) := by rw [norm_mul,norm_I,hd,mul_one];norm_num
  have heI : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have hC₁ : ContinuousOn Z₁ J := continuousOn_dysonMorseRay_comp (S:=J) x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁
    hdI hρ₁ id continuous_id (fun _ hp => abs_le.mpr hp)
  have hC₂ : ContinuousOn Z₂ J := continuousOn_dysonMorseRay_comp (S:=J) x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂
    heI hρ₂ id continuous_id (fun _ hp => abs_le.mpr hp)
  let E₁ := J.piecewise Z₁ (fun _ => 0)
  let E₂ := J.piecewise Z₂ (fun _ => 0)
  have hE₁ : Measurable E₁ := hC₁.measurable_piecewise continuousOn_const hJ
  have hE₂ : Measurable E₂ := hC₂.measurable_piecewise continuousOn_const hJ
  let Cut := fun p : ℝ×ℝ => verticalGraphCutValue G (E₁ p.1)-verticalGraphCutValue G (E₂ p.2)
  let D := fun p : ℝ×ℝ => ‖Z₁ p.1-Z₂ p.2‖
  let F := fun p : ℝ×ℝ => (D p)⁻¹
  let T := Box ∩ {p : ℝ×ℝ | Cut p ≠ 0}
  have hCut : Measurable Cut := ((measurable_verticalGraphCutValue G).comp (hE₁.comp measurable_fst)).sub
    ((measurable_verticalGraphCutValue G).comp (hE₂.comp measurable_snd))
  have hT : MeasurableSet T := hBox.inter (measurableSet_eq_fun hCut measurable_const).compl
  have hSub : T ⊆ Box := inter_subset_left
  have hAt₁ (p : ℝ×ℝ) (hp : p ∈ Box) : E₁ p.1=Z₁ p.1 := Set.piecewise_eq_of_mem J Z₁ _ hp.1
  have hAt₂ (p : ℝ×ℝ) (hp : p ∈ Box) : E₂ p.2=Z₂ p.2 := Set.piecewise_eq_of_mem J Z₂ _ hp.2
  have hCutAt (p : ℝ×ℝ) (hp : p ∈ Box) : Cut p=verticalGraphCutValue G (Z₁ p.1)-verticalGraphCutValue G (Z₂ p.2) := by
    dsimp only [Cut]
    rw [hAt₁ p hp,hAt₂ p hp]
  have hFM : AEStronglyMeasurable F (μ.restrict T) := by
    have hM : Measurable (fun p : ℝ×ℝ => ‖E₁ p.1-E₂ p.2‖⁻¹) :=
      ((hE₁.comp measurable_fst).sub (hE₂.comp measurable_snd)).norm.inv
    apply hM.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem hT] with p hp
    dsimp only [F,D]
    rw [hAt₁ p hp.1,hAt₂ p hp.1]
  obtain ⟨β,hβ,hGeom⟩ := exists_dyson_single_cut_ascent_planar_majorant x ht hv₁ hv₂ hMass₁ hMass₂ G₁ G₂
    hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hDir hρ hρ₁ hρ₂ hCenters G hGraph
  have hGeom' (p : ℝ×ℝ) (hp : p ∈ T) : Real.sqrt (p.1^2+(p.2-β)^2) ≤ 25*D p := by
    apply hGeom p.1 hp.1.1 p.2 hp.1.2
    have hpCut : Cut p ≠ 0 := hp.2
    rw [hCutAt p hp.1] at hpCut
    exact hpCut
  have hDom (p : ℝ×ℝ) (_hp : p ∈ T) : ‖F p‖ ≤ (1:ℝ)/D p := by
    dsimp only [F,D]
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),one_div]
  obtain ⟨hIF,hB⟩ := single_cut_pole_integrable_integral_norm_le hρ (by norm_num : (0:ℝ)≤1)
    (by norm_num : (0:ℝ)≤25) hT hSub D hFM hGeom' hDom
  have hKF : ∀ p ∈ Box,K p=T.indicator F p := by
    intro p hp
    dsimp only [K,graphCutPoleWeight]
    by_cases hC : Cut p ≠ 0
    · have hJump : verticalGraphCutValue G (Z₁ p.1)-verticalGraphCutValue G (Z₂ p.2) ≠ 0 := by rwa [hCutAt p hp] at hC
      rw [if_pos hJump,Set.indicator_of_mem (show p ∈ T from ⟨hp,hC⟩)]
    · have hJump : ¬verticalGraphCutValue G (Z₁ p.1)-verticalGraphCutValue G (Z₂ p.2) ≠ 0 := by rwa [hCutAt p hp] at hC
      rw [if_neg hJump,Set.indicator_of_notMem (show p ∉ T from fun h => hC h.2)]
  have hGlobal : Integrable (T.indicator F) μ := (integrable_indicator_iff hT).mpr hIF
  have hIK : IntegrableOn K Box μ := hGlobal.integrableOn.congr_fun (fun p hp => (hKF p hp).symm) hBox
  refine ⟨hIK,?_⟩
  have hEq : (∫ p in Box,K p ∂μ)=∫ p in T,F p ∂μ := by
    rw [setIntegral_congr_fun hBox hKF,integral_indicator hT,
      Measure.restrict_restrict_of_subset hSub]
  rw [hEq]
  have hPos : ∀ p : ℝ×ℝ,0 ≤ F p := fun p => inv_nonneg.mpr (norm_nonneg _)
  have hNorm : (fun p => ‖F p‖)=F := funext fun p => Real.norm_of_nonneg (hPos p)
  rw [hNorm] at hB
  norm_num only [one_mul,Nat.cast_ofNat] at hB
  exact hB

end
end AggarwalHuang

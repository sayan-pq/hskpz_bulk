import AggarwalHuang.DysonMorseGraphResidueAnalyticIntegral

/-! # Single-pole moments and actual collision-null sets on the local triple box -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1300000

theorem triple_first_pair_lift_integrable_integral (μ : Measure ℝ) [IsFiniteMeasure μ]
    (F : ℝ × ℝ → ℝ) (hF : Integrable F (μ.prod μ)) :
    Integrable (fun p : ℝ × (ℝ × ℝ) => F (p.1,p.2.1)) (μ.prod (μ.prod μ)) ∧
      (∫ p : ℝ × (ℝ × ℝ),F (p.1,p.2.1) ∂μ.prod (μ.prod μ))=(∫ p,F p ∂μ.prod μ)*μ.real univ := by
  have hMP := (measurePreserving_prodAssoc μ μ μ).symm MeasurableEquiv.prodAssoc
  have hOne : Integrable (fun _ : ℝ => (1:ℝ)) μ := integrable_const 1
  have hI := hMP.integrable_comp_of_integrable (hF.mul_prod hOne)
  change Integrable (fun p : ℝ × (ℝ × ℝ) => F (p.1,p.2.1)*1) (μ.prod (μ.prod μ)) at hI
  have hEq := hMP.integral_comp' (fun p : (ℝ × ℝ) × ℝ => F p.1*(1:ℝ))
  change (∫ p : ℝ × (ℝ × ℝ),F (p.1,p.2.1)*1 ∂μ.prod (μ.prod μ))=_ at hEq
  rw [integral_prod_mul F (fun _ : ℝ => (1:ℝ)),integral_const] at hEq
  simpa only [mul_one,smul_eq_mul] using And.intro hI hEq

theorem dysonMorse_triple_single_pole_moments {m : ℕ}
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
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ ρ) :
    let μ := (volume : Measure ℝ).restrict (Icc (-ρ) ρ)
    let W := dysonMorseRay G₁ d
    let Z₁ := dysonMorseRay G₂ (I*e)
    let Z₂ := dysonMorseRay G₁ (I*d)
    (Integrable (fun p : ℝ × (ℝ × ℝ) => ‖W p.1-Z₁ p.2.1‖⁻¹) (μ.prod (μ.prod μ)) ∧
      (∫ p : ℝ × (ℝ × ℝ),‖W p.1-Z₁ p.2.1‖⁻¹ ∂μ.prod (μ.prod μ)) ≤ 1500*ρ^2) ∧
    (Integrable (fun p : ℝ × (ℝ × ℝ) => ‖W p.1-Z₂ p.2.2‖⁻¹) (μ.prod (μ.prod μ)) ∧
      (∫ p : ℝ × (ℝ × ℝ),‖W p.1-Z₂ p.2.2‖⁻¹ ∂μ.prod (μ.prod μ)) ≤ 1500*ρ^2) ∧
    (∀ᵐ p : ℝ × (ℝ × ℝ) ∂μ.prod (μ.prod μ),W p.1 ≠ Z₁ p.2.1 ∧ W p.1 ≠ Z₂ p.2.2) := by
  intro μ W Z₁ Z₂
  obtain ⟨hCross,-⟩ := dysonMorse_local_unsquared_poles_integrable_integral_le x ht hv₁ hv₂ hMass₁ hMass₂
    G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hρ hρ₁ hρ₂ hCenters
  obtain ⟨hOwn,-⟩ := dysonMorse_local_unsquared_poles_integrable_integral_le (d:=d) (e:=d) x ht hv₁ hv₁ hMass₁ hMass₁
    G₁ G₁ hG₁ hG₁ hSrc₁ hSrc₁ hTarget₁ hTarget₁ hd
    (by simp only [sub_self,norm_zero];norm_num) (by rw [hd];norm_num) hρ hρ₁ hρ₁
    (by simp only [sub_self,norm_zero];exact hρ.le)
  obtain ⟨hI₁,hE₁⟩ := triple_first_pair_lift_integrable_integral μ (curvedPoleBoxKernel W Z₁) hCross.1
  obtain ⟨hI₂,hE₂⟩ := triple_first_pair_lift_integrable_integral μ (curvedPoleBoxKernel W Z₂) hOwn.1
  let E : (ℝ × (ℝ × ℝ)) ≃ᵐ (ℝ × (ℝ × ℝ)) :=
    (MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodComm
  have hSwap : MeasurePreserving E (μ.prod (μ.prod μ)) (μ.prod (μ.prod μ)) :=
    (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ:=μ) (ν:=μ))
  have hIS₂ := hSwap.integrable_comp_of_integrable hI₂
  change Integrable (fun p : ℝ × (ℝ × ℝ) => curvedPoleBoxKernel W Z₂ (p.1,p.2.2)) (μ.prod (μ.prod μ)) at hIS₂
  have hES₂ := hSwap.integral_comp' (fun p : ℝ × (ℝ × ℝ) => curvedPoleBoxKernel W Z₂ (p.1,p.2.1))
  change (∫ p : ℝ × (ℝ × ℝ),curvedPoleBoxKernel W Z₂ (p.1,p.2.2) ∂μ.prod (μ.prod μ))=_ at hES₂
  rw [hE₂] at hES₂
  have hMass : μ.real univ=2*ρ := by
    dsimp only [μ]
    rw [measureReal_restrict_apply MeasurableSet.univ]
    simp only [univ_inter,Real.volume_real_Icc_of_le (neg_le_self hρ.le)]
    ring
  have hB₁ : (∫ p : ℝ × (ℝ × ℝ),curvedPoleBoxKernel W Z₁ (p.1,p.2.1) ∂μ.prod (μ.prod μ)) ≤ 1500*ρ^2 := by
    rw [hE₁,hMass]
    exact (mul_le_mul_of_nonneg_right hCross.2 (by positivity : 0 ≤ 2*ρ)).trans_eq (by ring)
  have hB₂ : (∫ p : ℝ × (ℝ × ℝ),curvedPoleBoxKernel W Z₂ (p.1,p.2.2) ∂μ.prod (μ.prod μ)) ≤ 1500*ρ^2 := by
    rw [hES₂,hMass]
    exact (mul_le_mul_of_nonneg_right hOwn.2 (by positivity : 0 ≤ 2*ρ)).trans_eq (by ring)
  refine ⟨⟨hI₁,hB₁⟩,⟨hIS₂,hB₂⟩,?_⟩
  obtain ⟨a,b,-,-,h11,h12,-,-⟩ := exists_dysonMorse_fourPole_planar_majorants x ht hv₁ hv₂
    hMass₁ hMass₂ G₁ G₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd hNear he hρ hρ₁ hρ₂ hCenters
  have hDomain : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂μ.prod (μ.prod μ),
      p ∈ Icc (-ρ) ρ ×ˢ (Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ) := by
    dsimp only [μ]
    rw [Measure.prod_restrict,Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))
  have hNe (c : ℝ) : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂μ.prod (μ.prod μ),p.1 ≠ c :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae (by
      simpa only [Set.mem_singleton_iff] using (Set.countable_singleton c).ae_notMem (volume : Measure ℝ)))
  filter_upwards [hDomain,hNe a,hNe 0] with p hp ha h0
  have hN {w z : ℂ} {P Q A B : ℝ} (hPA : P ≠ A)
      (hBound : Real.sqrt ((P-A)^2+(Q-B)^2) ≤ 15*‖w-z‖) : w ≠ z := by
    intro he
    have hPositive : 0 < Real.sqrt ((P-A)^2+(Q-B)^2) := Real.sqrt_pos.mpr (by
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hPA)) (sq_nonneg _))
    rw [he,sub_self,norm_zero,mul_zero] at hBound
    exact hPositive.not_ge hBound
  have hFirst := hN (w:=dysonMorseRay G₁ d p.1) (z:=dysonMorseRay G₂ (I*e) p.2.1)
    (P:=p.1) (Q:=p.2.1) (A:=a) (B:=b) ha (h11 p.1 hp.1 p.2.1 hp.2.1)
  have hSecond := hN (w:=dysonMorseRay G₁ d p.1) (z:=dysonMorseRay G₁ (I*d) p.2.2)
    (P:=p.1) (Q:=p.2.2) (A:=0) (B:=0) h0 (by simpa only [sub_zero] using h12 p.1 hp.1 p.2.2 hp.2.2)
  exact ⟨hFirst,hSecond⟩

end
end AggarwalHuang

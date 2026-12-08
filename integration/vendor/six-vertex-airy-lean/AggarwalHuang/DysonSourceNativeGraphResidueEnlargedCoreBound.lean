import AggarwalHuang.DysonSourceNativeGraphResidueCoreBound

/-! # The actual native GR bound through phase 100 times the intrinsic cutoff -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2800000

theorem dyson_radial_phase_le_of_mem_ten_cutoff {m : ℕ}
    (x : Fin (m+1) → ℝ) (u : ℝ) {v P r : ℝ} (hv : 0 < v) (hP : 0 < P)
    (hr : r ∈ Icc (-(10*dysonResidueRadialCutoff x u v P))
      (10*dysonResidueRadialCutoff x u v P)) :
    ‖dysonSaddleHessian x u v‖*r^2/2 ≤ 100*(P^2)⁻¹ := by
  have hScale := (dysonResidueRadialCutoff_properties x u hv hP).2
  have hAbs : |r| ≤ 10*dysonResidueRadialCutoff x u v P := abs_le.mpr hr
  have hSq : r^2 ≤ (10*dysonResidueRadialCutoff x u v P)^2 := by
    nlinarith only [sq_abs r,sq_nonneg (10*dysonResidueRadialCutoff x u v P-|r|),
      mul_nonneg (show 0 ≤ |r| by positivity) (sub_nonneg.mpr hAbs)]
  have hMul := mul_le_mul_of_nonneg_left hSq (norm_nonneg (dysonSaddleHessian x u v))
  nlinarith only [hMul,hScale]

theorem dyson_halfPhase_window_native_graph_residue_enlarged_core_integrable_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v u₁ v₁ u₂ v₂ a b A P cL : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |a-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hb : |b-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hShift : |b-a|=(10000*P^10)⁻¹) (GB : VerticalGraph)
    (hGraph : ∀ y,0 < y →
      (finiteDysonPhase t b x (GB.path y)).im=(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im ∧
      (finiteDysonPhase t b x (GB.path y)).re ≤ (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).re)
    (hEven : ∀ y,(GB.path (-y)).re=(GB.path y).re)
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (Sb Sa : ℝ → ℂ) (hDiffb : Differentiable ℝ Sb) (hDiffa : Differentiable ℝ Sa)
    (hUpperb : ∀ r,0 < (Sb r).im) (hUppera : ∀ r,0 < (Sa r).im)
    (hPhaseb : ∀ r,finiteDysonPhase t b x (Sb r)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+
      ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (hPhasea : ∀ r,finiteDysonPhase t a x (Sa r)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+
      ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (haCap : |a| ≤ P) (hbCap : |b| ≤ P) (hLine : cL < -(3*P)) (f₁ f₂ : Bool) :
    let rb := 10*dysonResidueRadialCutoff x u₂ v₂ P
    let ra := 10*dysonResidueRadialCutoff x u₁ v₁ P
    let K := dysonNativeGraphResidueCoreKernel x D.graph GB t a b cL Sb Sa f₁ f₂
    IntegrableOn K (Icc (-rb) rb ×ˢ Icc (-ra) ra) (volume.prod volume) ∧
      (∫ p in Icc (-rb) rb ×ˢ Icc (-ra) ra,‖K p‖ ∂volume.prod volume) ≤
        200000000000000000000000*(Real.log P)^3 := by
  intro rb ra K
  let H₁ := ‖dysonSaddleHessian x u₁ v₁‖
  let H₂ := ‖dysonSaddleHessian x u₂ v₂‖
  let eps := 100*(P^2)⁻¹
  let Q := 100*(P^2)⁻¹
  let B := 40000000000000000000000*(Real.log P)^3
  let F := fun z₁ z₂ : ℂ =>
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁*
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂)⁻¹*
      gaussianTwoPoleGraphIntegral D.graph (dysonStartingPolynomial x) t a z₁ z₂*
      gaussianTwoPoleResidueDifference GB (dysonStartingPolynomial x) t b cL z₁ z₂
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hra₀,hScalea₀⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  obtain ⟨hrb₀,hScaleb₀⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  have hra : 0 < ra := mul_pos (by norm_num) hra₀
  have hrb : 0 < rb := mul_pos (by norm_num) hrb₀
  have hScalea : ‖dysonSaddleHessian x u₁ v₁‖*ra^2/2=eps := by
    dsimp only [ra,eps]
    nlinarith only [hScalea₀]
  have hScaleb : ‖dysonSaddleHessian x u₂ v₂‖*rb^2/2=eps := by
    dsimp only [rb,eps]
    nlinarith only [hScaleb₀]
  have heps : 0 < eps := by dsimp only [eps];positivity
  have hSub : Ioo (0:ℝ) eps ×ˢ Ioo (0:ℝ) eps ⊆ Ioo 0 Q ×ˢ Ioo 0 Q := by
    simpa only [eps,Q] using (Subset.refl (Ioo (0:ℝ) Q ×ˢ Ioo (0:ℝ) Q))
  have hPositive (e₁ e₂ : Bool) :
      let T₁ := fun r => Sb (signedPositiveParameter e₁ r)
      let T₂ := fun r => Sa (signedPositiveParameter e₂ r)
      IntegrableOn (dysonPositiveRadialProductKernel T₁ T₂ f₁ f₂ F) (Ioo 0 rb ×ˢ Ioo 0 ra) (volume.prod volume) ∧
      (∫ p in Ioo 0 rb ×ˢ Ioo 0 ra,‖dysonPositiveRadialProductKernel T₁ T₂ f₁ f₂ F p‖ ∂volume.prod volume) ≤ B := by
    intro T₁ T₂
    have hDiff₁ : Differentiable ℝ T₁ := hDiffb.comp (by unfold signedPositiveParameter;fun_prop)
    have hDiff₂ : Differentiable ℝ T₂ := hDiffa.comp (by unfold signedPositiveParameter;fun_prop)
    have hU₁ : ∀ r,0 < (T₁ r).im := fun r => hUpperb _
    have hU₂ : ∀ r,0 < (T₂ r).im := fun r => hUppera _
    have hP₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (T₁ r)=
        finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+((H₂*r^2/2:ℝ):ℂ) := by
      intro r
      rw [hGraph₂]
      have h := hPhaseb (signedPositiveParameter e₁ r)
      cases e₁ <;> simpa only [T₁,H₂,signedPositiveParameter,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul,neg_sq] using h
    have hP₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (T₂ r)=
        finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+((H₁*r^2/2:ℝ):ℂ) := by
      intro r
      rw [hGraph₁]
      have h := hPhasea (signedPositiveParameter e₂ r)
      cases e₂ <;> simpa only [T₂,H₁,signedPositiveParameter,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul,neg_sq] using h
    let Z₁ := dysonRadialPhaseBranch T₁ hDiff₁.continuous H₂
    let Z₂ := dysonRadialPhaseBranch T₂ hDiff₂.continuous H₁
    have hZ₁ := dysonRadialPhaseBranch_properties x hv₂ T₁ hDiff₁.continuous hU₁ hP₁
    have hZ₂ := dysonRadialPhaseBranch_properties x hv₁ T₂ hDiff₂.continuous hU₂ hP₂
    obtain ⟨hPhaseI,hPhaseB⟩ := dyson_halfPhase_window_graph_residue_outer_phase_integrable_bound
      x ht hv hMass k hHalf hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv hA hAP hX ha hb hShift GB
      hGraph hEven D Z₁ Z₂ hZ₁.1 hZ₂.1
      (by simpa only [hGraph₂] using hZ₁.2) (by simpa only [hGraph₁] using hZ₂.2) haCap hbCap hLine f₁ f₂
    let Pk := dysonAscentPhaseProductKernel x t u₂ v₂ u₁ v₁ Z₁ Z₂ f₁ f₂ F
    have hEq : Pk=dysonSignedGraphResidueOuterPhaseKernel x D.graph GB t a b cL Z₁ Z₂
        (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) f₁ f₂ := by
      funext p
      dsimp only [Pk,F,dysonAscentPhaseProductKernel,dysonSignedGraphResidueOuterPhaseKernel]
      rw [hGraph₁,hGraph₂]
      ring
    have hPI : IntegrableOn Pk (Ioo 0 eps ×ˢ Ioo 0 eps) (volume.prod volume) := by
      rw [hEq]
      exact hPhaseI.mono_set hSub
    have hPB : (∫ p in Ioo 0 eps ×ˢ Ioo 0 eps,‖Pk p‖ ∂volume.prod volume) ≤ B := by
      rw [hEq]
      exact (setIntegral_mono_set hPhaseI.norm (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ hmem => hSub hmem)).trans hPhaseB
    have hTrans := dyson_positive_local_radial_product_phase_transfer x ht hv₂ hv₁ hMass₂ hMass₁ T₁ T₂
      hDiff₁ hDiff₂ hU₁ hU₂ hP₁ hP₂ f₁ f₂ F hrb hra
      (by simpa only [hScaleb,hScalea,eps,Pk,Z₁,Z₂,H₁,H₂] using hPI)
    exact ⟨hTrans.1,hTrans.2.2.trans_le (by simpa only [hScaleb,hScalea,eps,Pk,Z₁,Z₂,H₁,H₂] using hPB)⟩
  obtain ⟨hKI,hKB⟩ := finite_radialProduct_integrable_integral_norm_le_of_positive_arm_bounds Sb Sa hDiffb hDiffa
    f₁ f₂ F hrb.le hra.le hPositive
  refine ⟨hKI,?_⟩
  have hLog : 0 ≤ Real.log P := Real.log_nonneg (by linarith only [hP])
  exact hKB.trans (by dsimp only [B];nlinarith only [show 0 ≤ (Real.log P)^3 by positivity])

end
end AggarwalHuang

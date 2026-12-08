import AggarwalHuang.DysonSourceGraphResidueOuterPhaseBound
import AggarwalHuang.DysonLocalRadialProductTransfer
import AggarwalHuang.FiniteRadialQuadrantAssembly

/-! # The original graph–residue bound on both actual intrinsic radial cores -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2600000

theorem finite_radialProduct_integrable_integral_norm_le_of_positive_arm_bounds
    (S₁ S₂ : ℝ → ℂ) (hDiff₁ : Differentiable ℝ S₁) (hDiff₂ : Differentiable ℝ S₂)
    (f₁ f₂ : Bool) (F : ℂ → ℂ → ℂ) {B R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hPositive : ∀ e₁ e₂ : Bool,
      let T₁ := fun r => S₁ (signedPositiveParameter e₁ r)
      let T₂ := fun r => S₂ (signedPositiveParameter e₂ r)
      IntegrableOn (dysonPositiveRadialProductKernel T₁ T₂ f₁ f₂ F) (Ioo 0 R₁ ×ˢ Ioo 0 R₂) (volume.prod volume) ∧
      (∫ p in Ioo 0 R₁ ×ˢ Ioo 0 R₂,‖dysonPositiveRadialProductKernel T₁ T₂ f₁ f₂ F p‖ ∂volume.prod volume) ≤ B) :
    IntegrableOn (dysonPositiveRadialProductKernel S₁ S₂ f₁ f₂ F) (Icc (-R₁) R₁ ×ˢ Icc (-R₂) R₂) (volume.prod volume) ∧
      (∫ p in Icc (-R₁) R₁ ×ˢ Icc (-R₂) R₂,‖dysonPositiveRadialProductKernel S₁ S₂ f₁ f₂ F p‖ ∂volume.prod volume) ≤ 4*B := by
  let K := dysonPositiveRadialProductKernel S₁ S₂ f₁ f₂ F
  let T := fun e₁ e₂ => dysonPositiveRadialProductKernel
    (fun r => S₁ (signedPositiveParameter e₁ r)) (fun r => S₂ (signedPositiveParameter e₂ r)) f₁ f₂ F
  let c := fun e₁ e₂ : Bool => (((if e₁ then (1:ℝ) else -1)*(if e₂ then (1:ℝ) else -1):ℝ):ℂ)
  have hCN (e₁ e₂ : Bool) : ‖c e₁ e₂‖=1 := by cases e₁ <;> cases e₂ <;> norm_num [c]
  have hCSq (e₁ e₂ : Bool) : c e₁ e₂*c e₁ e₂=1 := by cases e₁ <;> cases e₂ <;> norm_num [c]
  have hForward (e₁ e₂ : Bool) (p : ℝ×ℝ) : T e₁ e₂ p=
      c e₁ e₂*K (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2) := by
    dsimp only [T,K,dysonPositiveRadialProductKernel,c]
    rw [deriv_signedPositiveParameter_comp S₁ hDiff₁,deriv_signedPositiveParameter_comp S₂ hDiff₂]
    cases e₁ <;> cases e₂ <;> cases f₁ <;> cases f₂ <;> simp [dysonConjugateIf,mul_assoc]
  have hInverse (e₁ e₂ : Bool) (p : ℝ×ℝ) :
      K (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2)=c e₁ e₂*T e₁ e₂ p := by
    rw [hForward,←mul_assoc,hCSq,one_mul]
  have hI (e₁ e₂ : Bool) : IntegrableOn
      (fun p : ℝ×ℝ => K (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2))
      (Ioo 0 R₁ ×ˢ Ioo 0 R₂) (volume.prod volume) := by
    have hFun : (fun p : ℝ×ℝ => K (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2))=
        (fun p => c e₁ e₂*T e₁ e₂ p) := funext (hInverse e₁ e₂)
    rw [hFun]
    exact (hPositive e₁ e₂).1.const_mul _
  have hB (e₁ e₂ : Bool) : (∫ p in Ioo 0 R₁ ×ˢ Ioo 0 R₂,
      ‖K (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2)‖ ∂volume.prod volume) ≤ B := by
    have hNorm (p : ℝ×ℝ) : ‖K (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2)‖=‖T e₁ e₂ p‖ :=
      (congrArg norm (hInverse e₁ e₂ p)).trans (by rw [norm_mul,hCN,one_mul])
    exact (integral_congr_ae (Filter.Eventually.of_forall hNorm)).trans_le (hPositive e₁ e₂).2
  exact four_finite_signed_quadrants_integrable_integral_norm_le hR₁ hR₂ K hI hB


def dysonNativeGraphResidueCoreKernel {n : ℕ} (x : Fin n → ℝ) (GA GB : VerticalGraph)
    (t a b cL : ℝ) (Sb Sa : ℝ → ℂ) (f₁ f₂ : Bool) : ℝ×ℝ → ℂ :=
  dysonPositiveRadialProductKernel Sb Sa f₁ f₂ (fun z₁ z₂ =>
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁*
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂)⁻¹*
      gaussianTwoPoleGraphIntegral GA (dysonStartingPolynomial x) t a z₁ z₂*
      gaussianTwoPoleResidueDifference GB (dysonStartingPolynomial x) t b cL z₁ z₂)

theorem dyson_halfPhase_window_native_graph_residue_core_integrable_bound {m : ℕ}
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
    let rb := dysonResidueRadialCutoff x u₂ v₂ P
    let ra := dysonResidueRadialCutoff x u₁ v₁ P
    let K := dysonNativeGraphResidueCoreKernel x D.graph GB t a b cL Sb Sa f₁ f₂
    IntegrableOn K (Icc (-rb) rb ×ˢ Icc (-ra) ra) (volume.prod volume) ∧
      (∫ p in Icc (-rb) rb ×ˢ Icc (-ra) ra,‖K p‖ ∂volume.prod volume) ≤
        200000000000000000000000*(Real.log P)^3 := by
  intro rb ra K
  let H₁ := ‖dysonSaddleHessian x u₁ v₁‖
  let H₂ := ‖dysonSaddleHessian x u₂ v₂‖
  let eps := (P^2)⁻¹
  let Q := 100*eps
  let B := 40000000000000000000000*(Real.log P)^3
  let F := fun z₁ z₂ : ℂ =>
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁*
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂)⁻¹*
      gaussianTwoPoleGraphIntegral D.graph (dysonStartingPolynomial x) t a z₁ z₂*
      gaussianTwoPoleResidueDifference GB (dysonStartingPolynomial x) t b cL z₁ z₂
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hra,hScalea⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  obtain ⟨hrb,hScaleb⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < ra at hra
  change 0 < rb at hrb
  change ‖dysonSaddleHessian x u₁ v₁‖*ra^2/2=eps at hScalea
  change ‖dysonSaddleHessian x u₂ v₂‖*rb^2/2=eps at hScaleb
  have heps : 0 < eps := by dsimp only [eps];positivity
  have hSub : Ioo (0:ℝ) eps ×ˢ Ioo (0:ℝ) eps ⊆ Ioo 0 Q ×ˢ Ioo 0 Q := by
    rintro p ⟨hp₁,hp₂⟩
    exact ⟨⟨hp₁.1,hp₁.2.trans_le (by dsimp only [Q];linarith only [heps])⟩,
      ⟨hp₂.1,hp₂.2.trans_le (by dsimp only [Q];linarith only [heps])⟩⟩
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

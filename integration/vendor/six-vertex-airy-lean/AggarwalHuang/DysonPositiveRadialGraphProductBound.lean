import AggarwalHuang.DysonGraphPhaseProductHalfPhaseWindow
import AggarwalHuang.DysonPositiveRadialProductTransfer

/-! # The actual normalized graph product on the positive radial ascent quadrant -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

def dysonGraphTwoPoleOuterKernel {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (G₁ G₂ : VerticalGraph) (z₁ z₂ : ℂ) : ℂ :=
  ((∫ y,G₁.velocity y*(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (G₁.path y)/
      ((G₁.path y-z₁)*(G₁.path y-z₂))))*
    (∫ y,G₂.velocity y*(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (G₂.path y)/
      ((G₂.path y-z₁)*(G₂.path y-z₂)))))/
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁*
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂)

theorem dysonAscentPhaseProductKernel_graph_eq {n : ℕ} (x : Fin n → ℝ) (t u₁ v₁ u₂ v₂ : ℝ)
    (G₁ G₂ : VerticalGraph) (Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (f₁ f₂ : Bool) (p : ℝ×ℝ) :
    dysonAscentPhaseProductKernel x t u₂ v₂ u₁ v₁ Z₁ Z₂ f₁ f₂
      (dysonGraphTwoPoleOuterKernel x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) G₁ G₂) p=
      dysonGraphPhaseOuterProduct x t u₁ v₁ u₂ v₂ G₁ G₂ Z₁ Z₂ f₁ f₂ p := by
  dsimp only [dysonAscentPhaseProductKernel,dysonGraphTwoPoleOuterKernel,
    dysonGraphPhaseOuterProduct,dysonAscentPhasePairFactor]
  ring

theorem exists_dyson_graphs_with_positive_radial_product_log_eight_bound
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u v u₁ v₁ u₂ v₂ a b A P : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (haAbs : |a| ≤ P) (hbAbs : |b| ≤ P)
    (hab : a ≤ b)
    (ha : |a-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hb : |b-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hShift : |b-a|=(10000*P^10)⁻¹)
    : ∃ D₁ : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁,
      ∃ D₂ : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂,
    ∀ (S₁ S₂ : ℝ → ℂ) (_hDiff₁ : Differentiable ℝ S₁) (_hDiff₂ : Differentiable ℝ S₂)
      (_hUpper₁ : ∀ r,0 < (S₁ r).im) (_hUpper₂ : ∀ r,0 < (S₂ r).im)
      (_hZero₁ : S₁ 0=stieltjesSpectralPoint u₂ v₂) (_hZero₂ : S₂ 0=stieltjesSpectralPoint u₁ v₁)
      (_hPhase₁ : ∀ r,finiteDysonPhase t b x (S₁ r)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
      (_hPhase₂ : ∀ r,finiteDysonPhase t a x (S₂ r)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ)) (f₁ f₂ : Bool),
    let K := dysonPositiveRadialProductKernel S₁ S₂ f₁ f₂ (dysonGraphTwoPoleOuterKernel x t a b D₁.graph D₂.graph)
    IntegrableOn K (Ioi 0 ×ˢ Ioi 0) (volume.prod volume) ∧
      (∫ p in Ioi 0 ×ˢ Ioi 0,‖K p‖ ∂volume.prod volume) ≤ 256000000000000000000000000000000000000*(Real.log P)^8 ∧
      ‖∫ p in Ioi 0 ×ˢ Ioi 0,K p ∂volume.prod volume‖ ≤ 256000000000000000000000000000000000000*(Real.log P)^8 := by
  obtain ⟨D₁,D₂,hUniform⟩ := exists_dyson_graphs_with_phase_product_log_eight_bound
    (x := x)    (ht := ht)    (hv := hv)    (hMass := hMass)
    (k := k)    (hHalf := hHalf)    (hv₁ := hv₁)    (hv₂ := hv₂)
    (hMass₁ := hMass₁)    (hMass₂ := hMass₂)    (hGraph₁ := hGraph₁)    (hGraph₂ := hGraph₂)
    (hP := hP)    (hN := hN)    (hT := hT)    (hInv := hInv)
    (hA := hA)    (hAP := hAP)    (hX := hX)    (haAbs := haAbs)
    (hbAbs := hbAbs)    (hab := hab)    (ha := ha)    (hb := hb)
    (hShift := hShift)
  refine ⟨D₁,D₂,?_⟩
  intro S₁ S₂ hDiff₁ hDiff₂ hUpper₁ hUpper₂ hZero₁ hZero₂ hPhase₁ hPhase₂ f₁ f₂
  let Z₁ := dysonRadialPhaseBranch S₁ hDiff₁.continuous ‖dysonSaddleHessian x u₂ v₂‖
  let Z₂ := dysonRadialPhaseBranch S₂ hDiff₂.continuous ‖dysonSaddleHessian x u₁ v₁‖
  have hPhase₁' : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ) := by simpa only [hGraph₂] using hPhase₁
  have hPhase₂' : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ) := by simpa only [hGraph₁] using hPhase₂
  have hZ₁ := dysonRadialPhaseBranch_properties x hv₂ S₁ hDiff₁.continuous hUpper₁ hPhase₁'
  have hZ₂ := dysonRadialPhaseBranch_properties x hv₁ S₂ hDiff₂.continuous hUpper₂ hPhase₂'
  have hZE₁ : Tendsto Z₁ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)) := by
    simpa only [hZero₁] using dysonRadialPhaseBranch_endpoint S₁ hDiff₁.continuous ‖dysonSaddleHessian x u₂ v₂‖
  have hZE₂ : Tendsto Z₂ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)) := by
    simpa only [hZero₂] using dysonRadialPhaseBranch_endpoint S₂ hDiff₂.continuous ‖dysonSaddleHessian x u₁ v₁‖
  have hRate := hUniform Z₁ Z₂ hZ₁.1 hZ₂.1
    (by simpa only [hGraph₂] using hZ₁.2) (by simpa only [hGraph₁] using hZ₂.2) hZE₁ hZE₂ f₁ f₂
  let F := dysonGraphTwoPoleOuterKernel x t a b D₁.graph D₂.graph
  let P₀ := dysonAscentPhaseProductKernel x t u₂ v₂ u₁ v₁ Z₁ Z₂ f₁ f₂ F
  have hEq (p : ℝ×ℝ) : P₀ p=dysonGraphPhaseOuterProduct x t u₁ v₁ u₂ v₂ D₁.graph D₂.graph Z₁ Z₂ f₁ f₂ p := by
    dsimp only [P₀,F]
    rw [←hGraph₁,←hGraph₂]
    exact dysonAscentPhaseProductKernel_graph_eq x t u₁ v₁ u₂ v₂ D₁.graph D₂.graph Z₁ Z₂ f₁ f₂ p
  have hPI : IntegrableOn P₀ (Ioi 0 ×ˢ Ioi 0) (volume.prod volume) := by
    have hFun := funext hEq
    rw [hFun]
    simpa only [IntegrableOn,Measure.prod_restrict] using hRate.1
  have hPB : (∫ p in Ioi 0 ×ˢ Ioi 0,‖P₀ p‖ ∂volume.prod volume) ≤ 256000000000000000000000000000000000000*(Real.log P)^8 := by
    simp_rw [hEq]
    simpa only [Measure.prod_restrict] using hRate.2.1
  have hTransfer := dyson_positive_radial_product_phase_transfer x ht hv₂ hv₁ hMass₂ hMass₁
    S₁ S₂ hDiff₁ hDiff₂ hUpper₁ hUpper₂ hPhase₁' hPhase₂' f₁ f₂ F hPI
  have hBound := hTransfer.2.2.trans_le hPB
  exact ⟨hTransfer.1,hBound,(norm_integral_le_integral_norm _).trans hBound⟩

end
end AggarwalHuang

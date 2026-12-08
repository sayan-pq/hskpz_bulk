import AggarwalHuang.DysonRadialLeftPrincipalCorrection
import AggarwalHuang.DysonOneSidedCoupledPrincipal

/-! # A genuine foreign radial arm and own radial core retain their coupled principal identity -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

def dysonCoupledGraphCrossKernel {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (G : VerticalGraph) (z v : ℂ) : ℂ :=
  dysonRationalGraphCrossKernel x t a G z v+dysonExponentialGraphCrossKernel x t a b G v z

theorem dysonCoupledGraphCrossKernel_eq_gaussian_dslope {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (a b : ℝ) (G : VerticalGraph)
    {z v : ℂ} (hz : ∀ i,z ≠ (x i:ℂ)) (hv : ∀ i,v ≠ (x i:ℂ)) (hzv : z ≠ v) :
    dysonCoupledGraphCrossKernel x t a b G z v=dysonCoupledGraphCrossPrincipal x t a b G z v :=
  dysonRational_add_exponential_eq_coupled_principal x ht a b G hz hv hzv

theorem dyson_radial_left_coupled_principal_integrable_eq_principal_correction {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ l₁ R₁ l₂ R₂ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hOrder : dysonGraphEdge t x u₁ v₁ < dysonGraphEdge t x u₂ v₂)
    (S₁ S₂ : ℝ → ℂ) (hDiff₁ : Differentiable ℝ S₁) (hDiff₂ : Differentiable ℝ S₂)
    (hVel₁ : Continuous (deriv S₁)) (hVel₂ : Continuous (deriv S₂))
    (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hlR₁ : l₁ ≤ R₁) (hlR₂ : l₂ ≤ R₂)
    (G : VerticalGraph) {L M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ L) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M)
    (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    (hSide₁ : ∀ p ∈ Icc l₁ R₁,(S₁ p).re < (G.path (S₁ p).im).re)
    (hSide₂ : ∀ p ∈ Icc l₂ R₂,(S₂ p).re < (G.path (S₂ p).im).re)
 :
    let U := c1DysonContourArc S₁ hDiff₁ hVel₁ l₁ R₁
    let V := c1DysonContourArc S₂ hDiff₂ hVel₂ l₂ R₂
    let A := dysonRadialAnnularPhaseArc x ht hv₁ hMass₁ S₁ hDiff₁ hUpper₁ hPhase₁ hl₁ hlR₁
    let B := dysonRadialAnnularPhaseArc x ht hv₂ hMass₂ S₂ hDiff₂ hUpper₂ hPhase₂ hl₂ hlR₂
    let E := dysonGraphEdge t x u₂ v₂
    let E' := dysonGraphEdge t x u₁ v₁
    let K := dysonCoupledGraphCrossKernel x t E E' G
    (∀ e f : Bool,Integrable (dysonNativeProductKernel
      (if e then U.conjugate else U) (if f then V.conjugate else V) K)
        ((volume.restrict (Ioc l₁ R₁)).prod (volume.restrict (Ioc l₂ R₂)))) ∧
    nativeFourReflectedDoubleIntegral U V K=
      nativeOriginalColoredPrincipalPair x t E E' G A B+
        nativeOriginalColoredBranchCorrectionPair x t E E' G A B := by
  intro U V A B E E' K
  let H₁ := ‖dysonSaddleHessian x u₁ v₁‖
  let H₂ := ‖dysonSaddleHessian x u₂ v₂‖
  let Z₁ := dysonRadialPhaseBranch S₁ hDiff₁.continuous H₁
  let Z₂ := dysonRadialPhaseBranch S₂ hDiff₂.continuous H₂
  have hH₁ : 0 < H₁ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hH₂ : 0 < H₂ := (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  have hZ₁ := dysonRadialPhaseBranch_properties x hv₁ S₁ hDiff₁.continuous hUpper₁ hPhase₁
  have hZ₂ := dysonRadialPhaseBranch_properties x hv₂ S₂ hDiff₂.continuous hUpper₂ hPhase₂
  have hLow₁ : 0 < H₁*l₁^2/2 := by positivity
  have hLow₂ : 0 < H₂*l₂^2/2 := by positivity
  have hOrd₁ : H₁*l₁^2/2 ≤ H₁*R₁^2/2 := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hl₁.le (hl₁.trans_le hlR₁).le).mpr hlR₁) hH₁.le) (by norm_num)
  have hOrd₂ : H₂*l₂^2/2 ≤ H₂*R₂^2/2 := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hl₂.le (hl₂.trans_le hlR₂).le).mpr hlR₂) hH₂.le) (by norm_num)
  have hLeft₁ (q : ℝ) (hq : q ∈ Icc (H₁*l₁^2/2) (H₁*R₁^2/2)) :
      (positiveCurveExtension Z₁ (stieltjesSpectralPoint u₁ v₁) q).re <
        (G.path (positiveCurveExtension Z₁ (stieltjesSpectralPoint u₁ v₁) q).im).re := by
    obtain ⟨p,hp,he⟩ := positiveCurveExtension_radialPhaseBranch_mem_image_Icc S₁ hDiff₁.continuous hH₁ hl₁ hlR₁ hq (stieltjesSpectralPoint u₁ v₁)
    exact he ▸ hSide₁ p hp
  have hLeft₂ (q : ℝ) (hq : q ∈ Icc (H₂*l₂^2/2) (H₂*R₂^2/2)) :
      (positiveCurveExtension Z₂ (stieltjesSpectralPoint u₂ v₂) q).re <
        (G.path (positiveCurveExtension Z₂ (stieltjesSpectralPoint u₂ v₂) q).im).re := by
    obtain ⟨p,hp,he⟩ := positiveCurveExtension_radialPhaseBranch_mem_image_Icc S₂ hDiff₂.continuous hH₂ hl₂ hlR₂ hq (stieltjesSpectralPoint u₂ v₂)
    exact he ▸ hSide₂ p hp
  obtain ⟨hR,hExp⟩ := dyson_distinct_ascent_colored_graph_cross_products_integrable x ht hv₁ hv₂
    hMass₁ hMass₂ hOrder Z₁ Z₂ hZ₁.1 hZ₂.1 hZ₁.2 hZ₂.2 hLow₁ hOrd₁ hLow₂ hOrd₂
    G hBound hVel hM hReflection hLeft₁ hLeft₂
  have hSource := dyson_distinct_ascent_left_principal_integrable_and_eq_correction x ht hv₁ hv₂
    hMass₁ hMass₂ hOrder Z₁ Z₂ hZ₁.1 hZ₂.1 hZ₁.2 hZ₂.2 hLow₁ hOrd₁ hLow₂ hOrd₂
    G hBound hVel hM hReflection hLeft₁ hLeft₂
  have hRaw := nativeFourReflectedDoubleIntegral_eq_original_colored_pair_of_ae x t E E' G A B
    hOrd₁ hOrd₂ K 1 hR hExp (fun e f => ae_of_all _ fun p => by simp only [K,dysonCoupledGraphCrossKernel,one_mul])
  have hPhase : (∀ e f : Bool,Integrable (dysonNativeProductKernel
      (if e then A.conjugate else A) (if f then B.conjugate else B) K)
      ((volume.restrict (Ioc (H₁*l₁^2/2) (H₁*R₁^2/2))).prod (volume.restrict (Ioc (H₂*l₂^2/2) (H₂*R₂^2/2))))) ∧
      nativeFourReflectedDoubleIntegral A B K=
        nativeOriginalColoredPrincipalPair x t E E' G A B+nativeOriginalColoredBranchCorrectionPair x t E E' G A B := by
    refine ⟨hRaw.1,?_⟩
    have hRawEq : nativeFourReflectedDoubleIntegral A B K=nativeOriginalColoredGraphCrossPair x t E E' G A B := by
      simpa only [one_mul] using hRaw.2
    exact hRawEq.trans hSource.2.2.2.2
  have hTransfer := dyson_annular_radial_native_four_phase_transfer x ht hv₁ hv₂ hMass₁ hMass₂ S₁ S₂ hDiff₁ hDiff₂
    hVel₁ hVel₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂ hl₁ hl₂ hlR₁ hlR₂ K hPhase.1
  exact ⟨fun e f => (hTransfer.1 e f).1,hTransfer.2.trans hPhase.2⟩

end
end AggarwalHuang

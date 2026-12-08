import AggarwalHuang.DysonAnnularRadialNativeFourTransfer

/-! # The original finite radial LEFT GR integral with its true principal and branch terms -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

theorem positiveCurveExtension_radialPhaseBranch_mem_image_Icc
    (S : ℝ → ℂ) (hS : Continuous S) {H l R q : ℝ}
    (hH : 0 < H) (hl : 0 < l) (hlR : l ≤ R) (hq : q ∈ Icc (H*l^2/2) (H*R^2/2)) (s : ℂ) :
    positiveCurveExtension (dysonRadialPhaseBranch S hS H) s q ∈ S '' Icc l R := by
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq.1
  let p := Real.sqrt (2*q/H)
  have hArg : 0 ≤ 2*q/H := by positivity
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hSq : p^2=2*q/H := Real.sq_sqrt hArg
  have hMul : H*p^2=2*q := by rw [hSq];field_simp
  have hLo : l^2 ≤ p^2 := by
    apply (mul_le_mul_iff_right₀ hH).mp
    nlinarith only [hq.1,hMul]
  have hHi : p^2 ≤ R^2 := by
    apply (mul_le_mul_iff_right₀ hH).mp
    nlinarith only [hq.2,hMul]
  refine ⟨p,⟨(sq_le_sq₀ hl.le hp).mp hLo,(sq_le_sq₀ hp (hl.trans_le hlR).le).mp hHi⟩,?_⟩
  rw [positiveCurveExtension_of_pos _ s hq0]
  rfl

theorem dyson_radial_left_graph_residue_integrable_eq_principal_correction {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ l₁ R₁ l₂ R₂ cL : ℝ}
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
    (GA GB : VerticalGraph) {L M : ℝ}
    (hBound : ∀ y,|(GA.path y).re| ≤ L) (hVel : AEStronglyMeasurable GA.velocity volume)
    (hM : ∀ y,‖GA.velocity y‖ ≤ M)
    (hReflectionA : ∀ y,GA.path (-y)=conj (GA.path y))
    (hReflectionB : ∀ y,GB.path (-y)=conj (GB.path y))
    (hSide₁ : ∀ p ∈ Icc l₁ R₁,(S₁ p).re < (GA.path (S₁ p).im).re ∧ (S₁ p).re < (GB.path (S₁ p).im).re)
    (hSide₂ : ∀ p ∈ Icc l₂ R₂,(S₂ p).re < (GA.path (S₂ p).im).re ∧ (S₂ p).re < (GB.path (S₂ p).im).re)
    (hLine₁ : ∀ p ∈ Icc l₁ R₁,cL < (S₁ p).re)
    (hLine₂ : ∀ p ∈ Icc l₂ R₂,cL < (S₂ p).re) :
    let U := c1DysonContourArc S₁ hDiff₁ hVel₁ l₁ R₁
    let V := c1DysonContourArc S₂ hDiff₂ hVel₂ l₂ R₂
    let A := dysonRadialAnnularPhaseArc x ht hv₁ hMass₁ S₁ hDiff₁ hUpper₁ hPhase₁ hl₁ hlR₁
    let B := dysonRadialAnnularPhaseArc x ht hv₂ hMass₂ S₂ hDiff₂ hUpper₂ hPhase₂ hl₂ hlR₂
    let E := dysonGraphEdge t x u₂ v₂
    let E' := dysonGraphEdge t x u₁ v₁
    let K := dysonCovarianceGraphResidueCrossOuterKernel x GA GB t E E' cL
    (∀ e f : Bool,Integrable (dysonNativeProductKernel
      (if e then U.conjugate else U) (if f then V.conjugate else V) K)
        ((volume.restrict (Ioc l₁ R₁)).prod (volume.restrict (Ioc l₂ R₂)))) ∧
    nativeFourReflectedDoubleIntegral U V K=
      -(2*Real.pi*I:ℂ)*(t:ℂ)^2*(nativeOriginalColoredPrincipalPair x t E E' GA A B+
        nativeOriginalColoredBranchCorrectionPair x t E E' GA A B) := by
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
  have hImg₁ {q : ℝ} (hq : q ∈ Icc (H₁*l₁^2/2) (H₁*R₁^2/2)) :=
    positiveCurveExtension_radialPhaseBranch_mem_image_Icc S₁ hDiff₁.continuous hH₁ hl₁ hlR₁ hq (stieltjesSpectralPoint u₁ v₁)
  have hImg₂ {q : ℝ} (hq : q ∈ Icc (H₂*l₂^2/2) (H₂*R₂^2/2)) :=
    positiveCurveExtension_radialPhaseBranch_mem_image_Icc S₂ hDiff₂.continuous hH₂ hl₂ hlR₂ hq (stieltjesSpectralPoint u₂ v₂)
  have hSideZ₁ (q : ℝ) (hq : q ∈ Icc (H₁*l₁^2/2) (H₁*R₁^2/2)) :
      (positiveCurveExtension Z₁ (stieltjesSpectralPoint u₁ v₁) q).re <
        (GA.path (positiveCurveExtension Z₁ (stieltjesSpectralPoint u₁ v₁) q).im).re ∧
      (positiveCurveExtension Z₁ (stieltjesSpectralPoint u₁ v₁) q).re <
        (GB.path (positiveCurveExtension Z₁ (stieltjesSpectralPoint u₁ v₁) q).im).re := by
    obtain ⟨p,hp,he⟩ := hImg₁ hq
    exact he ▸ hSide₁ p hp
  have hSideZ₂ (q : ℝ) (hq : q ∈ Icc (H₂*l₂^2/2) (H₂*R₂^2/2)) :
      (positiveCurveExtension Z₂ (stieltjesSpectralPoint u₂ v₂) q).re <
        (GA.path (positiveCurveExtension Z₂ (stieltjesSpectralPoint u₂ v₂) q).im).re ∧
      (positiveCurveExtension Z₂ (stieltjesSpectralPoint u₂ v₂) q).re <
        (GB.path (positiveCurveExtension Z₂ (stieltjesSpectralPoint u₂ v₂) q).im).re := by
    obtain ⟨p,hp,he⟩ := hImg₂ hq
    exact he ▸ hSide₂ p hp
  have hLineZ₁ (q : ℝ) (hq : q ∈ Icc (H₁*l₁^2/2) (H₁*R₁^2/2)) :
      cL < (positiveCurveExtension Z₁ (stieltjesSpectralPoint u₁ v₁) q).re := by
    obtain ⟨p,hp,he⟩ := hImg₁ hq
    exact he ▸ hLine₁ p hp
  have hLineZ₂ (q : ℝ) (hq : q ∈ Icc (H₂*l₂^2/2) (H₂*R₂^2/2)) :
      cL < (positiveCurveExtension Z₂ (stieltjesSpectralPoint u₂ v₂) q).re := by
    obtain ⟨p,hp,he⟩ := hImg₂ hq
    exact he ▸ hLine₂ p hp
  have hSource := dyson_distinct_ascent_left_graph_residue_integrable_eq_principal_correction x ht hv₁ hv₂
    hMass₁ hMass₂ hOrder Z₁ Z₂ hZ₁.1 hZ₂.1 hZ₁.2 hZ₂.2 hLow₁ hOrd₁ hLow₂ hOrd₂ GA hBound hVel hM hReflectionA
    (fun q hq => (hSideZ₁ q hq).1) (fun q hq => (hSideZ₂ q hq).1) GB hReflectionB cL
    (fun q hq => (hSideZ₁ q hq).2) (fun q hq => (hSideZ₂ q hq).2) hLineZ₁ hLineZ₂
  have hPhaseNative : (∀ e f : Bool,Integrable (dysonNativeProductKernel
      (if e then A.conjugate else A) (if f then B.conjugate else B) K)
      ((volume.restrict (Ioc (H₁*l₁^2/2) (H₁*R₁^2/2))).prod (volume.restrict (Ioc (H₂*l₂^2/2) (H₂*R₂^2/2))))) ∧
      nativeFourReflectedDoubleIntegral A B K= -(2*Real.pi*I:ℂ)*(t:ℂ)^2*
        (nativeOriginalColoredPrincipalPair x t E E' GA A B+nativeOriginalColoredBranchCorrectionPair x t E E' GA A B) := by
    exact hSource
  have hTransfer := dyson_annular_radial_native_four_phase_transfer x ht hv₁ hv₂ hMass₁ hMass₂ S₁ S₂ hDiff₁ hDiff₂
    hVel₁ hVel₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂ hl₁ hl₂ hlR₁ hlR₂ K hPhaseNative.1
  exact ⟨fun e f => (hTransfer.1 e f).1,hTransfer.2.trans hPhaseNative.2⟩

end
end AggarwalHuang

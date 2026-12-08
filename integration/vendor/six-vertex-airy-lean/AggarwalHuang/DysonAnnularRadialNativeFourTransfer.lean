import AggarwalHuang.DysonAnnularRadialProductTransfer
import AggarwalHuang.DysonFiniteCrossCoefficient

/-! # Actual finite radial annuli and their canonical native phase arcs -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

def dysonRadialAnnularPhaseArc {m : ℕ} (x : Fin (m+1) → ℝ) {t u v l R : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ)) (hl : 0 < l) (hlR : l ≤ R) :
    DysonContourArc (‖dysonSaddleHessian x u v‖*l^2/2) (‖dysonSaddleHessian x u v‖*R^2/2) := by
  let H := ‖dysonSaddleHessian x u v‖
  let Z := dysonRadialPhaseBranch S hDiff.continuous H
  have hH : 0 < H := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hZ := dysonRadialPhaseBranch_properties x hv S hDiff.continuous hUpper hPhase
  have hLow : 0 < H*l^2/2 := by positivity
  have hOrder : H*l^2/2 ≤ H*R^2/2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hl.le (hl.trans_le hlR).le).mpr hlR) hH.le) (by norm_num)
  exact dysonGlobalAscentArc x ht hv hMass Z hZ.1 hZ.2 hLow hOrder

@[simp] theorem dysonRadialAnnularPhaseArc_path {m : ℕ} (x : Fin (m+1) → ℝ) {t u v l R : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ)) (hl : 0 < l) (hlR : l ≤ R) :
    (dysonRadialAnnularPhaseArc x ht hv hMass S hDiff hUpper hPhase hl hlR).path=
      positiveCurveExtension (dysonRadialPhaseBranch S hDiff.continuous ‖dysonSaddleHessian x u v‖)
        (stieltjesSpectralPoint u v) := rfl

@[simp] theorem dysonRadialAnnularPhaseArc_velocity {m : ℕ} (x : Fin (m+1) → ℝ) {t u v l R : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ)) (hl : 0 < l) (hlR : l ≤ R) :
    (dysonRadialAnnularPhaseArc x ht hv hMass S hDiff hUpper hPhase hl hlR).velocity=
      fun q => (deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x)
        (positiveCurveExtension (dysonRadialPhaseBranch S hDiff.continuous ‖dysonSaddleHessian x u v‖)
          (stieltjesSpectralPoint u v) q))⁻¹ := by
  simp only [dysonRadialAnnularPhaseArc,dysonGlobalAscentArc,dysonGlobalSteepArc_velocity,Complex.ofReal_one,one_mul]

theorem dyson_annular_radial_native_four_phase_transfer {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ l₁ R₁ l₂ R₂ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (S₁ S₂ : ℝ → ℂ) (hDiff₁ : Differentiable ℝ S₁) (hDiff₂ : Differentiable ℝ S₂)
    (hVel₁ : Continuous (deriv S₁)) (hVel₂ : Continuous (deriv S₂))
    (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hlR₁ : l₁ ≤ R₁) (hlR₂ : l₂ ≤ R₂) (F : ℂ → ℂ → ℂ) :
    let H₁ := ‖dysonSaddleHessian x u₁ v₁‖
    let H₂ := ‖dysonSaddleHessian x u₂ v₂‖
    let U := c1DysonContourArc S₁ hDiff₁ hVel₁ l₁ R₁
    let V := c1DysonContourArc S₂ hDiff₂ hVel₂ l₂ R₂
    let A := dysonRadialAnnularPhaseArc x ht hv₁ hMass₁ S₁ hDiff₁ hUpper₁ hPhase₁ hl₁ hlR₁
    let B := dysonRadialAnnularPhaseArc x ht hv₂ hMass₂ S₂ hDiff₂ hUpper₂ hPhase₂ hl₂ hlR₂
    let μ := ((volume : Measure ℝ).restrict (Ioc l₁ R₁)).prod (volume.restrict (Ioc l₂ R₂))
    let ν := ((volume : Measure ℝ).restrict (Ioc (H₁*l₁^2/2) (H₁*R₁^2/2))).prod
      (volume.restrict (Ioc (H₂*l₂^2/2) (H₂*R₂^2/2)))
    (∀ e f : Bool,Integrable (dysonNativeProductKernel (if e then A.conjugate else A) (if f then B.conjugate else B) F) ν) →
    (∀ e f : Bool,
      Integrable (dysonNativeProductKernel (if e then U.conjugate else U) (if f then V.conjugate else V) F) μ ∧
      (if e then U.conjugate else U).integral (fun z => (if f then V.conjugate else V).integral (F z))=
        (if e then A.conjugate else A).integral (fun z => (if f then B.conjugate else B).integral (F z)) ∧
      (∫ p,‖dysonNativeProductKernel (if e then U.conjugate else U) (if f then V.conjugate else V) F p‖ ∂μ)=
        (∫ p,‖dysonNativeProductKernel (if e then A.conjugate else A) (if f then B.conjugate else B) F p‖ ∂ν)) ∧
    nativeFourReflectedDoubleIntegral U V F=nativeFourReflectedDoubleIntegral A B F := by
  intro H₁ H₂ U V A B μ ν hI
  let Z₁ := dysonRadialPhaseBranch S₁ hDiff₁.continuous H₁
  let Z₂ := dysonRadialPhaseBranch S₂ hDiff₂.continuous H₂
  have hH₁ : 0 < H₁ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hH₂ : 0 < H₂ := (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  have hOrder₁ : H₁*l₁^2/2 ≤ H₁*R₁^2/2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hl₁.le (hl₁.trans_le hlR₁).le).mpr hlR₁) hH₁.le) (by norm_num)
  have hOrder₂ : H₂*l₂^2/2 ≤ H₂*R₂^2/2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hl₂.le (hl₂.trans_le hlR₂).le).mpr hlR₂) hH₂.le) (by norm_num)
  have hμ : μ=(volume.prod volume).restrict (Ioo l₁ R₁ ×ˢ Ioo l₂ R₂) := by
    dsimp only [μ]
    rw [←restrict_Ioo_eq_restrict_Ioc,←restrict_Ioo_eq_restrict_Ioc,Measure.prod_restrict]
  have hν : ν=(volume.prod volume).restrict
      (Ioo (H₁*l₁^2/2) (H₁*R₁^2/2) ×ˢ Ioo (H₂*l₂^2/2) (H₂*R₂^2/2)) := by
    dsimp only [ν]
    rw [←restrict_Ioo_eq_restrict_Ioc,←restrict_Ioo_eq_restrict_Ioc,Measure.prod_restrict]
  have hEach (e f : Bool) :
      Integrable (dysonNativeProductKernel (if e then U.conjugate else U) (if f then V.conjugate else V) F) μ ∧
      (if e then U.conjugate else U).integral (fun z => (if f then V.conjugate else V).integral (F z))=
        (if e then A.conjugate else A).integral (fun z => (if f then B.conjugate else B).integral (F z)) ∧
      (∫ p,‖dysonNativeProductKernel (if e then U.conjugate else U) (if f then V.conjugate else V) F p‖ ∂μ)=
        (∫ p,‖dysonNativeProductKernel (if e then A.conjugate else A) (if f then B.conjugate else B) F p‖ ∂ν) := by
    have hPhaseEq : dysonNativeProductKernel (if e then A.conjugate else A) (if f then B.conjugate else B) F=
        dysonAscentPhaseProductKernel x t u₁ v₁ u₂ v₂ Z₁ Z₂ e f F := by
      funext p
      cases e <;> cases f <;>
        simp only [A,B,dysonNativeProductKernel,DysonContourArc.conjugate,
          dysonRadialAnnularPhaseArc_path,dysonRadialAnnularPhaseArc_velocity,
          dysonAscentPhaseProductKernel,dysonConjugateIf,Bool.false_eq_true,if_false,if_true,Z₁,Z₂,H₁,H₂]
    have hRadialEq : dysonNativeProductKernel (if e then U.conjugate else U) (if f then V.conjugate else V) F=
        dysonPositiveRadialProductKernel S₁ S₂ e f F := by cases e <;> cases f <;> rfl
    have hPI : IntegrableOn (dysonAscentPhaseProductKernel x t u₁ v₁ u₂ v₂ Z₁ Z₂ e f F)
        (Ioo (H₁*l₁^2/2) (H₁*R₁^2/2) ×ˢ Ioo (H₂*l₂^2/2) (H₂*R₂^2/2)) (volume.prod volume) := by
      rw [←hPhaseEq]
      change Integrable _ _
      rw [←hν]
      exact hI e f
    obtain ⟨hRI,hIntegral,hNorm⟩ := dyson_positive_annular_radial_product_phase_transfer x ht hv₁ hv₂ hMass₁ hMass₂
      S₁ S₂ hDiff₁ hDiff₂ hUpper₁ hUpper₂ hPhase₁ hPhase₂ e f F hl₁ hl₂ hlR₁ hlR₂ hPI
    have hNativeI : Integrable (dysonNativeProductKernel (if e then U.conjugate else U) (if f then V.conjugate else V) F) μ := by
      rw [hμ,hRadialEq]
      exact hRI
    refine ⟨hNativeI,?_,?_⟩
    · rw [(if e then U.conjugate else U).double_integral_eq_product (if f then V.conjugate else V) hlR₁ hlR₂ F hNativeI,
        (if e then A.conjugate else A).double_integral_eq_product (if f then B.conjugate else B) hOrder₁ hOrder₂ F (hI e f)]
      change (∫ p,dysonNativeProductKernel (if e then U.conjugate else U) (if f then V.conjugate else V) F p ∂μ)=
        (∫ p,dysonNativeProductKernel (if e then A.conjugate else A) (if f then B.conjugate else B) F p ∂ν)
      rw [hμ,hν,hRadialEq,hPhaseEq]
      exact hIntegral
    · rw [hμ,hν,hRadialEq,hPhaseEq]
      exact hNorm
  refine ⟨hEach,?_⟩
  have h00 := (hEach false false).2.1
  have h01 := (hEach false true).2.1
  have h10 := (hEach true false).2.1
  have h11 := (hEach true true).2.1
  simp only [Bool.false_eq_true,if_false,if_true] at h00 h01 h10 h11
  unfold nativeFourReflectedDoubleIntegral
  rw [h00,h01,h10,h11]

end
end AggarwalHuang

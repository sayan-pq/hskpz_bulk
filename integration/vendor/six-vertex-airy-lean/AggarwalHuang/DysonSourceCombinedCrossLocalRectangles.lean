import AggarwalHuang.DysonSourceCombinedCrossEnlargedCoreBound

/-! # Source bounds on every actual native local rectangle, including one-sided annuli -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2800000

theorem dyson_halfPhase_window_combined_cross_local_subrectangle_integrable_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v u₁ v₁ u₂ v₂ a b A P cR cL : ℝ}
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
    (hShift : |b-a|=(10000*P^10)⁻¹)
    (DA : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (DB : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (Sb Sa : ℝ → ℂ) (hDiffb : Differentiable ℝ Sb) (hDiffa : Differentiable ℝ Sa)
    (hVelb : Continuous (deriv Sb)) (hVela : Continuous (deriv Sa))
    (hUpperb : ∀ r,0 < (Sb r).im) (hUppera : ∀ r,0 < (Sa r).im)
    (hPhaseb : ∀ r,finiteDysonPhase t b x (Sb r)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+
      ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (hPhasea : ∀ r,finiteDysonPhase t a x (Sa r)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+
      ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (haCap : |a| ≤ P) (hbCap : |b| ≤ P) (hRight : 3*P < cR) (hLeft : cL < -(3*P))
    (l₁ r₁ l₂ r₂ : ℝ) (hOrder₁ : l₁ ≤ r₁) (hOrder₂ : l₂ ≤ r₂)
    (hSub₁ : Ioc l₁ r₁ ⊆ Ioc (-(10*dysonResidueRadialCutoff x u₂ v₂ P)) (10*dysonResidueRadialCutoff x u₂ v₂ P))
    (hSub₂ : Ioc l₂ r₂ ⊆ Ioc (-(10*dysonResidueRadialCutoff x u₁ v₁ P)) (10*dysonResidueRadialCutoff x u₁ v₁ P)) :
    let U := c1DysonContourArc Sb hDiffb hVelb l₁ r₁
    let V := c1DysonContourArc Sa hDiffa hVela l₂ r₂
    let F := dysonCovarianceCombinedCrossOuterKernel x DA.graph DB.graph t a b cR cL
    let μ := ((volume : Measure ℝ).restrict (Ioc l₁ r₁)).prod (volume.restrict (Ioc l₂ r₂))
    (∀ e f : Bool,
      Integrable (dysonNativeProductKernel (if e then U.conjugate else U) (if f then V.conjugate else V) F) μ ∧
      (∫ p,‖dysonCovarianceOuterPrefactor t*dysonNativeProductKernel
        (if e then U.conjugate else U) (if f then V.conjugate else V) F p‖ ∂μ) ≤
          400000000000000000000000*(Real.log P)^3) ∧
    ‖dysonCovarianceOuterPrefactor t*nativeFourReflectedDoubleIntegral U V F‖ ≤
      2000000000000000000000000*(Real.log P)^3 := by
  intro U V F μ
  let rb := 10*dysonResidueRadialCutoff x u₂ v₂ P
  let ra := 10*dysonResidueRadialCutoff x u₁ v₁ P
  let U₀ := c1DysonContourArc Sb hDiffb hVelb (-rb) rb
  let V₀ := c1DysonContourArc Sa hDiffa hVela (-ra) ra
  have hFull := dyson_halfPhase_window_combined_cross_enlarged_core_integrable_bound
    x ht hv hMass k hHalf hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv hA hAP hX
    ha hb hShift DA DB Sb Sa hDiffb hDiffa hVelb hVela hUpperb hUppera hPhaseb hPhasea
    haCap hbCap hRight hLeft
  have hSub : Ioc l₁ r₁ ×ˢ Ioc l₂ r₂ ⊆ Ioc (-rb) rb ×ˢ Ioc (-ra) ra :=
    Set.prod_mono hSub₁ hSub₂
  have hEach (e f : Bool) :
      Integrable (dysonNativeProductKernel (if e then U.conjugate else U) (if f then V.conjugate else V) F) μ ∧
      (∫ p,‖dysonCovarianceOuterPrefactor t*dysonNativeProductKernel
        (if e then U.conjugate else U) (if f then V.conjugate else V) F p‖ ∂μ) ≤
          400000000000000000000000*(Real.log P)^3 := by
    let K := dysonNativeProductKernel (if e then U₀.conjugate else U₀) (if f then V₀.conjugate else V₀) F
    have hKI : IntegrableOn K (Ioc (-rb) rb ×ˢ Ioc (-ra) ra) (volume.prod volume) := by
      simpa only [K,U₀,V₀,rb,ra,IntegrableOn,Measure.prod_restrict,F] using (hFull.1 e f).1
    have hKB : (∫ p in Ioc (-rb) rb ×ˢ Ioc (-ra) ra,‖dysonCovarianceOuterPrefactor t*K p‖
        ∂volume.prod volume) ≤ 400000000000000000000000*(Real.log P)^3 := by
      simpa only [K,U₀,V₀,rb,ra,Measure.prod_restrict,F] using (hFull.1 e f).2
    have hSmallI := hKI.mono_set hSub
    have hSmallB := (setIntegral_mono_set (hKI.const_mul (dysonCovarianceOuterPrefactor t)).norm
      (ae_of_all _ fun p => norm_nonneg (dysonCovarianceOuterPrefactor t*K p)) hSub.eventuallyLE).trans hKB
    have hEq : dysonNativeProductKernel (if e then U.conjugate else U) (if f then V.conjugate else V) F=K := by
      cases e <;> cases f <;> rfl
    rw [hEq]
    exact ⟨by simpa only [μ,IntegrableOn,Measure.prod_restrict] using hSmallI,
      by simpa only [μ,Measure.prod_restrict] using hSmallB⟩
  refine ⟨hEach,?_⟩
  have hFour := U.norm_scaled_four_reflected_double_integral_le V hOrder₁ hOrder₂ F
    (dysonCovarianceOuterPrefactor t) (fun e f => (hEach e f).1) (fun e f => (hEach e f).2)
  have hNonneg : 0 ≤ (Real.log P)^3 := pow_nonneg (Real.log_nonneg (by linarith only [hP])) _
  exact hFour.trans (by nlinarith only [hNonneg])


def dysonLocalCrossLeftEndpoint (r : ℝ) (near left : Bool) : ℝ :=
  if near then (if left then -(10*r) else r) else -r

def dysonLocalCrossRightEndpoint (r : ℝ) (near left : Bool) : ℝ :=
  if near then (if left then -r else 10*r) else r

theorem dysonLocalCrossEndpoints_order_subset {r : ℝ} (hr : 0 ≤ r) (near left : Bool) :
    dysonLocalCrossLeftEndpoint r near left ≤ dysonLocalCrossRightEndpoint r near left ∧
      Ioc (dysonLocalCrossLeftEndpoint r near left) (dysonLocalCrossRightEndpoint r near left) ⊆
        Ioc (-(10*r)) (10*r) := by
  cases near <;> cases left <;>
    simp only [dysonLocalCrossLeftEndpoint,dysonLocalCrossRightEndpoint,Bool.false_eq_true,↓reduceIte] <;>
    constructor
  all_goals first
    | linarith only [hr]
    | (intro q hq;exact ⟨by linarith only [hq.1,hr],by linarith only [hq.2,hr]⟩)

theorem dyson_halfPhase_window_combined_cross_near_one_sided_integrable_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v u₁ v₁ u₂ v₂ a b A P cR cL : ℝ}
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
    (hShift : |b-a|=(10000*P^10)⁻¹)
    (DA : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (DB : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (Sb Sa : ℝ → ℂ) (hDiffb : Differentiable ℝ Sb) (hDiffa : Differentiable ℝ Sa)
    (hVelb : Continuous (deriv Sb)) (hVela : Continuous (deriv Sa))
    (hUpperb : ∀ r,0 < (Sb r).im) (hUppera : ∀ r,0 < (Sa r).im)
    (hPhaseb : ∀ r,finiteDysonPhase t b x (Sb r)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+
      ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (hPhasea : ∀ r,finiteDysonPhase t a x (Sa r)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+
      ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (haCap : |a| ≤ P) (hbCap : |b| ≤ P) (hRight : 3*P < cR) (hLeft : cL < -(3*P))
    (first left : Bool) :
    let rb := dysonResidueRadialCutoff x u₂ v₂ P
    let ra := dysonResidueRadialCutoff x u₁ v₁ P
    let l₁ := dysonLocalCrossLeftEndpoint rb first left
    let r₁ := dysonLocalCrossRightEndpoint rb first left
    let l₂ := dysonLocalCrossLeftEndpoint ra (!first) left
    let r₂ := dysonLocalCrossRightEndpoint ra (!first) left
    let U := c1DysonContourArc Sb hDiffb hVelb l₁ r₁
    let V := c1DysonContourArc Sa hDiffa hVela l₂ r₂
    let F := dysonCovarianceCombinedCrossOuterKernel x DA.graph DB.graph t a b cR cL
    let μ := ((volume : Measure ℝ).restrict (Ioc l₁ r₁)).prod (volume.restrict (Ioc l₂ r₂))
    (∀ e f : Bool,
      Integrable (dysonNativeProductKernel (if e then U.conjugate else U) (if f then V.conjugate else V) F) μ ∧
      (∫ p,‖dysonCovarianceOuterPrefactor t*dysonNativeProductKernel
        (if e then U.conjugate else U) (if f then V.conjugate else V) F p‖ ∂μ) ≤
          400000000000000000000000*(Real.log P)^3) ∧
    ‖dysonCovarianceOuterPrefactor t*nativeFourReflectedDoubleIntegral U V F‖ ≤
      2000000000000000000000000*(Real.log P)^3 := by
  intro rb ra l₁ r₁ l₂ r₂ U V F μ
  have hP0 : 0 < P := by linarith only [hP]
  have hrb := (dysonResidueRadialCutoff_properties x u₂ hv₂ hP0).1
  have hra := (dysonResidueRadialCutoff_properties x u₁ hv₁ hP0).1
  have hB := dysonLocalCrossEndpoints_order_subset hrb.le first left
  have hLocalA := dysonLocalCrossEndpoints_order_subset hra.le (!first) left
  exact dyson_halfPhase_window_combined_cross_local_subrectangle_integrable_bound x ht hv hMass k hHalf
    hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv hA hAP hX ha hb hShift DA DB
    Sb Sa hDiffb hDiffa hVelb hVela hUpperb hUppera hPhaseb hPhasea haCap hbCap hRight hLeft
    l₁ r₁ l₂ r₂ hB.1 hLocalA.1 hB.2 hLocalA.2

end
end AggarwalHuang

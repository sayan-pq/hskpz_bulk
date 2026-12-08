import AggarwalHuang.DysonNativeExponentialFarGraphDiscrepancy
import AggarwalHuang.DysonGraphResidueOuterPhaseFubini
import AggarwalHuang.DysonRadialCoreGraphAvoidance

/-! # The original exponential cut error with native outer parameters and phase inner parameter -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

/-- The descent inverse derivative is positive here; its orientation is
retained explicitly by the four-sheet transfer coefficients. -/
def dysonNativeExponentialCutPhaseKernel {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (Sa Sb : ℝ → ℂ) (W : C(Ioi (0:ℝ),ℂ)) (sA : ℂ) (τ : ℝ → ℂ)
    (e f g : Bool) (p : ℝ×(ℝ×ℝ)) : ℂ :=
  let w := dysonConjugateIf e (positiveCurveExtension W sA p.2.1)
  let c := dysonConjugateIf g (Sa p.1)
  let z := dysonConjugateIf f (Sb p.2.2)
  let dw := dysonConjugateIf e ((deriv (finiteDysonPhase t a x)
    (positiveCurveExtension W sA p.2.1))⁻¹)
  let dc := dysonConjugateIf g (deriv Sa p.1)
  let dz := dysonConjugateIf f (deriv Sb p.2.2)
  τ p.1*(dc*dw*dz*(Complex.exp (-((((a-b)/t)*(a+b)/2:ℝ):ℂ))*
    Complex.exp ((((a-b)/t:ℝ):ℂ)*c)*
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a w/
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z)/
          ((w-c)*(w-z)*(c-z)))


theorem native_exponential_graph_phase_factor {m : ℕ} (x : Fin (m+1) → ℝ)
    (t u v b : ℝ) (S Sb : ℝ → ℂ) (W : C(Ioi (0:ℝ),ℂ))
    (τ : ℝ → ℂ) (e f g : Bool) (s q r : ℝ) :
    dysonNativeExponentialCutPhaseKernel x t (dysonGraphEdge t x u v) b S Sb W
      (stieltjesSpectralPoint u v) τ e f g (s,(q,r)) =
    -(τ s*dysonConjugateIf g (deriv S s)*
      dysonConjugateIf f (deriv Sb r)*
      (Complex.exp (-(((((dysonGraphEdge t x u v)-b)/t)*((dysonGraphEdge t x u v)+b)/2:ℝ):ℂ)))*
      Complex.exp (((((dysonGraphEdge t x u v)-b)/t:ℝ):ℂ)*dysonConjugateIf g (S s))/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
        (dysonConjugateIf f (Sb r))/
      (dysonConjugateIf g (S s)-dysonConjugateIf f (Sb r)))*
      dysonSignedDescentTwoPolePhaseIntegrand x t u v W (S s)
        (Sb r) e g f q := by
  rw [dysonSignedDescentTwoPolePhaseIntegrand_eq]
  have hNeg (z : ℂ) : dysonConjugateIf e (-z)= -dysonConjugateIf e z := by
    cases e <;> simp [dysonConjugateIf]
  simp only [hNeg,dysonNativeExponentialCutPhaseKernel,div_eq_mul_inv,mul_inv_rev]
  ring

theorem DysonDescentGraphPhaseData.native_exponential_graph_transfer_of_ae_avoidance
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v b : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass)
    (S Sb : ℝ → ℂ) (τ : ℝ → ℂ)
    (J U : Set ℝ) (B : ℝ) (f g : Bool)
    (hAvoid : ∀ᵐ p ∂((volume : Measure ℝ).restrict J).prod
        ((volume : Measure ℝ).restrict U),
      (D.graph.path (dysonConjugateIf g (S p.1)).im).re ≠ (dysonConjugateIf g (S p.1)).re ∧
      (D.graph.path (dysonConjugateIf f (Sb p.2)).im).re ≠
        (dysonConjugateIf f (Sb p.2)).re ∧
      dysonConjugateIf g (S p.1) ≠ dysonConjugateIf f (Sb p.2))
    (hI : ∀ l e : Bool,Integrable
      (fun p : ℝ×(ℝ×ℝ) => dysonNativeExponentialCutPhaseKernel x t
        (dysonGraphEdge t x u v) b S Sb (D.sheet l) (stieltjesSpectralPoint u v) τ e f g p)
      (((volume : Measure ℝ).restrict J).prod
        (((volume : Measure ℝ).restrict (Ioi 0)).prod ((volume : Measure ℝ).restrict U))))
    (hB : ∀ l e : Bool,(∫ p,‖dysonNativeExponentialCutPhaseKernel x t
        (dysonGraphEdge t x u v) b S Sb (D.sheet l) (stieltjesSpectralPoint u v) τ e f g p‖
      ∂(((volume : Measure ℝ).restrict J).prod
        (((volume : Measure ℝ).restrict (Ioi 0)).prod ((volume : Measure ℝ).restrict U)))) ≤ B) :
    let ν := ((volume : Measure ℝ).restrict J).prod ((volume : Measure ℝ).restrict U)
    let μ := ((volume : Measure ℝ).restrict J).prod
      (((volume : Measure ℝ).restrict (Ioi 0)).prod ((volume : Measure ℝ).restrict U))
    let F := dysonNativeExponentialCoreFarGraphKernel x D.graph t (dysonGraphEdge t x u v) b S Sb τ f g
    Integrable F ν ∧ (∫ p,‖F p‖ ∂ν) ≤ 4*B ∧
      (∫ p,F p ∂ν)=∑ i : Bool×Bool,-dysonDescentPhaseSheetCoefficient i*
        (∫ p,dysonNativeExponentialCutPhaseKernel x t (dysonGraphEdge t x u v) b S Sb
          (D.sheet i.1) (stieltjesSpectralPoint u v) τ i.2 f g p ∂μ) := by
  intro ν μ F
  let α := (volume : Measure ℝ).restrict J
  let β := (volume : Measure ℝ).restrict (Ioi 0)
  let γ := (volume : Measure ℝ).restrict U
  let K := fun (i : Bool×Bool) (p : ℝ×(ℝ×ℝ)) =>
    dysonNativeExponentialCutPhaseKernel x t (dysonGraphEdge t x u v) b S Sb (D.sheet i.1)
      (stieltjesSpectralPoint u v) τ i.2 f g (p.2.1,(p.1,p.2.2))
  let c := fun i : Bool×Bool => -dysonDescentPhaseSheetCoefficient i
  let C := fun p : ℝ×ℝ => τ p.1*dysonConjugateIf g (deriv S p.1)*
    dysonConjugateIf f (deriv Sb p.2)*
    Complex.exp (-(((((dysonGraphEdge t x u v)-b)/t)*((dysonGraphEdge t x u v)+b)/2:ℝ):ℂ))*
    Complex.exp (((((dysonGraphEdge t x u v)-b)/t:ℝ):ℂ)*dysonConjugateIf g (S p.1))/
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
      (dysonConjugateIf f (Sb p.2))/
    (dysonConjugateIf g (S p.1)-dysonConjugateIf f (Sb p.2))
  have hMP := measurePreserving_swapFirstTwoRealCoordinates β α γ
  have hKi (i : Bool×Bool) : Integrable (K i) (β.prod ν) := by
    exact hMP.integrable_comp_of_integrable (hI i.1 i.2)
  have hKiB (i : Bool×Bool) : (∫ p,‖K i p‖ ∂β.prod ν) ≤ B := by
    have hInt := hMP.integral_comp' (fun p : ℝ×(ℝ×ℝ) =>
      ‖dysonNativeExponentialCutPhaseKernel x t (dysonGraphEdge t x u v) b S Sb
        (D.sheet i.1) (stieltjesSpectralPoint u v) τ i.2 f g p‖)
    exact hInt.le.trans (hB i.1 i.2)
  have hc (i : Bool×Bool) : ‖c i‖=1 := by
    exact (norm_neg _).trans (dysonDescentPhaseSheetCoefficient_norm i)
  have hFactor (i : Bool×Bool) (q : ℝ) (p : ℝ×ℝ) : K i (q,p)=
      -(C p)*dysonSignedDescentTwoPolePhaseIntegrand x t u v (D.sheet i.1)
        (S p.1) (Sb p.2) i.2 g f q :=
    native_exponential_graph_phase_factor x t u v b S Sb (D.sheet i.1) τ i.2 f g p.1 q p.2
  have hEq : F =ᵐ[ν] (fun p => ∑ i : Bool×Bool,c i*(∫ q,K i (q,p) ∂β)) := by
    filter_upwards [hAvoid] with p hp
    have hExp := D.twoPole_phase_expansion (S p.1) (Sb p.2)
      g f hp.1 hp.2.1 hp.2.2
    change gaussianTwoPoleGraphIntegral D.graph (dysonStartingPolynomial x) t
      (dysonGraphEdge t x u v) (dysonConjugateIf g (S p.1))
        (dysonConjugateIf f (Sb p.2))=_ at hExp
    have hOuter : F p=C p*gaussianTwoPoleGraphIntegral D.graph (dysonStartingPolynomial x) t
        (dysonGraphEdge t x u v) (dysonConjugateIf g (S p.1))
          (dysonConjugateIf f (Sb p.2)) := by
      dsimp only [F,C,dysonNativeExponentialCoreFarGraphKernel,dysonExponentialGraphCrossKernel]
      simp only [div_eq_mul_inv]
      ring
    rw [hOuter,hExp]
    dsimp only [dysonExpandedDescentTwoPolePhaseIntegral]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [hFactor]
    simp only [integral_const_mul]
    change C p*(dysonDescentPhaseSheetCoefficient i*
      (∫ q,dysonSignedDescentTwoPolePhaseIntegrand x t u v (D.sheet i.1)
        (S p.1) (Sb p.2) i.2 g f q ∂β))=
      -dysonDescentPhaseSheetCoefficient i*((-(C p))*_)
    ring
  obtain ⟨hSumI,hSumB⟩ := finite_inner_phase_integrable_integral_norm_le β ν K c hc hKi
  have hFI : Integrable F ν := hSumI.congr hEq.symm
  refine ⟨hFI,?_,?_⟩
  · calc
      _ = ∫ p,‖∑ i : Bool×Bool,c i*(∫ q,K i (q,p) ∂β)‖ ∂ν :=
        integral_congr_ae (hEq.mono fun _ h => congrArg norm h)
      _ ≤ ∑ i : Bool×Bool,∫ p,‖K i p‖ ∂β.prod ν := hSumB
      _ ≤ ∑ _i : Bool×Bool,B := Finset.sum_le_sum (fun i _ => hKiB i)
      _ = 4*B := by simp
  · rw [integral_congr_ae hEq]
    rw [integral_finsetSum _ (fun i _ => (hKi i).integral_prod_right.const_mul (c i))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul,←integral_prod_symm _ (hKi i)]
    have hSwap := hMP.integral_comp' (fun p : ℝ×(ℝ×ℝ) =>
      dysonNativeExponentialCutPhaseKernel x t (dysonGraphEdge t x u v) b S Sb
        (D.sheet i.1) (stieltjesSpectralPoint u v) τ i.2 f g p)
    exact congrArg (fun z : ℂ => c i * z) hSwap

theorem DysonDescentGraphPhaseData.ae_native_exponential_graph_avoidance
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁) (hv₂ : 0 < v₂)
    (hObs : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (Sa Sb : ℝ → ℂ) (hCa : Continuous Sa) (hCb : Continuous Sb)
    (hUa : ∀ s,0 < (Sa s).im) (hUb : ∀ s,0 < (Sb s).im)
    (hPa : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Sa s)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*s^2/2:ℝ):ℂ))
    (hPb : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Sb s)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*s^2/2:ℝ):ℂ))
    (J U : Set ℝ) (f g : Bool) :
    ∀ᵐ p ∂((volume : Measure ℝ).restrict J).prod ((volume : Measure ℝ).restrict U),
      (D.graph.path (dysonConjugateIf g (Sa p.1)).im).re ≠ (dysonConjugateIf g (Sa p.1)).re ∧
      (D.graph.path (dysonConjugateIf f (Sb p.2)).im).re ≠ (dysonConjugateIf f (Sb p.2)).re ∧
      dysonConjugateIf g (Sa p.1) ≠ dysonConjugateIf f (Sb p.2) := by
  have hA := ae_restrict_of_ae (s:=J)
    (D.ae_radial_self_graph_avoidance_of_positive_phase Sa hUa hPa g)
  have hB := ae_restrict_of_ae (s:=U) (D.ae_radial_mixed_graph_avoidance hv₂ hObs Sb hUb hPb f)
  have hκ : ‖dysonSaddleHessian x u₂ v₂‖/2 ≠ 0 := ne_of_gt
    (div_pos ((dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)) (by norm_num))
  have hFib (z : ℂ) : Set.Finite {r : ℝ | Sb r=z} :=
    finite_fibers_of_quadratic_complex_phase Sb (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x)
      (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)) hκ
      (fun r => by simpa only [div_mul_eq_mul_div] using hPb r) z
  let E := {p : ℝ×ℝ | dysonConjugateIf g (Sa p.1)=dysonConjugateIf f (Sb p.2)}
  have hEM : MeasurableSet E := measurableSet_eq_fun
    ((continuous_dysonConjugateIf g).measurable.comp (hCa.measurable.comp measurable_fst))
    ((continuous_dysonConjugateIf f).measurable.comp (hCb.measurable.comp measurable_snd))
  have hNull : ((volume : Measure ℝ).prod volume) E=0 := by
    apply (Measure.measure_prod_null hEM).mpr
    apply ae_of_all
    intro s
    have hSub : (Prod.mk s) ⁻¹' E ⊆ {r : ℝ | Sb r=dysonConjugateIf f (dysonConjugateIf g (Sa s))} := by
      intro r hr
      change dysonConjugateIf g (Sa s)=dysonConjugateIf f (Sb r) at hr
      cases f
      · exact hr.symm
      · have h := congrArg star hr
        simpa [dysonConjugateIf] using h.symm
    exact measure_mono_null hSub ((hFib _).countable.measure_zero volume)
  have hPair : ∀ᵐ p ∂((volume : Measure ℝ).restrict J).prod ((volume : Measure ℝ).restrict U),
      dysonConjugateIf g (Sa p.1) ≠ dysonConjugateIf f (Sb p.2) := by
    rw [Measure.prod_restrict]
    exact ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hNull)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hA,
    Measure.quasiMeasurePreserving_snd.ae hB,hPair] with p hAp hBp hPairp
  exact ⟨hAp,hBp,hPairp⟩

end
end AggarwalHuang

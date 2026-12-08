import AggarwalHuang.DysonSourceLocalTinyFarExponentialIntegral
import AggarwalHuang.DysonGraphResidueOuterPhaseFubini
import AggarwalHuang.DysonNativeCoreFarGraphAvoidance

/-!
# The masked exponential cut error on the actual whole descent graph

This identity keeps the original Gaussian colors and all actual outer
velocities.  Its four descent sheets have coefficient minus the usual
height-sheet coefficient, because the phase kernel uses the positive
inverse phase derivative.  Genuine sheet integrability is the explicit
input of the transfer; no covariance estimate is asserted here.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

def dysonExponentialCoreFarGraphKernel {n : ℕ} (x : Fin n → ℝ) (G : VerticalGraph)
    (t a b : ℝ) (S : ℝ → ℂ) (Z : C(Ioi (0:ℝ),ℂ)) (s₂ : ℂ)
    (τ : ℝ → ℂ) (f g : Bool) (p : ℝ×ℝ) : ℂ :=
  let z := positiveCurveExtension Z s₂ p.2
  τ p.1*dysonConjugateIf g (deriv S p.1)*
    dysonConjugateIf f ((deriv (finiteDysonPhase t b x) z)⁻¹)*
      dysonExponentialGraphCrossKernel x t a b G
        (dysonConjugateIf g (S p.1)) (dysonConjugateIf f z)

theorem exponential_core_far_graph_phase_factor {m : ℕ} (x : Fin (m+1) → ℝ)
    (t u v b : ℝ) (S : ℝ → ℂ) (W Z : C(Ioi (0:ℝ),ℂ)) (s₂ : ℂ)
    (τ : ℝ → ℂ) (e f g : Bool) (s q r : ℝ) :
    τ s*dysonExponentialCoreFarPhaseKernel x t (dysonGraphEdge t x u v) b S W Z
      (stieltjesSpectralPoint u v) s₂ e f g (s,(q,r)) =
    -(τ s*dysonConjugateIf g (deriv S s)*
      dysonConjugateIf f ((deriv (finiteDysonPhase t b x)
        (positiveCurveExtension Z s₂ r))⁻¹)*
      (Complex.exp (-(((((dysonGraphEdge t x u v)-b)/t)*((dysonGraphEdge t x u v)+b)/2:ℝ):ℂ)))*
      Complex.exp (((((dysonGraphEdge t x u v)-b)/t:ℝ):ℂ)*dysonConjugateIf g (S s))/
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
        (dysonConjugateIf f (positiveCurveExtension Z s₂ r))/
      (dysonConjugateIf g (S s)-dysonConjugateIf f (positiveCurveExtension Z s₂ r)))*
      dysonSignedDescentTwoPolePhaseIntegrand x t u v W (S s)
        (positiveCurveExtension Z s₂ r) e g f q := by
  rw [dysonSignedDescentTwoPolePhaseIntegrand_eq]
  have hNeg (z : ℂ) : dysonConjugateIf e (-z)= -dysonConjugateIf e z := by
    cases e <;> simp [dysonConjugateIf]
  simp only [hNeg,dysonExponentialCoreFarPhaseKernel,div_eq_mul_inv,mul_inv_rev]
  ring

theorem DysonDescentGraphPhaseData.exponential_core_far_graph_transfer_of_ae_avoidance
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v b : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass)
    (S : ℝ → ℂ) (Z : C(Ioi (0:ℝ),ℂ)) (s₂ : ℂ) (τ : ℝ → ℂ)
    (J : Set ℝ) (Q B : ℝ) (f g : Bool)
    (hAvoid : ∀ᵐ p ∂((volume : Measure ℝ).restrict J).prod
        ((volume : Measure ℝ).restrict (Ioi Q)),
      (D.graph.path (dysonConjugateIf g (S p.1)).im).re ≠ (dysonConjugateIf g (S p.1)).re ∧
      (D.graph.path (dysonConjugateIf f (positiveCurveExtension Z s₂ p.2)).im).re ≠
        (dysonConjugateIf f (positiveCurveExtension Z s₂ p.2)).re ∧
      dysonConjugateIf g (S p.1) ≠ dysonConjugateIf f (positiveCurveExtension Z s₂ p.2))
    (hI : ∀ l e : Bool,Integrable
      (fun p : ℝ×(ℝ×ℝ) => τ p.1*dysonExponentialCoreFarPhaseKernel x t
        (dysonGraphEdge t x u v) b S (D.sheet l) Z (stieltjesSpectralPoint u v) s₂ e f g p)
      (((volume : Measure ℝ).restrict J).prod
        (((volume : Measure ℝ).restrict (Ioi 0)).prod ((volume : Measure ℝ).restrict (Ioi Q)))))
    (hB : ∀ l e : Bool,(∫ p,‖τ p.1*dysonExponentialCoreFarPhaseKernel x t
        (dysonGraphEdge t x u v) b S (D.sheet l) Z (stieltjesSpectralPoint u v) s₂ e f g p‖
      ∂(((volume : Measure ℝ).restrict J).prod
        (((volume : Measure ℝ).restrict (Ioi 0)).prod ((volume : Measure ℝ).restrict (Ioi Q))))) ≤ B) :
    let ν := ((volume : Measure ℝ).restrict J).prod ((volume : Measure ℝ).restrict (Ioi Q))
    let μ := ((volume : Measure ℝ).restrict J).prod
      (((volume : Measure ℝ).restrict (Ioi 0)).prod ((volume : Measure ℝ).restrict (Ioi Q)))
    let F := dysonExponentialCoreFarGraphKernel x D.graph t (dysonGraphEdge t x u v) b S Z s₂ τ f g
    Integrable F ν ∧ (∫ p,‖F p‖ ∂ν) ≤ 4*B ∧
      (∫ p,F p ∂ν)=∑ i : Bool×Bool,-dysonDescentPhaseSheetCoefficient i*
        (∫ p,τ p.1*dysonExponentialCoreFarPhaseKernel x t (dysonGraphEdge t x u v) b S
          (D.sheet i.1) Z (stieltjesSpectralPoint u v) s₂ i.2 f g p ∂μ) := by
  intro ν μ F
  let α := (volume : Measure ℝ).restrict J
  let β := (volume : Measure ℝ).restrict (Ioi 0)
  let γ := (volume : Measure ℝ).restrict (Ioi Q)
  let K := fun (i : Bool×Bool) (p : ℝ×(ℝ×ℝ)) => τ p.2.1*
    dysonExponentialCoreFarPhaseKernel x t (dysonGraphEdge t x u v) b S (D.sheet i.1) Z
      (stieltjesSpectralPoint u v) s₂ i.2 f g (p.2.1,(p.1,p.2.2))
  let c := fun i : Bool×Bool => -dysonDescentPhaseSheetCoefficient i
  let C := fun p : ℝ×ℝ => τ p.1*dysonConjugateIf g (deriv S p.1)*
    dysonConjugateIf f ((deriv (finiteDysonPhase t b x) (positiveCurveExtension Z s₂ p.2))⁻¹)*
    Complex.exp (-(((((dysonGraphEdge t x u v)-b)/t)*((dysonGraphEdge t x u v)+b)/2:ℝ):ℂ))*
    Complex.exp (((((dysonGraphEdge t x u v)-b)/t:ℝ):ℂ)*dysonConjugateIf g (S p.1))/
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
      (dysonConjugateIf f (positiveCurveExtension Z s₂ p.2))/
    (dysonConjugateIf g (S p.1)-dysonConjugateIf f (positiveCurveExtension Z s₂ p.2))
  have hMP := measurePreserving_swapFirstTwoRealCoordinates β α γ
  have hKi (i : Bool×Bool) : Integrable (K i) (β.prod ν) := by
    exact hMP.integrable_comp_of_integrable (hI i.1 i.2)
  have hKiB (i : Bool×Bool) : (∫ p,‖K i p‖ ∂β.prod ν) ≤ B := by
    have hInt := hMP.integral_comp' (fun p : ℝ×(ℝ×ℝ) =>
      ‖τ p.1*dysonExponentialCoreFarPhaseKernel x t (dysonGraphEdge t x u v) b S
        (D.sheet i.1) Z (stieltjesSpectralPoint u v) s₂ i.2 f g p‖)
    exact hInt.le.trans (hB i.1 i.2)
  have hc (i : Bool×Bool) : ‖c i‖=1 := by
    exact (norm_neg _).trans (dysonDescentPhaseSheetCoefficient_norm i)
  have hFactor (i : Bool×Bool) (q : ℝ) (p : ℝ×ℝ) : K i (q,p)=
      -(C p)*dysonSignedDescentTwoPolePhaseIntegrand x t u v (D.sheet i.1)
        (S p.1) (positiveCurveExtension Z s₂ p.2) i.2 g f q :=
    exponential_core_far_graph_phase_factor x t u v b S (D.sheet i.1) Z s₂ τ i.2 f g p.1 q p.2
  have hEq : F =ᵐ[ν] (fun p => ∑ i : Bool×Bool,c i*(∫ q,K i (q,p) ∂β)) := by
    filter_upwards [hAvoid] with p hp
    have hExp := D.twoPole_phase_expansion (S p.1) (positiveCurveExtension Z s₂ p.2)
      g f hp.1 hp.2.1 hp.2.2
    change gaussianTwoPoleGraphIntegral D.graph (dysonStartingPolynomial x) t
      (dysonGraphEdge t x u v) (dysonConjugateIf g (S p.1))
        (dysonConjugateIf f (positiveCurveExtension Z s₂ p.2))=_ at hExp
    have hOuter : F p=C p*gaussianTwoPoleGraphIntegral D.graph (dysonStartingPolynomial x) t
        (dysonGraphEdge t x u v) (dysonConjugateIf g (S p.1))
          (dysonConjugateIf f (positiveCurveExtension Z s₂ p.2)) := by
      dsimp only [F,C,dysonExponentialCoreFarGraphKernel,dysonExponentialGraphCrossKernel]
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
        (S p.1) (positiveCurveExtension Z s₂ p.2) i.2 g f q ∂β))=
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
      τ p.1*dysonExponentialCoreFarPhaseKernel x t (dysonGraphEdge t x u v) b S
        (D.sheet i.1) Z (stieltjesSpectralPoint u v) s₂ i.2 f g p)
    exact congrArg (fun z : ℂ => c i * z) hSwap

end
end AggarwalHuang

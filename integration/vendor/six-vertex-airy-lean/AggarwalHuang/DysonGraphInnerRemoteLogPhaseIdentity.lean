import AggarwalHuang.DysonWeightedDescentPhaseTransfer
import AggarwalHuang.DysonGaInnerRemoteEndpointLogLimit

/-! # Exact actual whole-graph binding for the remote inner logarithm -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

def dysonGraphInnerRemoteLogPhaseKernel {n : ℕ} (x : Fin n → ℝ) (t b E : ℝ)
    (G : VerticalGraph) (Z : C(Ioi (0:ℝ),ℂ)) (s₂ remote : ℂ) (f : Bool) (r : ℝ) : ℂ :=
  let v := positiveCurveExtension Z s₂ r
  let z := dysonConjugateIf f v
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  dysonConjugateIf f ((deriv (finiteDysonPhase t b x) v)⁻¹)*(F z)⁻¹*
    (∫ y,G.velocity y*(F (G.path y)/(G.path y-z)^2*
      (Complex.log (G.path y-remote)-Complex.log (G.path y-conj remote))))

theorem DysonDescentGraphPhaseData.inner_remote_log_four_slice_identity
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (E b : ℝ)
    (Z : C(Ioi (0:ℝ),ℂ)) (s₂ remote : ℂ) (f : Bool) (r : ℝ)
    (hAvoid : (D.graph.path (dysonConjugateIf f (positiveCurveExtension Z s₂ r)).im).re ≠
      (dysonConjugateIf f (positiveCurveExtension Z s₂ r)).re)
    (hRemote : max 2 (2*D.realBound) ≤ |remote.re|) (hHeight : |remote.im| ≤ 1/2) :
    let a := dysonGraphEdge t x u v
    let s := stieltjesSpectralPoint u v
    let K := fun low e => dysonGaussianPairInnerRemoteLogKernel x t a b E (D.sheet low) Z s s₂ remote e f
    dysonGraphInnerRemoteLogPhaseKernel x t b E D.graph Z s₂ remote f r=
      -(∫ q in Ioi (0:ℝ),K false false (q,r))+(∫ q in Ioi (0:ℝ),K true false (q,r))+
      (∫ q in Ioi (0:ℝ),K false true (q,r))-(∫ q in Ioi (0:ℝ),K true true (q,r)) := by
  intro a s K
  let v₀ := positiveCurveExtension Z s₂ r
  let z := dysonConjugateIf f v₀
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  let L := fun w : ℂ => Complex.log (w-remote)-Complex.log (w-conj remote)
  let Fw := fun w : ℂ => F w/(w-z)^2*L w
  let C := dysonConjugateIf f ((deriv (finiteDysonPhase t b x) v₀)⁻¹)*(F z)⁻¹
  have hBare : Integrable (fun y => D.graph.velocity y*(F (D.graph.path y)/(D.graph.path y-z)^2)) :=
    D.graph.integrable_gaussian_div_pole D.bounded_re D.velocity_measurable D.velocity_bound
      (dysonStartingPolynomial x) ht E z hAvoid 2
  have hLogBound (y : ℝ) : ‖L (D.graph.path y)‖ ≤ 9 := by
    apply norm_reflected_remote_log_difference_le_nine_of_half_real_gap ((le_max_left _ _).trans hRemote) hHeight
    have hFar := (le_max_right (2:ℝ) (2*D.realBound)).trans hRemote
    linarith only [hFar,D.bounded_re y]
  have hFwM : Measurable Fw := by
    have hF : Measurable F := (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous.measurable
    dsimp only [Fw,L]
    fun_prop
  have hRawMeas : AEStronglyMeasurable (fun y => D.graph.velocity y*Fw (D.graph.path y)) volume :=
    D.velocity_measurable.mul (hFwM.comp D.graph.continuous_path.measurable).aestronglyMeasurable
  have hRawI : Integrable (fun y => D.graph.velocity y*Fw (D.graph.path y)) := by
    apply (hBare.norm.const_mul 9).mono' hRawMeas
    exact ae_of_all _ fun y => by
      have h := mul_le_mul_of_nonneg_left (hLogBound y)
        (norm_nonneg (D.graph.velocity y*(F (D.graph.path y)/(D.graph.path y-z)^2)))
      simpa only [Fw,norm_mul,mul_assoc,mul_comm,mul_left_comm] using h
  have hTransfer := D.weighted_descent_phase_transfer Fw hRawI
  have hPoint (low e : Bool) (q : ℝ) :
      C*dysonWeightedDescentPhaseIntegrand D Fw low e q= -K low e (q,r) := by
    dsimp only [C,dysonWeightedDescentPhaseIntegrand,Fw,K,dysonGaussianPairInnerRemoteLogKernel,
      dysonColoredGaussianPairPhaseKernel,F,v₀,z,L,a,s]
    cases e <;> simp only [dysonConjugateIf,Bool.false_eq_true,if_false,if_true,map_neg] <;> ring
  have hSlice (low e : Bool) :
      C*(∫ q in Ioi (0:ℝ),dysonWeightedDescentPhaseIntegrand D Fw low e q)=
        -(∫ q in Ioi (0:ℝ),K low e (q,r)) := by
    rw [←integral_const_mul,←integral_neg]
    exact integral_congr_ae (ae_of_all _ fun q => hPoint low e q)
  change C*(∫ y,D.graph.velocity y*Fw (D.graph.path y))=_
  rw [hTransfer.2,mul_add,mul_sub,mul_sub,hSlice,hSlice,hSlice,hSlice]
  ring

end
end AggarwalHuang

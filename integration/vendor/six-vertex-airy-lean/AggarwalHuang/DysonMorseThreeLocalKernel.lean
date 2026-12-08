import AggarwalHuang.DysonMorseRayRegularityBounds
import AggarwalHuang.DysonSteepPhaseCycle

/-!
# The three-local Gaussian normal form of the actual steep cycle

The first coordinate is the shared local ascent parameter. The next
two coordinates parametrize the local descent rays, and the last
coordinate is the remaining global ascent phase.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

def dysonMorseThreeLocalDenominator (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ)
    (Z : C(Ioi (0:ℝ),ℂ)) (s : ℂ) (p : (ℝ×(ℝ×ℝ))×ℝ) : ℂ :=
  let w₁ := dysonMorseRay G₁ d p.1.2.1
  let w₂ := dysonMorseRay G₂ e p.1.2.2
  let z₁ := dysonMorseRay G₂ (I*e) p.1.1
  let z₂ := positiveCurveExtension Z s p.2
  (w₁-z₁)*(w₁-z₂)*(w₂-z₁)*(w₂-z₂)

def dysonMorseThreeLocalNumerator {n : ℕ} (x : Fin n → ℝ) (t a κ : ℝ)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ)
    (Z : C(Ioi (0:ℝ),ℂ)) (s : ℂ) (p : (ℝ×(ℝ×ℝ))×ℝ) : ℂ :=
  Complex.exp (((-κ*(p.1.2.1^2+p.1.2.2^2+p.1.1^2)/2-p.2:ℝ):ℂ))*
    (deriv (dysonMorseRay G₁ d) p.1.2.1*deriv (dysonMorseRay G₂ e) p.1.2.2*
      deriv (dysonMorseRay G₂ (I*e)) p.1.1*
      (deriv (finiteDysonPhase t a x) (positiveCurveExtension Z s p.2))⁻¹)

def dysonMorseThreeLocalGaussianCycle {n : ℕ} (x : Fin n → ℝ) (t a κ : ℝ)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ)
    (Z : C(Ioi (0:ℝ),ℂ)) (s : ℂ) (p : (ℝ×(ℝ×ℝ))×ℝ) : ℂ :=
  dysonMorseThreeLocalNumerator x t a κ G₁ G₂ d e Z s p/
    dysonMorseThreeLocalDenominator G₁ G₂ d e Z s p

theorem measurable_dysonMorseThreeLocalNumerator {n : ℕ} (x : Fin n → ℝ) (t a κ : ℝ)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ)
    (Z : C(Ioi (0:ℝ),ℂ)) (s : ℂ) :
    Measurable (dysonMorseThreeLocalNumerator x t a κ G₁ G₂ d e Z s) := by
  have hZ := measurable_positiveComplexCurveExtension Z s
  have hD := measurable_deriv (finiteDysonPhase t a x)
  have hV₁ := measurable_deriv (dysonMorseRay G₁ d)
  have hV₂ := measurable_deriv (dysonMorseRay G₂ e)
  have hU₁ := measurable_deriv (dysonMorseRay G₂ (I*e))
  unfold dysonMorseThreeLocalNumerator
  fun_prop

theorem norm_dysonMorseThreeLocal_phase_weight_le {κ : ℝ} (hκ : 0 ≤ κ)
    (p : (ℝ×(ℝ×ℝ))×ℝ) :
    ‖Complex.exp (((-κ*(p.1.2.1^2+p.1.2.2^2+p.1.1^2)/2-p.2:ℝ):ℂ))‖ ≤ Real.exp (-p.2) := by
  rw [Complex.norm_exp,Complex.ofReal_re]
  apply Real.exp_le_exp.mpr
  have hSum : 0 ≤ p.1.2.1^2+p.1.2.2^2+p.1.1^2 := by positivity
  have h := mul_nonneg hκ hSum
  nlinarith only [h]

theorem dysonMorseThreeLocal_actual_phase_weight_eq_gaussian {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ ρ κ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hSrc₂ : G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₁ : Metric.closedBall 0 (v₁/1600) ⊆ G₁.target)
    (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖ ≤ (8/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
    (hD : dysonSaddleHessian x u₁ v₁*d^2= -(κ:ℂ))
    (hE : dysonSaddleHessian x u₂ v₂*e^2= -(κ:ℂ))
    (Z : C(Ioi (0:ℝ),ℂ))
    (hZPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (p : (ℝ×(ℝ×ℝ))×ℝ)
    (hp₁ : |p.1.2.1| ≤ ρ) (hp₂ : |p.1.2.2| ≤ ρ) (hps : |p.1.1| ≤ ρ) (hq : 0 < p.2) :
    Complex.exp (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (dysonMorseRay G₁ d p.1.2.1)+
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (dysonMorseRay G₂ e p.1.2.2)-
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (dysonMorseRay G₂ (I*e) p.1.1)-
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x
        (positiveCurveExtension Z (stieltjesSpectralPoint u₁ v₁) p.2))=
      Complex.exp (((-κ*(p.1.2.1^2+p.1.2.2^2+p.1.1^2)/2-p.2:ℝ):ℂ)) := by
  have hIe : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have hIE : dysonSaddleHessian x u₂ v₂*(I*e)^2=(κ:ℂ) := by
    rw [mul_pow,Complex.I_sq,show dysonSaddleHessian x u₂ v₂*((-1)*e^2)=
      -(dysonSaddleHessian x u₂ v₂*e^2) by ring,hE,neg_neg]
  have h₁ := dysonMorseRay_phase_eq x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hd hρ₁ hp₁
  have h₂ := dysonMorseRay_phase_eq x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ he hρ₂ hp₂
  have h₃ := dysonMorseRay_phase_eq x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIe hρ₂ hps
  rw [hD] at h₁
  rw [hE] at h₂
  rw [hIE] at h₃
  change finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (dysonMorseRay G₁ d p.1.2.1)-
    finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)=_ at h₁
  rw [positiveCurveExtension_of_pos Z _ hq,hZPhase]
  congr 1
  push_cast at h₁ h₂ h₃ ⊢
  linear_combination h₁+h₂-h₃

section
variable {m : ℕ} (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ ρ Q : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source=Metric.ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hSrc₂ : G₂.source=Metric.ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₁ : Metric.closedBall 0 (v₁/1600) ⊆ G₁.target)
    (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖ ≤ (8/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400) (hQ : 0 ≤ Q)
    (Z : C(Ioi (0:ℝ),ℂ)) (s : ℂ)

include ht hv₁ hv₂ hMass₁ hMass₂ hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd he hρ₁ hρ₂ hQ

theorem continuousOn_dysonMorseThreeLocalDenominator :
    let J := Icc (-ρ) ρ
    ContinuousOn (dysonMorseThreeLocalDenominator G₁ G₂ d e Z s)
      ((J ×ˢ (J ×ˢ J)) ×ˢ Ioi Q) := by
  intro J
  let S := (J ×ˢ (J ×ˢ J)) ×ˢ Ioi Q
  have hIe : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have hW₁ : ContinuousOn (dysonMorseRay G₁ d) J :=
    continuousOn_dysonMorseRay_comp x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hd hρ₁
      id continuous_id (fun _ hp => abs_le.mpr hp)
  have hW₂ : ContinuousOn (dysonMorseRay G₂ e) J :=
    continuousOn_dysonMorseRay_comp x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ he hρ₂
      id continuous_id (fun _ hp => abs_le.mpr hp)
  have hZ₁ : ContinuousOn (dysonMorseRay G₂ (I*e)) J :=
    continuousOn_dysonMorseRay_comp x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIe hρ₂
      id continuous_id (fun _ hp => abs_le.mpr hp)
  have hA : ContinuousOn (fun p : (ℝ×(ℝ×ℝ))×ℝ => dysonMorseRay G₁ d p.1.2.1) S :=
    hW₁.comp (continuous_fst.snd.fst.continuousOn) (fun _ hp => hp.1.2.1)
  have hB : ContinuousOn (fun p : (ℝ×(ℝ×ℝ))×ℝ => dysonMorseRay G₂ e p.1.2.2) S :=
    hW₂.comp (continuous_fst.snd.snd.continuousOn) (fun _ hp => hp.1.2.2)
  have hC : ContinuousOn (fun p : (ℝ×(ℝ×ℝ))×ℝ => dysonMorseRay G₂ (I*e) p.1.1) S :=
    hZ₁.comp (continuous_fst.fst.continuousOn) (fun _ hp => hp.1.1)
  have hD : ContinuousOn (fun p : (ℝ×(ℝ×ℝ))×ℝ => positiveCurveExtension Z s p.2) S :=
    (continuousOn_positiveCurveExtension_Ioi Z s).comp continuous_snd.continuousOn
      (fun _ hp => lt_of_le_of_lt hQ hp.2)
  exact (((hA.sub hC).mul (hA.sub hD)).mul (hB.sub hC)).mul (hB.sub hD)

theorem aestronglyMeasurable_dysonMorseThreeLocalGaussianCycle (κ a : ℝ) :
    let μ := (volume : Measure ℝ).restrict (Icc (-ρ) ρ)
    let ν := (volume : Measure ℝ).restrict (Ioi Q)
    AEStronglyMeasurable (dysonMorseThreeLocalGaussianCycle x t a κ G₁ G₂ d e Z s)
      ((μ.prod (μ.prod μ)).prod ν) := by
  intro μ ν
  have hD := continuousOn_dysonMorseThreeLocalDenominator x ht hv₁ hv₂ hMass₁ hMass₂ G₁ G₂
    hG₁ hG₂ hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd he hρ₁ hρ₂ hQ Z s
  have hM : AEStronglyMeasurable (dysonMorseThreeLocalDenominator G₁ G₂ d e Z s)
      ((μ.prod (μ.prod μ)).prod ν) := by
    dsimp only [μ,ν]
    rw [Measure.prod_restrict,Measure.prod_restrict,Measure.prod_restrict]
    exact hD.aestronglyMeasurable ((measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)).prod measurableSet_Ioi)
  exact ((measurable_dysonMorseThreeLocalNumerator x t a κ G₁ G₂ d e Z s).aemeasurable.div
    hM.aemeasurable).aestronglyMeasurable

end
end
end AggarwalHuang

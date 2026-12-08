import AggarwalHuang.DysonMorseRayBounds
import AggarwalHuang.FourPoleBoxIntegralPermutation

/-! # Exact Gaussian decay along the actual four local Morse rays -/

namespace AggarwalHuang
open Complex Set
noncomputable section

theorem dysonMorseRay_phase_eq {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v ρ p : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    {d : ℂ} (hd : ‖d‖ ≤ (8/7:ℝ)) (hρ : ρ ≤ v/6400) (hp : |p| ≤ ρ) :
    finiteDysonPhase t (dysonGraphEdge t x u v) x (dysonMorseRay G d p)-
      finiteDysonPhase t (dysonGraphEdge t x u v) x ((u:ℂ)+(v:ℂ)*I)=
      (dysonSaddleHessian x u v*d^2)*(p:ℂ)^2/2 := by
  obtain ⟨-,hw,hW⟩ := dysonMorseRay_point_data x hv G hG hSrc hTarget hd hρ hp
  have hw' : dysonMorseRay G d p ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/100) := by
    rw [Metric.mem_ball,dist_eq_norm] at hw ⊢
    linarith only [hw,hv]
  have h := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.2.1 _ hw'
  rw [hW] at h
  exact h.trans (by ring)

def dysonMorseFourPhaseWeight {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ) (d e : ℂ) (p : FourPoleBoxPoint) : ℂ :=
  Complex.exp (finiteDysonPhase t a x (dysonMorseRay G₁ d p.1.1)-
    finiteDysonPhase t a x (dysonMorseRay G₁ (I*d) p.2.2)+
    finiteDysonPhase t b x (dysonMorseRay G₂ e p.2.1)-
    finiteDysonPhase t b x (dysonMorseRay G₂ (I*e) p.1.2))

theorem dysonMorseFourPhaseWeight_eq_gaussian {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ ρ κ : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source=Metric.ball ((u₁:ℂ)+(v₁:ℂ)*I) (v₁/400))
    (hSrc₂ : G₂.source=Metric.ball ((u₂:ℂ)+(v₂:ℂ)*I) (v₂/400))
    (hTarget₁ : Metric.closedBall 0 (v₁/1600) ⊆ G₁.target)
    (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖ ≤ (8/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
    (hD : dysonSaddleHessian x u₁ v₁*d^2= -(κ:ℂ))
    (hE : dysonSaddleHessian x u₂ v₂*e^2= -(κ:ℂ))
    (p : FourPoleBoxPoint) (hp : p ∈
      (Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ) ×ˢ (Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ)) :
    dysonMorseFourPhaseWeight x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      G₁ G₂ d e p=
      Complex.exp (((-κ*(p.1.1^2+p.1.2^2+p.2.1^2+p.2.2^2)/2:ℝ):ℂ)) := by
  have hId : ‖I*d‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hd
  have hIe : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have hID : dysonSaddleHessian x u₁ v₁*(I*d)^2=(κ:ℂ) := by
    rw [mul_pow,Complex.I_sq,show dysonSaddleHessian x u₁ v₁*((-1)*d^2)=
      -(dysonSaddleHessian x u₁ v₁*d^2) by ring,hD,neg_neg]
  have hIE : dysonSaddleHessian x u₂ v₂*(I*e)^2=(κ:ℂ) := by
    rw [mul_pow,Complex.I_sq,show dysonSaddleHessian x u₂ v₂*((-1)*e^2)=
      -(dysonSaddleHessian x u₂ v₂*e^2) by ring,hE,neg_neg]
  have hW₁ := dysonMorseRay_phase_eq x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hd hρ₁ (abs_le.mpr hp.1.1)
  have hW₂ := dysonMorseRay_phase_eq x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ he hρ₂ (abs_le.mpr hp.2.1)
  have hZ₁ := dysonMorseRay_phase_eq x ht hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂ hIe hρ₂ (abs_le.mpr hp.1.2)
  have hZ₂ := dysonMorseRay_phase_eq x ht hv₁ hMass₁ G₁ hG₁ hSrc₁ hTarget₁ hId hρ₁ (abs_le.mpr hp.2.2)
  rw [hD] at hW₁
  rw [hE] at hW₂
  rw [hIE] at hZ₁
  rw [hID] at hZ₂
  have hPhase : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (dysonMorseRay G₁ d p.1.1)-
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (dysonMorseRay G₁ (I*d) p.2.2)+
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (dysonMorseRay G₂ e p.2.1)-
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (dysonMorseRay G₂ (I*e) p.1.2)=
      ((-κ*(p.1.1^2+p.1.2^2+p.2.1^2+p.2.2^2)/2:ℝ):ℂ) := by
    push_cast
    linear_combination hW₁+hW₂-hZ₁-hZ₂
  unfold dysonMorseFourPhaseWeight
  rw [hPhase]

theorem norm_dysonMorseFourPhaseWeight_le_one {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ ρ κ : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source=Metric.ball ((u₁:ℂ)+(v₁:ℂ)*I) (v₁/400))
    (hSrc₂ : G₂.source=Metric.ball ((u₂:ℂ)+(v₂:ℂ)*I) (v₂/400))
    (hTarget₁ : Metric.closedBall 0 (v₁/1600) ⊆ G₁.target)
    (hTarget₂ : Metric.closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖ ≤ (8/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hρ₁ : ρ ≤ v₁/6400) (hρ₂ : ρ ≤ v₂/6400)
    (hκ : 0 ≤ κ) (hD : dysonSaddleHessian x u₁ v₁*d^2= -(κ:ℂ))
    (hE : dysonSaddleHessian x u₂ v₂*e^2= -(κ:ℂ))
    (p : FourPoleBoxPoint) (hp : p ∈
      (Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ) ×ˢ (Icc (-ρ) ρ ×ˢ Icc (-ρ) ρ)) :
    ‖dysonMorseFourPhaseWeight x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      G₁ G₂ d e p‖ ≤ 1 := by
  rw [dysonMorseFourPhaseWeight_eq_gaussian x ht hv₁ hv₂ hMass₁ hMass₂ G₁ G₂ hG₁ hG₂
    hSrc₁ hSrc₂ hTarget₁ hTarget₂ hd he hρ₁ hρ₂ hD hE p hp,
    Complex.norm_exp,Complex.ofReal_re]
  apply Real.exp_le_one_iff.mpr
  have hSum : 0 ≤ p.1.1^2+p.1.2^2+p.2.1^2+p.2.2^2 := by positivity
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ) hSum) (by norm_num)

end
end AggarwalHuang

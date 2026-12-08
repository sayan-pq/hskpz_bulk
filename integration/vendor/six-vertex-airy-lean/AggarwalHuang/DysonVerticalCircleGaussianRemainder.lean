import AggarwalHuang.SmallSupportDysonVerticalCircleIntegral

/-!
# Identification of the centered integral with the actual Gaussian graph remainder
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000

def dysonVerticalGaussianKernelRemainder {n : ℕ} (t u₁ v₁ u₂ v₂ : ℝ)
    (x : Fin n → ℝ) (z : ℂ) : ℂ :=
  let y₁ := dysonGraphEdge t x u₁ v₁
  let y₂ := dysonGraphEdge t x u₂ v₂
  let Fy := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y₁
  let Fz := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y₂
  ((t:ℂ)⁻¹*dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x)*
    ((Fz z)⁻¹*∫ a : ℝ, I*(Fy (verticalLinePoint u₁ a)/(verticalLinePoint u₁ a-z)))

theorem exp_twoSaddle_centered_eq_gauged_gaussian {n : ℕ}
    (t u₁ v₁ u₂ v₂ : ℝ) (x : Fin n → ℝ) (w z : ℂ)
    (hw : ∀ i, w≠(x i:ℂ)) (hz : ∀ i, z≠(x i:ℂ)) :
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    Complex.exp ((finiteDysonPhase t y₁ x w-finiteDysonPhase t y₁ x (verticalLinePoint u₁ v₁))-
      (finiteDysonPhase t y₂ x z-finiteDysonPhase t y₂ x (verticalLinePoint u₂ v₂)))=
      dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x*
        (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y₂ z)⁻¹*
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y₁ w := by
  intro y₁ y₂
  rw [show (finiteDysonPhase t y₁ x w-finiteDysonPhase t y₁ x (verticalLinePoint u₁ v₁))-
      (finiteDysonPhase t y₂ x z-finiteDysonPhase t y₂ x (verticalLinePoint u₂ v₂))=
      (-finiteDysonPhase t y₁ x (verticalLinePoint u₁ v₁)+finiteDysonPhase t y₂ x (verticalLinePoint u₂ v₂))-
        finiteDysonPhase t y₂ x z+finiteDysonPhase t y₁ x w by ring,
    Complex.exp_add,Complex.exp_sub,
    exp_finiteDysonPhase_eq_gaussianInverseHeatIntegrand x t y₁ w hw,
    exp_finiteDysonPhase_eq_gaussianInverseHeatIntegrand x t y₂ z hz]
  simp only [dysonTwoSaddleKernelGauge,verticalLinePoint,div_eq_mul_inv]
  rfl

theorem integral_dysonVerticalCirclePhaseIntegrand_slice_eq {m : ℕ}
    (x : Fin (m+1) → ℝ) (u₁ v₁ u₂ v₂ : ℝ) {r : ℝ} (hr : 0<r)
    (hX : ∀ i, |x i|<r) (θ : ℝ) :
    (∫ a : ℝ, dysonVerticalCirclePhaseIntegrand u₁ v₁ u₂ v₂ r x (θ,a))=
      (circleMap 0 r θ*I)*dysonVerticalGaussianKernelRemainder
        (criticalCount m)⁻¹ u₁ v₁ u₂ v₂ x (circleMap 0 r θ) := by
  let N := criticalCount m
  let t := N⁻¹
  let y₁ := dysonGraphEdge t x u₁ v₁
  let y₂ := dysonGraphEdge t x u₂ v₂
  let Fy := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y₁
  let Fz := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y₂
  let Q := dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x
  let Z := circleMap (0:ℂ) r θ
  have hZ : ∀ i, Z≠(x i:ℂ) := by
    intro i hi
    have hNorm : ‖Z‖=r := by
      change ‖circleMap (0:ℂ) r θ‖=r
      rw [norm_circleMap_zero,abs_of_pos hr]
    rw [hi,Complex.norm_real,Real.norm_eq_abs] at hNorm
    exact (hX i).ne hNorm
  have hEq : ∀ᵐ a : ℝ,
      dysonVerticalCirclePhaseIntegrand u₁ v₁ u₂ v₂ r x (θ,a)=
        ((Z*I)*(N:ℂ)*Q*(Fz Z)⁻¹)*(I*(Fy (verticalLinePoint u₁ a)/(verticalLinePoint u₁ a-Z))) := by
    filter_upwards [show ∀ᵐ a : ℝ, a≠0 from ae_iff.mpr (by simp)] with a ha
    have hW : ∀ i, verticalLinePoint u₁ a≠(x i:ℂ) := by
      intro i hi
      exact ha (by simpa only [verticalLinePoint_im,Complex.ofReal_im] using congrArg Complex.im hi)
    have hE := exp_twoSaddle_centered_eq_gauged_gaussian t u₁ v₁ u₂ v₂ x
      (verticalLinePoint u₁ a) Z hW hZ
    dsimp only at hE
    unfold dysonVerticalCirclePhaseIntegrand
    dsimp only
    change (N:ℂ)*(Z*I)*I*Complex.exp
      ((finiteDysonPhase t y₁ x (verticalLinePoint u₁ a)-finiteDysonPhase t y₁ x (verticalLinePoint u₁ v₁))-
        (finiteDysonPhase t y₂ x Z-finiteDysonPhase t y₂ x (verticalLinePoint u₂ v₂)))*
      (verticalLinePoint u₁ a-Z)⁻¹=_
    rw [hE]
    change (N:ℂ)*(Z*I)*I*(Q*(Fz Z)⁻¹*Fy (verticalLinePoint u₁ a))*
      (verticalLinePoint u₁ a-Z)⁻¹=_
    ring
  rw [integral_congr_ae hEq,integral_const_mul]
  unfold dysonVerticalGaussianKernelRemainder
  dsimp only
  have htCast : (((criticalCount m)⁻¹:ℝ):ℂ)⁻¹=(criticalCount m:ℂ) := by push_cast; rw [inv_inv]
  rw [htCast]
  change ((Z*I)*(N:ℂ)*Q*(Fz Z)⁻¹)*(∫ a : ℝ, I*(Fy (verticalLinePoint u₁ a)/(verticalLinePoint u₁ a-Z)))=
    (Z*I)*(((N:ℂ)*Q)*((Fz Z)⁻¹*(∫ a : ℝ, I*(Fy (verticalLinePoint u₁ a)/(verticalLinePoint u₁ a-Z)))))
  ring

theorem dysonCircular_integral_verticalGaussianRemainder_eq_product {m : ℕ}
    (x : Fin (m+1) → ℝ) (u₁ v₁ u₂ v₂ : ℝ) {r : ℝ} (hr : 0<r)
    (hX : ∀ i, |x i|<r)
    (hF : Integrable (dysonVerticalCirclePhaseIntegrand u₁ v₁ u₂ v₂ r x)
      (((volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)).prod volume)) :
    (dysonCircularEnclosingContour hr).integral
      (dysonVerticalGaussianKernelRemainder (criticalCount m)⁻¹ u₁ v₁ u₂ v₂ x)=
      ∫ p : ℝ×ℝ, dysonVerticalCirclePhaseIntegrand u₁ v₁ u₂ v₂ r x p
        ∂((volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)).prod volume := by
  have hSlice := integral_dysonVerticalCirclePhaseIntegrand_slice_eq x u₁ v₁ u₂ v₂ hr hX
  have hI : IntegrableOn (fun θ : ℝ => (circleMap 0 r θ*I)*dysonVerticalGaussianKernelRemainder
      (criticalCount m)⁻¹ u₁ v₁ u₂ v₂ x (circleMap 0 r θ)) (Ioc (-Real.pi) Real.pi) := by
    exact hF.integral_prod_left.congr (ae_of_all _ fun θ => hSlice θ)
  have hInterval := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by linarith [Real.pi_pos] : -Real.pi≤Real.pi)).2 hI
  rw [dysonCircularEnclosingContour_integral_eq hr _ hInterval,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi≤Real.pi),
    integral_prod _ hF]
  exact integral_congr_ae (ae_of_all _ fun θ => (hSlice θ).symm)

theorem norm_smallSupport_dysonCircular_verticalGaussianRemainder_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {u₁ v₁ u₂ v₂ r α g : ℝ} (hv₁ : 0<v₁) (hv₁Hi : v₁≤2) (hv₂ : 0<v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=criticalCount m)
    (hMass₂ : dysonHeightMass x u₂ v₂=criticalCount m)
    (hr : (1/2:ℝ)≤r) (hrHi : r≤(3/2:ℝ)) (hu₁ : |u₁|≤2)
    (hα : α∈Ioo 0 Real.pi) (hu₂ : u₂=r*Real.cos α) (hv₂Eq : v₂=r*Real.sin α)
    (hg : 0<g) (hGap : g≤|u₁-u₂|) :
    let hrP : 0<r := by linarith only [hr]
    ‖(dysonCircularEnclosingContour hrP).integral
      (dysonVerticalGaussianKernelRemainder (criticalCount m)⁻¹ u₁ v₁ u₂ v₂ x)‖≤
        (4096/g+30208/g^2)/(v₁*v₂) := by
  intro hrP
  obtain ⟨hFI,hFB⟩ := integrable_dysonVerticalCirclePhaseIntegrand_and_norm_integral_le
    hx hv₁ hv₁Hi hv₂ hMass₁ hMass₂ hr hrHi hu₁ hα hu₂ hv₂Eq hg hGap
  have hX : ∀ i, |x i|<r := fun i => (hx i).trans_lt (by linarith only [hr])
  rw [dysonCircular_integral_verticalGaussianRemainder_eq_product x u₁ v₁ u₂ v₂ hrP hX hFI]
  exact hFB

end
end AggarwalHuang

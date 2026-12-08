import AggarwalHuang.DampedPhaseQuarticDomination
import AggarwalHuang.DysonFarFarScaledPairLogBound
import AggarwalHuang.DysonDampedGraphResiduePhaseKernel

/-! # Actual two-source far/far domination of the damped graph--residue phase kernel -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 1400000

def dysonDampedGraphResiduePointKernel {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ) (z₀ w v : ℂ) : ℂ :=
  let δ := (a-b)/t
  (-(deriv (finiteDysonPhase t a x) w)⁻¹)*(deriv (finiteDysonPhase t b x) v)⁻¹*
    Complex.exp (finiteDysonPhase t a x w-finiteDysonPhase t b x v-((δ*(a+b)/2:ℝ):ℂ))*
    exponentialArmLogCut δ w v z₀/(w-v)^2

theorem dysonDampedGraphResiduePhaseKernel_eq_pointKernel {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (s₁ s₂ z₀ : ℂ) (p : ℝ × ℝ) :
    dysonDampedGraphResiduePhaseKernel x t a b W Z s₁ s₂ z₀ p=
      dysonDampedGraphResiduePointKernel x t a b z₀ (positiveCurveExtension W s₁ p.1)
        (positiveCurveExtension Z s₂ p.2) := rfl

theorem dyson_damped_graph_residue_far_pointwise_bound {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b A P q r : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im-Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im-Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hShift : |a-b|=(10000*P^10)⁻¹) (hOrder : b < a)
    (hq : 100*(P^2)⁻¹ ≤ q) (hr : 100*(P^2)⁻¹ ≤ r) {w v z₀ : ℂ}
    (hv : 0 < v.im) (hz₀ : 0 < z₀.im)
    (hW : finiteDysonPhase t a x w=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)-(q:ℂ))
    (hV : finiteDysonPhase t b x v=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(r:ℂ))
    (hZ₀ : finiteDysonPhase t a x z₀=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(((P^2)⁻¹:ℝ):ℂ))
    (hwIm : Real.sqrt t/8*Real.exp (-4*q) ≤ w.im)
    (hvIm : Real.sqrt t/8*Real.exp (-4*r) ≤ v.im) :
    ‖dysonDampedGraphResiduePointKernel x t a b z₀ w v‖ ≤
      36864*Real.exp 2*(dysonNearFarLogConstant P)^3*
        halfExponentialQuarticPoleWeight q*halfExponentialQuarticPoleWeight r := by
  let δ := (a-b)/t
  let C₀ := (finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).re-
    (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).re-δ*(a+b)/2
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hq0 : 0 < q := (by positivity : 0 < 100*(P^2)⁻¹).trans_le hq
  have hr0 : 0 < r := (by positivity : 0 < 100*(P^2)⁻¹).trans_le hr
  have hGeometry := dyson_damped_cut_far_geometry x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ k₁ hBand₁
    hP hN hT hInv hA hAP hX ha hb hShift hOrder hq hr hv hz₀ hW hV hZ₀ hwIm hvIm
  have hPair := dyson_far_far_scaled_pair_uniform_log_bound x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
    (by rw [hGraph₁];exact hBand₁) (by rw [hGraph₂];exact hBand₂) hP2 hN hT hInv hA hAP hX
    (by rw [hGraph₁];exact ha) (by rw [hGraph₂];exact hb)
    (by rw [hGraph₁,hGraph₂];exact hShift.le) hq hr
    (by rw [hGraph₁];exact hW) (by rw [hGraph₂];exact hV) hwIm hvIm
  rw [hGraph₁,hGraph₂] at hPair
  let U := finiteDysonPhase t a x w-((δ*(a+b)/2:ℝ):ℂ)
  let V := finiteDysonPhase t b x v
  have hPhase : (U-V).re=C₀-q-r := by
    dsimp only [U,V,C₀]
    rw [hW,hV]
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re]
    ring
  have h := norm_damped_phase_kernel_le_half_quartic (dysonNearFarLogConstant_bounds hP2).1 hq0 hr0
    (g₁:=-(deriv (finiteDysonPhase t a x) w)⁻¹) (g₂:=(deriv (finiteDysonPhase t b x) v)⁻¹)
    hGeometry hPhase (by simpa only [norm_neg] using hPair)
  have hExp : U-V=finiteDysonPhase t a x w-finiteDysonPhase t b x v-((δ*(a+b)/2:ℝ):ℂ) := by
    dsimp only [U,V];ring
  rw [hExp] at h
  exact h

end
end AggarwalHuang

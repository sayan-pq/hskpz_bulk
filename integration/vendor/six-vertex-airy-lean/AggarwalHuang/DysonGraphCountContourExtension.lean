import AggarwalHuang.DysonGraphCountExtension
import AggarwalHuang.DysonNativeEnclosingTransfer

/-!
# Exact contour transfer to the continuous count extension
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate

noncomputable section

set_option maxHeartbeats 1000000

theorem DysonContourArc.integral_eq_of_integrand_ae {a b : ℝ} (hab : a ≤ b)
    (δ : DysonContourArc a b) (f g : ℂ → ℂ)
    (hEq : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc a b)),f (δ.path q)=g (δ.path q)) :
    δ.integral f=δ.integral g := by
  unfold DysonContourArc.integral
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
  apply integral_congr_ae
  filter_upwards [hEq] with q hq
  rw [hq]

theorem DysonContourArc.graph_count_integral_eq_extension {a b : ℝ} (hab : a ≤ b)
    (δ : DysonContourArc a b) {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (E c : ℝ) (γ : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y,|(γ.path y).re| ≤ B) (hVel : AEStronglyMeasurable γ.velocity volume)
    (hVelocity : ∀ y,‖γ.velocity y‖ ≤ M) (hRe : ∀ q ∈ Icc a b,(δ.path q).re < c)
    (hCross : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc a b)),
      (γ.path (δ.path q).im).re ≠ (δ.path q).re) :
    δ.integral (dysonGraphCountIntegrand x t E γ)=δ.integral (dysonGraphCountExtension x t E c γ) := by
  apply δ.integral_eq_of_integrand_ae hab
  filter_upwards [hCross,ae_restrict_mem measurableSet_Ioc] with q hq hRange
  exact dysonGraphCountIntegrand_eq_extension_of_separated x ht E c γ hBound hVel hVelocity hq
    (hRe q (Ioc_subset_Icc_self hRange))

theorem DysonEnclosingContour.graph_count_integral_eq_extension {a b : ℝ} (hab : a ≤ b)
    (Γ : DysonEnclosingContour a b) {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (E c : ℝ) (hc : b < c) (γ : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y,|(γ.path y).re| ≤ B) (hVel : AEStronglyMeasurable γ.velocity volume)
    (hVelocity : ∀ y,‖γ.velocity y‖ ≤ M)
    (hCrossL : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc a b)),
      (γ.path (Γ.lower.path q).im).re ≠ (Γ.lower.path q).re)
    (hCrossU : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc a b)),
      (γ.path (Γ.upper.path q).im).re ≠ (Γ.upper.path q).re) :
    Γ.integral (dysonGraphCountIntegrand x t E γ)=Γ.integral (dysonGraphCountExtension x t E c γ) := by
  have hSide (δ : DysonContourArc a b) (hRe : ∀ q ∈ Icc a b,(δ.path q).re ≤ b)
      (hCross : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc a b)),
        (γ.path (δ.path q).im).re ≠ (δ.path q).re) :
      δ.integral (dysonGraphCountIntegrand x t E γ)=δ.integral (dysonGraphCountExtension x t E c γ) := by
    apply δ.integral_eq_of_integrand_ae hab
    filter_upwards [hCross,ae_restrict_mem measurableSet_Ioc] with q hq hRange
    exact dysonGraphCountIntegrand_eq_extension_of_separated x ht E c γ hBound hVel hVelocity hq
      ((hRe q (Ioc_subset_Icc_self hRange)).trans_lt hc)
  unfold DysonEnclosingContour.integral dysonTwoArcIntegral
  rw [hSide Γ.lower Γ.lower_re_le hCrossL,hSide Γ.upper Γ.upper_re_le hCrossU]

theorem DysonEnclosingContour.graph_count_extension_integral_eq_real_upper {a b : ℝ}
    (Γ : DysonEnclosingContour a b) (hLower : Γ.lower=Γ.upper.conjugate)
    {n : ℕ} (x : Fin n → ℝ) (t E c : ℝ) (γ : VerticalGraph)
    (hEven : ∀ y : ℝ,(γ.path (-y)).re=(γ.path y).re) :
    Γ.integral (dysonGraphCountExtension x t E c γ)=
      -((2*(Γ.upper.integral (dysonGraphCountExtension x t E c γ)).re:ℝ):ℂ) := by
  let H := dysonGraphCountExtension x t E c γ
  have hTransform : (fun z => conj (H (conj z)))=(fun z => -H z) := by
    funext z
    dsimp only [H]
    rw [dysonGraphCountExtension_conj x t E c γ hEven z,map_neg,Complex.conj_conj]
  have hNeg : Γ.upper.integral (fun z => -H z)= -Γ.upper.integral H := by
    unfold DysonContourArc.integral
    simp_rw [mul_neg]
    exact intervalIntegral.integral_neg
  have hL : Γ.lower.integral H= -conj (Γ.upper.integral H) := by
    rw [hLower,Γ.upper.integral_conjugate_eq,hTransform,hNeg,map_neg]
  change Γ.lower.integral H-Γ.upper.integral H=_
  rw [hL]
  calc
    _ = -(Γ.upper.integral H+conj (Γ.upper.integral H)) := by ring
    _ = _ := by rw [Complex.add_conj]

end

end AggarwalHuang

import AggarwalHuang.DysonOffDiagonalVerticalKernel
import AggarwalHuang.VerticalGraphSimplePoleCrossing

/-!
# The exact off-diagonal finite Dyson kernel on a bounded descent graph
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory
open scoped Interval

noncomputable section

set_option maxHeartbeats 1000000

theorem dysonDeformedKernel_eq_verticalGraph_contour {a b : ℝ} (hab : a < b)
    (Γ : DysonEnclosingContour a b) (γ : VerticalGraph) {B M : ℝ}
    (hB : ∀ q, |(γ.path q).re| ≤ B)
    (hVel : AEStronglyMeasurable γ.velocity volume) (hM : ∀ q, ‖γ.velocity q‖ ≤ M)
    {n : ℕ} [Nonempty (Fin n)] {t : ℝ} (ht : 0 < t) {x : Fin n → ℝ}
    (hx : StrictMono x) (hInside : ∀ i, x i ∈ Ioo a b) (y z : ℝ)
    (hCrossL : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc a b)),
      (γ.path (Γ.lower.path q).im).re ≠ (Γ.lower.path q).re)
    (hCrossU : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc a b)),
      (γ.path (Γ.upper.path q).im).re ≠ (Γ.upper.path q).re) :
    let P := dysonStartingPolynomial x
    let Fy := gaussianInverseHeatIntegrand P t y
    let Fz := gaussianInverseHeatIntegrand P t z
    let R (ζ : ℂ) := if (γ.path ζ.im).re < ζ.re then Fy ζ/Fz ζ else 0
    (dysonDeformedKernel t x y z:ℂ) =
      ((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹*
        ((2*Real.pi:ℂ)*Γ.integral R-I*Γ.integral (fun ζ =>
          (Fz ζ)⁻¹*∫ q : ℝ, γ.velocity q*(Fy (γ.path q)/(γ.path q-ζ)))) := by
  intro P Fy Fz R
  let c := b+1
  let V (ζ : ℂ) := (Fz ζ)⁻¹*∫ q : ℝ, Fy (verticalLinePoint c q)/(verticalLinePoint c q-ζ)
  let G (ζ : ℂ) := (Fz ζ)⁻¹*∫ q : ℝ, γ.velocity q*(Fy (γ.path q)/(γ.path q-ζ))
  let C : ℂ := 2*Real.pi*I
  have hc : b < c := by dsimp only [c]; linarith
  have hFyC : Continuous Fy := (differentiable_gaussianInverseHeatIntegrand P t y).continuous
  have hFzC : Continuous Fz := (differentiable_gaussianInverseHeatIntegrand P t z).continuous
  have hFW : Integrable (fun q : ℝ => Fy (verticalLinePoint c q)) :=
    integrable_gaussianInverseHeatIntegrand_vertical P ht y c
  have hRM : Measurable R := by
    have hCut : MeasurableSet {ζ : ℂ | (γ.path ζ.im).re < ζ.re} :=
      measurableSet_lt ((Complex.continuous_re.comp (γ.continuous_path.comp Complex.continuous_im)).measurable)
        Complex.continuous_re.measurable
    exact Measurable.ite hCut (hFyC.measurable.div hFzC.measurable) measurable_const
  have hLNode (i : Fin n) : (x i:ℂ) ∉ Γ.lower.path '' Icc a b :=
    realNode_not_mem_arc (hInside i) Γ.lower_start Γ.lower_end (fun q hq => (Γ.lower_im_neg q hq).ne)
  have hUNode (i : Fin n) : (x i:ℂ) ∉ Γ.upper.path '' Icc a b :=
    realNode_not_mem_arc (hInside i) Γ.upper_start Γ.upper_end (fun q hq => (Γ.upper_im_pos q hq).ne')
  have hSide {δ : DysonContourArc a b} (hRe : ∀ q ∈ Icc a b, (δ.path q).re ≤ b)
      (hNode : ∀ i, (x i:ℂ) ∉ δ.path '' Icc a b)
      (hCross : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc a b)),
        (γ.path (δ.path q).im).re ≠ (δ.path q).re) :
      δ.integral G = I*δ.integral V-C*δ.integral R := by
    let ν := (volume : Measure ℝ).restrict (Ioc a b)
    have hNe (q : ℝ) (hq : q ∈ Icc a b) : Fz (δ.path q) ≠ 0 :=
      gaussianInverseHeatIntegrand_ne_zero_of_not_start x t z (δ.path q)
        (fun i he => hNode i (he ▸ mem_image_of_mem _ hq))
    have hInvC : ContinuousOn (fun ζ => (Fz ζ)⁻¹) (δ.path '' Icc a b) := by
      apply hFzC.continuousOn.inv₀
      rintro ζ ⟨q,hq,rfl⟩
      exact hNe q hq
    have hVI : Integrable (fun q => δ.velocity q*V (δ.path q)) ν :=
      (δ.integral_vertical_simplePole_swap_all hab.le hRe hc Fy (fun ζ => (Fz ζ)⁻¹) hInvC hFW).2.2
    have hBaseC : ContinuousOn (fun ζ => Fy ζ/Fz ζ) (δ.path '' Icc a b) := by
      apply hFyC.continuousOn.div hFzC.continuousOn
      rintro ζ ⟨q,hq,rfl⟩
      exact hNe q hq
    have hBaseInt : IntervalIntegrable (fun q => δ.velocity q*(Fy (δ.path q)/Fz (δ.path q))) volume a b :=
      δ.intervalIntegrable_integrand hab.le (f := fun ζ : ℂ => Fy ζ/Fz ζ) hBaseC
    have hBaseI : Integrable (fun q => δ.velocity q*(Fy (δ.path q)/Fz (δ.path q))) ν :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) hab.le).mp hBaseInt
    have hPathM : AEMeasurable δ.path ν :=
      ((δ.continuousOn_path.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).aemeasurable
    have hVelI : Integrable δ.velocity ν :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp δ.intervalIntegrable_velocity
    have hRMeas : AEStronglyMeasurable (fun q => δ.velocity q*R (δ.path q)) ν :=
      (hVelI.aestronglyMeasurable.aemeasurable.mul (hRM.comp_aemeasurable hPathM)).aestronglyMeasurable
    have hRI : Integrable (fun q => δ.velocity q*R (δ.path q)) ν := by
      apply hBaseI.norm.mono' hRMeas
      exact ae_of_all _ fun q => by dsimp only [R]; split_ifs <;> simp; positivity
    have hAE : (fun q => δ.velocity q*G (δ.path q)) =ᵐ[ν]
        (fun q => I*(δ.velocity q*V (δ.path q))-C*(δ.velocity q*R (δ.path q))) := by
      filter_upwards [hCross,ae_restrict_mem measurableSet_Ioc] with q hq hRange
      let ζ := δ.path q
      have hζc : ζ.re < c := (hRe q (Ioc_subset_Icc_self hRange)).trans_lt hc
      have hEq := integral_gaussian_verticalGraph_simplePole_sub_eq γ hB hVel hM P ht y c ζ hq hζc
      change I*(∫ s : ℝ, Fy (verticalLinePoint c s)/(verticalLinePoint c s-ζ))-
        (∫ s : ℝ, γ.velocity s*(Fy (γ.path s)/(γ.path s-ζ))) =
        if (γ.path ζ.im).re < ζ.re then C*Fy ζ else 0 at hEq
      change δ.velocity q*((Fz ζ)⁻¹*∫ s : ℝ, γ.velocity s*(Fy (γ.path s)/(γ.path s-ζ))) =
        I*(δ.velocity q*((Fz ζ)⁻¹*∫ s : ℝ, Fy (verticalLinePoint c s)/(verticalLinePoint c s-ζ)))-
        C*(δ.velocity q*(if (γ.path ζ.im).re < ζ.re then Fy ζ/Fz ζ else 0))
      by_cases h : (γ.path ζ.im).re < ζ.re
      · rw [if_pos h] at hEq ⊢
        simp only [div_eq_mul_inv] at hEq ⊢
        linear_combination -δ.velocity q*(Fz ζ)⁻¹*hEq
      · rw [if_neg h] at hEq ⊢
        linear_combination -δ.velocity q*(Fz ζ)⁻¹*hEq
    have hGI : Integrable (fun q => δ.velocity q*G (δ.path q)) ν :=
      ((hVI.const_mul I).sub (hRI.const_mul C)).congr hAE.symm
    unfold DysonContourArc.integral
    simp_rw [intervalIntegral.integral_of_le hab.le]
    change (∫ q, δ.velocity q*G (δ.path q) ∂ν) =
      I*(∫ q, δ.velocity q*V (δ.path q) ∂ν)-C*(∫ q, δ.velocity q*R (δ.path q) ∂ν)
    rw [integral_congr_ae hAE,integral_sub (hVI.const_mul I) (hRI.const_mul C),integral_const_mul,integral_const_mul]
  have hGL := hSide Γ.lower_re_le hLNode hCrossL
  have hGU := hSide Γ.upper_re_le hUNode hCrossU
  have hGlobal : Γ.integral G = I*Γ.integral V-C*Γ.integral R := by
    unfold DysonEnclosingContour.integral dysonTwoArcIntegral
    rw [hGL,hGU]
    ring
  have hV : Γ.integral V = (2*Real.pi:ℂ)*Γ.integral R-I*Γ.integral G := by
    have hEq : I*Γ.integral V = Γ.integral G+C*Γ.integral R := by linear_combination -hGlobal
    calc
      _ = (-I)*(I*Γ.integral V) := by simp [← mul_assoc]
      _ = (-I)*(Γ.integral G+C*Γ.integral R) := by rw [hEq]
      _ = _ := by dsimp only [C]; ring_nf; simp [Complex.I_sq]
  rw [dysonDeformedKernel_eq_enclosingVertical_simplePole hab Γ ht hx hInside y z hc]
  change ((2*Real.pi*t:ℝ):ℂ)⁻¹*C⁻¹*Γ.integral V = _
  rw [hV]

end
end AggarwalHuang

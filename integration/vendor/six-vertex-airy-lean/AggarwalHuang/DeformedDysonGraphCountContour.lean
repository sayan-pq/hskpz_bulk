import AggarwalHuang.DeformedDysonEnclosingCountContour
import AggarwalHuang.GaussianVerticalGraphCrossing
import AggarwalHuang.VerticalGraphIntegrationByParts

/-!
# The deformed count mean on a bounded descent graph
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory
open scoped Interval

noncomputable section

set_option maxHeartbeats 1000000

/-- Moving the count contour onto any bounded Gaussian descent graph
separates the exact pole residue from a simple-pole remainder. -/
theorem deformedDysonCountMean_eq_verticalGraph_contour {a b : ℝ} (hab : a<b)
    (Γ : DysonEnclosingContour a b) (γ : VerticalGraph) {B M : ℝ}
    (hB : ∀ q, |(γ.path q).re|≤B)
    (hVel : AEStronglyMeasurable γ.velocity volume) (hM : ∀ q, ‖γ.velocity q‖≤M)
    {n : ℕ} [Nonempty (Fin n)] {t r c : ℝ}
    (ht : 0<t) (hr : 0<r) (hc : max b r<c) {x : Fin n → ℝ}
    (hx : StrictMono x) (hInside : ∀ i, x i∈Ioo a b) (hR : ∀ i, |x i|<r) (y : ℝ)
    (hCrossL : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc a b)),
      (γ.path (Γ.lower.path q).im).re≠(Γ.lower.path q).re)
    (hCrossU : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc a b)),
      (γ.path (Γ.upper.path q).im).re≠(Γ.upper.path q).re) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
    let R (z : ℂ) := if (γ.path z.im).re<z.re then (F z)⁻¹*deriv F z else 0
    (deformedDysonCountMean t x y:ℂ) =
      (2*Real.pi*I:ℂ)⁻¹*Γ.integral R-
        ((4*Real.pi^2:ℝ):ℂ)⁻¹*Γ.integral (fun z =>
          (F z)⁻¹*∫ q : ℝ, γ.velocity q*(deriv F (γ.path q)/(γ.path q-z))) := by
  intro F R
  let P := dysonStartingPolynomial x
  let V (z : ℂ) := (F z)⁻¹*∫ q : ℝ, F ((c:ℂ)+(q:ℂ)*I)/(((c:ℂ)+(q:ℂ)*I)-z)^2
  let G (z : ℂ) := (F z)⁻¹*∫ q : ℝ, γ.velocity q*(deriv F (γ.path q)/(γ.path q-z))
  let C : ℂ := 2*Real.pi*I
  let K : ℂ := ((2*Real.pi:ℝ):ℂ)⁻¹*C⁻¹
  have hcB : b<c := (le_max_left _ _).trans_lt hc
  have hFC : Continuous F := (differentiable_gaussianInverseHeatIntegrand P t y).continuous
  have hDC : Continuous (deriv F) := continuous_gaussianInverseHeatIntegrand_deriv P t y
  have hRM : Measurable R := by
    have hCut : MeasurableSet {z : ℂ | (γ.path z.im).re<z.re} :=
      measurableSet_lt ((Complex.continuous_re.comp (γ.continuous_path.comp Complex.continuous_im)).measurable)
        Complex.continuous_re.measurable
    exact Measurable.ite hCut (hFC.measurable.inv.mul hDC.measurable) measurable_const
  have hLNode (i : Fin n) : (x i:ℂ)∉Γ.lower.path '' Icc a b :=
    realNode_not_mem_arc (hInside i) Γ.lower_start Γ.lower_end
      (fun q hq => (Γ.lower_im_neg q hq).ne)
  have hUNode (i : Fin n) : (x i:ℂ)∉Γ.upper.path '' Icc a b :=
    realNode_not_mem_arc (hInside i) Γ.upper_start Γ.upper_end
      (fun q hq => (Γ.upper_im_pos q hq).ne')
  have hSide {δ : DysonContourArc a b} (hRe : ∀ q∈Icc a b, (δ.path q).re≤b)
      (hNode : ∀ i, (x i:ℂ)∉δ.path '' Icc a b)
      (hCross : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc a b)),
        (γ.path (δ.path q).im).re≠(δ.path q).re) :
      δ.integral G=I*δ.integral V-C*δ.integral R := by
    let ν := (volume : Measure ℝ).restrict (Ioc a b)
    have hNe (q : ℝ) (hq : q∈Icc a b) : F (δ.path q)≠0 :=
      gaussianInverseHeatIntegrand_ne_zero_of_not_start x t y (δ.path q)
        (fun i he => hNode i (he ▸ mem_image_of_mem _ hq))
    have hVI : Integrable (fun q => δ.velocity q*V (δ.path q)) ν :=
      δ.integrableOn_vertical_doublePole_outer hab.le hRe hcB P ht y hNe
    have hBaseC : ContinuousOn (fun z : ℂ => (F z)⁻¹*deriv F z) (δ.path '' Icc a b) := by
      apply (hFC.continuousOn.inv₀ _).mul hDC.continuousOn
      rintro z ⟨q,hq,rfl⟩
      exact hNe q hq
    have hBaseI : Integrable (fun q => δ.velocity q*((F (δ.path q))⁻¹*deriv F (δ.path q))) ν :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (μ:=volume) hab.le).1
        (δ.intervalIntegrable_integrand hab.le (f:=fun z => (F z)⁻¹*deriv F z) hBaseC)
    have hPathM : AEMeasurable δ.path ν :=
      ((δ.continuousOn_path.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).aemeasurable
    have hVelI : Integrable δ.velocity ν :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 δ.intervalIntegrable_velocity
    have hRMeas' : AEStronglyMeasurable (fun q => δ.velocity q*R (δ.path q)) ν :=
      (hVelI.aestronglyMeasurable.aemeasurable.mul
        (hRM.comp_aemeasurable hPathM)).aestronglyMeasurable
    have hRI : Integrable (fun q => δ.velocity q*R (δ.path q)) ν := by
      apply hBaseI.norm.mono' hRMeas'
      exact ae_of_all _ fun q => by
        unfold R
        split_ifs <;> simp [norm_mul]
        positivity
    have hAE : (fun q => δ.velocity q*G (δ.path q)) =ᶠ[ae ν]
        (fun q => I*(δ.velocity q*V (δ.path q))-C*(δ.velocity q*R (δ.path q))) := by
      have hIn : ∀ᵐ q ∂ν, q∈Ioc a b := ae_restrict_mem measurableSet_Ioc
      filter_upwards [hCross,hIn] with q hq hRange
      let z := δ.path q
      have hzc : z.re<c := (hRe q (Ioc_subset_Icc_self hRange)).trans_lt hcB
      have hEq := integral_gaussian_verticalGraph_doublePole_sub_eq γ hB hVel hM P ht y c z hq hzc
      rw [integral_gaussian_verticalGraph_doublePole_eq_deriv_singlePole γ hB hVel hM P ht y z hq] at hEq
      change I*(∫ s : ℝ, F ((c:ℂ)+(s:ℂ)*I)/(((c:ℂ)+(s:ℂ)*I)-z)^2)-
        (∫ s : ℝ, γ.velocity s*(deriv F (γ.path s)/(γ.path s-z))) =
        if (γ.path z.im).re<z.re then C*deriv F z else 0 at hEq
      change δ.velocity q*((F z)⁻¹*∫ s : ℝ, γ.velocity s*(deriv F (γ.path s)/(γ.path s-z))) =
        I*(δ.velocity q*((F z)⁻¹*∫ s : ℝ, F ((c:ℂ)+(s:ℂ)*I)/(((c:ℂ)+(s:ℂ)*I)-z)^2))-
        C*(δ.velocity q*(if (γ.path z.im).re<z.re then (F z)⁻¹*deriv F z else 0))
      by_cases h : (γ.path z.im).re<z.re
      · rw [if_pos h] at hEq ⊢
        linear_combination -δ.velocity q*(F z)⁻¹*hEq
      · rw [if_neg h] at hEq ⊢
        linear_combination -δ.velocity q*(F z)⁻¹*hEq
    have hGI : Integrable (fun q => δ.velocity q*G (δ.path q)) ν :=
      ((hVI.const_mul I).sub (hRI.const_mul C)).congr hAE.symm
    unfold DysonContourArc.integral
    simp_rw [intervalIntegral.integral_of_le hab.le]
    change (∫ q, δ.velocity q*G (δ.path q) ∂ν)=I*(∫ q, δ.velocity q*V (δ.path q) ∂ν)-
      C*(∫ q, δ.velocity q*R (δ.path q) ∂ν)
    rw [integral_congr_ae hAE,integral_sub (hVI.const_mul I) (hRI.const_mul C),integral_const_mul,integral_const_mul]
  have hGL := hSide Γ.lower_re_le hLNode hCrossL
  have hGU := hSide Γ.upper_re_le hUNode hCrossU
  have hGlobal : Γ.integral G=I*Γ.integral V-C*Γ.integral R := by
    unfold DysonEnclosingContour.integral dysonTwoArcIntegral
    rw [hGL,hGU]
    ring
  have hV : Γ.integral V=(-I)*Γ.integral G+(2*Real.pi:ℂ)*Γ.integral R := by
    have hEq : I*Γ.integral V=Γ.integral G+C*Γ.integral R := by linear_combination -hGlobal
    calc
      _ = (-I)*(I*Γ.integral V) := by simp [← mul_assoc]
      _ = (-I)*(Γ.integral G+C*Γ.integral R) := by rw [hEq]
      _ = _ := by unfold C; ring_nf; simp [Complex.I_sq]
  rw [deformedDysonCountMean_eq_enclosingContour hab Γ ht hr hc hx hInside hR y]
  rw [← mul_assoc]
  change K*Γ.integral V=_
  rw [hV,mul_add]
  have hKG : K*(-I)= -((4*Real.pi^2:ℝ):ℂ)⁻¹ := by
    unfold K C
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,Complex.I_ne_zero]
    norm_num [Complex.I_sq]
  have hKR : K*(2*Real.pi:ℂ)=C⁻¹ := by
    unfold K
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [← mul_assoc,← mul_assoc,hKG,hKR]
  ring

end
end AggarwalHuang

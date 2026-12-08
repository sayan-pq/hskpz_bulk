import AggarwalHuang.SmallSupportDysonFarCountBounds
import AggarwalHuang.SmallSupportDysonAscentGeometry
import AggarwalHuang.GaussianTailRemainderBound

/-!
# Actual uniform outer-tail bounds at every point of the ascent contour
-/

namespace AggarwalHuang

open Set Complex MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000

theorem smallSupport_dysonPairAscentPoint_ne_node {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v : ℝ} (hu : 0≤u) (hv : 0<v) (hv' : v≤1/16)
    (hM : dysonHeightMass x u v=criticalCount m) (z : ℂ) (hz : dysonPairAscentPoint u v z)
    (i : Fin (m+1)) : z≠(x i:ℂ) := by
  have hU := (smallSupport_dysonRightSaddle_bounds hx hu hv hv' hM).1
  have hS : (9/10:ℝ)≤u-1/16+v/2 := by linarith only [hU.1,hv]
  intro he
  rcases hz with hz | hz
  · rw [he,Complex.ofReal_re,Complex.ofReal_im,zero_pow (by decide : 2≠0),add_zero] at hz
    have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤9/10) hS 2
    have h2 := pow_le_pow_left₀ (abs_nonneg (x i)) (hx i) 2
    rw [sq_abs] at h2
    nlinarith only [hz.2,h1,h2]
  · rw [he,Complex.ofReal_re] at hz
    linarith only [hz.1.1,(abs_le.mp (hx i)).2,hS]

/-- The complete upper outer tail has a fixed integral bound at every
actual circle-or-line point of the ascent contour. -/
theorem norm_integral_smallSupport_graph_positive_tail_of_ascentPoint_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v : ℝ}
    (hu : 0≤u) (hv : 0<v) (hv' : v≤1/16)
    (hM : dysonHeightMass x u v=criticalCount m) (z : ℂ) (hz : dysonPairAscentPoint u v z) :
    let N := criticalCount m
    let t := N⁻¹
    let y := dysonGraphEdge t x u v
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
    let γ := dysonPairDescentGraph u v
    let f (a : ℝ) := γ.velocity a*((F z)⁻¹*deriv F (γ.path a)/(γ.path a-z))
    IntegrableOn f (Ioi (1/8:ℝ)) ∧ ‖∫ a in Ioi (1/8:ℝ), f a‖≤41369600 := by
  apply norm_integral_smallSupport_graph_simplePole_positive_tail_le hx hu hv hv' hM z
    (smallSupport_dysonPairAscentPoint_ne_node hx hu hv hv' hM z hz)
  · intro a ha
    apply dysonPairAscentPoint_far_descent_separation hv'
    · rw [abs_of_nonneg (by linarith only [show (1/8:ℝ)<a from ha])]
      exact (show (1/8:ℝ)<a from ha).le
    · exact hz
  · exact smallSupport_finiteDysonPhase_ascentPoint_ge_saddle hx hu hv hv' hM z hz

theorem norm_integral_smallSupport_graph_negative_tail_of_ascentPoint_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v : ℝ}
    (hu : 0≤u) (hv : 0<v) (hv' : v≤1/16)
    (hM : dysonHeightMass x u v=criticalCount m) (z : ℂ) (hz : dysonPairAscentPoint u v z) :
    let N := criticalCount m
    let t := N⁻¹
    let y := dysonGraphEdge t x u v
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
    let γ := dysonPairDescentGraph u v
    let f (a : ℝ) := γ.velocity a*((F z)⁻¹*deriv F (γ.path a)/(γ.path a-z))
    IntegrableOn f (Iic (-1/8:ℝ)) ∧ ‖∫ a in Iic (-1/8:ℝ), f a‖≤41369600 := by
  intro N t y F γ f
  have hN : 1≤N := by
    unfold N criticalCount
    exact_mod_cast Nat.le_add_left 1 m
  have hVelM : Measurable γ.velocity :=
    (Complex.measurable_ofReal.comp measurable_dysonPairDescentRealVelocity).add_const I
  have hFM : Measurable (deriv F) := (continuous_gaussianInverseHeatIntegrand_deriv _ _ _).measurable
  have hPathM := γ.continuous_path.measurable
  have hfM : Measurable f :=
    hVelM.mul ((measurable_const.mul (hFM.comp hPathM)).div (hPathM.sub_const z))
  have hBound : ∀ a∈Ioi (1/8:ℝ), ‖f (-a)‖≤
      64*(N*(a+7)*Real.exp (-(N/50)*(a^2-(1/8:ℝ)^2))) := by
    intro a ha
    have ha' : 0≤a := (by norm_num : (0:ℝ)≤1/8).trans (show 1/8<a from ha).le
    have hAbs : (1/8:ℝ)≤|-a| := by rw [abs_neg,abs_of_nonneg ha']; exact (show 1/8<a from ha).le
    have hSep := dysonPairAscentPoint_far_descent_separation hv' hAbs z hz
    have hAscent := smallSupport_finiteDysonPhase_ascentPoint_ge_saddle hx hu hv hv' hM z hz
    have h := norm_smallSupport_graph_simplePole_vertical_tail_le hx hu hv hv' hM hAbs z
      (smallSupport_dysonPairAscentPoint_ne_node hx hu hv hv' hM z hz) hSep hAscent
    change ‖f (-a)‖≤64*(N*(|-a|+7)*Real.exp (-(N/50)*((-a)^2-(1/8:ℝ)^2))) at h
    simpa only [abs_neg,abs_of_nonneg ha',neg_sq] using h
  obtain ⟨hI,hInt⟩ := norm_integral_le_of_gaussian_descent_tail hN (by norm_num : (0:ℝ)≤64)
    (fun a => f (-a)) (hfM.comp measurable_neg |>.aestronglyMeasurable)
    ((ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono hBound)
  have hIio : IntegrableOn f (Iio (-(1/8):ℝ)) := by
    have hI' : IntegrableOn (fun a : ℝ => f (-a)) (Ioi (-(-(1/8:ℝ)))) := by
      rw [neg_neg]
      exact hI
    have hJ : IntegrableOn (fun a : ℝ => f (-(-a))) (Iio (-(1/8):ℝ)) :=
      hI'.comp_neg_Iio (c:=-(1/8:ℝ))
    convert hJ using 1
    funext a
    rw [neg_neg]
  have hIic : IntegrableOn f (Iic (-1/8:ℝ)) := by
    simpa only [neg_div] using (Iff.mpr integrableOn_Iic_iff_integrableOn_Iio hIio)
  have hEq := integral_comp_neg_Ioi (1/8:ℝ) f
  rw [hEq] at hInt
  refine ⟨hIic,?_⟩
  convert hInt using 1 <;> norm_num

end
end AggarwalHuang

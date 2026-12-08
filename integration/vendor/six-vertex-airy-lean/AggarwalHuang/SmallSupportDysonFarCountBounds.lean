import AggarwalHuang.DysonCountPhaseFactor
import AggarwalHuang.DysonPairFarSeparation
import AggarwalHuang.SmallSupportDysonPhaseDerivative
import AggarwalHuang.SmallSupportDysonDescentPhase
import AggarwalHuang.DysonGaussianTailRemainder

/-!
# Pointwise bounds for the nonlocal count-contour remainder
-/

namespace AggarwalHuang

open Set Complex MeasureTheory

noncomputable section

theorem norm_smallSupport_graph_simplePole_le {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v a D : ℝ}
    (hu : 0≤u) (hv : 0<v) (hv' : v≤1/16)
    (hM : dysonHeightMass x u v=criticalCount m) (z : ℂ)
    (hz : ∀ i, z≠(x i:ℂ))
    (hSep : (1/32:ℝ)≤‖(dysonPairDescentGraph u v).path a-z‖)
    (hPhase : (finiteDysonPhase (criticalCount m)⁻¹
      (dysonGraphEdge (criticalCount m)⁻¹ x u v) x ((dysonPairDescentGraph u v).path a)-
      finiteDysonPhase (criticalCount m)⁻¹ (dysonGraphEdge (criticalCount m)⁻¹ x u v) x z).re≤D) :
    let N := criticalCount m
    let t := N⁻¹
    let y := dysonGraphEdge t x u v
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
    let γ := dysonPairDescentGraph u v
    ‖γ.velocity a*((F z)⁻¹*deriv F (γ.path a)/(γ.path a-z))‖≤
      64*N*(|a|+7)*Real.exp D := by
  intro N t y F γ
  let w := γ.path a
  have hN : 0<N := criticalCount_pos m
  have ht : 0<t := inv_pos.mpr hN
  have hU := (smallSupport_dysonRightSaddle_bounds hx hu hv hv' hM).1
  have hWR : w.re=dysonPairDescentReal u v a := by
    simp [w,γ,dysonPairDescentGraph,Complex.add_re,Complex.mul_re]
  have hBounds := dysonPairDescentReal_bounds u v a
  have hSlit (i : Fin (m+1)) : w-(x i:ℂ)∈Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.2
    left
    rw [Complex.sub_re,Complex.ofReal_re,hWR]
    linarith only [hBounds.1,hU.1,hv',(abs_le.mp (hx i)).2]
  have hFactor := gaussianInverseHeat_simplePole_eq_phaseDerivative x ht y w z hSlit hz
  change (F z)⁻¹*deriv F w/(w-z) =
    ((w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹)/(w-z)*
      Complex.exp (finiteDysonPhase t y x w-finiteDysonPhase t y x z) at hFactor
  rw [hFactor,norm_mul,norm_mul,norm_div,Complex.norm_exp]
  have hDeriv := norm_smallSupport_finiteDysonPhaseDeriv_descentGraph_le hx hu hv hv' hM a
  change ‖(w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹‖≤N*(|a|+7) at hDeriv
  have hQuot : ‖(w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹‖/‖w-z‖≤32*N*(|a|+7) := by
    have hPos : 0<‖w-z‖ := (by norm_num : (0:ℝ)<1/32).trans_le hSep
    apply (div_le_iff₀ hPos).2
    have h := mul_le_mul_of_nonneg_left hSep (show 0≤32*N*(|a|+7) by positivity)
    nlinarith only [h,hDeriv]
  have hExp := Real.exp_le_exp.mpr hPhase
  have hVel := norm_dysonPairDescentGraph_velocity_le u v a
  change ‖γ.velocity a‖≤2 at hVel
  exact (mul_le_mul hVel
    (mul_le_mul hQuot hExp (Real.exp_nonneg _) (by positivity))
    (mul_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_nonneg _))
    (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

/-- The compact-versus-circular part of the remainder has a uniform
pointwise bound after its exponential phase loss. -/
theorem norm_smallSupport_graph_simplePole_circle_le {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v a : ℝ} (hu : 0≤u) (hv : 0<v) (hv' : v≤1/16)
    (hM : dysonHeightMass x u v=criticalCount m) (ha : |a|≤(1/8:ℝ)) (z : ℂ)
    (hz : ∀ i, z≠(x i:ℂ)) (hRe : z.re≤u-1/16+v/2)
    (hCircle : z.re^2+z.im^2=(u-1/16+v/2)^2+(1/8:ℝ)^2) :
    let N := criticalCount m
    let t := N⁻¹
    let y := dysonGraphEdge t x u v
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
    let γ := dysonPairDescentGraph u v
    ‖γ.velocity a*((F z)⁻¹*deriv F (γ.path a)/(γ.path a-z))‖≤31457280 := by
  intro N t y F γ
  have hN : 0<N := criticalCount_pos m
  have hU := (smallSupport_dysonRightSaddle_bounds hx hu hv hv' hM).1
  have hSep := dysonPairDescent_circle_separation hU.1 hv' ha rfl
    (show 0<u-1/16+v/2 by linarith only [hU.1,hv]) z hRe hCircle
  have hW := smallSupport_finiteDysonPhase_descentGraph_le_saddle hx hu hv hv' hM a
  have hZ := smallSupport_finiteDysonPhase_far_circle hx hu hv hv' hM hCircle hRe
  dsimp only at hZ
  rw [Complex.re_add_im] at hZ
  have hPhase : (finiteDysonPhase t y x (γ.path a)-finiteDysonPhase t y x z).re≤-N/61440 := by
    change (finiteDysonPhase t y x (γ.path a)).re≤(finiteDysonPhase t y x ((u:ℂ)+(v:ℂ)*I)).re at hW
    change N/61440≤(finiteDysonPhase t y x z).re-(finiteDysonPhase t y x ((u:ℂ)+(v:ℂ)*I)).re at hZ
    rw [Complex.sub_re]
    linarith only [hW,hZ]
  have h := norm_smallSupport_graph_simplePole_le hx hu hv hv' hM z hz hSep hPhase
  change _≤64*N*(|a|+7)*Real.exp (-N/61440) at h
  have hCoeff : 64*N*(|a|+7)*Real.exp (-N/61440)≤512*N*Real.exp (-N/61440) := by
    have hMul := mul_le_mul_of_nonneg_right ha (show 0≤64*N*Real.exp (-N/61440) by positivity)
    nlinarith only [hMul,hN,Real.exp_pos (-N/61440)]
  have hExp : N*Real.exp (-N/61440)≤61440 := by
    have h1 : N/61440≤Real.exp (N/61440) := by linarith only [Real.add_one_le_exp (N/61440)]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-N/61440))
    rw [← Real.exp_add,show N/61440+-N/61440=0 by ring,Real.exp_zero] at h2
    nlinarith only [h2]
  exact h.trans (hCoeff.trans (by nlinarith only [hExp]))

theorem norm_smallSupport_graph_simplePole_vertical_tail_le {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v a : ℝ}
    (hu : 0≤u) (hv : 0<v) (hv' : v≤1/16)
    (hM : dysonHeightMass x u v=criticalCount m) (ha : (1/8:ℝ)≤|a|) (z : ℂ)
    (hz : ∀ i, z≠(x i:ℂ))
    (hSep : (1/32:ℝ)≤‖(dysonPairDescentGraph u v).path a-z‖)
    (hAscent : (finiteDysonPhase (criticalCount m)⁻¹ (dysonGraphEdge (criticalCount m)⁻¹ x u v) x
      ((u:ℂ)+(v:ℂ)*I)).re≤
        (finiteDysonPhase (criticalCount m)⁻¹ (dysonGraphEdge (criticalCount m)⁻¹ x u v) x z).re) :
    let N := criticalCount m
    let t := N⁻¹
    let y := dysonGraphEdge t x u v
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
    let γ := dysonPairDescentGraph u v
    ‖γ.velocity a*((F z)⁻¹*deriv F (γ.path a)/(γ.path a-z))‖≤
      64*(N*(|a|+7)*Real.exp (-(N/50)*(a^2-(1/8:ℝ)^2))) := by
  intro N t y F γ
  have hN : 0<N := criticalCount_pos m
  have hFar := smallSupport_finiteDysonPhase_far_vertical hx hu hv hv' hM ha
  have hWR : γ.path a=((u+1/16-v/2:ℝ):ℂ)+(a:ℂ)*I := by
    change (dysonPairDescentReal u v a:ℂ)+(a:ℂ)*I=_
    rw [dysonPairDescentReal_eq_constant ha]
  change (finiteDysonPhase t y x (((u+1/16-v/2:ℝ):ℂ)+(a:ℂ)*I)).re-
    (finiteDysonPhase t y x ((u:ℂ)+(v:ℂ)*I)).re≤-N/61440-(N/50)*(a^2-(1/8:ℝ)^2) at hFar
  have hPhase : (finiteDysonPhase t y x (γ.path a)-finiteDysonPhase t y x z).re≤
      -(N/50)*(a^2-(1/8:ℝ)^2) := by
    rw [Complex.sub_re,hWR]
    linarith only [hFar,hAscent,hN]
  exact (norm_smallSupport_graph_simplePole_le hx hu hv hv' hM z hz hSep hPhase).trans_eq (by ring)

/-- Each outer descent tail contributes a uniformly bounded integral
for every point on an ascent contour with uniform separation. -/
theorem norm_integral_smallSupport_graph_simplePole_positive_tail_le {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v : ℝ}
    (hu : 0≤u) (hv : 0<v) (hv' : v≤1/16)
    (hM : dysonHeightMass x u v=criticalCount m) (z : ℂ)
    (hz : ∀ i, z≠(x i:ℂ))
    (hSep : ∀ a∈Ioi (1/8:ℝ), (1/32:ℝ)≤‖(dysonPairDescentGraph u v).path a-z‖)
    (hAscent : (finiteDysonPhase (criticalCount m)⁻¹ (dysonGraphEdge (criticalCount m)⁻¹ x u v) x
      ((u:ℂ)+(v:ℂ)*I)).re≤
        (finiteDysonPhase (criticalCount m)⁻¹ (dysonGraphEdge (criticalCount m)⁻¹ x u v) x z).re) :
    let N := criticalCount m
    let t := N⁻¹
    let y := dysonGraphEdge t x u v
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
    let γ := dysonPairDescentGraph u v
    let f (a : ℝ) := γ.velocity a*((F z)⁻¹*deriv F (γ.path a)/(γ.path a-z))
    IntegrableOn f (Ioi (1/8:ℝ)) ∧ ‖∫ a in Ioi (1/8:ℝ), f a‖≤41369600 := by
  intro N t y F γ f
  have hN : 1≤N := by
    unfold N criticalCount
    exact_mod_cast Nat.le_add_left 1 m
  obtain ⟨hGI,hGInt⟩ := integrableOn_gaussian_descent_tail_prefactor hN
  have hVelM : Measurable γ.velocity :=
    (Complex.measurable_ofReal.comp measurable_dysonPairDescentRealVelocity).add_const I
  have hFM : Measurable (deriv F) := (continuous_gaussianInverseHeatIntegrand_deriv _ _ _).measurable
  have hPathM := γ.continuous_path.measurable
  have hMeas : AEStronglyMeasurable f ((volume : Measure ℝ).restrict (Ioi (1/8:ℝ))) :=
    (hVelM.mul ((measurable_const.mul (hFM.comp hPathM)).div (hPathM.sub_const z))).aestronglyMeasurable
  have hBound : ∀ a∈Ioi (1/8:ℝ), ‖f a‖≤
      64*(N*(a+7)*Real.exp (-(N/50)*(a^2-(1/8:ℝ)^2))) := by
    intro a ha
    have ha' : 0≤a := (by norm_num : (0:ℝ)≤1/8).trans (show 1/8<a from ha).le
    have h := norm_smallSupport_graph_simplePole_vertical_tail_le hx hu hv hv' hM
      (by rw [abs_of_nonneg ha']; exact (show (1/8:ℝ)<a from ha).le) z hz (hSep a ha) hAscent
    simpa only [abs_of_nonneg ha'] using h
  have hAE := (ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono hBound
  have hI : IntegrableOn f (Ioi (1/8:ℝ)) := (hGI.const_mul 64).mono' hMeas hAE
  refine ⟨hI,(norm_integral_le_of_norm_le (hGI.const_mul 64) hAE).trans ?_⟩
  rw [integral_const_mul]
  nlinarith only [hGInt]

end
end AggarwalHuang

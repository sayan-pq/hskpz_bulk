import AggarwalHuang.DysonMorseCrossLocalCount
import AggarwalHuang.DysonTiltedEnclosingContour

/-!
# Actual contour arcs supplied by the inverse Dyson Morse chart

The local rays are packaged in the same contour API as the global Dyson
deformations. In particular, the local count bounds include the derivatives
of the actual curved arcs, rather than only their unweighted images.
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped ComplexConjugate Topology

noncomputable section

theorem continuousOn_dysonMorse_inverse_ray_velocity {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) {G : OpenPartialHomeomorph ℂ ℂ}
    (hSrc : G.source = Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (d : ℂ) (hd : ‖d‖ = 1) :
    let C := dysonSaddleMorseCoordinate x t u v
    ContinuousOn (fun q : ℝ => d*(deriv C (G.symm ((q:ℂ)*d)))⁻¹)
      (Icc (-v/1600) (v/1600)) := by
  intro C
  let J := Icc (-v/1600) (v/1600)
  let s := (u:ℂ)+(v:ℂ)*I
  have hMem (q : ℝ) (hq : q ∈ J) : (q:ℂ)*d ∈ G.target := by
    apply hTarget
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,hd,mul_one]
    exact abs_le.mpr ⟨by simpa only [neg_div] using hq.1,hq.2⟩
  have hW (q : ℝ) (hq : q ∈ J) : G.symm ((q:ℂ)*d) ∈ Metric.ball s (v/400) := by
    rw [← hSrc]
    exact G.map_target (hMem q hq)
  have hW' (q : ℝ) (hq : q ∈ J) : G.symm ((q:ℂ)*d) ∈ Metric.ball s (v/100) := by
    have h := Metric.mem_ball.mp (hW q hq)
    apply Metric.mem_ball.mpr
    linarith only [h,hv]
  have hPath : ContinuousOn (fun q : ℝ => G.symm ((q:ℂ)*d)) J :=
    G.continuousOn_symm.comp (by fun_prop) hMem
  have hDiff := (dysonSaddleMorseCoordinate_properties x ht hv hMass).1
  have hDeriv : ContinuousOn (deriv C) (Metric.ball s (v/100)) :=
    (hDiff.deriv Metric.isOpen_ball).continuousOn
  have hComp : ContinuousOn (fun q : ℝ => deriv C (G.symm ((q:ℂ)*d))) J :=
    hDeriv.comp hPath hW'
  apply continuousOn_const.mul (hComp.inv₀ ?_)
  intro q hq
  have hE := norm_deriv_dysonSaddleMorseCoordinate_sub_one_le x ht hv hMass (hW q hq)
  change ‖deriv C (G.symm ((q:ℂ)*d))-1‖ ≤ (1/8:ℝ) at hE
  intro he
  rw [he,zero_sub,norm_neg,norm_one] at hE
  norm_num at hE

/-- A genuine curved steep ray, with its actual integrable velocity. -/
def dysonMorseRayArc {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source = Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (d : ℂ) (hd : ‖d‖ = 1) : DysonContourArc (-v/1600) (v/1600) where
  path q := G.symm ((q:ℂ)*d)
  velocity q := d*(deriv (dysonSaddleMorseCoordinate x t u v) (G.symm ((q:ℂ)*d)))⁻¹
  continuousOn_path := G.continuousOn_symm.comp (by fun_prop) (by
    intro q hq
    apply hTarget
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,hd,mul_one]
    exact abs_le.mpr ⟨by simpa only [neg_div] using hq.1,hq.2⟩)
  hasDerivWithinAt_path q hq :=
    (hasDerivAt_dysonMorse_inverse_ray x ht hv hMass hG hSrc hTarget d hd
      (abs_le.mpr ⟨by simpa only [neg_div] using hq.1.le,hq.2.le⟩)).hasDerivWithinAt
  intervalIntegrable_velocity := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith only [hv] : -v/1600 ≤ v/1600)]
    exact continuousOn_dysonMorse_inverse_ray_velocity x ht hv hMass hSrc hTarget d hd

theorem norm_dysonMorseRayArc_velocity_le {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source = Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (d : ℂ) (hd : ‖d‖ = 1) {q : ℝ} (hq : q ∈ Icc (-v/1600) (v/1600)) :
    ‖(dysonMorseRayArc x ht hv hMass G hG hSrc hTarget d hd).velocity q‖ ≤ 2 := by
  have hMem : (q:ℂ)*d ∈ G.target := hTarget (by
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,hd,mul_one]
    exact abs_le.mpr ⟨by simpa only [neg_div] using hq.1,hq.2⟩)
  change ‖d*(deriv (dysonSaddleMorseCoordinate x t u v) (G.symm ((q:ℂ)*d)))⁻¹‖ ≤ 2
  rw [norm_mul,hd,one_mul]
  exact (dysonSaddleMorse_inverse_derivative_bound x ht hv hMass hG hSrc hMem).2

/-- Fubini in the native arc API, under integrability of the weighted product.
The order is outer ascent and inner descent, as in the count contour identity. -/
theorem DysonContourArc.integral_integral_eq_square {a b : ℝ} (hab : a ≤ b)
    (δ γ : DysonContourArc a b) (f : ℂ → ℂ → ℂ)
    (hI : Integrable (((Icc a b) ×ˢ (Icc a b)).indicator
      (fun p : ℝ × ℝ => δ.velocity p.1*γ.velocity p.2*f (δ.path p.1) (γ.path p.2)))
      ((volume : Measure ℝ).prod volume)) :
    γ.integral (fun z => δ.integral (fun w => f w z)) =
      ∫ p : ℝ × ℝ, (((Icc a b) ×ˢ (Icc a b)).indicator
        (fun p : ℝ × ℝ => δ.velocity p.1*γ.velocity p.2*f (δ.path p.1) (γ.path p.2))) p
        ∂((volume : Measure ℝ).prod volume) := by
  let F (p : ℝ × ℝ) := δ.velocity p.1*γ.velocity p.2*f (δ.path p.1) (γ.path p.2)
  have hJ : MeasurableSet ((Icc a b) ×ˢ (Icc a b)) := measurableSet_Icc.prod measurableSet_Icc
  have hFI : Integrable F ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) := by
    rw [Measure.prod_restrict]
    exact (integrable_indicator_iff hJ).mp hI
  change _ = ∫ p : ℝ × ℝ, (((Icc a b) ×ˢ (Icc a b)).indicator F) p ∂_
  rw [integral_indicator hJ,← Measure.prod_restrict,integral_prod_symm F hFI]
  unfold DysonContourArc.integral
  simp_rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc,
    ← integral_const_mul]
  congr 1
  funext r
  congr 1
  funext q
  dsimp only [F]
  ring

/-- The source-independent local estimates apply directly to the native count
contour integral, for both the upper and lower ascent segments. -/
theorem norm_dysonMorseRayArc_count_integrals_le {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source = Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (b c : ℂ) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hOrth : b = I*c)
    (hDes : dysonSaddleHessian x u v*b^2 = -(‖dysonSaddleHessian x u v‖:ℂ))
    (hAsc : dysonSaddleHessian x u v*c^2 = (‖dysonSaddleHessian x u v‖:ℂ)) :
    let δ := dysonMorseRayArc x ht hv hMass G hG hSrc hTarget b hb
    let γ := dysonMorseRayArc x ht hv hMass G hG hSrc hTarget c hc
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
    ‖γ.integral (fun z => δ.integral (fun w => (F z)⁻¹*deriv F w/(w-z)))‖ ≤ 8*Real.pi ∧
      ‖γ.conjugate.integral (fun z => δ.integral (fun w => (F z)⁻¹*deriv F w/(w-z)))‖ ≤ 8*Real.pi := by
  intro δ γ F
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let J := (Icc (-v/1600) (v/1600)) ×ˢ (Icc (-v/1600) (v/1600))
  let f := fun w z : ℂ => (F z)⁻¹*deriv F w/(w-z)
  have hab : -v/1600 ≤ v/1600 := by linarith only [hv]
  obtain ⟨hI,hB⟩ := norm_integral_dysonMorseLocalCount_le x ht hv hMass G hG hSrc hTarget
    b c hb hc hOrth hDes hAsc
  obtain ⟨hIC,hBC⟩ := norm_integral_dysonMorseCrossLocalCount_le x ht hv hMass G hG hSrc hTarget
    b c hb hc hDes hAsc
  have hEq : J.indicator (fun p : ℝ × ℝ =>
      δ.velocity p.1*γ.velocity p.2*f (δ.path p.1) (γ.path p.2)) =
      J.indicator (dysonMorseLocalCountIntegrand x t u v G b c) := by
    funext p
    by_cases hp : p ∈ J
    · simp only [indicator_of_mem hp]
      exact (dysonMorseLocalCountIntegrand_eq_actual x ht hv G hSrc hTarget b c hb hc hp).symm
    · simp only [indicator_of_notMem hp]
  have hEqC : J.indicator (fun p : ℝ × ℝ =>
      δ.velocity p.1*γ.conjugate.velocity p.2*f (δ.path p.1) (γ.conjugate.path p.2)) =
      J.indicator (dysonMorseCrossLocalCountIntegrand x t u v G b c) := by
    funext p
    by_cases hp : p ∈ J
    · simp only [indicator_of_mem hp]
      exact (dysonMorseCrossLocalCountIntegrand_eq_actual x ht hv G hSrc hTarget b c hb hc hp).symm
    · simp only [indicator_of_notMem hp]
  have hIF : Integrable (J.indicator (fun p : ℝ × ℝ =>
      δ.velocity p.1*γ.velocity p.2*f (δ.path p.1) (γ.path p.2))) μ := by
    rw [hEq]
    exact hI
  have hICF : Integrable (J.indicator (fun p : ℝ × ℝ =>
      δ.velocity p.1*γ.conjugate.velocity p.2*f (δ.path p.1) (γ.conjugate.path p.2))) μ := by
    rw [hEqC]
    exact hIC
  constructor
  · change ‖γ.integral (fun z => δ.integral (fun w => f w z))‖ ≤ _
    rw [DysonContourArc.integral_integral_eq_square hab δ γ f hIF,hEq]
    exact hB
  · change ‖γ.conjugate.integral (fun z => δ.integral (fun w => f w z))‖ ≤ _
    rw [DysonContourArc.integral_integral_eq_square hab δ γ.conjugate f hICF,hEqC]
    exact hBC

end
end AggarwalHuang

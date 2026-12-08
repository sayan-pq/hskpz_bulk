import AggarwalHuang.DysonGraphEndpointLogCapPoint
import AggarwalHuang.DysonRadialGraphEndpointLogCapLimit
import AggarwalHuang.DysonGraphCountCauchyReciprocity

/-! # Genuine absolute graph-count mass on remote closing caps tends to zero -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

def dysonGraphBareCapKernel {n : ℕ} (x : Fin n → ℝ) (t E : ℝ) (G : VerticalGraph)
    (U : ℝ) (e : Bool) (y : ℝ) : ℂ :=
  dysonConjugateIf e I*dysonGraphCountIntegrand x t E G (dysonConjugateIf e (verticalLinePoint U y))

theorem dyson_graph_bare_cap_l1_tendsto_zero_of_real_height_ends
    {α : Type*} {l : Filter α} {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (E A : ℝ) (hSource : ∀ i,|x i| ≤ A) (G : VerticalGraph) {B M : ℝ}
    (hB : ∀ q,|(G.path q).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ q,‖G.velocity q‖ ≤ M) (Z : α → ℂ)
    (hUpper : ∀ᶠ q in l,0 ≤ (Z q).im) (hReal : Tendsto (fun q => |(Z q).re|) l atTop)
    (hHeight : Tendsto (fun q => (Z q).im) l (𝓝 0)) (e : Bool) :
    let K := fun q => dysonGraphBareCapKernel x t E G (Z q).re e
    (∀ᶠ q in l,IntegrableOn (K q) (Icc (0:ℝ) (Z q).im) volume ∧
      IntervalIntegrable (K q) volume 0 (Z q).im) ∧
    Tendsto (fun q => ∫ y in Icc (0:ℝ) (Z q).im,‖K q y‖) l (𝓝 0) ∧
    Tendsto (fun q => ∫ y in (0:ℝ)..(Z q).im,K q y) l (𝓝 0) := by
  intro K
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  let C := ∫ y : ℝ,‖G.velocity y*deriv F (G.path y)‖
  have hC : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  have hBounds : ∀ᶠ q in l,IntegrableOn (K q) (Icc (0:ℝ) (Z q).im) volume ∧
      (∫ y in Icc (0:ℝ) (Z q).im,‖K q y‖) ≤ C*(Z q).im := by
    filter_upwards [hUpper,hHeight.eventually_le_const (by norm_num : (0:ℝ)<1),
      hReal.eventually_ge_atTop (A+1),hReal.eventually_ge_atTop (|E|+1),
      hReal.eventually_ge_atTop (B+1)] with q hU hOne hS hE hFar
    have hPoint (y : ℝ) (hy : y ∈ Icc (0:ℝ) (Z q).im) : ‖K q y‖ ≤ C := by
      have hyOne : |y| ≤ 1 := by rw [abs_of_nonneg hy.1];exact hy.2.trans hOne
      have hGaussian := one_le_norm_gaussian_dyson_far_vertical_strip x ht E (Z q).re A y
        hSource hS hE hyOne
      have hGRef : 1 ≤ ‖F (dysonConjugateIf e (verticalLinePoint (Z q).re y))‖ := by
        cases e
        · exact hGaussian
        · simpa only [F,dysonConjugateIf,if_true,gaussianInverseHeatIntegrand_dyson_conj,Complex.norm_conj] using hGaussian
      have hRe : (dysonConjugateIf e (verticalLinePoint (Z q).re y)).re=(Z q).re := by
        cases e <;> simp only [dysonConjugateIf,Bool.false_eq_true,if_false,if_true,
          Complex.conj_re,verticalLinePoint_re]
      have hH := norm_dysonGraphCount_le_derivative_mass_div_real_gap x ht E G hB hVel hM
        (by rw [hRe];linarith only [hFar])
        (by rw [norm_inv];exact inv_le_one_of_one_le₀ hGRef)
      rw [hRe] at hH
      have hRatio : C/(|(Z q).re|-B) ≤ C := (div_le_self hC (by linarith only [hFar])).trans le_rfl
      change ‖dysonConjugateIf e I*dysonGraphCountIntegrand x t E G
        (dysonConjugateIf e (verticalLinePoint (Z q).re y))‖ ≤ C
      rw [norm_mul,norm_dysonConjugateIf,Complex.norm_I,one_mul]
      exact hH.trans hRatio
    have hMeas : AEStronglyMeasurable (K q) (volume.restrict (Icc (0:ℝ) (Z q).im)) := by
      have hH := measurable_dysonGraphCountIntegrand x t E G
      have hPath : Continuous (fun y => dysonConjugateIf e (verticalLinePoint (Z q).re y)) :=
        (continuous_dysonConjugateIf e).comp (by unfold verticalLinePoint;fun_prop)
      exact (measurable_const.mul (hH.comp hPath.measurable)).aestronglyMeasurable
    have hConst : IntegrableOn (fun _ : ℝ => C) (Icc (0:ℝ) (Z q).im) volume :=
      integrableOn_const isCompact_Icc.measure_ne_top
    have hI := hConst.mono' hMeas ((ae_restrict_mem measurableSet_Icc).mono hPoint)
    refine ⟨hI,?_⟩
    have hCompare := integral_mono_ae hI.norm hConst ((ae_restrict_mem measurableSet_Icc).mono hPoint)
    have hExact : (∫ _ : ℝ in Icc (0:ℝ) (Z q).im,C)=C*(Z q).im := by
      rw [integral_const]
      simp only [measureReal_restrict_apply MeasurableSet.univ,univ_inter,
        Real.volume_real_Icc_of_le hU,sub_zero,smul_eq_mul]
      ring
    exact hCompare.trans_eq hExact
  have hMassLimit : Tendsto (fun q => ∫ y in Icc (0:ℝ) (Z q).im,‖K q y‖) l (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)
      (hBounds.mono fun _ h => h.2) (by simpa only [mul_zero] using hHeight.const_mul C)
  refine ⟨?_,hMassLimit,?_⟩
  · filter_upwards [hBounds,hUpper] with q h hU
    exact ⟨h.1,(intervalIntegrable_iff_integrableOn_Icc_of_le hU enorm_ne_top).mpr h.1⟩
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hMassLimit
    filter_upwards [hUpper] with q hU
    rw [intervalIntegral.integral_of_le hU,←integral_Icc_eq_integral_Ioc]
    exact norm_integral_le_integral_norm _


theorem dyson_graph_bare_cap_l1_tendsto_zero_of_ascent_phase {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E b A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (G : VerticalGraph) {B M : ℝ} (hB : ∀ q,|(G.path q).re| ≤ B)
    (hVel : AEStronglyMeasurable G.velocity volume) (hM : ∀ q,‖G.velocity q‖ ≤ M)
    (offset : ℂ) (Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t b x (Z q)=offset+(q.val:ℂ))
    (e : Bool) :
    let K := fun q => dysonGraphBareCapKernel x t E G (Z q).re e
    (∀ᶠ q in atTop,IntegrableOn (K q) (Icc (0:ℝ) (Z q).im) volume ∧
      IntervalIntegrable (K q) volume 0 (Z q).im) ∧
    Tendsto (fun q => ∫ y in Icc (0:ℝ) (Z q).im,‖K q y‖) atTop (𝓝 0) ∧
    Tendsto (fun q => ∫ y in (0:ℝ)..(Z q).im,K q y) atTop (𝓝 0) := by
  exact dyson_graph_bare_cap_l1_tendsto_zero_of_real_height_ends x ht E A hSource G hB hVel hM
    Z (Eventually.of_forall fun q => (hUpper q).le)
      (tendsto_abs_re_shifted_ascent_atTop x ht b offset Z hUpper hPhase)
      (tendsto_shifted_dyson_ascent_height_zero x ht b offset Z hUpper hPhase) e

theorem dyson_radial_graph_bare_caps_l1_tendsto_zero {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (E A : ℝ) (hSource : ∀ i,|x i| ≤ A) (G : VerticalGraph) {B M : ℝ}
    (hB : ∀ q,|(G.path q).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ q,‖G.velocity q‖ ≤ M)
    (S : ℝ → ℂ) (hS : Continuous S) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ))
    (left e : Bool) :
    let z := fun T => S (if left then -T else T)
    let K := fun T => dysonGraphBareCapKernel x t E G (z T).re e
    (∀ᶠ T in atTop,IntegrableOn (K T) (Icc (0:ℝ) (z T).im) volume ∧
      IntervalIntegrable (K T) volume 0 (z T).im) ∧
    Tendsto (fun T => ∫ y in Icc (0:ℝ) (z T).im,‖K T y‖) atTop (𝓝 0) ∧
    Tendsto (fun T => ∫ y in (0:ℝ)..(z T).im,K T y) atTop (𝓝 0) := by
  intro z K
  let C := fun r => S (if left then -r else r)
  have hCC : Continuous C := by
    cases left
    · simpa only [C,Bool.false_eq_true,↓reduceIte] using hS
    · simpa only [C,↓reduceIte,Function.comp_def] using hS.comp continuous_neg
  have hCU (r : ℝ) : 0 < (C r).im := hUpper _
  have hCP (r : ℝ) : finiteDysonPhase t (dysonGraphEdge t x u v) x (C r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ) := by
    cases left
    · simpa only [C,Bool.false_eq_true,↓reduceIte] using hPhase r
    · simpa only [C,↓reduceIte,neg_sq] using hPhase (-r)
  let H := ‖dysonSaddleHessian x u v‖
  have hH : 0 < H := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  let Z := dysonRadialPhaseBranch C hCC H
  have hZ := dysonRadialPhaseBranch_properties x hv C hCC hCU hCP
  have hBase := dyson_graph_bare_cap_l1_tendsto_zero_of_ascent_phase x ht E
    (dysonGraphEdge t x u v) A hSource G hB hVel hM
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)) Z hZ.1 hZ.2 e
  let q : ℝ → Ioi (0:ℝ) := fun T => ⟨H*(max T 1)^2/2,by
    change 0 < H*(max T 1)^2/2
    have hMax : 0 < max T 1 := zero_lt_one.trans_le (le_max_right _ _)
    positivity⟩
  have hqVal : Tendsto (fun T => (q T).val) atTop atTop := by
    apply (tendsto_dysonRadialPhaseParameter_atTop hH).congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    simp only [q,max_eq_left hT,dysonRadialPhaseParameter]
  have hq : Tendsto q atTop atTop := tendsto_Ioi_atTop.mpr hqVal
  have hEnd : ∀ᶠ T in atTop,Z (q T)=z T := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    have hT0 : 0 < T := zero_lt_one.trans_le hT
    have h := dysonRadialPhaseBranch_at_quadratic C hCC hH hT0
    simpa only [Z,q,max_eq_left hT,C,z] using h
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hq.eventually hBase.1,hEnd] with T hI hEq
    simpa only [hEq] using hI
  · apply (hBase.2.1.comp hq).congr'
    filter_upwards [hEnd] with T hEq
    simp only [Function.comp_def,hEq,K]
  · apply (hBase.2.2.comp hq).congr'
    filter_upwards [hEnd] with T hEq
    simp only [Function.comp_def,hEq,K]

end
end AggarwalHuang

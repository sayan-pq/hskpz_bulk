import AggarwalHuang.DysonCountContourIntegrability
import AggarwalHuang.DysonSeparatedPhaseKernel
import AggarwalHuang.DeformedDysonRankFromCounts

/-!
# The exact squared-pole contour formula for the deformed count mean
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory Metric
open scoped Interval

noncomputable section

private theorem integral_triple_cycle (μ ν σ : Measure ℝ) [SFinite μ] [SFinite ν] [SFinite σ]
    (f : ℝ → ℝ → ℝ → ℂ)
    (hf : Integrable (fun q : ℝ × (ℝ × ℝ) => f q.1 q.2.1 q.2.2) (μ.prod (ν.prod σ))) :
    (∫ y, ∫ a, ∫ θ, f y a θ ∂σ ∂ν ∂μ) = ∫ a, ∫ θ, ∫ y, f y a θ ∂μ ∂σ ∂ν := by
  calc
    _ = ∫ y, ∫ q : ℝ × ℝ, f y q.1 q.2 ∂ν.prod σ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf.prod_right_ae] with y hy
      exact (integral_prod _ hy).symm
    _ = ∫ q : ℝ × ℝ, ∫ y, f y q.1 q.2 ∂μ ∂ν.prod σ :=
      integral_integral_swap hf
    _ = _ := integral_prod _ hf.integral_prod_right

private theorem deformedDysonCountMean_eq_separatedContour_both {n : ℕ} [Nonempty (Fin n)]
    {t r c : ℝ} (ht : 0 < t) (hr : 0 < r) (hc : r < c) {x : Fin n → ℝ}
    (hx : StrictMono x) (hInside : ∀ i, |x i| < r) (s : ℝ) :
    ((deformedDysonCountMean t x s:ℂ) = ((2*Real.pi:ℝ):ℂ)⁻¹*
      ((2*Real.pi*I:ℂ)⁻¹*∫ a : ℝ, ∮ z in C((0:ℂ),r),
        let w := (c:ℂ)+(a:ℂ)*I
        Complex.exp (finiteDysonPhase t s x w-finiteDysonPhase t s x z)/(w-z)^2)) ∧
    (let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t s
     (deformedDysonCountMean t x s:ℂ) = ((2*Real.pi:ℝ):ℂ)⁻¹*
      ((2*Real.pi*I:ℂ)⁻¹*∮ z in C((0:ℂ),r), (F z)⁻¹*
        ∫ a : ℝ, let w := (c:ℂ)+(a:ℂ)*I; F w/(w-z)^2)) ∧
    (let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t s
     IntegrableOn
      (fun θ : ℝ => let z := circleMap (0:ℂ) r θ; (z*I)*((F z)⁻¹*
        ∫ a : ℝ, let w := (c:ℂ)+(a:ℂ)*I; F w/(w-z)^2)) (Ioc 0 (2*Real.pi))) := by
  let μ := (volume : Measure ℝ).restrict (Ioi s)
  let σ := (volume : Measure ℝ).restrict (Ioc 0 (2*Real.pi))
  let W (a : ℝ) := (c:ℂ)+(a:ℂ)*I
  let Z (θ : ℝ) := circleMap (0:ℂ) r θ
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t s
  let T (y a θ : ℝ) := dysonSeparatedCountIntegrand t x s c r y a θ
  let B (a θ : ℝ) := (Z θ*I)*(F (W a)*(F (Z θ))⁻¹/(W a-Z θ)^2)
  let p₀ : ℂ := ((2*Real.pi*t:ℝ):ℂ)⁻¹
  let p₁ : ℂ := (2*Real.pi*I:ℂ)⁻¹
  let p₂ : ℂ := ((2*Real.pi:ℝ):ℂ)⁻¹
  have hSep (a θ : ℝ) : 0 < (W a-Z θ).re := by
    have h1 : (W a-Z θ).re=c-(Z θ).re := by simp [W,Complex.sub_re,Complex.add_re,Complex.mul_re]
    have h2 : (Z θ).re ≤ r := (Complex.re_le_norm _).trans_eq (by simp [Z,abs_of_pos hr])
    rw [h1]
    exact sub_pos.mpr (h2.trans_lt hc)
  have hW (a : ℝ) (i : Fin n) : W a ≠ (x i:ℂ) := by
    intro h
    have he : (W a).re=c := by simp [W,Complex.add_re,Complex.mul_re]
    rw [h,Complex.ofReal_re] at he
    linarith [(abs_lt.mp (hInside i)).2,hc]
  have hZ (θ : ℝ) (i : Fin n) : Z θ ≠ (x i:ℂ) := by
    intro h
    have hN : ‖Z θ‖=r := by simp [Z,abs_of_pos hr]
    rw [h,Complex.norm_real,Real.norm_eq_abs] at hN
    exact (hInside i).ne hN
  have hExp (a θ : ℝ) : Complex.exp (finiteDysonPhase t s x (W a)-finiteDysonPhase t s x (Z θ)) =
      F (W a)*(F (Z θ))⁻¹ := by
    rw [Complex.exp_sub,exp_finiteDysonPhase_eq x t s (W a) (hW a),
      exp_finiteDysonPhase_eq x t s (Z θ) (hZ θ)]
    unfold F gaussianInverseHeatIntegrand
    rw [mul_comm ((dysonStartingPolynomial x).eval (W a)),mul_comm ((dysonStartingPolynomial x).eval (Z θ))]
    rw [div_eq_mul_inv]
  have hJ (y a : ℝ) :
      (∮ z in C((0:ℂ),r), Complex.exp (finiteDysonPhase t y x (W a)-finiteDysonPhase t y x z)/(W a-z)) =
        ∫ θ, T y a θ ∂σ := by
    unfold circleIntegral
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    apply integral_congr_ae
    exact ae_of_all _ fun θ => by
      simp only [deriv_circleMap,smul_eq_mul]
      rw [finiteDysonPhase_difference_shift_observation x ht s y,
        sub_eq_add_neg,Complex.exp_add,hExp]
      unfold T dysonSeparatedCountIntegrand
      change (Z θ*I)*(F (W a)*(F (Z θ))⁻¹*
        cexp (-(((y-s:ℝ):ℂ)*(W a-Z θ)/(t:ℂ)))/(W a-Z θ)) =
          (Z θ*I)*(F (W a)*(F (Z θ))⁻¹/(W a-Z θ))*cexp (-((y-s:ℝ):ℂ)*(W a-Z θ)/(t:ℂ))
      simp only [neg_div,neg_mul]
      ring
  have hK (y : ℝ) : (dysonDeformedKernel t x y y:ℂ)=p₀*(p₁*∫ a, ∫ θ, T y a θ ∂σ) := by
    rw [dysonDeformedKernel_eq_separatedPhase ht hr hc hx hInside]
    change p₀*(p₁*∫ a, ∮ z in C((0:ℂ),r),
      Complex.exp (finiteDysonPhase t y x (W a)-finiteDysonPhase t y x z)/(W a-z)) = _
    simp_rw [hJ]
  have hT : Integrable (fun q : ℝ × (ℝ × ℝ) => T q.1 q.2.1 q.2.2) (μ.prod (volume.prod σ)) :=
    integrable_dysonSeparatedCountIntegrand ht hr hc x hInside s
  have hY (a θ : ℝ) : (∫ y, T y a θ ∂μ) = (t:ℂ)*B a θ := by
    unfold T dysonSeparatedCountIntegrand
    change (∫ y in Ioi s, (Z θ*I)*(F (W a)*(F (Z θ))⁻¹/(W a-Z θ))*
      cexp (-((y-s:ℝ):ℂ)*(W a-Z θ)/(t:ℂ))) = (t:ℂ)*B a θ
    rw [integral_const_mul,integral_exp_dysonPhase_shift_Ioi ht s (hSep a θ)]
    unfold B
    simp only [div_eq_mul_inv,← inv_pow]
    ring
  have hB (a : ℝ) : (∫ θ, B a θ ∂σ) =
      ∮ z in C((0:ℂ),r), Complex.exp (finiteDysonPhase t s x (W a)-finiteDysonPhase t s x z)/(W a-z)^2 := by
    unfold circleIntegral
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    apply integral_congr_ae
    exact ae_of_all _ fun θ => by
      simp only [deriv_circleMap,smul_eq_mul]
      change (Z θ*I)*(F (W a)*(F (Z θ))⁻¹/(W a-Z θ)^2) =
        (Z θ*I)*(cexp (finiteDysonPhase t s x (W a)-finiteDysonPhase t s x (Z θ))/(W a-Z θ)^2)
      rw [hExp]
  have hMean :
      (deformedDysonCountMean t x s:ℂ) = p₀*(p₁*∫ a, ∫ θ, (t:ℂ)*B a θ ∂σ) := by
    rw [deformedDysonCountMean,dysonCountCompression_trace_eq_kernel ht,← integral_complex_ofReal]
    change (∫ y, (dysonDeformedKernel t x y y:ℂ) ∂μ) = _
    simp_rw [hK]
    rw [integral_const_mul,integral_const_mul,integral_triple_cycle μ volume σ T hT]
    simp_rw [hY]
  have h' (a : ℝ) :
      (∫ θ, (t:ℂ)*B a θ ∂σ) = (t:ℂ)*∮ z in C((0:ℂ),r),
        Complex.exp (finiteDysonPhase t s x (W a)-finiteDysonPhase t s x z)/(W a-z)^2 := by
    rw [integral_const_mul,hB]
  have hP : p₀*(t:ℂ)=p₂ := by
    unfold p₀ p₂
    push_cast
    rw [mul_inv_rev,mul_comm ((t:ℂ)⁻¹),mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'),mul_one]
  have hTB : Integrable (fun q : ℝ × ℝ => (t:ℂ)*B q.1 q.2) (volume.prod σ) :=
    hT.integral_prod_right.congr (ae_of_all _ fun q => hY q.1 q.2)
  have hBI : Integrable (fun q : ℝ × ℝ => B q.1 q.2) (volume.prod σ) := by
    have hh := hTB.const_mul ((t:ℂ)⁻¹)
    simpa only [← mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'),one_mul] using hh
  have hS (θ : ℝ) : (∫ a : ℝ, B a θ) =
      (Z θ*I)*((F (Z θ))⁻¹*∫ a : ℝ, F (W a)/(W a-Z θ)^2) := by
    rw [← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun a => ?_)
    unfold B
    ring
  refine ⟨?_,?_,?_⟩
  · rw [hMean]
    simp_rw [h',integral_const_mul]
    change p₀*(p₁*((t:ℂ)*(∫ a, ∮ z in C((0:ℂ),r),
      Complex.exp (finiteDysonPhase t s x (W a)-finiteDysonPhase t s x z)/(W a-z)^2))) =
        p₂*(p₁*(∫ a, ∮ z in C((0:ℂ),r),
          Complex.exp (finiteDysonPhase t s x (W a)-finiteDysonPhase t s x z)/(W a-z)^2))
    rw [← hP]
    ring
  · dsimp only
    rw [hMean,integral_integral_swap hTB,circleIntegral,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
    simp_rw [integral_const_mul,hS,deriv_circleMap,smul_eq_mul]
    change p₀*(p₁*((t:ℂ)*_))=p₂*(p₁*_)
    rw [← hP]
    ring
  · dsimp only
    change Integrable _ σ
    exact hBI.integral_prod_right.congr (ae_of_all _ hS)

/-- Integrating the exact diagonal kernel over the observation
half-line replaces the simple diagonal resolvent pole with its square. -/
theorem deformedDysonCountMean_eq_separatedContour {n : ℕ} [Nonempty (Fin n)]
    {t r c : ℝ} (ht : 0 < t) (hr : 0 < r) (hc : r < c) {x : Fin n → ℝ}
    (hx : StrictMono x) (hInside : ∀ i, |x i| < r) (s : ℝ) :
    (deformedDysonCountMean t x s:ℂ) = ((2*Real.pi:ℝ):ℂ)⁻¹*
      ((2*Real.pi*I:ℂ)⁻¹*∫ a : ℝ, ∮ z in C((0:ℂ),r),
        let w := (c:ℂ)+(a:ℂ)*I
        Complex.exp (finiteDysonPhase t s x w-finiteDysonPhase t s x z)/(w-z)^2) :=
  (deformedDysonCountMean_eq_separatedContour_both ht hr hc hx hInside s).1

/-- The separated squared-pole count mean with the vertical integration evaluated first. -/
theorem deformedDysonCountMean_eq_separatedContour_verticalFirst {n : ℕ} [Nonempty (Fin n)]
    {t r c : ℝ} (ht : 0 < t) (hr : 0 < r) (hc : r < c) {x : Fin n → ℝ}
    (hx : StrictMono x) (hInside : ∀ i, |x i| < r) (s : ℝ) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t s
    (deformedDysonCountMean t x s:ℂ) = ((2*Real.pi:ℝ):ℂ)⁻¹*
      ((2*Real.pi*I:ℂ)⁻¹*∮ z in C((0:ℂ),r), (F z)⁻¹*
        ∫ a : ℝ, let w := (c:ℂ)+(a:ℂ)*I; F w/(w-z)^2) :=
  (deformedDysonCountMean_eq_separatedContour_both ht hr hc hx hInside s).2.1

theorem integrableOn_deformedDysonCountMean_separatedContour_verticalFirst {n : ℕ} [Nonempty (Fin n)]
    {t r c : ℝ} (ht : 0 < t) (hr : 0 < r) (hc : r < c) {x : Fin n → ℝ}
    (hx : StrictMono x) (hInside : ∀ i, |x i| < r) (s : ℝ) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t s
    IntegrableOn
      (fun θ : ℝ => let z := circleMap (0:ℂ) r θ; (z*I)*((F z)⁻¹*
        ∫ a : ℝ, let w := (c:ℂ)+(a:ℂ)*I; F w/(w-z)^2)) (Ioc 0 (2*Real.pi)) :=
  (deformedDysonCountMean_eq_separatedContour_both ht hr hc hx hInside s).2.2

end
end AggarwalHuang

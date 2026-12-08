import AggarwalHuang.DeformedDysonCountCovariance

/-!
# Removing extreme strips from the count-variance integral

The full cross-threshold integral is the central rectangle plus three
signed edge covariances. Cauchy--Schwarz bounds these by the actual
extreme count variances, which can then be absorbed algebraically.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson

noncomputable section

/-- Exact central-rectangle and edge-strip decomposition for any
integrable real kernel on the plane. -/
theorem integral_crossThreshold_eq_central_add_edges
    (F : ℝ × ℝ → ℝ) (hF : Integrable F ((volume : Measure ℝ).prod volume))
    {c s b : ℝ} (hcs : c ≤ s) (hsb : s ≤ b) :
    (∫ p in Ioi s ×ˢ Iic s,F p ∂((volume : Measure ℝ).prod volume))=
      (∫ p in Ioc s b ×ˢ Ioc c s,F p ∂((volume : Measure ℝ).prod volume))+
      (∫ p in Ioi b ×ˢ Iic s,F p ∂((volume : Measure ℝ).prod volume))+
      (∫ p in Ioi s ×ˢ Iic c,F p ∂((volume : Measure ℝ).prod volume))-
      (∫ p in Ioi b ×ˢ Iic c,F p ∂((volume : Measure ℝ).prod volume)) := by
  classical
  let Q : Set (ℝ × ℝ) := Ioi s ×ˢ Iic s
  let R : Set (ℝ × ℝ) := Ioc s b ×ˢ Ioc c s
  let T : Set (ℝ × ℝ) := Ioi b ×ˢ Iic s
  let U : Set (ℝ × ℝ) := Ioi s ×ˢ Iic c
  let V : Set (ℝ × ℝ) := Ioi b ×ˢ Iic c
  have hQ : MeasurableSet Q := measurableSet_Ioi.prod measurableSet_Iic
  have hR : MeasurableSet R := measurableSet_Ioc.prod measurableSet_Ioc
  have hT : MeasurableSet T := measurableSet_Ioi.prod measurableSet_Iic
  have hU : MeasurableSet U := measurableSet_Ioi.prod measurableSet_Iic
  have hV : MeasurableSet V := measurableSet_Ioi.prod measurableSet_Iic
  have hIndicator (p : ℝ × ℝ) :
      Q.indicator F p=R.indicator F p+T.indicator F p+U.indicator F p-V.indicator F p := by
    by_cases hY : s < p.1 <;> by_cases hB : p.1 ≤ b <;>
      by_cases hS : p.2 ≤ s <;> by_cases hC : p.2 ≤ c <;>
      simp_all [Q,R,T,U,V] <;> linarith
  change (∫ p in Q,F p ∂((volume : Measure ℝ).prod volume))=_
  rw [← integral_indicator hQ]
  simp_rw [hIndicator]
  have hTwo : Integrable (fun p => R.indicator F p+T.indicator F p)
      ((volume : Measure ℝ).prod volume) := (hF.indicator hR).add (hF.indicator hT)
  have hThree : Integrable (fun p => R.indicator F p+T.indicator F p+U.indicator F p)
      ((volume : Measure ℝ).prod volume) := hTwo.add (hF.indicator hU)
  rw [integral_sub hThree
      (hF.indicator hV),
    integral_add hTwo (hF.indicator hU),
    integral_add (hF.indicator hR) (hF.indicator hT),
    integral_indicator hR,integral_indicator hT,integral_indicator hU,integral_indicator hV]

/-- The three edge covariance terms can be absorbed at a cost of three
times the sum of the two extreme variances. -/
theorem le_two_mul_add_three_extremes_of_sqrt_terms
    {v p q A : ℝ} (hv : 0 ≤ v) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : v ≤ A+Real.sqrt (p*v)+Real.sqrt (q*v)+Real.sqrt (p*q)) :
    v ≤ 2*A+3*(p+q) := by
  rw [Real.sqrt_mul hp,Real.sqrt_mul hq,Real.sqrt_mul hp] at h
  have hV : (Real.sqrt v)^2=v := Real.sq_sqrt hv
  have hP : (Real.sqrt p)^2=p := Real.sq_sqrt hp
  have hQ : (Real.sqrt q)^2=q := Real.sq_sqrt hq
  nlinarith only [h,hV,hP,hQ,sq_nonneg (Real.sqrt v/2-Real.sqrt p),
    sq_nonneg (Real.sqrt v/2-Real.sqrt q),sq_nonneg (Real.sqrt p-Real.sqrt q)]

/-- The actual variance is the central rectangle plus the three signed
kernel edge integrals. -/
theorem deformedDysonCountVariance_eq_central_add_edges
    {n : ℕ} {t : ℝ} (ht : 0 < t) {x : Fin n → ℝ} (hx : StrictMono x)
    {c s b : ℝ} (hcs : c ≤ s) (hsb : s ≤ b) :
    deformedDysonCountVariance t x s=
      (∫ p in Ioc s b ×ˢ Ioc c s,dysonDeformedKernel t x p.1 p.2*dysonDeformedKernel t x p.2 p.1
        ∂((volume : Measure ℝ).prod volume))+
      (∫ p in Ioi b ×ˢ Iic s,dysonDeformedKernel t x p.1 p.2*dysonDeformedKernel t x p.2 p.1
        ∂((volume : Measure ℝ).prod volume))+
      (∫ p in Ioi s ×ˢ Iic c,dysonDeformedKernel t x p.1 p.2*dysonDeformedKernel t x p.2 p.1
        ∂((volume : Measure ℝ).prod volume))-
      (∫ p in Ioi b ×ˢ Iic c,dysonDeformedKernel t x p.1 p.2*dysonDeformedKernel t x p.2 p.1
        ∂((volume : Measure ℝ).prod volume)) := by
  rw [deformedDysonCountVariance_eq_crossProductIntegral ht hx s]
  exact integral_crossThreshold_eq_central_add_edges _
    (integrable_dysonDeformedKernel_reverseProduct ht x) hcs hsb

/-- An upper bound on the central rectangle gives the full count
variance up to square roots of its two extreme variances. -/
theorem deformedDysonCountVariance_le_central_add_edge_sqrts
    {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) {x : Fin n → ℝ} (hx : StrictMono x)
    {c s b A : ℝ} (hcs : c ≤ s) (hsb : s ≤ b)
    (hCentral : (∫ p in Ioc s b ×ˢ Ioc c s,
      dysonDeformedKernel t x p.1 p.2*dysonDeformedKernel t x p.2 p.1
        ∂((volume : Measure ℝ).prod volume)) ≤ A) :
    deformedDysonCountVariance t x s ≤ A+
      Real.sqrt (deformedDysonCountVariance t x b*deformedDysonCountVariance t x s)+
      Real.sqrt (deformedDysonCountVariance t x c*deformedDysonCountVariance t x s)+
      Real.sqrt (deformedDysonCountVariance t x b*deformedDysonCountVariance t x c) := by
  have hExact := deformedDysonCountVariance_eq_central_add_edges ht hx hcs hsb
  have hTop := (le_abs_self _).trans
    (abs_deformedDyson_crossThreshold_kernelIntegral_le_sqrt_variance hn ht hx hsb)
  have hBottom := (le_abs_self _).trans
    (abs_deformedDyson_crossThreshold_kernelIntegral_le_sqrt_variance hn ht hx hcs)
  rw [mul_comm (deformedDysonCountVariance t x s) (deformedDysonCountVariance t x c)] at hBottom
  have hOverlap := (neg_le_abs _).trans
    (abs_deformedDyson_crossThreshold_kernelIntegral_le_sqrt_variance hn ht hx (hcs.trans hsb))
  linarith only [hExact,hCentral,hTop,hBottom,hOverlap]

/-- After absorption the full variance is bounded by twice the central
integral bound plus three times the sum of the extreme variances. -/
theorem deformedDysonCountVariance_le_central_add_extremes
    {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) {x : Fin n → ℝ} (hx : StrictMono x)
    {c s b A : ℝ} (hcs : c ≤ s) (hsb : s ≤ b)
    (hCentral : (∫ p in Ioc s b ×ˢ Ioc c s,
      dysonDeformedKernel t x p.1 p.2*dysonDeformedKernel t x p.2 p.1
        ∂((volume : Measure ℝ).prod volume)) ≤ A) :
    deformedDysonCountVariance t x s ≤ 2*A+
      3*(deformedDysonCountVariance t x b+deformedDysonCountVariance t x c) := by
  have hNon (a : ℝ) : 0 ≤ deformedDysonCountVariance t x a := by
    have h := variance_nonneg (fun y => (gueCountAbove a y:ℝ))
      (dysonMotionMeasure t ⟨x,hx.monotone⟩)
    rw [variance_gueCountAbove_deformed_trace hn ht ⟨x,hx⟩ a] at h
    exact h
  exact le_two_mul_add_three_extremes_of_sqrt_terms (hNon s) (hNon b) (hNon c)
    (deformedDysonCountVariance_le_central_add_edge_sqrts hn ht hx hcs hsb hCentral)

/-- Bounded extreme count variances allow the extreme strips to be
removed at a fixed additive cost. -/
theorem deformedDysonCountVariance_le_of_central_and_extreme_bounds
    {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) {x : Fin n → ℝ} (hx : StrictMono x)
    {c s b A C : ℝ} (hcs : c ≤ s) (hsb : s ≤ b)
    (hCentral : (∫ p in Ioc s b ×ˢ Ioc c s,
      dysonDeformedKernel t x p.1 p.2*dysonDeformedKernel t x p.2 p.1
        ∂((volume : Measure ℝ).prod volume)) ≤ A)
    (hUpper : deformedDysonCountVariance t x b ≤ C)
    (hLower : deformedDysonCountVariance t x c ≤ C) :
    deformedDysonCountVariance t x s ≤ 2*A+6*C := by
  have h := deformedDysonCountVariance_le_central_add_extremes hn ht hx hcs hsb hCentral
  linarith only [h,hUpper,hLower]

end
end AggarwalHuang

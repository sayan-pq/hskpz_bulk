import AggarwalHuang.ExponentialDoublePolePrimitive
import AggarwalHuang.DysonTiltedEnclosingContour
import AggarwalHuang.VerticalGraphPole

/-!
# Exact exponential double-pole integrals on finite native arcs

The actual slit-plane second primitive evaluates the integral at four
corners. No velocity continuity or two-sided curve differentiability
is needed beyond the native arc structure.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 600000

theorem DysonContourArc.exponential_doublePole_integral_eq_deriv_endpoints
    {a b : ℝ} (hab : a ≤ b) (γ : DysonContourArc a b)
    {δ : ℝ} (hδ : 0 < δ) (w : ℂ)
    (hSlit : ∀ r ∈ Icc a b, w-γ.path r ∈ Complex.slitPlane) :
    γ.integral (fun z => Complex.exp (-(δ:ℂ)*(w-z))/(w-z)^2) =
      scaledExponentialDoublePolePrimitiveDeriv δ (w-γ.path a)-
        scaledExponentialDoublePolePrimitiveDeriv δ (w-γ.path b) := by
  have hDeriv (z : ℂ) (hz : z ∈ γ.path '' Icc a b) :
      HasDerivAt (fun z => -scaledExponentialDoublePolePrimitiveDeriv δ (w-z))
        (Complex.exp (-(δ:ℂ)*(w-z))/(w-z)^2) z := by
    rcases hz with ⟨r,hr,rfl⟩
    have h := ((hasDerivAt_scaledExponentialDoublePolePrimitiveDeriv hδ (hSlit r hr)).comp
      (γ.path r) ((hasDerivAt_id (γ.path r)).const_sub w)).neg
    convert h using 1
    · rfl
    · simp
  have hCont : ContinuousOn (fun z => Complex.exp (-(δ:ℂ)*(w-z))/(w-z)^2)
      (γ.path '' Icc a b) := by
    apply (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))).div
        ((continuousOn_const.sub continuousOn_id).pow 2)
    rintro _ ⟨r,hr,rfl⟩
    exact pow_ne_zero _ (Complex.slitPlane_ne_zero (hSlit r hr))
  simpa only [neg_sub_neg] using γ.integral_eq_sub_of_primitive hab hDeriv hCont

theorem DysonContourArc.double_exponential_doublePole_integral_eq_corners
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (η : DysonContourArc c d)
    {δ : ℝ} (hδ : 0 < δ)
    (hSlit : ∀ r ∈ Icc a b, ∀ s ∈ Icc c d,
      γ.path r-η.path s ∈ Complex.slitPlane) :
    γ.integral (fun z => η.integral (fun w => Complex.exp (-(δ:ℂ)*(z-w))/(z-w)^2)) =
      scaledExponentialDoublePolePrimitive δ (γ.path b-η.path c)-
        scaledExponentialDoublePolePrimitive δ (γ.path b-η.path d)-
        scaledExponentialDoublePolePrimitive δ (γ.path a-η.path c)+
        scaledExponentialDoublePolePrimitive δ (γ.path a-η.path d) := by
  let f : ℂ → ℂ := fun z =>
    scaledExponentialDoublePolePrimitiveDeriv δ (z-η.path c)-
      scaledExponentialDoublePolePrimitiveDeriv δ (z-η.path d)
  have hEq : γ.integral (fun z => η.integral (fun w => Complex.exp (-(δ:ℂ)*(z-w))/(z-w)^2)) =
      γ.integral f := by
    unfold DysonContourArc.integral
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hab] at hr
    change γ.velocity r*η.integral (fun w => Complex.exp (-(δ:ℂ)*(γ.path r-w))/(γ.path r-w)^2) =
      γ.velocity r*f (γ.path r)
    rw [η.exponential_doublePole_integral_eq_deriv_endpoints hcd hδ (γ.path r) (hSlit r hr)]
  have hDC : ∀ z ∈ γ.path '' Icc a b,
      HasDerivAt (fun z => scaledExponentialDoublePolePrimitive δ (z-η.path c))
        (scaledExponentialDoublePolePrimitiveDeriv δ (z-η.path c)) z := by
    rintro _ ⟨r,hr,rfl⟩
    simpa only [mul_one,Function.comp_def,id_eq] using
      (hasDerivAt_scaledExponentialDoublePolePrimitive hδ (hSlit r hr c ⟨le_rfl,hcd⟩)).comp
        (γ.path r) ((hasDerivAt_id (γ.path r)).sub_const (η.path c))
  have hDD : ∀ z ∈ γ.path '' Icc a b,
      HasDerivAt (fun z => scaledExponentialDoublePolePrimitive δ (z-η.path d))
        (scaledExponentialDoublePolePrimitiveDeriv δ (z-η.path d)) z := by
    rintro _ ⟨r,hr,rfl⟩
    simpa only [mul_one,Function.comp_def,id_eq] using
      (hasDerivAt_scaledExponentialDoublePolePrimitive hδ (hSlit r hr d ⟨hcd,le_rfl⟩)).comp
        (γ.path r) ((hasDerivAt_id (γ.path r)).sub_const (η.path d))
  have hFC : ContinuousOn (fun z => scaledExponentialDoublePolePrimitiveDeriv δ (z-η.path c))
      (γ.path '' Icc a b) := by
    rintro _ ⟨r,hr,rfl⟩
    exact ((hasDerivAt_scaledExponentialDoublePolePrimitiveDeriv hδ
      (hSlit r hr c ⟨le_rfl,hcd⟩)).comp (γ.path r)
        ((hasDerivAt_id (γ.path r)).sub_const (η.path c))).continuousAt.continuousWithinAt
  have hFD : ContinuousOn (fun z => scaledExponentialDoublePolePrimitiveDeriv δ (z-η.path d))
      (γ.path '' Icc a b) := by
    rintro _ ⟨r,hr,rfl⟩
    exact ((hasDerivAt_scaledExponentialDoublePolePrimitiveDeriv hδ
      (hSlit r hr d ⟨hcd,le_rfl⟩)).comp (γ.path r)
        ((hasDerivAt_id (γ.path r)).sub_const (η.path d))).continuousAt.continuousWithinAt
  rw [hEq,γ.integral_eq_sub_of_primitive hab (fun z hz => (hDC z hz).sub (hDD z hz))
    (hFC.sub hFD)]
  dsimp only [Pi.sub_apply]
  ring

def curveExponentialPrimitiveReflectionDifference (δ : ℝ) (w z : ℂ) : ℂ :=
  scaledExponentialDoublePolePrimitive δ (w-z)-
    scaledExponentialDoublePolePrimitive δ (w-conj z)

theorem DysonContourArc.reflected_exponential_doublePole_difference_eq_corners
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (η : DysonContourArc c d)
    {δ : ℝ} (hδ : 0 < δ)
    (hSlit : ∀ r ∈ Icc a b, ∀ s ∈ Icc c d,
      γ.path r-η.path s ∈ Complex.slitPlane)
    (hSlitStar : ∀ r ∈ Icc a b, ∀ s ∈ Icc c d,
      γ.path r-conj (η.path s) ∈ Complex.slitPlane) :
    γ.integral (fun z => η.integral (fun w => Complex.exp (-(δ:ℂ)*(z-w))/(z-w)^2))-
      γ.integral (fun z => η.conjugate.integral (fun w => Complex.exp (-(δ:ℂ)*(z-w))/(z-w)^2)) =
      curveExponentialPrimitiveReflectionDifference δ (γ.path b) (η.path c)-
        curveExponentialPrimitiveReflectionDifference δ (γ.path b) (η.path d)-
        curveExponentialPrimitiveReflectionDifference δ (γ.path a) (η.path c)+
        curveExponentialPrimitiveReflectionDifference δ (γ.path a) (η.path d) := by
  rw [γ.double_exponential_doublePole_integral_eq_corners hab hcd η hδ hSlit,
    γ.double_exponential_doublePole_integral_eq_corners hab hcd η.conjugate hδ hSlitStar]
  dsimp only [curveExponentialPrimitiveReflectionDifference,DysonContourArc.conjugate]
  ring

theorem sub_mem_slitPlane_of_graph_straddling (G : VerticalGraph) {w z : ℂ}
    (hRight : (G.path w.im).re < w.re) (hLeft : z.re ≤ (G.path z.im).re) :
    w-z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  by_cases hIm : w.im = z.im
  · left
    rw [hIm] at hRight
    simp only [Complex.sub_re]
    linarith
  · exact Or.inr (by simpa only [Complex.sub_im] using sub_ne_zero.mpr hIm)

theorem sub_conj_mem_slitPlane_of_upper {w z : ℂ} (hw : 0 < w.im) (hz : 0 < z.im) :
    w-conj z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  right
  simp only [Complex.sub_im,Complex.conj_im,sub_neg_eq_add]
  exact ne_of_gt (add_pos hw hz)

theorem DysonContourArc.reflected_exponential_doublePole_difference_of_graph_cuts
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (η : DysonContourArc c d)
    {δ : ℝ} (hδ : 0 < δ) (G : VerticalGraph)
    (hUpperγ : ∀ r ∈ Icc a b, 0 < (γ.path r).im)
    (hUpperη : ∀ s ∈ Icc c d, 0 < (η.path s).im)
    (hRight : ∀ r ∈ Icc a b, (G.path (γ.path r).im).re < (γ.path r).re)
    (hLeft : ∀ s ∈ Icc c d, (η.path s).re ≤ (G.path (η.path s).im).re) :
    γ.integral (fun z => η.integral (fun w => Complex.exp (-(δ:ℂ)*(z-w))/(z-w)^2))-
      γ.integral (fun z => η.conjugate.integral (fun w => Complex.exp (-(δ:ℂ)*(z-w))/(z-w)^2)) =
      curveExponentialPrimitiveReflectionDifference δ (γ.path b) (η.path c)-
        curveExponentialPrimitiveReflectionDifference δ (γ.path b) (η.path d)-
        curveExponentialPrimitiveReflectionDifference δ (γ.path a) (η.path c)+
        curveExponentialPrimitiveReflectionDifference δ (γ.path a) (η.path d) :=
  γ.reflected_exponential_doublePole_difference_eq_corners hab hcd η hδ
    (fun r hr s hs => sub_mem_slitPlane_of_graph_straddling G (hRight r hr) (hLeft s hs))
    (fun r hr s hs => sub_conj_mem_slitPlane_of_upper (hUpperγ r hr) (hUpperη s hs))

end
end AggarwalHuang

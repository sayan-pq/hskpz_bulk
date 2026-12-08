import AggarwalHuang.CurveExponentialDoublePole
import AggarwalHuang.DysonGlobalRadialAscent
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Rational two-pole integrals on a left ascent arm

The primitive uses genuine principal logarithms with explicit slit
conditions. Its remote logarithmic difference tends to zero whenever
the real coordinate escapes to the left, with no height assumption.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 600000

theorem DysonContourArc.rational_twoPole_integral_eq_log_endpoints
    {a b : ℝ} (hab : a ≤ b) (γ : DysonContourArc a b) (w v : ℂ) (hWV : w ≠ v)
    (hW : ∀ r ∈ Icc a b, w-γ.path r ∈ Complex.slitPlane)
    (hV : ∀ r ∈ Icc a b, v-γ.path r ∈ Complex.slitPlane) :
    γ.integral (fun z => 1/((w-z)*(v-z))) =
      ((Complex.log (w-γ.path b)-Complex.log (v-γ.path b))-
        (Complex.log (w-γ.path a)-Complex.log (v-γ.path a)))/(w-v) := by
  have hD (z : ℂ) (hz : z ∈ γ.path '' Icc a b) : HasDerivAt
      (fun z => (Complex.log (w-z)-Complex.log (v-z))/(w-v))
      (1/((w-z)*(v-z))) z := by
    rcases hz with ⟨r,hr,rfl⟩
    have h := (((Complex.hasDerivAt_log (hW r hr)).comp (γ.path r)
      ((hasDerivAt_id (γ.path r)).const_sub w)).sub
        ((Complex.hasDerivAt_log (hV r hr)).comp (γ.path r)
          ((hasDerivAt_id (γ.path r)).const_sub v))).div_const (w-v)
    convert h using 1
    · rfl
    · field_simp [Complex.slitPlane_ne_zero (hW r hr),Complex.slitPlane_ne_zero (hV r hr),sub_ne_zero.mpr hWV]
      ring
  have hCont : ContinuousOn (fun z => 1/((w-z)*(v-z))) (γ.path '' Icc a b) := by
    apply continuousOn_const.div ((continuousOn_const.sub continuousOn_id).mul
      (continuousOn_const.sub continuousOn_id))
    rintro _ ⟨r,hr,rfl⟩
    exact mul_ne_zero (Complex.slitPlane_ne_zero (hW r hr)) (Complex.slitPlane_ne_zero (hV r hr))
  rw [γ.integral_eq_sub_of_primitive hab hD hCont]
  ring

theorem norm_complex_log_difference_le_of_re_ge {R : ℝ} (hR : 0 < R)
    {w v : ℂ} (hw : R ≤ w.re) (hv : R ≤ v.re) :
    ‖Complex.log w-Complex.log v‖ ≤ ‖w-v‖/R := by
  have hD (z : ℂ) (hz : R ≤ z.re) : HasDerivAt Complex.log z⁻¹ z :=
    Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl (hR.trans_le hz)))
  have hBound (z : ℂ) (hz : R ≤ z.re) : ‖z⁻¹‖ ≤ R⁻¹ := by
    rw [norm_inv]
    exact (inv_le_inv₀ (hR.trans_le (hz.trans (Complex.re_le_norm z))) hR).mpr
      (hz.trans (Complex.re_le_norm z))
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hD z hz).hasDerivWithinAt) hBound (convex_halfSpace_re_ge R) hv hw
  simpa only [div_eq_mul_inv,mul_comm] using h

theorem tendsto_complex_log_difference_of_re_atBot
    {α : Type*} {F : Filter α} (Z : α → ℂ) (w v : ℂ)
    (hRe : Tendsto (fun q => (Z q).re) F atBot) :
    Tendsto (fun q => Complex.log (w-Z q)-Complex.log (v-Z q)) F (𝓝 0) := by
  let d : α → ℝ := fun q => min w.re v.re-(Z q).re
  have hD : Tendsto d F atTop := by
    apply tendsto_atTop.mpr
    intro C
    filter_upwards [(tendsto_atBot.mp hRe) (min w.re v.re-C)] with q hq
    dsimp only [d]
    linarith
  apply squeeze_zero_norm' (a := fun q => ‖w-v‖/d q)
  · filter_upwards [hD.eventually_ge_atTop 1] with q hq
    have hPos : 0 < d q := zero_lt_one.trans_le hq
    have hW : d q ≤ (w-Z q).re := by
      dsimp only [d]
      rw [Complex.sub_re]
      exact sub_le_sub_right (min_le_left _ _) _
    have hV : d q ≤ (v-Z q).re := by
      dsimp only [d]
      rw [Complex.sub_re]
      exact sub_le_sub_right (min_le_right _ _) _
    have h := norm_complex_log_difference_le_of_re_ge hPos hW hV
    simpa only [sub_sub_sub_cancel_right] using h
  · exact hD.const_div_atTop ‖w-v‖

theorem tendsto_left_arm_rational_twoPole_integral
    (Z : ℝ → ℂ) (hDiff : Differentiable ℝ Z) (hVel : Continuous (deriv Z))
    (hRe : Tendsto (fun s => (Z s).re) atBot atBot) (a : ℝ)
    (w v : ℂ) (hWV : w ≠ v)
    (hW : ∀ s, s ≤ a → w-Z s ∈ Complex.slitPlane)
    (hV : ∀ s, s ≤ a → v-Z s ∈ Complex.slitPlane) :
    Tendsto (fun R : ℝ => (c1DysonContourArc Z hDiff hVel (-R) a).integral
      (fun z => 1/((w-z)*(v-z)))) atTop
        (𝓝 ((Complex.log (w-Z a)-Complex.log (v-Z a))/(w-v))) := by
  have hRemote := tendsto_complex_log_difference_of_re_atBot (fun R : ℝ => Z (-R)) w v
    (hRe.comp tendsto_neg_atTop_atBot)
  have hLim : Tendsto (fun R : ℝ => ((Complex.log (w-Z a)-Complex.log (v-Z a))-
      (Complex.log (w-Z (-R))-Complex.log (v-Z (-R))))/(w-v)) atTop
        (𝓝 ((Complex.log (w-Z a)-Complex.log (v-Z a))/(w-v))) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hRemote).div_const (w-v)
  apply hLim.congr'
  filter_upwards [eventually_ge_atTop (-a)] with R hR
  have hOrder : -R ≤ a := by linarith
  exact ((c1DysonContourArc Z hDiff hVel (-R) a).rational_twoPole_integral_eq_log_endpoints
    hOrder w v hWV (fun s hs => hW s hs.2) (fun s hs => hV s hs.2)).symm

theorem tendsto_left_arm_reflected_rational_twoPole_integral
    (Z : ℝ → ℂ) (hDiff : Differentiable ℝ Z) (hVel : Continuous (deriv Z))
    (hRe : Tendsto (fun s => (Z s).re) atBot atBot) (a : ℝ)
    (w v : ℂ) (hWV : w ≠ v) (hw : 0 < w.im) (hv : 0 < v.im)
    (hUpper : ∀ s, 0 < (Z s).im)
    (hW : ∀ s, s ≤ a → w-Z s ∈ Complex.slitPlane)
    (hV : ∀ s, s ≤ a → v-Z s ∈ Complex.slitPlane) :
    Tendsto (fun R : ℝ =>
      let γ := c1DysonContourArc Z hDiff hVel (-R) a
      γ.integral (fun z => 1/((w-z)*(v-z)))-γ.conjugate.integral (fun z => 1/((w-z)*(v-z))))
      atTop (𝓝 (((Complex.log (w-Z a)-Complex.log (v-Z a))-
        (Complex.log (w-conj (Z a))-Complex.log (v-conj (Z a))))/(w-v))) := by
  have hMain := tendsto_left_arm_rational_twoPole_integral Z hDiff hVel hRe a w v hWV hW hV
  have hRemote := tendsto_complex_log_difference_of_re_atBot (fun R : ℝ => conj (Z (-R))) w v
    (by simpa only [Complex.conj_re,Function.comp_def] using hRe.comp tendsto_neg_atTop_atBot)
  have hLimStar : Tendsto (fun R : ℝ =>
      ((Complex.log (w-conj (Z a))-Complex.log (v-conj (Z a)))-
        (Complex.log (w-conj (Z (-R)))-Complex.log (v-conj (Z (-R)))))/(w-v)) atTop
      (𝓝 ((Complex.log (w-conj (Z a))-Complex.log (v-conj (Z a)))/(w-v))) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hRemote).div_const (w-v)
  have hStar : Tendsto (fun R : ℝ =>
      (c1DysonContourArc Z hDiff hVel (-R) a).conjugate.integral (fun z => 1/((w-z)*(v-z)))) atTop
      (𝓝 ((Complex.log (w-conj (Z a))-Complex.log (v-conj (Z a)))/(w-v))) := by
    apply hLimStar.congr'
    filter_upwards [eventually_ge_atTop (-a)] with R hR
    have hOrder : -R ≤ a := by linarith
    exact ((c1DysonContourArc Z hDiff hVel (-R) a).conjugate.rational_twoPole_integral_eq_log_endpoints
      hOrder w v hWV (fun s _ => sub_conj_mem_slitPlane_of_upper hw (hUpper s))
      (fun s _ => sub_conj_mem_slitPlane_of_upper hv (hUpper s))).symm
  simpa only [←sub_div] using hMain.sub hStar

theorem sub_mem_slitPlane_of_graph_weak_right_strict_left (G : VerticalGraph) {w z : ℂ}
    (hRight : (G.path w.im).re ≤ w.re) (hLeft : z.re < (G.path z.im).re) :
    w-z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  by_cases hIm : w.im = z.im
  · left
    rw [hIm] at hRight
    simp only [Complex.sub_re]
    linarith
  · exact Or.inr (by simpa only [Complex.sub_im] using sub_ne_zero.mpr hIm)

theorem tendsto_left_arm_reflected_rational_twoPole_integral_of_graph_cuts
    (Z : ℝ → ℂ) (hDiff : Differentiable ℝ Z) (hVel : Continuous (deriv Z))
    (hRe : Tendsto (fun s => (Z s).re) atBot atBot) (a : ℝ)
    (G : VerticalGraph) (w v : ℂ) (hWV : w ≠ v) (hw : 0 < w.im) (hv : 0 < v.im)
    (hUpper : ∀ s, 0 < (Z s).im) (hWGraph : (G.path w.im).re = w.re)
    (hVCut : (G.path v.im).re < v.re)
    (hZCut : ∀ s, s ≤ a → (Z s).re < (G.path (Z s).im).re) :
    Tendsto (fun R : ℝ =>
      let γ := c1DysonContourArc Z hDiff hVel (-R) a
      γ.integral (fun z => 1/((w-z)*(v-z)))-γ.conjugate.integral (fun z => 1/((w-z)*(v-z))))
      atTop (𝓝 (((Complex.log (w-Z a)-Complex.log (v-Z a))-
        (Complex.log (w-conj (Z a))-Complex.log (v-conj (Z a))))/(w-v))) :=
  tendsto_left_arm_reflected_rational_twoPole_integral Z hDiff hVel hRe a w v hWV hw hv hUpper
    (fun s hs => sub_mem_slitPlane_of_graph_weak_right_strict_left G hWGraph.le (hZCut s hs))
    (fun s hs => sub_mem_slitPlane_of_graph_straddling G hVCut (hZCut s hs).le)

end
end AggarwalHuang

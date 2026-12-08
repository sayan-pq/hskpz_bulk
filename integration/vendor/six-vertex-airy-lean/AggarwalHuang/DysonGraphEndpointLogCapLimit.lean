import AggarwalHuang.DysonGraphEndpointLogCapIntegral
import AggarwalHuang.DysonWeightedVerticalAscentCap

/-! # Fixed-endpoint graph-transform logarithm caps vanish in genuine L1 -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem dyson_graph_endpointLog_cap_l1_tendsto_zero_of_real_height_ends
    {α : Type*} {l : Filter α} {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (E A : ℝ) (hSource : ∀ i,|x i| ≤ A) (G : VerticalGraph) {B M : ℝ}
    (hB : ∀ q,|(G.path q).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ q,‖G.velocity q‖ ≤ M) (Z : α → ℂ)
    (hUpper : ∀ᶠ q in l,0 ≤ (Z q).im)
    (hReal : Tendsto (fun q => |(Z q).re|) l atTop)
    (hHeight : Tendsto (fun q => (Z q).im) l (𝓝 0)) (z₀ : ℂ) (e f : Bool) :
    let K := fun q => dysonGraphEndpointLogCapKernel x t E G (Z q).re z₀ e f
    (∀ᶠ q in l,IntegrableOn (K q) (Icc (0:ℝ) (Z q).im) volume ∧
      IntervalIntegrable (K q) volume 0 (Z q).im) ∧
    Tendsto (fun q => ∫ y in Icc (0:ℝ) (Z q).im,‖K q y‖) l (𝓝 0) ∧
    Tendsto (fun q => ∫ y in (0:ℝ)..(Z q).im,K q y) l (𝓝 0) := by
  intro K
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  let C := ∫ y : ℝ,‖G.velocity y*deriv F (G.path y)‖
  have hBounds : ∀ᶠ q in l,
      IntegrableOn (K q) (Icc (0:ℝ) (Z q).im) volume ∧
      (∫ y in Icc (0:ℝ) (Z q).im,‖K q y‖) ≤ 3*C*(Z q).im ∧
      IntervalIntegrable (K q) volume 0 (Z q).im ∧
      ‖∫ y in (0:ℝ)..(Z q).im,K q y‖ ≤ 3*C*(Z q).im := by
    filter_upwards [hUpper,hHeight.eventually_le_const (by norm_num : (0:ℝ)<1),
      hReal.eventually_ge_atTop (A+1),hReal.eventually_ge_atTop (|E|+1),
      hReal.eventually_ge_atTop (2*(B+1+‖z₀‖+Real.pi))] with q hU hOne hS hE hFar
    exact dyson_graph_endpointLog_cap_integrable_integral_norm_le x ht E (Z q).re A (Z q).im
      hSource hS hE G hB hVel hM z₀ hFar hU hOne e f
  have hLimit : Tendsto (fun q => 3*C*(Z q).im) l (𝓝 0) := by
    simpa only [mul_zero] using hHeight.const_mul (3*C)
  refine ⟨hBounds.mono (fun _ h => ⟨h.1,h.2.2.1⟩),?_,?_⟩
  · exact squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (hBounds.mono fun _ h => h.2.1) hLimit
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hBounds.mono fun _ h => h.2.2.2) hLimit

theorem dyson_graph_endpointLog_cap_l1_tendsto_zero_of_ascent_phase {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E b A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (G : VerticalGraph) {B M : ℝ} (hB : ∀ q,|(G.path q).re| ≤ B)
    (hVel : AEStronglyMeasurable G.velocity volume) (hM : ∀ q,‖G.velocity q‖ ≤ M)
    (offset : ℂ) (Z : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (Z q).im)
    (hPhase : ∀ q,finiteDysonPhase t b x (Z q)=offset+(q.val:ℂ))
    (z₀ : ℂ) (e f : Bool) :
    let K := fun q => dysonGraphEndpointLogCapKernel x t E G (Z q).re z₀ e f
    (∀ᶠ q in atTop,IntegrableOn (K q) (Icc (0:ℝ) (Z q).im) volume ∧
      IntervalIntegrable (K q) volume 0 (Z q).im) ∧
    Tendsto (fun q => ∫ y in Icc (0:ℝ) (Z q).im,‖K q y‖) atTop (𝓝 0) ∧
    Tendsto (fun q => ∫ y in (0:ℝ)..(Z q).im,K q y) atTop (𝓝 0) := by
  exact dyson_graph_endpointLog_cap_l1_tendsto_zero_of_real_height_ends x ht E A hSource G hB hVel hM
    Z (Eventually.of_forall fun q => (hUpper q).le)
      (tendsto_abs_re_shifted_ascent_atTop x ht b offset Z hUpper hPhase)
      (tendsto_shifted_dyson_ascent_height_zero x ht b offset Z hUpper hPhase) z₀ e f

end
end AggarwalHuang

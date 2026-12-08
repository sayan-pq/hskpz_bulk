import AggarwalHuang.DysonMeanRadialCapsIdentity
import AggarwalHuang.DysonGraphCountVerticalCapDecay
import AggarwalHuang.VanishingCapsCoreBound

/-!
# The actual mean estimate follows from the verified radial core bound
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate

noncomputable section

set_option maxHeartbeats 1600000

theorem abs_dysonCountMean_halfPhase_le_of_radialCore_bound {m : ℕ} (x : Fin (m+1) → ℝ)
    (hx : StrictMono x) {t u v L M K : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) (γ : VerticalGraph)
    (hBound : ∀ y,|(γ.path y).re| ≤ L) (hVel : AEStronglyMeasurable γ.velocity volume)
    (hVelocity : ∀ y,‖γ.velocity y‖ ≤ M) (hReflect : ∀ y,γ.path (-y)=conj (γ.path y))
    (hGraphSaddle : γ.path v=stieltjesSpectralPoint u v)
    (hGraphPhase : ∀ y : ℝ,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hZero : S 0=stieltjesSpectralPoint u v) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ))
    (hRight : Tendsto (fun r => (S r).re) atTop atTop)
    (hLeft : Tendsto (fun r => (S r).re) atBot atBot)
    (hCore : ∀ a b : ℝ,a < 0 → 0 < b →
      |((c1DysonContourArc S hDiff hDeriv a b).integral
        (dysonGraphCountIntegrand x t (dysonGraphEdge t x u v) γ)).re| ≤ K) :
    |deformedDysonCountMean t x (dysonGraphEdge t x u v)-((k:ℝ)+1/2)| ≤
      (2*(4*Real.pi^2)⁻¹)*K := by
  classical
  let E := dysonGraphEdge t x u v
  let Φ := finiteDysonPhase t E x
  let s := stieltjesSpectralPoint u v
  let H := dysonGraphCountIntegrand x t E γ
  choose a b ha hb hFarA hFarB hEq using fun R : ℝ =>
    exists_dyson_countMean_eq_radial_caps x hx ht hv hMass k hHalf γ hBound hVel hVelocity hReflect
      hGraphSaddle hGraphPhase S hDiff hDeriv hZero hUpper hPhase hRight hLeft R
  let CA (R : ℝ) := ((VerticalGraph.vertical (S (a R)).re).arc 0 (S (a R)).im).integral H
  let CB (R : ℝ) := ((VerticalGraph.vertical (S (b R)).re).arc 0 (S (b R)).im).integral H
  let Core (R : ℝ) := (c1DysonContourArc S hDiff hDeriv (a R) (b R)).integral H
  have hReA : Tendsto (fun R : ℝ => (S (a R)).re) atTop atBot := by
    apply tendsto_atBot.mpr
    intro C
    filter_upwards [eventually_ge_atTop (-C)] with R hR
    have h := hFarA R
    have hAbs := le_abs_self R
    linarith only [h,hAbs,hR]
  have hReB : Tendsto (fun R : ℝ => (S (b R)).re) atTop atTop := by
    apply tendsto_atTop.mpr
    intro C
    filter_upwards [eventually_ge_atTop C] with R hR
    have h := hFarB R
    have hAbs := le_abs_self R
    linarith only [h,hAbs,hR]
  let A := (∑ i,|x i|)+1
  have hSource (i : Fin (m+1)) : |x i| ≤ A := by
    have h := Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
    dsimp only [A]
    linarith only [h]
  have hIm (r : ℝ) : (Φ (S r)).im=(Φ s).im := by
    have h := congrArg Complex.im (hPhase r)
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using h
  have hLower (r : ℝ) : (Φ s).re ≤ (Φ (S r)).re := by
    have h := congrArg Complex.re (hPhase r)
    simp only [Complex.add_re,Complex.ofReal_re] at h
    have hNonneg : 0 ≤ ‖dysonSaddleHessian x u v‖*r^2/2 := by positivity
    linarith only [h,hNonneg]
  have hCA : Tendsto CA atTop (𝓝 0) :=
    tendsto_dyson_graph_count_vertical_caps_zero_of_phase_ends x ht E A hSource γ hBound hVel hVelocity
      (fun R : ℝ => S (a R)) (Eventually.of_forall fun R => hUpper (a R))
      (Eventually.of_forall fun R => hIm (a R)) (Eventually.of_forall fun R => hLower (a R)) (Or.inr hReA)
  have hCB : Tendsto CB atTop (𝓝 0) :=
    tendsto_dyson_graph_count_vertical_caps_zero_of_phase_ends x ht E A hSource γ hBound hVel hVelocity
      (fun R : ℝ => S (b R)) (Eventually.of_forall fun R => hUpper (b R))
      (Eventually.of_forall fun R => hIm (b R)) (Eventually.of_forall fun R => hLower (b R)) (Or.inl hReB)
  let κ := 2*(4*Real.pi^2)⁻¹
  have hκ : 0 ≤ κ := by dsimp only [κ];positivity
  have hCoreBound (R : ℝ) : |(Core R).re| ≤ K := hCore (a R) (b R) (ha R) (hb R)
  have hEquality (R : ℝ) :
      deformedDysonCountMean t x E-((k:ℝ)+1/2)=κ*(CA R+Core R-CB R).re := by
    have h := hEq R
    change deformedDysonCountMean t x E-((k:ℝ)+1/2)=
      (4*Real.pi^2)⁻¹*(2*(CA R+Core R-CB R).re) at h
    calc
      _ = (4*Real.pi^2)⁻¹*(2*(CA R+Core R-CB R).re) := h
      _ = _ := by dsimp only [κ];ring
  exact abs_constant_le_core_of_vanishing_caps hκ hCA hCB hCoreBound hEquality

end

end AggarwalHuang

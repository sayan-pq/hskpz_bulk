import SixVertexJams.GeometricLPPScale
import SixVertexJams.AnchoredProbeWeakLimit
import SixVertexJams.UnitPathMeasureExt

/-!
# The joint compact-window limit of the two boundary walks
-/

namespace SixVertexJams

open Set Filter MeasureTheory Probe Brownian
open scoped ENNReal Topology BigOperators

noncomputable section

namespace Brownian

theorem brownianUnitMeasure_map_neg :
    brownianUnitMeasure.map (fun f : UnitPath => -f) = brownianUnitMeasure := by
  let g : UnitPath → UnitPath := fun f => -f
  have hg : Measurable g := continuous_neg.measurable
  apply unitPathMeasure_ext_of_linear_evaluations
  intro I hI t a
  let F (f : UnitPath) := ∑ i, a i * f (t i)
  let G (f : UnitPath) := ∑ i, (-a i) * f (t i)
  have hF : Measurable F := Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.mul (continuous_eval_const (t i)).measurable
  change (brownianUnitMeasure.map g).map F = brownianUnitMeasure.map F
  have hFG : F ∘ g = G := by
    funext f
    simp [F, G, g, neg_mul, mul_neg]
  rw [Measure.map_map hF hg, hFG]
  unfold F G
  rw [brownianUnitMeasure_linearCombination_gaussian, brownianUnitMeasure_linearCombination_gaussian]
  congr 1
  simp

end Brownian

namespace GeometricLPP

abbrev BoundaryWindowParameters := Ioi (0 : ℝ) × ℝ × ℝ × ℝ × ℝ

def rightBoundaryDrift (d : ℝ) : ContinuousPath :=
  ⟨fun t => d * max t 0, continuous_const.mul (continuous_id.max continuous_const)⟩

/-- The two standardized Brownian or walk profiles run from the origin
outward along their respective boundary. Both paths enter with a plus sign. -/
def boundaryWindowMap (T : ℝ) (z : BoundaryWindowParameters × (UnitPath × UnitPath)) :
    C(Icc (-T) T, ℝ) :=
  (scaledGlueUnitProbePath z.1.1 (-z.1.2.1) z.1.2.2.1 0 z.1.2.2.2.1 z.2 +
    rightBoundaryDrift z.1.2.2.2.2).restrict (Icc (-T) T)

theorem continuous_boundaryWindowMap (T : ℝ) : Continuous (boundaryWindowMap T) := by
  have hBase : Continuous (fun z : BoundaryWindowParameters × (UnitPath × UnitPath) =>
      ((z.1.1, -z.1.2.1, z.1.2.2.1, (0 : ℝ), z.1.2.2.2.1), z.2)) := by fun_prop
  have hD : Continuous rightBoundaryDrift := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun p : ℝ × ℝ => p.1 * max p.2 0
    fun_prop
  have hp : Continuous (fun z : BoundaryWindowParameters × (UnitPath × UnitPath) => z.1.2.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))
  exact (ContinuousMap.continuous_restrict _).comp
    ((continuous_scaledGlueUnitProbePath.comp hBase).add (hD.comp hp))

def boundaryWindowLaw (T : ℝ) (P : BoundaryWindowParameters)
    (μL μR : ProbabilityMeasure UnitPath) : ProbabilityMeasure C(Icc (-T) T, ℝ) :=
  ((pointLaw P).prod (μL.prod μR)).map (continuous_boundaryWindowMap T).measurable.aemeasurable

/-- Weak convergence of each centered geometric walk gives the joint
boundary window limit for any convergent deterministic scales. -/
theorem tendsto_boundaryWindowLaw
    {P : ℕ → BoundaryWindowParameters} {P₀ : BoundaryWindowParameters}
    {μL μR : ℕ → ProbabilityMeasure UnitPath}
    (hP : Tendsto P atTop (𝓝 P₀)) (hL : Tendsto μL atTop (𝓝 brownianUnitLaw))
    (hR : Tendsto μR atTop (𝓝 brownianUnitLaw)) (T : ℝ) :
    Tendsto (fun n => boundaryWindowLaw T (P n) (μL n) (μR n)) atTop
      (𝓝 (boundaryWindowLaw T P₀ brownianUnitLaw brownianUnitLaw)) := by
  have hPair := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hL.prodMk_nhds hR)
  have hAll := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    ((continuous_pointLaw.continuousAt.tendsto.comp hP).prodMk_nhds hPair)
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hAll (continuous_boundaryWindowMap T)

def shiftedBoundaryBrownianPath (dL dR : ℝ) (B : ContinuousPath) : ContinuousPath :=
  Real.sqrt 2 • B + ⟨fun t => dL * max (-t) 0,
    continuous_const.mul (continuous_id.neg.max continuous_const)⟩ + rightBoundaryDrift dR

/-- The limiting independent two-sided boundary noise has diffusion two
and the prescribed one-sided drifts. -/
theorem boundaryWindowLaw_brownian_eq (T : ℝ) {S : ℝ} (hS : 0 < S) (hTS : T ≤ S) (dL dR : ℝ) :
    (boundaryWindowLaw T (⟨S, hS⟩, Real.sqrt (2*S), Real.sqrt (2*S), dL, dR)
      brownianUnitLaw brownianUnitLaw : Measure C(Icc (-T) T, ℝ)) =
      twoSidedBrownianMeasure.map (fun B => (shiftedBoundaryBrownianPath dL dR B).restrict (Icc (-T) T)) := by
  let P : BoundaryWindowParameters := (⟨S, hS⟩, Real.sqrt (2*S), Real.sqrt (2*S), dL, dR)
  let F := boundaryWindowMap T ∘ Prod.mk P
  let N (p : UnitPath × UnitPath) := (-p.1, p.2)
  let R := windowRestriction T
  let W (p : UnitPath × UnitPath) := R (Real.sqrt S • glueUnitProbePath S p)
  let U (q : C(Icc (-T) T, ℝ)) := Real.sqrt 2 • q +
    R ⟨fun t => dL * max (-t) 0, continuous_const.mul (continuous_id.neg.max continuous_const)⟩ +
    R (rightBoundaryDrift dR)
  have hR : Continuous R := ContinuousMap.continuous_restrict _
  have hW : Continuous W := hR.comp ((continuous_glueUnitProbePath S).const_smul _)
  have hU : Continuous U := ((continuous_id.const_smul _).add continuous_const).add continuous_const
  have hN : Measurable N := (continuous_fst.neg.prodMk continuous_snd).measurable
  have hF : F = (U ∘ W) ∘ N := by
    funext p
    ext t
    change Real.sqrt (2*S) * p.2 (clippedTime (((t : ℝ) + 0) / S)) -
      (-Real.sqrt (2*S)) * p.1 (clippedTime (-((t : ℝ) + 0) / S)) + dL * max (-((t : ℝ) + 0)) 0 +
      dR * max (t : ℝ) 0 = Real.sqrt 2 * (Real.sqrt S *
        (p.2 (clippedTime ((t : ℝ) / S)) - (-p.1) (clippedTime (-(t : ℝ) / S)))) +
        dL * max (-(t : ℝ)) 0 + dR * max (t : ℝ) 0
    rw [add_zero, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)), ContinuousMap.neg_apply]
    ring
  have hInv : (brownianUnitMeasure.prod brownianUnitMeasure).map N =
      brownianUnitMeasure.prod brownianUnitMeasure := by
    change (brownianUnitMeasure.prod brownianUnitMeasure).map
      (Prod.map (fun f : UnitPath => -f) id) = _
    rw [← Measure.map_prod_map _ _ continuous_neg.measurable measurable_id,
      brownianUnitMeasure_map_neg, Measure.map_id]
  change ((Measure.dirac P).prod (brownianUnitMeasure.prod brownianUnitMeasure)).map (boundaryWindowMap T) = _
  rw [Measure.dirac_prod, Measure.map_map (continuous_boundaryWindowMap T).measurable measurable_prodMk_left]
  change (brownianUnitMeasure.prod brownianUnitMeasure).map F = _
  have hWlaw : (brownianUnitMeasure.prod brownianUnitMeasure).map W = twoSidedBrownianMeasure.map R :=
    (twoSidedBrownianMeasure_window_eq_unitProduct hTS hS).symm
  rw [hF, ← Measure.map_map (hU.comp hW).measurable hN, hInv,
    ← Measure.map_map hU.measurable hW.measurable, hWlaw,
    Measure.map_map hU.measurable hR.measurable]
  rfl

end GeometricLPP

end

end SixVertexJams

module

public import HalfSpaceKPZ.Polymer.KPZBulkTheorem
public import HalfSpaceKPZ.Polymer.ACQLeftFiniteResidual
public import HalfSpaceKPZ.Polymer.BarraquandWangTrapezoidPhysicalLimit
public import HalfSpaceKPZ.Polymer.WhittakerRightBoundaryBarnesEvaluation
public import HalfSpaceKPZ.Polymer.UnboundPhaseFiniteBridgeMesh
public import HalfSpaceKPZ.Polymer.UnboundPhaseFiniteGridComparison

/-! # Manuscript conclusions from the remaining exact input statements -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The aligned finite Barraquand–Wang identity for the actual lattice
tail and exceptional-row rectangle. -/
theorem raw_wallTail_map_eq {N : ℕ} {α t x : ℝ} (ha : 1 ≤ latticeTheta N+α)
    (hm : 0 ≤ ⌊x*Real.sqrt (N:ℝ)/2⌋) (hTm : ⌊x*Real.sqrt (N:ℝ)/2⌋ ≤ ⌊t*(N:ℝ)/2⌋) :
    (environmentLaw (latticeTheta N)).map (unnormalizedRobinWallTailSum N α t x) =
      ((exceptionalRowLaw α N).prod (environmentLaw (latticeTheta N))).map
        (unnormalizedExceptionalWallRectangle N t x) :=
  raw_wallTail_map_eq_of_ishiiStade whittakerOddBoundaryIshiiStade ha hm hTm

/-- The all-rank boundary evaluation gives the continuum integrated wall
identity at each fixed wall parameter, time, and spatial cutoff. -/
theorem integratedRobinWallLaw_of_ishiiStade {b t z : ℝ} (ht : 0 < t) (hz : 0 ≤ z)
    (W : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (hIS : WhittakerOddBoundaryIshiiStade) : IntegratedRobinWallLaw ht W F z := by
  apply integratedRobinWallLaw_of_finite_law ht hz W F
  have hs : Tendsto (fun N : ℕ ↦ sqrt (N:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hs.eventually_ge_atTop (b+1/2),eventually_wallTailCutoff_le_time (x := z) ht] with N hN hCut
  exact raw_wallTail_map_eq_of_ishiiStade hIS (by unfold latticeTheta; linarith)
    (Int.floor_nonneg.mpr (by positivity)) hCut

theorem integratedRobinWallLaws_of_ishiiStade (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (hIS : WhittakerOddBoundaryIshiiStade) : IntegratedRobinWallLaws F := by
  unfold IntegratedRobinWallLaws
  intro _ _ _ _ ht W _ z hz
  exact integratedRobinWallLaw_of_ishiiStade (z := z) ht hz W F hIS

/-- The continuum integrated wall law with the exact factor two,
for arbitrary continuous versions of the Robin and full-space kernels. -/
theorem integratedRobinWallLaw {b t z : ℝ} (ht : 0 < t) (hz : 0 ≤ z)
    (W : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ) : IntegratedRobinWallLaw ht W F z :=
  integratedRobinWallLaw_of_ishiiStade ht hz W F whittakerOddBoundaryIshiiStade

theorem integratedRobinWallLaws (F : ContinuousSHEVersion fullSHEKernelBound univ) : IntegratedRobinWallLaws F :=
  integratedRobinWallLaws_of_ishiiStade F whittakerOddBoundaryIshiiStade

theorem robinUnboundFiniteGridDomination : RobinUnboundFiniteGridDomination :=
  robinUnboundFiniteGridDomination_of_freeBridgeComparison unboundEvenMeshFreeBridgeComparison

/-- Proposition 3.2 follows from the scalar crossover and integrated wall
identities through the finite-grid comparison for the actual lattice law. -/
theorem robinWallUpperTightness_of_crossoverLaw_and_wallLaw
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (hLaw : FullSHEAiryCrossoverLaw F)
    (hWall : ∀ {b t : ℝ}, 1 ≤ t → ∀ (ht : 0 < t) (W : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0)),
      Measurable (Function.uncurry W.kernel) → ∀ z ≥ 0, IntegratedRobinWallLaw ht W F z) :
    RobinWallUpperTightness :=
  robinWallUpperTightness_of_finiteGridDomination F mF hLaw hWall robinUnboundFiniteGridDomination

/-- Proposition 3.2, conditional on the scalar full-space crossover law. -/
theorem robinWallUpperTightness_of_crossoverLaw
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (hLaw : FullSHEAiryCrossoverLaw F) : RobinWallUpperTightness :=
  robinWallUpperTightness_of_crossoverLaw_and_wallLaw F mF hLaw
    (fun _ ht W _ z hz ↦ integratedRobinWallLaw (z := z) ht hz W F)

section Manuscript

variable (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (R : ∀ α : ℝ, ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mD : Measurable (Function.uncurry D.kernel)) (mF : Measurable (Function.uncurry F.kernel))
    (mR : ∀ α, Measurable (Function.uncurry (R α).kernel))
    (hMix : FullOriginSquareFiniteMixedLimit)
    (β : Ioi (0 : ℝ) → ℝ) (hβ₀ : ∀ T, 0 < β T) (hβ : Tendsto β atTop atTop)

include D F R mD mF mR hMix β hβ₀ hβ

theorem theorem1_3_of_blueprintInputs
    (σ : ProbabilityMeasure C(ℝ × ℝ,ℝ)) (hRat : LandscapeUnitSheetRationalLimit F σ)
    (μ : Ioi (0 : ℝ) → ℝ) (hμ : Tendsto (fun T ↦ max (-μ T) 0/β T) atTop (𝓝 0)) :
    ∃ ν : ProbabilityMeasure C(SHEEndpointDomain univ,ℝ),
      LandscapeMetricLaw (ν : Measure C(SHEEndpointDomain univ,ℝ)) (σ : Measure C(ℝ × ℝ,ℝ)) ∧
      let α (T : Ioi (0 : ℝ)) := μ T/(T : ℝ)^(1/3:ℝ)
      ∃ X : Ioi (0 : ℝ) → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ),
        (∀ T, Measurable (X T)) ∧
        (∀ T, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e,
          X T ω e = 2^(1/3:ℝ)/(T : ℝ)^(1/3:ℝ)*
            (log ((R (α T)).kernel (bulkClippedEndpoints T.property (β T) e) ω)
              + (T : ℝ)*(e.val.2.2-e.val.1.2)/24)) ∧
        (∀ K : Set (SHEEndpointDomain univ), IsCompact K → ∀ᶠ T : Ioi (0 : ℝ) in atTop, ∀ e ∈ K,
          fullSHEEndpointOfHalfLine (bulkClippedEndpoints T.property (β T) e) = bulkRescaledEndpoints T.property (β T) e) ∧
        TendstoInDistribution X atTop id (fun _ ↦ whiteNoiseLaw) (ν : Measure C(SHEEndpointDomain univ,ℝ)) :=
  theorem1_3_of_crossoverLaw_upper_and_rationalSheet D F R mD mF mR
    (fullSHEAiryCrossoverLaw_of_squareFiniteMixedLimit F hMix)
    (robinWallUpperTightness_of_crossoverLaw F mF
      (fullSHEAiryCrossoverLaw_of_squareFiniteMixedLimit F hMix))
    σ hRat β μ hβ₀ hβ hμ

theorem theorem1_4a_of_blueprintInputs {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (hsub : t < 4/c) :
    TendstoInDistribution
      (fun T : Ioi (0 : ℝ) ↦ phaseRobinHeight T.property (hβ₀ T) ht (R (phaseRobinParameter T (β T) c)))
      atTop (fun z : ℝ ↦ z*(t/2)^(1/3:ℝ)) (fun _ ↦ whiteNoiseLaw) gueTracyWidomMeasure :=
  theorem1_4a_of_wallLaw_and_crossoverLaw D F R mD mF mR
    (fullSHEAiryCrossoverLaw_of_squareFiniteMixedLimit F hMix)
    (integratedRobinWallLaws F) β hβ₀ hβ hc ht hsub

theorem theorem1_4b_of_blueprintInputs {c t : ℝ} (hc : 0 < c) (hsuper : 4/c < t) :
    let ht : 0 < t := (div_pos (by norm_num) hc).trans hsuper
    let X (T : Ioi (0 : ℝ)) := phaseRobinHeight T.property (hβ₀ T) ht (R (phaseRobinParameter T (β T) c))
    TendstoInDistribution (fun T ω ↦ (X T ω-c/2*(c*t-4)*(β T)^2)/sqrt ((c*t-2)*β T))
      atTop id (fun _ ↦ whiteNoiseLaw) (gaussianReal 0 1) ∧
    ∀ M : ℝ, Tendsto (fun T ↦ whiteNoiseLaw {ω | X T ω ≤ M}) atTop (𝓝 0) :=
  theorem1_4b_of_wallLaw_and_crossoverLaw D F R mD mF mR
    (fullSHEAiryCrossoverLaw_of_squareFiniteMixedLimit F hMix)
    (integratedRobinWallLaws F) β hβ₀ hβ hc hsuper

theorem theorem1_4c_of_blueprintInputs (t : Ioi (0 : ℝ) → ℝ) {c κ : ℝ} (hc : 0 < c)
    (hκ : Tendsto (fun T ↦ (β T)^(3/2:ℝ)*(t T-4/c)) atTop (𝓝 κ)) :
    (∀ᶠ T in atTop, 0 < t T) ∧
    TendstoInDistribution
      (fun T ω ↦ phaseRobinHeight T.property (hβ₀ T) (positivePhaseDuration_pos (t T))
          (R (phaseRobinParameter T (β T) c)) ω/sqrt (2*β T))
      atTop (fun g : ℝ ↦ max g 0) (fun _ ↦ whiteNoiseLaw) (gaussianReal (c^2*κ/(2*sqrt 2)) 1) :=
  theorem1_4c_of_wallLaw_and_crossoverLaw D F R mD mF mR
    (fullSHEAiryCrossoverLaw_of_squareFiniteMixedLimit F hMix)
    (integratedRobinWallLaws F) β hβ₀ hβ t hc hκ

end Manuscript

end HalfSpaceKPZ.Polymer

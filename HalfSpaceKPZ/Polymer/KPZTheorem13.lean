module

public import HalfSpaceKPZ.Polymer.ACQBackwardFredholmEquality
public import HalfSpaceKPZ.Polymer.KPZBlueprintTheorems
public import HalfSpaceKPZ.Polymer.KPZAggarwalHuangConvergence
public import HalfSpaceKPZ.Polymer.LandscapeUnitSheetGeometricLimit
public import HalfSpaceKPZ.Polymer.AiryRankedPathLaw
public import HalfSpaceKPZ.Polymer.LandscapeUnitSheetFromAiryReference

/-! # Reduction of the bulk limit to geometric couplings of the unit sheet -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The compact-open conclusion of Theorem 1.3, with the parabolic
Airy sheet law and a directed landscape satisfying metric composition.
The clipped field agrees with the manuscript field eventually on every compact. -/
@[expose] def BulkKPZConvergenceToLandscape
    (R : ∀ α : ℝ, ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (β μ : Ioi (0 : ℝ) → ℝ) : Prop :=
  ∃ σ : ProbabilityMeasure C(ℝ × ℝ,ℝ), IsParabolicAirySheetLawRelativeTo parabolicAiryRankedPathLaw σ.toMeasure ∧
    ∃ L : ProbabilityMeasure C(SHEEndpointDomain univ,ℝ),
      LandscapeMetricLaw L.toMeasure σ.toMeasure ∧
      let α (T : Ioi (0 : ℝ)) := μ T/(T : ℝ)^(1/3:ℝ)
      ∃ X : Ioi (0 : ℝ) → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ),
        (∀ T, Measurable (X T)) ∧
        (∀ T, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e,
          X T ω e = 2^(1/3:ℝ)/(T : ℝ)^(1/3:ℝ)*
            (log ((R (α T)).kernel (bulkClippedEndpoints T.property (β T) e) ω)
              + (T : ℝ)*(e.val.2.2-e.val.1.2)/24)) ∧
        (∀ K : Set (SHEEndpointDomain univ), IsCompact K → ∀ᶠ T : Ioi (0 : ℝ) in atTop, ∀ e ∈ K,
          fullSHEEndpointOfHalfLine (bulkClippedEndpoints T.property (β T) e) = bulkRescaledEndpoints T.property (β T) e) ∧
        TendstoInDistribution X atTop id (fun _ ↦ whiteNoiseLaw) L.toMeasure

/-- Theorem 1.3 follows from the geometric identification of every unit
sheet subsequential limit with the same parabolic Airy line ensemble. -/
theorem theorem1_3_of_geometricCouplings
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (R : ∀ α : ℝ, ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mD : Measurable (Function.uncurry D.kernel)) (mF : Measurable (Function.uncurry F.kernel))
    (mR : ∀ α, Measurable (Function.uncurry (R α).kernel))
    (hJoint : LandscapeUnitSheetGeometricCouplings F parabolicAiryRankedPathLaw)
    (β : Ioi (0 : ℝ) → ℝ) (hβ₀ : ∀ T, 0 < β T) (hβ : Tendsto β atTop atTop)
    (μ : Ioi (0 : ℝ) → ℝ) (hμ : Tendsto (fun T ↦ max (-μ T) 0/β T) atTop (𝓝 0)) :
    BulkKPZConvergenceToLandscape R β μ := by
  obtain ⟨σ,hGeo,hSheet⟩ := exists_landscapeUnitSheetLimit_of_geometricCouplings F mF
    (fullSHEAiryCrossoverLaw F) parabolicAiryRankedPathLaw_map_stationaryTopLine hJoint
  exact ⟨σ,hGeo,theorem1_3_of_blueprintInputs D F R mD mF mR fullOriginSquareFiniteMixedLimit β hβ₀ hβ
    σ (landscapeUnitSheetRationalLimit_of_sheetLimit F mF σ hSheet) μ hμ⟩

private theorem theorem1_3_of_airySheetStabilization_and_rankedConvergence
    (hStab : AirySheetStabilization) (hRanked : WuKPZLineEnsembleConvergence)
    (R : ∀ α : ℝ, ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (β : Ioi (0 : ℝ) → ℝ) (hβ₀ : ∀ T, 0 < β T) (hβ : Tendsto β atTop atTop)
    (μ : Ioi (0 : ℝ) → ℝ) (hμ : Tendsto (fun T ↦ max (-μ T) 0/β T) atTop (𝓝 0)) :
    BulkKPZConvergenceToLandscape R β μ := by
  obtain ⟨D,mD,_,_⟩ := nonempty_continuousSHEVersion_dirichlet.some.exists_jointlyMeasurable
  obtain ⟨F,mF,_,_⟩ := nonempty_continuousSHEVersion_full.some.exists_jointlyMeasurable
  choose R' mR' _ hR' using fun α ↦ (R α).exists_jointlyMeasurable
  have hGeo := landscapeUnitSheetGeometricCouplings_of_rankedConvergence_reference F mF
    hRanked (airySheetReferenceCoupling_of_stabilization hStab)
  obtain ⟨σ,hσ,L,hL,X,mX,hX,hClip,hLim⟩ :=
    theorem1_3_of_geometricCouplings D F R' mD mF mR' hGeo β hβ₀ hβ μ hμ
  refine ⟨σ,hσ,L,hL,X,mX,?_,hClip,hLim⟩
  intro T
  filter_upwards [hX T,hR' (μ T/(T : ℝ)^(1/3:ℝ))] with ω hXω hRω e
  rw [hXω e,hRω (bulkClippedEndpoints T.property (β T) e)]

/-- Theorem 1.3 under Airy sheet stabilization and the strong
Aggarwal–Huang characterization. -/
theorem theorem1_3_of_airySheetStabilization_and_aggarwalHuang
    (hStab : AirySheetStabilization) (hAH : AggarwalHuangParabolicCharacterization)
    (R : ∀ α : ℝ, ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (β : Ioi (0 : ℝ) → ℝ) (hβ₀ : ∀ T, 0 < β T) (hβ : Tendsto β atTop atTop)
    (μ : Ioi (0 : ℝ) → ℝ) (hμ : Tendsto (fun T ↦ max (-μ T) 0/β T) atTop (𝓝 0)) :
    BulkKPZConvergenceToLandscape R β μ :=
  theorem1_3_of_airySheetStabilization_and_rankedConvergence hStab
    (wuKPZLineEnsembleConvergence_of_aggarwalHuang hAH) R β hβ₀ hβ μ hμ

/-- Theorem 1.3 with the Aggarwal–Huang characterization as the sole
deferred input. The Airy sheet stabilization identity follows from DOV Theorem 6.3. -/
theorem theorem1_3_of_aggarwalHuang
    (hAH : AggarwalHuangParabolicCharacterization)
    (R : ∀ α : ℝ, ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (β : Ioi (0 : ℝ) → ℝ) (hβ₀ : ∀ T, 0 < β T) (hβ : Tendsto β atTop atTop)
    (μ : Ioi (0 : ℝ) → ℝ) (hμ : Tendsto (fun T ↦ max (-μ T) 0/β T) atTop (𝓝 0)) :
    BulkKPZConvergenceToLandscape R β μ :=
  theorem1_3_of_airySheetStabilization_and_aggarwalHuang airySheetStabilization hAH R β hβ₀ hβ μ hμ

/-- Theorem 1.3 also follows from the nearest-neighbor Gibbs characterization
for ensembles with a uniformly tight parabolically centered top curve. -/
theorem theorem1_3_of_aggarwalHuang_tightTop
    (hAH : AggarwalHuangTightTopCharacterization)
    (R : ∀ α : ℝ, ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (β : Ioi (0 : ℝ) → ℝ) (hβ₀ : ∀ T, 0 < β T) (hβ : Tendsto β atTop atTop)
    (μ : Ioi (0 : ℝ) → ℝ) (hμ : Tendsto (fun T ↦ max (-μ T) 0/β T) atTop (𝓝 0)) :
    BulkKPZConvergenceToLandscape R β μ :=
  theorem1_3_of_airySheetStabilization_and_rankedConvergence airySheetStabilization
    (wuKPZLineEnsembleConvergence_of_aggarwalHuang_tightTop hAH) R β hβ₀ hβ μ hμ

end HalfSpaceKPZ.Polymer

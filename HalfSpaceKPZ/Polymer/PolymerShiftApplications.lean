module

public import HalfSpaceKPZ.Polymer.PolymerShift
public import HalfSpaceKPZ.Polymer.BulkTouchingRatio
public import HalfSpaceKPZ.Polymer.TouchingPhaseLimit
public import HalfSpaceKPZ.Polymer.HalfBrownianTightness

/-! # Applying the shift law to the bulk and touching limits -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The law of the continuous touching mass translated to a wall start at time zero. -/
theorem map_continuous_touching_eq_wall_duration {α : ℝ} {s t : ℝ}
    (hst : s < t) (r : Ici (0 : ℝ))
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel)) :
    let a : SHEEndpointDomain (Ici (0 : ℝ)) := ⟨((r,s),(r,t)),r.property,r.property,hst⟩
    let w : SHEEndpointDomain (Ici (0 : ℝ)) :=
      ⟨((0,0),(2*r,t-s)),le_rfl,mul_nonneg two_pos.le r.property,sub_pos.mpr hst⟩
    whiteNoiseLaw.map (R.kernel a-D.kernel a) = whiteNoiseLaw.map (R.kernel w) :=
  map_continuous_touching_eq_wall_duration_of_fullTower hst r D R mR
    (eventually_fullTowerAnchoredJoint_shift hst (fun _ : Unit ↦ r))

/-- The reference touching ratio vanishes under the wall upper-tail and
full-space one-point law inputs. -/
theorem tendstoInMeasure_bulk_touchingRatio_of_upper
    (T β μ : ℕ → ℝ) {B : ℝ} (hB : 1 < B) (hT₀ : ∀ N, 0 < T N) (hT : Tendsto T atTop atTop)
    (hβ₀ : ∀ N, 0 < β N) (hβ : Tendsto β atTop atTop)
    (hμ : Tendsto (fun N ↦ max (-μ N) 0/β N) atTop (𝓝 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (mD : Measurable (Function.uncurry D.kernel))
    (hLaw : FullSHEAiryCrossoverLaw F) (hUpper : RobinWallUpperTightness) :
    let α (N : ℕ) := μ N*(T N)^(-(1/3):ℝ)
    let a (N : ℕ) := bulkReferenceStart (T N) (β N) B
    let b (N : ℕ) := bulkReferenceEnd (T N) (β N) B
    ∀ (R : ∀ N, ContinuousSHEVersion (robinSHEKernelBound (α N)) (Ici 0)),
      TendstoInMeasure whiteNoiseLaw (fun N ω ↦
        let ha := (bulkReference_space_pos B (hT₀ N) (hβ₀ N)).le
        let e : SHEEndpointDomain (Ici (0 : ℝ)) := ⟨(a N,b N),ha,ha,bulkReference_time_lt (β N) (hT₀ N) hB⟩
        ((R N).kernel e ω-D.kernel e ω)/F.kernel (fullSHEEndpointOfHalfLine e) ω) atTop 0 := by
  intro α a b R
  exact tendstoInMeasure_bulk_touchingRatio_of_fullTower_and_upper
    T β μ hB hT₀ hT hβ₀ hβ hμ F mF D mD hLaw hUpper R (Eventually.of_forall fun N ↦
      eventually_fullTowerAnchoredJoint_shift (bulkReference_time_lt (β N) (hT₀ N) hB)
        (fun _ : Unit ↦ ⟨(a N).1,(bulkReference_space_pos B (hT₀ N) (hβ₀ N)).le⟩))

/-- The crossover law and the wall upper-tail estimate supply all
reference bridge limits needed in the compact-open bulk comparison. -/
theorem exists_bulkReferenceLimits_of_crossoverLaw_and_upper
    (T β μ : ℕ → ℝ) (B : ℝ) (hT₀ : ∀ N, 0 < T N) (hT : Tendsto T atTop atTop)
    (hβ₀ : ∀ N, 0 < β N) (hβ : Tendsto β atTop atTop) (hB : 1 < B)
    (hμ : Tendsto (fun N ↦ max (-μ N) 0/β N) atTop (𝓝 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (mD : Measurable (Function.uncurry D.kernel))
    (hLaw : FullSHEAiryCrossoverLaw F) (hUpper : RobinWallUpperTightness)
    (R : ∀ N, ContinuousSHEVersion
      (robinSHEKernelBound (μ N/(T N)^(1/3:ℝ))) (Ici 0)) :
    Nonempty (BulkReferenceLimits T β (fun N ↦ μ N/(T N)^(1/3:ℝ)) B hT₀ hβ₀ hB F D R) := by
  have hExp : (fun N ↦ μ N/(T N)^(1/3:ℝ)) = (fun N ↦ μ N*(T N)^(-(1/3):ℝ)) := by
    funext N
    rw [rpow_neg (hT₀ N).le, div_eq_mul_inv]
  let HasReference (a : ℕ → ℝ) : Prop :=
    ∀ W : ∀ N, ContinuousSHEVersion (robinSHEKernelBound (a N)) (Ici 0),
      Nonempty (BulkReferenceLimits T β a B hT₀ hβ₀ hB F D W)
  suffices hReference : HasReference (fun N ↦ μ N/(T N)^(1/3:ℝ)) from hReference R
  rw [hExp]
  intro R
  exact exists_bulkReferenceLimits_of_crossoverLaw_and_touchingRatio
    T β _ B hT₀ hT hβ₀ hβ hB F mF hLaw D R
    (tendstoInMeasure_bulk_touchingRatio_of_upper T β μ hB hT₀ hT hβ₀ hβ hμ F mF D mD hLaw hUpper R)

/-- At time zero the diagonal touching mass and the wall-start Robin mass
have equal laws for the same continuous versions. -/
theorem map_touching_eq_wall (α : ℝ) {u : ℝ} (hu : 0 < u)
    (d : ℝ≥0) (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0)) :
    let e : SHEEndpointDomain (Ici 0) := ⟨(((d : ℝ),0),((d : ℝ),u)),d.property,d.property,hu⟩
    whiteNoiseLaw.map (fun ω ↦ R.kernel e ω-D.kernel e ω) =
      whiteNoiseLaw.map (stationaryRobinSHEKernel hu R 0 (2*d)) :=
  map_touching_eq_wall_of_fullTower α hu d D R
    (eventually_fullTowerAnchoredJoint_shift hu (fun _ : Unit ↦ ⟨d,d.property⟩))

/-- The touching-height Gaussian limit under the integrated wall law and
half-Brownian tightness inputs. -/
theorem tendstoInDistribution_touching_of_wallLaw
    (T β t : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hT₀ : ∀ N, 0 < T N) (hT : Tendsto T atTop atTop)
    (hβ₀ : ∀ N, 0 < β N) (hβ : Tendsto β atTop atTop)
    (ht₀ : ∀ N, 0 < t N) (ht : ∀ᶠ N in atTop, 3 ≤ c*t N)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (mD : Measurable (Function.uncurry D.kernel))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) :
    let r (N : ℕ) := (T N)^(1/3:ℝ)
    let b (N : ℕ) := c*β N/r N
    let u (N : ℕ) := T N*t N
    let d (N : ℕ) : ℝ≥0 := (β N*(r N)^2).toNNReal
    let hu (N : ℕ) : 0 < u N := mul_pos (hT₀ N) (ht₀ N)
    ∀ (R : ∀ N, ContinuousSHEVersion (robinSHEKernelBound (-b N)) (Ici 0)),
      (∀ N, Measurable (Function.uncurry (R N).kernel)) →
      (∀ᶠ N in atTop, ∀ y ≥ 0, IntegratedRobinWallLaw (hu N) (R N) F y) →
      IsTightMeasureSet (range fun N ↦ brownianNoiseLaw.map (halfBrownianHeightScale (hu N) F)) →
      TendstoInDistribution
        (fun N ω ↦ let e : SHEEndpointDomain (Ici 0) :=
                     ⟨(((d N : ℝ),0),((d N : ℝ),u N)),(d N).property,(d N).property,hu N⟩
                   let H := log ((R N).kernel e ω-D.kernel e ω)
                   ((H+u N/24)/r N-c/2*(c*t N-4)*(β N)^2)/sqrt ((c*t N-2)*β N))
        atTop id (fun _ ↦ whiteNoiseLaw) (gaussianReal 0 1) := by
  intro r b u d hu R mR hIntegrated hCQ
  exact tendstoInDistribution_touching_of_fullTower_and_wallLaw
    T β t hc hT₀ hT hβ₀ hβ ht₀ ht D mD F mF R mR hIntegrated hCQ
    (Eventually.of_forall fun N ↦ eventually_fullTowerAnchoredJoint_shift (hu N)
      (fun _ : Unit ↦ ⟨d N,(d N).property⟩))

/-- The touching-height Gaussian limit from the integrated wall law and the
one-point crossover law for the actual full-space SHE. -/
theorem tendstoInDistribution_touching_of_wallLaw_and_crossoverLaw
    (T β t : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hT₀ : ∀ N, 0 < T N) (hT : Tendsto T atTop atTop)
    (hβ₀ : ∀ N, 0 < β N) (hβ : Tendsto β atTop atTop)
    (ht₀ : ∀ N, 0 < t N) (ht : ∀ᶠ N in atTop, 3 ≤ c*t N)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (mD : Measurable (Function.uncurry D.kernel))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F) :
    let r (N : ℕ) := (T N)^(1/3:ℝ)
    let b (N : ℕ) := c*β N/r N
    let u (N : ℕ) := T N*t N
    let d (N : ℕ) : ℝ≥0 := (β N*(r N)^2).toNNReal
    let hu (N : ℕ) : 0 < u N := mul_pos (hT₀ N) (ht₀ N)
    ∀ (R : ∀ N, ContinuousSHEVersion (robinSHEKernelBound (-b N)) (Ici 0)),
      (∀ N, Measurable (Function.uncurry (R N).kernel)) →
      (∀ᶠ N in atTop, ∀ y ≥ 0, IntegratedRobinWallLaw (hu N) (R N) F y) →
      TendstoInDistribution
        (fun N ω ↦ let e : SHEEndpointDomain (Ici 0) :=
                     ⟨(((d N : ℝ),0),((d N : ℝ),u N)),(d N).property,(d N).property,hu N⟩
                   let H := log ((R N).kernel e ω-D.kernel e ω)
                   ((H+u N/24)/r N-c/2*(c*t N-4)*(β N)^2)/sqrt ((c*t N-2)*β N))
        atTop id (fun _ ↦ whiteNoiseLaw) (gaussianReal 0 1) := by
  intro r b u d hu R mR hIntegrated
  have hInf : Tendsto u atTop atTop := by
    refine tendsto_atTop.2 fun x ↦ ?_
    filter_upwards [ht, (hT.const_mul_atTop (show 0 < 3/c by positivity)).eventually_ge_atTop x]
      with N htN hN
    have hLower : 3/c ≤ t N := (div_le_iff₀ hc).mpr (by rwa [mul_comm])
    exact hN.trans (by simpa only [u,mul_comm] using mul_le_mul_of_nonneg_left hLower (hT₀ N).le)
  have hTight := isTightMeasureSet_halfBrownianHeightScale_of_crossoverLaw u hu hInf F mF hLaw
  exact tendstoInDistribution_touching_of_wallLaw T β t hc hT₀ hT hβ₀ hβ ht₀ ht D mD F mF R mR hIntegrated hTight

end HalfSpaceKPZ.Polymer

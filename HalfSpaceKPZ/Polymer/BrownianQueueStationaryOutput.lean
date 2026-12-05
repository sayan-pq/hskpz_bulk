module

public import HalfSpaceKPZ.Polymer.BrownianQueueOutput

/-! # The compact output of the queue driven by two-sided Brownian motion -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Workload and the negative forward input from any deterministic cut.
The future path uses the variance-one clock. -/
@[expose] def brownianStationaryQueueStart (θ s : ℝ) (p : BrownianPathPair) : ℝ × C(ℝ≥0,ℝ) :=
  (brownianQueueWorkload θ s p,-brownianQueueFuture s p)

theorem measurable_brownianStationaryQueueStart (θ s : ℝ) : Measurable (brownianStationaryQueueStart θ s) :=
  (measurable_brownianQueueWorkload θ s).prodMk (measurable_brownianQueueFuture s).neg

theorem map_brownianStationaryQueueStart {θ : ℝ} (hθ : 0 < θ) (s : ℝ) :
    brownianPathPairLaw.map (brownianStationaryQueueStart θ s) = (expMeasure θ).prod brownianPathLaw := by
  change brownianPathPairLaw.map (Prod.map (id : ℝ → ℝ) (Neg.neg : C(ℝ≥0,ℝ) → _) ∘
    fun p ↦ (brownianQueueWorkload θ s p,brownianQueueFuture s p)) = _
  rw [← Measure.map_map (measurable_id.prodMap measurable_neg)
    ((measurable_brownianQueueWorkload θ s).prodMk (measurable_brownianQueueFuture s)),
    map_brownianQueueWorkload_future hθ s,← Measure.map_prod_map _ _ measurable_id measurable_neg,
    Measure.map_id,measurePreserving_neg_brownianPath.map_eq]

private theorem brownianQueueInput_displacement (θ s : ℝ) (p : BrownianPathPair) (u : ℝ≥0) :
    addBrownianLinearDrift (θ/2) (-brownianQueueFuture s p) u =
      brownianQueueInput θ p s-brownianQueueInput θ p (s+(u:ℝ)/2) := by
  change -(twoSidedBrownianPath p (2*s+(u:ℝ))-twoSidedBrownianPath p (2*s))+(θ/2)*(u:ℝ) =
    twoSidedBrownianPath p (2*s)-θ*s-
      (twoSidedBrownianPath p (2*(s+(u:ℝ)/2))-θ*(s+(u:ℝ)/2))
  rw [show 2*(s+(u:ℝ)/2) = 2*s+(u:ℝ) by ring]
  ring

private theorem brownianQueueInput_windowMaximum (θ s : ℝ) (p : BrownianPathPair) (U : ℝ≥0) :
    brownianRunningMaximum U (addBrownianLinearDrift (θ/2) (-brownianQueueFuture s p)) =
      brownianQueueInput θ p s+pitmanRunningMaximum (-brownianQueueInput θ p) s (s+(U:ℝ)/2) := by
  let X := brownianQueueInput θ p
  let t := s+(U:ℝ)/2
  have hst : s ≤ t := by dsimp [t]; exact le_add_of_nonneg_right (by positivity)
  rw [pitmanRunningMaximum_eq_sSup (-X) hst]
  let e : ℝ ≃o ℝ := OrderIso.addRight (X s)
  have he : (addBrownianLinearDrift (θ/2) (-brownianQueueFuture s p)) '' Icc 0 U =
      e '' ((-X) '' Icc s t) := by
    rw [image_image]
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      refine ⟨s+(u:ℝ)/2,⟨le_add_of_nonneg_right (by positivity),?_⟩,?_⟩
      · have hu' : (u:ℝ) ≤ (U:ℝ) := by exact_mod_cast hu.2
        exact add_le_add_right (div_le_div_of_nonneg_right hu' (by norm_num : (0:ℝ) ≤ 2)) s
      · rw [brownianQueueInput_displacement]
        change -X (s+(u:ℝ)/2)+X s = X s-X (s+(u:ℝ)/2)
        ring
    · rintro ⟨v,hv,rfl⟩
      let u := (2*(v-s)).toNNReal
      have hu : (u:ℝ) = 2*(v-s) := Real.coe_toNNReal _ (mul_nonneg (by norm_num) (sub_nonneg.mpr hv.1))
      refine ⟨u,⟨zero_le,?_⟩,?_⟩
      · apply NNReal.coe_le_coe.mp
        rw [hu]
        have h := hv.2
        change v ≤ s+(U:ℝ)/2 at h
        linarith
      · rw [brownianQueueInput_displacement,hu,show s+2*(v-s)/2 = v by ring]
        change X s-X v = -X v+X s
        ring
  unfold brownianRunningMaximum
  rw [he,← e.map_csSup' ((nonempty_Icc.mpr hst).image _) ((isCompact_Icc.image (-X).continuous).bddAbove)]
  change _+X s = X s+_
  exact add_comm _ _

/-- The finite reflected path started from the genuine two-sided queue
has its actual stationary workload at the end of its window. -/
theorem ae_brownianQueueStep_eq_stationaryWorkload {θ : ℝ} (hθ : 0 < θ) (s : ℝ) (U : ℝ≥0) :
    ∀ᵐ p ∂brownianPathPairLaw, (brownianQueueStep (θ/2) U (brownianStationaryQueueStart θ s p)).1 =
      brownianQueueWorkload θ (s+(U:ℝ)/2) p := by
  have hst : s ≤ s+(U:ℝ)/2 := le_add_of_nonneg_right (by positivity)
  filter_upwards [ae_brownianQueueWorkload_reflect hθ hst] with p h
  let X := brownianQueueInput θ p
  let q := brownianQueueWorkload θ s p
  let t := s+(U:ℝ)/2
  let m := pitmanRunningMaximum (-X) s t
  change brownianQueueWorkload θ t p = max (q+X t-X s) (X t+m) at h
  unfold brownianQueueStep
  change q-addBrownianLinearDrift (θ/2) (-brownianQueueFuture s p) U+
    max 0 (brownianRunningMaximum U (addBrownianLinearDrift (θ/2) (-brownianQueueFuture s p))-q) = _
  rw [brownianQueueInput_displacement,brownianQueueInput_windowMaximum,h]
  change q-(X s-X t)+max 0 (X s+m-q) = max (q+X t-X s) (X t+m)
  rw [add_comm,← max_add_add_right,zero_add]
  congr 1 <;> ring

/-- The continuous compact output from a two-sided stationary queue
is Brownian with drift `θ/2` in its variance-one clock. Its terminal
workload is the genuine later stationary workload. -/
theorem map_brownianStationaryQueueOutput_workload_prod {θ : ℝ} (hθ : 0 < θ) (s : ℝ) {U : ℝ≥0} (hU : 0 < U) :
    brownianPathPairLaw.map (fun p ↦
      ((brownianQueueOutput (θ/2) (brownianStationaryQueueStart θ s p)).restrict (Iic U),
        brownianQueueWorkload θ (s+(U:ℝ)/2) p)) =
      (brownianPathLaw.map (fun p ↦ (addBrownianLinearDrift (θ/2) p).restrict (Iic U))).prod (expMeasure θ) := by
  let F (x : ℝ × C(ℝ≥0,ℝ)) :=
    ((brownianQueueOutput (θ/2) x).restrict (Iic U),(brownianQueueStep (θ/2) U x).1)
  have mF : Measurable F := ((ContinuousMap.continuous_restrict _).measurable.comp
    (measurable_brownianQueueOutput (θ/2))).prodMk
    (measurable_fst.comp (measurable_brownianQueueStep (θ/2) U))
  have hEq : (fun p ↦ ((brownianQueueOutput (θ/2) (brownianStationaryQueueStart θ s p)).restrict (Iic U),
      brownianQueueWorkload θ (s+(U:ℝ)/2) p)) =ᵐ[brownianPathPairLaw] F ∘ brownianStationaryQueueStart θ s :=
    (ae_brownianQueueStep_eq_stationaryWorkload hθ s U).mono fun _ h ↦ Prod.ext rfl h.symm
  rw [Measure.map_congr hEq,← Measure.map_map mF (measurable_brownianStationaryQueueStart θ s),
    map_brownianStationaryQueueStart hθ s]
  have h := map_brownianQueueOutput_workload_prod (show 0 < θ/2 by positivity) hU
  rwa [show 2*(θ/2) = θ by ring] at h

/-- The queue output is the increment of minus the driving path plus
twice the workload. This is the net input/output identity for the
stationary max-plus Brownian passage transform. -/
theorem ae_brownianStationaryQueueOutput_eq_increment {θ : ℝ} (hθ : 0 < θ) (s : ℝ) (U : ℝ≥0) :
    ∀ᵐ p ∂brownianPathPairLaw,
      let X := brownianQueueInput θ p
      let t := s+(U:ℝ)/2
      brownianQueueOutput (θ/2) (brownianStationaryQueueStart θ s p) U =
        (2*brownianQueueWorkload θ t p-X t)-(2*brownianQueueWorkload θ s p-X s) := by
  filter_upwards [ae_brownianQueueStep_eq_stationaryWorkload hθ s U] with p h
  let Y := addBrownianLinearDrift (θ/2) (-brownianQueueFuture s p)
  let q := brownianQueueWorkload θ s p
  let L := max 0 (brownianRunningMaximum U Y-q)
  let X := brownianQueueInput θ p
  let t := s+(U:ℝ)/2
  change q-Y U+L = brownianQueueWorkload θ t p at h
  change 2*L-Y U = (2*brownianQueueWorkload θ t p-X t)-(2*q-X s)
  have hY : Y U = X s-X t := brownianQueueInput_displacement θ s p U
  linarith

end HalfSpaceKPZ.Polymer

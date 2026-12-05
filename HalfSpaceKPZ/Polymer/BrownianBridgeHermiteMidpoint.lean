module

public import HalfSpaceKPZ.Polymer.BrownianBridgeCoalescingMidpointLaw
public import HalfSpaceKPZ.Polymer.HermiteMaximumRankScale

/-! # Hermite scale for coalescing ordered Brownian bridges -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The variance-one ordered Dyson entrance law is the increasing rearrangement
of the stationary labelled Hermite configuration. -/
theorem noncollidingOUStationaryLaw_map_ascendingConfiguration (n : ℕ) :
    (noncollidingOUStationaryLaw n).map ascendingConfiguration =
      (brownianDysonOrderedEntranceLaw (n := n) (by norm_num : (0:ℝ≥0) < 1) : Measure (Fin n → ℝ)) := by
  let r (_ : ℕ) : Ioo (0:ℝ) 1 := ⟨1/2,by norm_num⟩
  let t (_ : Fin 1) : ℝ := 0
  let Q (ω : ℕ → Fin n → ℝ) : Fin 1 → Fin n → ℝ := fun j ↦ ascendingConfiguration (ω j.val)
  let E (z : Fin 1 → Fin n → ℝ) : Fin n → ℝ := z 0
  let B := strictOUGridChamber (Fin 1) n
  let d (y : Fin n → ℝ) := brownianDysonOrderedEntranceDensity 1 y
  have mQ : Measurable Q := Measurable.of_eval fun _ ↦ measurable_ascendingConfiguration.comp (measurable_pi_apply _)
  have hp : MeasurePreserving E volume volume := volume_preserving_funUnique (Fin 1) _
  have hGrid := map_noncollidingOUChain_ascendingGrid_eq_withDensity (n := n) t r (fun j ↦ j.elim0)
  have hDensity : B.indicator (fun z ↦ ENNReal.ofReal (orderedOUChainDensity t z)) = d ∘ E := by
    funext z
    have hz : z ∈ B ↔ StrictMono (E z) := by
      change (∀ j : Fin 1, StrictMono (z j)) ↔ StrictMono (E z)
      exact ⟨fun h ↦ h 0,fun h j ↦ (Subsingleton.elim (0:Fin 1) j) ▸ h⟩
    have hDet : brownianDysonEntranceDensity 1 (E z) = hermiteDet (z 0)^2 := by
      simpa [E] using (brownianDysonEntranceDensity_lamperti 0 (z 0))
    by_cases h : z ∈ B
    · simp only [indicator_of_mem h,Function.comp_apply,d,brownianDysonOrderedEntranceDensity,
        ite_eq_left (hz.mp h),hDet,orderedOUChainDensity,Finset.univ_eq_empty,Finset.prod_empty,mul_one]
    · simp only [indicator_of_notMem h,Function.comp_apply,d,brownianDysonOrderedEntranceDensity,
        ite_eq_right (fun hh ↦ h (hz.mpr hh))]
  have hMap : (noncollidingOUStationaryLaw n).map ascendingConfiguration =
      ((noncollidingOUChain n r).map Q).map E := by
    rw [Measure.map_map hp.measurable mQ]
    let ev (ω : ℕ → Fin n → ℝ) := ω 0
    change _ = (noncollidingOUChain n r).map (ascendingConfiguration ∘ ev)
    have mev : Measurable ev := measurable_pi_apply (0:ℕ)
    rw [← Measure.map_map measurable_ascendingConfiguration mev,noncollidingOUChain_map_eval]
  rw [hMap,hGrid,← withDensity_indicator measurableSet_strictOUGridChamber,hDensity]
  change ((volume : Measure (Fin 1 → Fin n → ℝ)).withDensity (d ∘ E)).map E = volume.withDensity d
  ext A mA
  have md : Measurable d := measurable_brownianDysonOrderedEntranceDensity 1
  rw [Measure.map_apply hp.measurable mA,withDensity_apply _ (hp.measurable mA),withDensity_apply _ mA,
    ← lintegral_indicator (hp.measurable mA), ← lintegral_indicator mA, ← hp.map_eq,
    lintegral_map (md.indicator mA) hp.measurable]
  exact lintegral_congr fun z ↦ by
    by_cases hz : E z ∈ A <;> simp [hz,Function.comp_apply]

/-- At every sufficiently large width, all sufficiently close strictly
ordered equally spaced pins give the square-root rank height with positive
probability at the midpoint of the ordered bridge. -/
theorem eventually_brownianOrderedBridgeMidpointLaw_maximum_ge_sqrt_rank :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (1/4 : ℝ≥0∞) < brownianOrderedBridgeMidpointLaw
        (brownianDysonEquallySpacedStart (n := n+1) ε) (brownianDysonEquallySpacedStart ε)
        {z | √((n:ℝ)+1) ≤ configurationMaximum z} := by
  filter_upwards [eventually_noncollidingOUStationaryLaw_maximum_ge_sqrt_rank] with n hn
  let A := {z : Fin (n+1) → ℝ | √((n:ℝ)+1) ≤ configurationMaximum z}
  have mA : MeasurableSet A := measurableSet_le measurable_const (measurable_configurationMaximum n)
  have hPre : ascendingConfiguration ⁻¹' A = A := by
    ext z
    have he : configurationMaximum (ascendingConfiguration z) = configurationMaximum z := by
      change configurationMaximum (z ∘ ⇑(Fin.revPerm.trans (Tuple.sortDesc z))) = _
      exact configurationMaximum_perm z _
    change √((n:ℝ)+1) ≤ configurationMaximum (ascendingConfiguration z) ↔ _
    rw [he]
    rfl
  have hEntrance : (1/2:ℝ≥0∞) ≤
      (brownianDysonOrderedEntranceLaw (n := n+1) (by norm_num : (0:ℝ≥0) < 1) : Measure _) A := by
    rw [← noncollidingOUStationaryLaw_map_ascendingConfiguration,
      Measure.map_apply measurable_ascendingConfiguration mA,hPre]
    exact hn
  exact eventually_lt_of_lt_liminf ((by norm_num : (1/4:ℝ≥0∞) < 1/2).trans_le
    (hEntrance.trans (brownianDysonOrderedEntranceLaw_le_liminf_brownianOrderedBridgeMidpointLaw A mA)))

end HalfSpaceKPZ.Polymer

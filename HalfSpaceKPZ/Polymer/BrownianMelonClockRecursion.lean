module

public import HalfSpaceKPZ.Polymer.BrownianMelonSweepCrossing
public import HalfSpaceKPZ.Polymer.LineEnsemblePitmanClockUpdate

/-! # Exact late-crossing event in the Brownian driver coordinates -/

noncomputable section
public section

open MeasureTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- The path obtained from raw Brownian last passage by the local gap
updates in the triangular schedule. -/
@[expose] def brownianMelonRawClock (k : ℕ) {s t : ℝ} (hst : s ≤ t)
    (w : ℕ → C(ℝ≥0,ℝ)) : Fin (k+2) → ℝ :=
  let f := brownianMelonDriverLines w
  (lineEnsembleTropicalPitmanClockSequence 0 k 0 (lineEnsembleTropicalMelonOrder 0 k) f
    (rightmostLineEnsembleGeodesic f 0 k hst)).2

/-- The Brownian clock recursion computes the exact optimizer of the
transformed Brownian paths. -/
theorem brownianMelonRawClock_eq (k : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (w : ℕ → C(ℝ≥0,ℝ)) :
    brownianMelonRawClock k hst w = rightmostLineEnsembleGeodesic
      (lineEnsembleTropicalMelon (brownianMelonDriverLines w) 0 k 0) 0 k hst := by
  unfold brownianMelonRawClock lineEnsembleTropicalMelon
  exact congrArg Prod.snd (lineEnsembleTropicalPitmanClockSequence_eq
    (brownianMelonDriverLines w) 0 k _ (mem_lineEnsembleTropicalMelonOrder 0 k) hs hst)

/-- The late crossing has exactly the raw Brownian driver probability of
the corresponding local clock recursion exceeding the physical threshold. -/
theorem measure_brownianMelonRescaledLaw_lateClock_eq_rawClock
    (k : ℕ) (u : ℝ) {τ scale : ℝ} (hτ : 0 < τ) (hscale : 0 < scale) (b c : ℝ)
    {s t x : ℝ} (hst : s ≤ t) (hs : 0 ≤ u+τ*s)
    (hst' : u+τ*s ≤ u+τ*t) (i : Fin (k+2)) :
    (brownianMelonRescaledLaw k u τ scale b c).toMeasure
      {f | x < rightmostLineEnsembleGeodesic f 0 k hst i} =
      brownianMelonDriverLaw {w | u+τ*x < brownianMelonRawClock k hst' w i} := by
  have hC : Measurable (fun f ↦ rightmostLineEnsembleGeodesic f 0 k hst i) :=
    (measurable_pi_apply i).comp (measurable_rightmostLineEnsembleGeodesic 0 k hst)
  have hE : MeasurableSet {f | x < rightmostLineEnsembleGeodesic f 0 k hst i} :=
    measurableSet_lt measurable_const hC
  change (brownianMelonDriverLaw.map (brownianMelonRescaledPaths k u τ scale b c))
    {f | x < rightmostLineEnsembleGeodesic f 0 k hst i} = _
  rw [Measure.map_apply (measurable_brownianMelonRescaledPaths ..) hE]
  congr 1
  ext w
  have hA := rightmostLineEnsembleGeodesic_affineRescale
    (lineEnsembleTropicalMelon (brownianMelonDriverLines w) 0 k 0)
    u hτ hscale b (fun _ ↦ c) 0 k hst hst' i
  rw [← brownianMelonRawClock_eq k hs hst' w] at hA
  change u+τ*rightmostLineEnsembleGeodesic (brownianMelonRescaledPaths k u τ scale b c w)
    0 k hst i = _ at hA
  change x < rightmostLineEnsembleGeodesic (brownianMelonRescaledPaths k u τ scale b c w)
    0 k hst i ↔ u+τ*x < brownianMelonRawClock k hst' w i
  rw [← hA]
  constructor
  · intro h
    exact add_lt_add_of_le_of_lt (le_refl u) (mul_lt_mul_of_pos_left h hτ)
  · intro h
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_left hn hτ.le
    linarith only [h,hh]

end HalfSpaceKPZ.Polymer

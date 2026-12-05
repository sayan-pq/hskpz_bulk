module

public import HalfSpaceKPZ.Polymer.BrownianMelonSweepCrossing
public import HalfSpaceKPZ.Polymer.LineEnsemblePitmanTransformedGapChain

/-! # A mixed record and gap criterion for Brownian melon clocks -/

noncomputable section
public section

open MeasureTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- In each step of the first sweep there is either a strict raw record
or a strictly better transformed gap value before the next clock bound. -/
@[expose] def brownianMelonSweepGapEvidence (k p : ℕ) (T : ℝ) (X : ℕ → ℝ)
    (w : ℕ → C(ℝ≥0,ℝ)) : Prop :=
  ∀ j < p,
    let g := lineEnsembleTropicalPitmanSequence (brownianMelonDriverLines w) 0
      (lineEnsembleTropicalSweepOrder (k-j) j)
    let r := k-(j+1)
    let d := g (r+1)-g r
    let q := lineEnsembleTropicalPitmanPair g r 0
    let D := q (r+1)-q r
    pitmanRunningMaximum d 0 (X j) < pitmanRunningMaximum d 0 (X (j+1)) ∨
      ∃ u ∈ Ico (X j) (X (j+1)), pitmanRunningMaximum D (X (j+1)) T < D u

/-- The raw record-or-gap criterion is sufficient for an early
crossing in the actual rescaled Brownian melon. -/
theorem measure_brownianMelonRescaledLaw_lateClock_le_noGapChain
    (k p : ℕ) (hp : p ≤ k) (u : ℝ) {τ scale : ℝ}
    (hτ : 0 < τ) (hscale : 0 < scale) (b c : ℝ)
    {s t x : ℝ} (hst : s ≤ t) (hs : 0 ≤ u+τ*s) :
    (brownianMelonRescaledLaw k u τ scale b c).toMeasure
      {f | x < rightmostLineEnsembleGeodesic f 0 k hst ⟨p,by omega⟩} ≤
      brownianMelonDriverLaw {w | ¬ ∃ X : ℕ → ℝ, Monotone X ∧
        u+τ*s ≤ X 0 ∧ X p ≤ u+τ*x ∧ brownianMelonSweepGapEvidence k p (u+τ*t) X w} := by
  let i : Fin (k+2) := ⟨p,by omega⟩
  have hC : Measurable (fun f ↦ rightmostLineEnsembleGeodesic f 0 k hst i) :=
    (measurable_pi_apply i).comp (measurable_rightmostLineEnsembleGeodesic 0 k hst)
  have hE : MeasurableSet {f | x < rightmostLineEnsembleGeodesic f 0 k hst i} :=
    measurableSet_lt measurable_const hC
  have hst' : u+τ*s ≤ u+τ*t :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hst hτ.le)
  change (brownianMelonDriverLaw.map (brownianMelonRescaledPaths k u τ scale b c))
    {f | x < rightmostLineEnsembleGeodesic f 0 k hst i} ≤ _
  rw [Measure.map_apply (measurable_brownianMelonRescaledPaths ..) hE]
  apply measure_mono
  rintro w hw ⟨X,hX,hStart,hEnd,hProof⟩
  have hF := rightmostLineEnsembleGeodesic_tropicalMelon_clock_le_of_gap_chain
    (brownianMelonDriverLines w) 0 k p hp hs hst' X hX hStart
    (by simpa only [brownianMelonSweepGapEvidence,Nat.zero_add] using hProof)
  have hA := rightmostLineEnsembleGeodesic_affineRescale
    (lineEnsembleTropicalMelon (brownianMelonDriverLines w) 0 k 0)
    u hτ hscale b (fun _ ↦ c) 0 k hst hst' i
  change x < rightmostLineEnsembleGeodesic (brownianMelonRescaledPaths k u τ scale b c w)
    0 k hst i at hw
  change u+τ*rightmostLineEnsembleGeodesic (brownianMelonRescaledPaths k u τ scale b c w)
    0 k hst i = _ at hA
  have hW := add_lt_add_of_le_of_lt (le_refl u) (mul_lt_mul_of_pos_left hw hτ)
  exact ((hF.trans hEnd).not_gt (hA ▸ hW))

end HalfSpaceKPZ.Polymer

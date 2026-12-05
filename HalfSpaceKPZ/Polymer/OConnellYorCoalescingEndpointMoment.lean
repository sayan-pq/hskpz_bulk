module

public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingCoefficientIncrement
public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingResummation
public import HalfSpaceKPZ.Probability.GeometricChaosIncrement

/-! # Even-moment bounds for actual rank-k endpoint increments -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

theorem hasSum_oyCoalescingWickPartition (m N k : ℕ) {t : ℝ} (ht : 0 < t)
    (hN : 0 < N) (hk : k+m ≤ N^2) :
    let Z := oyCoalescingWickPartition m N k t
    HasSum (fun n ↦ orderedWienerIntegral n (orderedWienerCoefficient n Z)) Z := by
  intro Z
  obtain ⟨hZero,hExp⟩ := coalescingWick_coefficient_and_expansion m N k ht hN hk
  change orderedWienerCoefficient 0 Z = orderedWickTest 0 0 at hZero
  change Z = ∑' n, orderedWienerIntegral n (orderedWienerCoefficient n Z) at hExp
  have hZ : Z ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hZero
    have h := norm_sq_orderedWickTest (0 : NoiseTests) 0
    rw [← hZero] at h
    norm_num at h
  have hS : Summable (fun n ↦ orderedWienerIntegral n (orderedWienerCoefficient n Z)) := by
    by_contra hNo
    exact hZ (hExp.trans (tsum_eq_zero_of_not_summable hNo))
  simpa only [← hExp] using hS.hasSum

/-- The actual common-noise consecutive O'Connell–Yor partition on the
compact terminal grid has uniform spatial increment bounds at every even
moment, for each fixed particle rank and positive physical time. -/
theorem exists_eventually_lpIncrement_oyCoalescingWickPartition
    (m : ℕ) {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (p : ℕ) (hp : p ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ {k l : ℕ}, k+m ≤ N^2 → l+m ≤ N^2 →
      |oyConsecutivePinCenter N t k| ≤ R → |oyConsecutivePinCenter N t l| ≤ R →
      |(k:ℝ)-(l:ℝ)|/√(N:ℝ) ≤ 1 →
      HasLpIncrement whiteNoiseLaw ((2*p : ℕ) : ℝ≥0∞) (oyCoalescingWickPartition m N k t)
        (oyCoalescingWickPartition m N l t)
        (C*(|(k:ℝ)-(l:ℝ)|/√(N:ℝ))^(oyConsecutiveEndpointMomentExponent (m+1)/2)) := by
  obtain ⟨ρ,hρ,hLift⟩ := exists_lpIncrement_of_geometric_orderedCoefficients p hp
  obtain ⟨D,hD,hCoeff⟩ := exists_eventually_norm_sq_oyCoalescingWick_coefficient_sub_le_geometric m ht hR hρ
  obtain ⟨C,hC,hB⟩ := hLift hD
  refine ⟨C,hC,?_⟩
  filter_upwards [hCoeff,eventually_gt_atTop (0:ℕ)] with N hCoeffN hN
  intro k l hk hl hkR hlR he
  have hZero := (orderedWienerCoefficient_zero_oyCoalescingWickPartition m N k ht hN hk).trans
    (orderedWienerCoefficient_zero_oyCoalescingWickPartition m N l ht hN hl).symm
  exact hB (by positivity) (hasSum_oyCoalescingWickPartition m N k ht hN hk)
    (hasSum_oyCoalescingWickPartition m N l ht hN hl) hZero (hCoeffN hk hl hkR hlR he)

end HalfSpaceKPZ.Polymer

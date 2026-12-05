module

public import HalfSpaceKPZ.Probability.CompactInMeasureLog
public import HalfSpaceKPZ.Probability.LpIncrementTails
public import HalfSpaceKPZ.Probability.PositivityUpgrade

/-! # Quantitative logarithmic increments from inverse moments -/

noncomputable section

public section

open MeasureTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ

/-- A small-value cutoff turns an Lp increment and two inverse moments into
a tail bound for a logarithmic increment. -/
theorem measure_lt_dist_log_le_of_lpIncrement_inverseMoments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    {p : ℕ} (hp : p ≠ 0) {B : ℝ} (hInc : HasLpIncrement μ (p:ℝ≥0∞) X Y B)
    (q : ℕ) {M : ℝ≥0∞}
    (hIX : inversePowerMoment μ (q:ℝ) X ≤ M) (hIY : inversePowerMoment μ (q:ℝ) Y ≤ M)
    {d r : ℝ} (hd : 0 < d) (hr : 0 < r) :
    μ {ω | r < dist (log (X ω)) (log (Y ω))} ≤
      (2:ℝ≥0∞)*M*(ENNReal.ofReal d)^q + ENNReal.ofReal (B^p/(r*d)^p) := by
  let _ : Fact (1 ≤ (p:ℝ≥0∞)) := ⟨by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp⟩
  obtain ⟨F,hF,hB⟩ := hInc
  have hRaw := measure_lt_dist_le_of_ae_eq_Lp hp F hF (mul_pos hr hd)
  have hDX := measure_le_of_inversePowerMoment hX q hd
  have hDY := measure_le_of_inversePowerMoment hY q hd
  have hSub : {ω | r < dist (log (X ω)) (log (Y ω))} ⊆
      ({ω | X ω ≤ d} ∪ {ω | Y ω ≤ d}) ∪ {ω | r*d < dist (X ω) (Y ω)} := by
    intro ω hω
    by_contra hBad
    simp only [mem_union,mem_ofPred_eq,not_or,not_le,not_lt] at hBad
    change r < dist (log (X ω)) (log (Y ω)) at hω
    have hLog := abs_log_sub_le_div_of_le hd hBad.1.1.le hBad.1.2.le
    rw [Real.dist_eq] at hω hBad
    exact hω.not_ge (hLog.trans ((div_le_iff₀ hd).2 hBad.2))
  have hDX' : μ {ω | X ω ≤ d} ≤ M * (ENNReal.ofReal d)^q := hDX.trans (by gcongr)
  have hDY' : μ {ω | Y ω ≤ d} ≤ M * (ENNReal.ofReal d)^q := hDY.trans (by gcongr)
  have hPow : ‖F‖^p ≤ B^p := pow_le_pow_left₀ (show 0 ≤ ‖F‖ from norm_nonneg F) hB p
  have hRaw' := hRaw.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right hPow (pow_nonneg (mul_pos hr hd).le _)))
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((measure_union_le _ _).trans (add_le_add hDX' hDY')) hRaw').trans_eq ?_
  rw [two_mul,add_mul]

end HalfSpaceKPZ

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Sublinear probability tails and random slopes

This is the probability argument in Section 3.7 of Aggarwal–Huang.
It applies to a family of observations on any probability space.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-- Sublinear tails, uniform over the deterministic observation time.
The additive cutoff can depend on the desired error. -/
def HasSublinearTails {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℝ → Ω → ℝ) : Prop :=
  ∀ ε > 0, ∃ C > 1, ∀ t : ℝ, μ {ω | ε * |t| + C < |X t ω|} ≤ ENNReal.ofReal ε

/-- A fixed observable is tight under any probability measure. -/
theorem exists_abs_tail_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ C > 1, μ {ω | C < |X ω|} ≤ ε := by
  let E (n : ℕ) : Set Ω := {ω | (n : ℝ) < |X ω|}
  have hE (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hX)
  have hMon : Antitone E := by
    intro i j h z hz
    exact (show (i : ℝ) ≤ j by exact_mod_cast h).trans_lt hz
  have hEmpty : (⋂ n : ℕ, E n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨n, hn⟩ := exists_nat_gt |X z|
    exact (not_lt_of_gt hn) (Set.mem_iInter.mp hz n)
  have hLim := tendsto_measure_iInter_atTop (fun n => (hE n).nullMeasurableSet) hMon
    ⟨0, measure_ne_top μ (E 0)⟩
  rw [hEmpty, measure_empty] at hLim
  obtain ⟨n, hn, hm⟩ := ((eventually_ge_atTop (2 : ℕ)).and (hLim.eventually_lt_const hε)).exists
  exact ⟨n, by exact_mod_cast (show 1 < n by omega), hm.le⟩

/-- If both the residual and that residual plus a random slope have
sublinear tails, the slope vanishes almost surely. -/
theorem ae_slope_eq_zero_of_sublinearTails {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℝ → Ω → ℝ} {S : Ω → ℝ}
    (hX : HasSublinearTails μ X)
    (hY : HasSublinearTails μ (fun t ω => X t ω + t * S ω)) :
    ∀ᵐ ω ∂μ, S ω = 0 := by
  have hSlope (d : ℝ) (hd : 0 < d) : μ {ω | d < |S ω|} = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add ?_) bot_le
    intro η hη _
    let e : ℝ := min (d/4) ((η : ℝ)/2)
    have he : 0 < e := lt_min (by linarith) (by exact half_pos (NNReal.coe_pos.mpr hη))
    have hed : e ≤ d/4 := min_le_left _ _
    have heη : e ≤ (η : ℝ)/2 := min_le_right _ _
    obtain ⟨a, ha, hA⟩ := hX e he
    obtain ⟨b, hb, hB⟩ := hY e he
    have hh : 0 < d - 2*e := by linarith
    let t := (a+b+1)/(d-2*e)
    have ht : 0 < t := div_pos (by linarith) hh
    have ht' : t * (d - 2*e) = a+b+1 := div_mul_cancel₀ _ hh.ne'
    have hIncluded : {ω | d < |S ω|} ⊆
        {ω | e * |t| + a < |X t ω|} ∪ {ω | e * |t| + b < |X t ω + t * S ω|} := by
      intro ω hω
      change d < |S ω| at hω
      by_contra! hOutside
      change ¬ (_ ∨ _) at hOutside
      obtain ⟨h₁, h₂⟩ := not_or.mp hOutside
      have h₁' : |X t ω| ≤ e*|t|+a := le_of_not_gt h₁
      have h₂' : |X t ω+t*S ω| ≤ e*|t|+b := le_of_not_gt h₂
      have htri : |t*S ω| ≤ |X t ω+t*S ω|+|X t ω| := by
        calc
          _ = |(X t ω+t*S ω) + (-X t ω)| := congrArg abs (by ring)
          _ ≤ _ := by simpa only [abs_neg] using abs_add_le (X t ω+t*S ω) (-X t ω)
      rw [abs_mul, abs_of_pos ht] at htri
      rw [abs_of_pos ht] at h₁' h₂'
      linarith only [htri,h₁',h₂',ht',mul_lt_mul_of_pos_left hω ht]
    calc
      _ ≤ μ ({ω | e * |t| + a < |X t ω|} ∪ {ω | e * |t| + b < |X t ω + t * S ω|}) :=
        measure_mono hIncluded
      _ ≤ ENNReal.ofReal e + ENNReal.ofReal e := (measure_union_le _ _).trans (add_le_add (hA t) (hB t))
      _ = ENNReal.ofReal (e+e) := (ENNReal.ofReal_add he.le he.le).symm
      _ ≤ (η : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = 0 + (η : ℝ≥0∞) := (zero_add _).symm
  have hAll (n : ℕ) : ∀ᵐ ω ∂μ, |S ω| ≤ 1 / (n+1 : ℝ) := by
    rw [ae_iff]
    simpa only [not_le] using hSlope (1/(n+1 : ℝ)) (by positivity)
  filter_upwards [ae_all_iff.mpr hAll] with ω hω
  apply abs_eq_zero.mp
  exact le_antisymm (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat hω) (abs_nonneg _)

end AggarwalHuang

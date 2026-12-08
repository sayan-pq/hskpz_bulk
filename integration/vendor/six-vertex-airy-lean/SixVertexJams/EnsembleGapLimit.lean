import SixVertexJams.BrownianGibbs
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The non-touching estimate passes to the limiting ensemble
-/

namespace SixVertexJams.LineEnsemble

open Set MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section

/-- The event that an adjacent gap goes below a prescribed size in a compact window. -/
def smallAdjacentGap (j T : ℕ) (a : ℝ) : Set Ensemble :=
  {L | ∃ t ∈ Icc (-(T : ℝ)) T, L j t - L (j + 1) t < a}

theorem isOpen_smallAdjacentGap (j T : ℕ) (a : ℝ) : IsOpen (smallAdjacentGap j T a) := by
  let J := Icc (-(T : ℝ)) T
  have h (i : ℕ) (t : ℝ) : Continuous (fun L : Ensemble => L i t) :=
    (continuous_eval_const t).comp (continuous_apply i)
  have he : smallAdjacentGap j T a =
      ⋃ t : J, {L : Ensemble | L j t - L (j + 1) t < a} := by
    ext L
    constructor
    · rintro ⟨t, ht, hL⟩
      exact mem_iUnion.mpr ⟨⟨t, ht⟩, hL⟩
    · intro hL
      obtain ⟨t, ht⟩ := mem_iUnion.mp hL
      exact ⟨t, t.prop, ht⟩
  rw [he]
  exact isOpen_iUnion fun t => isOpen_lt ((h j t).sub (h (j + 1) t)) continuous_const

theorem strictlyOrdered_of_smallAdjacentGap_probability
    {μs : ℕ → ProbabilityMeasure Ensemble} {μ : ProbabilityMeasure Ensemble}
    (hμ : Tendsto μs atTop (𝓝 μ))
    (hGap : ∀ (j T : ℕ) (ε : ℝ≥0∞), 0 < ε → ∃ a > 0,
      ∀ᶠ n in atTop, (μs n : Measure Ensemble) (smallAdjacentGap j T a) ≤ ε) :
    ∀ᵐ L ∂(μ : Measure Ensemble), StrictlyOrdered L := by
  have hLocal (j T : ℕ) : ∀ᵐ L ∂(μ : Measure Ensemble),
      ∀ t ∈ Icc (-(T : ℝ)) T, L (j + 1) t < L j t := by
    rw [ae_iff]
    refine le_antisymm ?_ bot_le
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    change _ ≤ (0 : ℝ≥0∞) + (ε : ℝ≥0∞)
    rw [zero_add]
    obtain ⟨a, ha, hA⟩ := hGap j T ε (ENNReal.coe_pos.mpr hε)
    have hSub : {L : Ensemble | ¬ ∀ t ∈ Icc (-(T : ℝ)) T, L (j + 1) t < L j t} ⊆
        smallAdjacentGap j T a := by
      intro L hL
      push_neg at hL
      obtain ⟨t, ht, hBad⟩ := hL
      exact ⟨t, ht, (sub_nonpos.mpr hBad).trans_lt ha⟩
    have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ (isOpen_smallAdjacentGap j T a)
    exact (measure_mono hSub).trans (h.trans (liminf_le_of_frequently_le' hA.frequently))
  have hAll : ∀ᵐ L ∂(μ : Measure Ensemble), ∀ j T : ℕ,
      ∀ t ∈ Icc (-(T : ℝ)) T, L (j + 1) t < L j t :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun T => hLocal j T
  filter_upwards [hAll] with L hL
  intro j t
  obtain ⟨T, hT⟩ := exists_nat_ge |t|
  exact hL j T t (abs_le.mp hT)

end

end SixVertexJams.LineEnsemble

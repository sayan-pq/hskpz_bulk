import SixVertexJams.WeakTailSandwich

/-!
# Limits of maxima from finite observation meshes

The upper mesh can use a different finite model, for example one obtained
by appending independent last-passage rectangles to selected endpoints.
-/

namespace SixVertexJams

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

noncomputable section

theorem eventually_upper_tail_of_weak {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (h : Tendsto μs atTop (𝓝 μ)) {a b : ℝ} (hab : a < b) {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (μs n : Measure ℝ) (Ioi b) ≤ (μ : Measure ℝ) (Ioi a) + ε := by
  have hClosed := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h (isClosed_Ici (a := b))
  have hLim : atTop.limsup (fun n => (μs n : Measure ℝ) (Ici b)) < (μ : Measure ℝ) (Ioi a) + ε :=
    (hClosed.trans (measure_mono fun _ h => hab.trans_le h)).trans_lt
      (ENNReal.lt_add_right (measure_ne_top _ _) (ENNReal.coe_pos.mpr hε).ne')
  filter_upwards [eventually_lt_of_limsup_lt hLim (by isBoundedDefault)] with n hn
  exact (measure_mono Ioi_subset_Ici_self).trans hn.le

theorem eventually_lower_tail_of_weak {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (h : Tendsto μs atTop (𝓝 μ)) {a b : ℝ} (hab : a < b) {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (μ : Measure ℝ) (Ioi b) ≤ (μs n : Measure ℝ) (Ioi a) + ε := by
  by_cases hSmall : (μ : Measure ℝ) (Ioi b) ≤ (ε : ℝ≥0∞)
  · exact Eventually.of_forall fun n => hSmall.trans le_add_self
  have hLim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h (isOpen_Ioi (a := a))
  have hMono : (μ : Measure ℝ) (Ioi b) ≤ (μ : Measure ℝ) (Ioi a) :=
    measure_mono (Ioi_subset_Ioi hab.le)
  have hBound : (μ : Measure ℝ) (Ioi b) - (ε : ℝ≥0∞) <
      atTop.liminf (fun n => (μs n : Measure ℝ) (Ioi a)) :=
    (ENNReal.sub_lt_self (measure_ne_top _ _) ((ENNReal.coe_pos.mpr hε).trans
      (lt_of_not_ge hSmall)).ne' (ENNReal.coe_pos.mpr hε).ne').trans_le
      (hMono.trans hLim)
  filter_upwards [eventually_lt_of_lt_liminf hBound] with n hn
  exact tsub_le_iff_right.mp hn.le

/-- Two successive limits of lower and upper finite meshes suffice
for convergence of the full maximum. Threshold gaps allow for
approximation errors in the comparisons. -/
theorem tendsto_probabilityMeasure_of_weak_mesh_sandwich
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hT : IsTightMeasureSet (range fun n => (μs n : Measure ℝ)))
    (lower upper : ℕ → ℕ → ProbabilityMeasure ℝ)
    (lowerLimit upperLimit : ℕ → ProbabilityMeasure ℝ)
    (hL₀ : Tendsto lowerLimit atTop (𝓝 μ)) (hU₀ : Tendsto upperLimit atTop (𝓝 μ))
    (hL : ∀ m, Tendsto (lower m) atTop (𝓝 (lowerLimit m)))
    (hU : ∀ m, Tendsto (upper m) atTop (𝓝 (upperLimit m)))
    (hLower : ∀ m a, ∀ᶠ n in atTop, (lower m n : Measure ℝ) (Ioi a) ≤ (μs n : Measure ℝ) (Ioi a))
    (hUpper : ∀ a b : ℝ, a < b → ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ m in atTop,
      ∀ᶠ n in atTop, (μs n : Measure ℝ) (Ioi b) ≤ (upper m n : Measure ℝ) (Ioi a) + ε) :
    Tendsto μs atTop (𝓝 μ) := by
  apply tendsto_probabilityMeasure_of_shifted_tails hT
  · intro a b hab ε hε
    obtain ⟨c, hac, hcb⟩ := exists_between hab
    obtain ⟨d, hcd, hdb⟩ := exists_between hcb
    let δ : ℝ≥0 := ε / 3
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hSum : (δ : ℝ≥0∞) + δ + δ = (ε : ℝ≥0∞) := by
      rw [← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_inj]
      dsimp only [δ]
      ring
    obtain ⟨m, hm₀, hm⟩ := ((eventually_upper_tail_of_weak hU₀ hac hδ).and
      (hUpper d b hdb δ hδ)).exists
    filter_upwards [hm, eventually_upper_tail_of_weak (hU m) hcd hδ] with n hn₀ hn₁
    calc
      _ ≤ (upper m n : Measure ℝ) (Ioi d) + δ := hn₀
      _ ≤ ((upperLimit m : Measure ℝ) (Ioi c) + δ) + δ := add_le_add_right hn₁ _
      _ ≤ (((μ : Measure ℝ) (Ioi a) + δ) + δ) + δ := add_le_add_right (add_le_add_right hm₀ _) _
      _ = _ := by rw [add_assoc, add_assoc, ← add_assoc (δ : ℝ≥0∞), hSum]
  · intro a b hab ε hε
    obtain ⟨c, hac, hcb⟩ := exists_between hab
    let δ : ℝ≥0 := ε / 2
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hSum : (δ : ℝ≥0∞) + δ = (ε : ℝ≥0∞) := by
      rw [← ENNReal.coe_add, ENNReal.coe_inj]
      dsimp only [δ]
      ring
    obtain ⟨m, hm⟩ := (eventually_lower_tail_of_weak hL₀ hcb hδ).exists
    filter_upwards [hLower m a, eventually_lower_tail_of_weak (hL m) hac hδ] with n hn₀ hn₁
    calc
      _ ≤ (lowerLimit m : Measure ℝ) (Ioi c) + δ := hm
      _ ≤ ((lower m n : Measure ℝ) (Ioi a) + δ) + δ := add_le_add_right hn₁ _
      _ ≤ ((μs n : Measure ℝ) (Ioi a) + δ) + δ := add_le_add_right (add_le_add_right hn₀ _) _
      _ = _ := by rw [add_assoc, hSum]

end

end SixVertexJams

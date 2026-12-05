module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # Strong convergence from local Lp convergence and small tails -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Fatou transports any eventual finite seminorm bound to an almost-everywhere limit. -/
theorem eLpNorm_limit_le_of_eventually {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ≥0∞) (f : ℕ → X → ℝ) (g : X → ℝ)
    (hf : ∀ N,AEStronglyMeasurable (f N) μ) (hg : AEStronglyMeasurable g μ)
    (hPoint : ∀ᵐ x ∂μ,Tendsto (fun N ↦ f N x) atTop (𝓝 (g x)))
    {C : ℝ≥0∞} (hC : ∀ᶠ N : ℕ in atTop,eLpNorm (f N) p μ ≤ C) : eLpNorm g p μ ≤ C :=
  (Lp.eLpNorm_lim_le_liminf_eLpNorm hf g hg hPoint).trans (liminf_le_of_frequently_le' hC.frequently)

/-- An almost-everywhere limit is an Lp limit when the approximants have
uniformly small tails and converge strongly on the chosen measurable sets. -/
theorem tendsto_eLpNorm_sub_of_truncations {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (f : ℕ → X → ℝ) (g : X → ℝ)
    (hf : ∀ N,AEStronglyMeasurable (f N) μ) (hg : AEStronglyMeasurable g μ)
    (hPoint : ∀ᵐ x ∂μ,Tendsto (fun N ↦ f N x) atTop (𝓝 (g x)))
    (hCut : ∀ δ : ℝ≥0∞, 0 < δ → ∃ S : Set X, MeasurableSet S ∧
      Tendsto (fun N ↦ eLpNorm (f N-g) p (μ.restrict S)) atTop (𝓝 0) ∧
      (∀ᶠ N : ℕ in atTop,eLpNorm (f N) p (μ.restrict Sᶜ) ≤ δ)) :
    Tendsto (fun N ↦ eLpNorm (f N-g) p μ) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  let A := min ε 1
  have hA : A ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hA₀ : A ≠ 0 := (lt_min hε zero_lt_one).ne'
  let d := A.toReal/3
  have hd : 0 < d := div_pos (ENNReal.toReal_pos hA₀ hA) (by norm_num)
  let δ := ENNReal.ofReal d
  obtain ⟨S,hS,hLocal,hTail⟩ := hCut δ (ENNReal.ofReal_pos.mpr hd)
  let ν := μ.restrict Sᶜ
  have hμ : ν ≤ μ := Measure.restrict_le_self
  have hGTail : eLpNorm g p ν ≤ δ := eLpNorm_limit_le_of_eventually ν p f g
    (fun N ↦ (hf N).mono_measure hμ) (hg.mono_measure hμ) ((ae_mono hμ) hPoint) hTail
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hLocal δ (ENNReal.ofReal_pos.mpr hd),hTail] with N hL hF
  let U := S.indicator (f N-g)
  let V := Sᶜ.indicator (f N-g)
  have hEq : f N-g = U+V := by
    funext x
    by_cases hx : x ∈ S <;> simp [U,V,hx]
  have hV : eLpNorm V p μ ≤ δ+δ := by
    change eLpNorm (Sᶜ.indicator (f N-g)) p μ ≤ δ+δ
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hS.compl.nullMeasurableSet]
    exact (eLpNorm_sub_le hp).trans (add_le_add hF hGTail)
  have hU : eLpNorm U p μ ≤ δ := by
    change eLpNorm (S.indicator (f N-g)) p μ ≤ δ
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet]
    exact hL
  calc
    eLpNorm (f N-g) p μ = eLpNorm (U+V) p μ := by rw [hEq]
    _ ≤ δ+(δ+δ) := (eLpNorm_add_le hp).trans (add_le_add hU hV)
    _ = A := by
      change ENNReal.ofReal d+(ENNReal.ofReal d+ENNReal.ofReal d) = A
      rw [← ENNReal.ofReal_add hd.le hd.le,← ENNReal.ofReal_add hd.le (add_nonneg hd.le hd.le)]
      rw [show d+(d+d) = A.toReal by unfold d; ring,ENNReal.ofReal_toReal hA]
    _ ≤ ε := min_le_left _ _

end HalfSpaceKPZ.Polymer

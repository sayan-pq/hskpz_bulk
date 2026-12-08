import SixVertexJams.BrownianSupTail
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Exponential moments of the unit Brownian sup norm

Binning the norm above an integral mesh gives a convergent geometric
majorant for the exponential moment at every real parameter.
-/

namespace SixVertexJams.Brownian

open Set MeasureTheory
open scoped ENNReal

noncomputable section

private theorem exists_norm_bin (C Y : ℝ) (hC : 0 < C) (hY : 2 * C < Y) :
    ∃ n : ℕ, C * ((n : ℝ) + 1) < Y ∧ Y ≤ C * ((n : ℝ) + 2) := by
  let m := ⌈Y / C⌉₊
  have h₁ : Y / C ≤ (m : ℝ) := Nat.le_ceil _
  have hp : 0 ≤ Y / C := div_nonneg (by linarith) hC.le
  have h₂ : (m : ℝ) < Y / C + 1 := Nat.ceil_lt_add_one hp
  have h₃ : (2 : ℝ) < Y / C := (lt_div_iff₀ hC).2 hY
  have hm : 2 ≤ m := by exact_mod_cast (show (2 : ℝ) ≤ (m : ℝ) by linarith)
  let n := m - 2
  have hn : n + 2 = m := Nat.sub_add_cancel hm
  have hn' : (n : ℝ) + 2 = (m : ℝ) := by exact_mod_cast hn
  refine ⟨n, ?_, ?_⟩
  · have h : (n : ℝ) + 1 < Y / C := by linarith
    simpa only [mul_comm C] using (lt_div_iff₀ hC).1 h
  · have h : Y / C ≤ (n : ℝ) + 2 := by rwa [hn']
    simpa only [mul_comm C] using (div_le_iff₀ hC).1 h

/-- Exponentials of every multiple of the standard unit Brownian sup norm
are integrable. -/
theorem integrable_exp_norm_brownianUnit (α : ℝ) :
    Integrable (fun f : UnitPath => Real.exp (α * ‖f‖)) brownianUnitMeasure := by
  suffices main : ∀ a : ℝ, 0 ≤ a →
      Integrable (fun f : UnitPath => Real.exp (a * ‖f‖)) brownianUnitMeasure by
    refine (main |α| (abs_nonneg _)).mono' ?_ (ae_of_all _ fun f => ?_)
    · exact (Real.continuous_exp.comp ((continuous_const : Continuous (fun _ : UnitPath => α)).mul
        continuous_norm)).measurable.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self α) (norm_nonneg _))
  intro a ha
  let C := brownianUnitNormScale
  let A := a * C
  let θ := 4 + A
  have hC : 0 < C := brownianUnitNormScale_pos
  have hA : 0 ≤ A := mul_nonneg ha hC.le
  have hθ : 3 ≤ θ := by dsimp [θ]; linarith
  let E (n : ℕ) : Set UnitPath := {f | C * ((n : ℝ) + 1) < ‖f‖}
  let Y (n : ℕ) : UnitPath → ℝ≥0∞ := (E n).indicator
    (fun _ => ENNReal.ofReal (Real.exp (A * ((n : ℝ) + 2))))
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_lt measurable_const continuous_norm.measurable
  have hY (n : ℕ) : Measurable (Y n) := measurable_const.indicator (hE n)
  have hPoint (f : UnitPath) :
      ENNReal.ofReal (Real.exp (a * ‖f‖)) ≤ ENNReal.ofReal (Real.exp (2 * A)) + ∑' n, Y n f := by
    by_cases hf : ‖f‖ ≤ 2 * C
    · apply le_add_right
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ a * (2 * C) := mul_le_mul_of_nonneg_left hf ha
        _ = _ := by dsimp [A]; ring
    · obtain ⟨n, hn, hn'⟩ := exists_norm_bin C ‖f‖ hC (lt_of_not_ge hf)
      have h' : f ∈ E n := hn
      have H : ENNReal.ofReal (Real.exp (a * ‖f‖)) ≤ Y n f := by
        unfold Y
        rw [indicator_of_mem h']
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        calc
          _ ≤ a * (C * ((n : ℝ) + 2)) := mul_le_mul_of_nonneg_left hn' ha
          _ = _ := by dsimp [A]; ring
      exact H.trans ((ENNReal.le_tsum n).trans (le_add_left (le_refl _)))
  let K : ℝ≥0∞ := ENNReal.ofReal (2 * Real.exp (2 * A + θ ^ 2 / 2 - θ)) *
    (1 + (1 - expLevelRatio θ)⁻¹)
  have hK : K < ∞ := by
    have hG : (1 - expLevelRatio θ)⁻¹ < ∞ :=
      (ENNReal.tsum_geometric (expLevelRatio θ)) ▸
        (tsum_geometric_lt_top.2 (expLevelRatio_lt_one hθ))
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hG⟩)
  let q : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-4))
  have hq : q < 1 := by
    change ENNReal.ofReal (Real.exp (-4)) < 1
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (Real.exp_lt_one_iff.mpr (by norm_num))
  have hBound (n : ℕ) : ∫⁻ f, Y n f ∂brownianUnitMeasure ≤ K * q ^ n := by
    unfold Y
    rw [lintegral_indicator (hE n), setLIntegral_const]
    have hMass : brownianUnitMeasure (E n) ≤
        ENNReal.ofReal (2 * Real.exp (θ ^ 2 / 2 - θ * ((n : ℝ) + 1))) *
        (1 + (1 - expLevelRatio θ)⁻¹) :=
      brownianUnitMeasure_norm_tail hθ (le_add_of_nonneg_left (Nat.cast_nonneg n))
    refine (mul_le_mul_left' hMass _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have hpow : q ^ n = ENNReal.ofReal (Real.exp ((n : ℝ) * (-4))) := by
      unfold q
      rw [Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos _).le]
    have hE' : A * ((n : ℝ) + 2) + (θ ^ 2 / 2 - θ * ((n : ℝ) + 1)) =
        (2 * A + θ ^ 2 / 2 - θ) + (n : ℝ) * (-4) := by
      dsimp [θ]
      ring
    unfold K
    rw [hpow]
    conv_rhs => rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
    apply congrArg (fun x => x * (1 + (1 - expLevelRatio θ)⁻¹))
    apply congrArg ENNReal.ofReal
    change Real.exp (A * ((n : ℝ) + 2)) * (2 * Real.exp (θ ^ 2 / 2 - θ * ((n : ℝ) + 1))) = _
    calc
      _ = 2 * Real.exp (A * ((n : ℝ) + 2) + (θ ^ 2 / 2 - θ * ((n : ℝ) + 1))) := by
        rw [Real.exp_add]
        ring
      _ = _ := by rw [hE', Real.exp_add]; ring
  refine ⟨(Real.continuous_exp.comp ((continuous_const : Continuous (fun _ : UnitPath => a)).mul
    continuous_norm)).measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp only [Real.enorm_eq_ofReal (Real.exp_pos _).le]
  apply (lintegral_mono hPoint).trans_lt
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum (fun n => (hY n).aemeasurable)]
  apply ENNReal.add_lt_top.2
  refine ⟨ENNReal.ofReal_lt_top, (ENNReal.tsum_le_tsum hBound).trans_lt ?_⟩
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top hK (tsum_geometric_lt_top.2 hq)

end

end SixVertexJams.Brownian

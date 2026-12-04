module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Positivity

/-! # Polynomial tails from Lp increments -/

noncomputable section

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ

/-- An increment has an Lp representative of bounded norm. -/
@[expose] def HasLpIncrement {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : ℝ≥0∞) (U V : Ω → ℝ) (B : ℝ) : Prop :=
  ∃ F : Lp ℝ p μ, ⇑F =ᵐ[μ] (fun ω ↦ U ω - V ω) ∧ ‖F‖ ≤ B

theorem HasLpIncrement.symm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {U V : Ω → ℝ} {B : ℝ} (h : HasLpIncrement μ p U V B) :
    HasLpIncrement μ p V U B := by
  obtain ⟨F,hF,hB⟩ := h
  refine ⟨-F, ?_, (norm_neg F).trans_le hB⟩
  filter_upwards [Lp.coeFn_neg F,hF] with ω h₁ h₂
  rw [h₁, Pi.neg_apply, h₂, neg_sub]

theorem HasLpIncrement.trans {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {U V W : Ω → ℝ} {B C : ℝ}
    (h₁ : HasLpIncrement μ p U V B) (h₂ : HasLpIncrement μ p V W C) :
    HasLpIncrement μ p U W (B+C) := by
  obtain ⟨F,hF,hB⟩ := h₁
  obtain ⟨G,hG,hC⟩ := h₂
  refine ⟨F+G, ?_, (norm_add_le _ _).trans (add_le_add hB hC)⟩
  filter_upwards [Lp.coeFn_add F G,hF,hG] with ω h₀ hFω hGω
  rw [h₀, Pi.add_apply, hFω, hGω, sub_add_sub_cancel]

theorem HasLpIncrement.mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} {U V : Ω → ℝ} {B C : ℝ} (h : HasLpIncrement μ p U V B) (hBC : B ≤ C) :
    HasLpIncrement μ p U V C := by
  obtain ⟨F,hF,hB⟩ := h
  exact ⟨F,hF,hB.trans hBC⟩

theorem HasLpIncrement.of_ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} {U V U' V' : Ω → ℝ} {B : ℝ} (h : HasLpIncrement μ p U V B)
    (hu : U =ᵐ[μ] U') (hv : V =ᵐ[μ] V') : HasLpIncrement μ p U' V' B := by
  obtain ⟨F,hF,hB⟩ := h
  exact ⟨F,hF.trans (hu.sub hv),hB⟩

/-- Markov's inequality for a real increment represented as an Lp random variable. -/
theorem measure_lt_dist_le_of_ae_eq_Lp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} (hk : k ≠ 0) {U V : Ω → ℝ} (F : Lp ℝ (k : ℝ≥0∞) μ)
    (hF : ⇑F =ᵐ[μ] fun ω ↦ U ω - V ω) {r : ℝ} (hr : 0 < r) :
    μ {ω | r < dist (U ω) (V ω)} ≤ ENNReal.ofReal (‖F‖^k / r^k) := by
  have hk' : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  let _ : Fact (1 ≤ (k : ℝ≥0∞)) := ⟨by exact_mod_cast hk'⟩
  let H (ω : Ω) : ℝ≥0∞ := ‖F ω‖ₑ ^ k
  have hH : AEMeasurable H μ := (Lp.stronglyMeasurable F).measurable.eNorm.pow_const _ |>.aemeasurable
  have hm : μ {ω | r < dist (U ω) (V ω)} ≤ μ {ω | ENNReal.ofReal (r^k) ≤ H ω} := by
    apply measure_mono_ae
    filter_upwards [hF] with ω hω hR
    change ENNReal.ofReal (r^k) ≤ ‖F ω‖ₑ^k
    rw [← ofReal_norm (F ω), ← ENNReal.ofReal_pow (norm_nonneg (F ω)), hω, ← dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.le hR.le _)
  refine hm.trans ((meas_ge_le_lintegral_div hH (by positivity) ENNReal.ofReal_ne_top).trans_eq ?_)
  have hP : eLpNorm F (k : ℝ≥0∞) μ ^ k = ∫⁻ ω, H ω ∂μ := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := (k : ℝ≥0))
      (by exact_mod_cast hk) (Lp.aestronglyMeasurable F)
    simpa only [ENNReal.coe_natCast, NNReal.coe_natCast, ENNReal.rpow_natCast] using h
  have hN : ENNReal.ofReal ‖F‖ = eLpNorm F (k : ℝ≥0∞) μ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp F).eLpNorm_ne_top]
  rw [← hP, ← hN, ← ENNReal.ofReal_pow (norm_nonneg F), ← ENNReal.ofReal_div_of_pos (pow_pos hr k)]

/-- Markov's inequality for a real increment with an integrable even power. -/
theorem measure_lt_dist_le_of_integrable_evenPow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {U V : Ω → ℝ} (m : ℕ)
    (hI : Integrable (fun ω ↦ (U ω - V ω)^(2*m)) μ) {r : ℝ} (hr : 0 < r) :
    μ {ω | r < dist (U ω) (V ω)} ≤
      ENNReal.ofReal ((∫ ω, (U ω - V ω)^(2*m) ∂μ) / r^(2*m)) := by
  let f (ω : Ω) := (U ω - V ω)^(2*m)
  have hf (ω : Ω) : 0 ≤ f ω := by dsimp only [f]; rw [pow_mul]; positivity
  have hmeas : AEMeasurable (fun ω ↦ ENNReal.ofReal (f ω)) μ := hI.aemeasurable.ennreal_ofReal
  have hlt : μ {ω | r < dist (U ω) (V ω)} ≤
      μ {ω | ENNReal.ofReal (r^(2*m)) ≤ ENNReal.ofReal (f ω)} := by
    apply measure_mono
    intro ω hω
    apply ENNReal.ofReal_le_ofReal
    change r < dist (U ω) (V ω) at hω
    rw [Real.dist_eq] at hω
    have hpow := pow_le_pow_left₀ hr.le hω.le (2*m)
    simpa only [f, pow_mul _ 2 _, sq_abs] using hpow
  refine hlt.trans ((meas_ge_le_lintegral_div hmeas (by positivity)
    ENNReal.ofReal_ne_top).trans_eq ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hf),
    ← ENNReal.ofReal_div_of_pos (pow_pos hr _)]

end HalfSpaceKPZ

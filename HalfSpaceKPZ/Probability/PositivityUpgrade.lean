module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.Positivity

/-! # Simultaneous strict positivity from lower tails and Hölder bounds -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ

/-- The inverse-power moment, with infinite contribution at nonpositive values. -/
@[expose] noncomputable def inversePowerMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (q : ℝ) (X : Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, (ENNReal.ofReal (X ω))⁻¹ ^ q ∂μ

private theorem continuous_invOfReal_rpow (q : ℝ) :
    Continuous (fun x : ℝ ↦ (ENNReal.ofReal x)⁻¹ ^ q) :=
  (ENNReal.continuous_rpow_const (y := q)).comp ((continuous_inv : Continuous (Inv.inv : ℝ≥0∞ → ℝ≥0∞)).comp
    ENNReal.continuous_ofReal)

/-- A finite inverse-power moment implies strict positivity almost surely. -/
theorem ae_pos_of_inversePowerMoment_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {q : ℝ} (hq : 0 < q) {X : Ω → ℝ} (hm : AEMeasurable X μ)
    (h : inversePowerMoment μ q X ≠ ∞) : ∀ᵐ ω ∂μ, 0 < X ω := by
  have hfinite := ae_lt_top' ((continuous_invOfReal_rpow q).measurable.comp_aemeasurable hm) h
  filter_upwards [hfinite] with ω hw
  by_contra! hx
  change (ENNReal.ofReal (X ω))⁻¹ ^ q < ∞ at hw
  rw [ENNReal.ofReal_eq_zero.mpr hx, ENNReal.inv_zero, ENNReal.top_rpow_of_pos hq] at hw
  exact (lt_irrefl _ hw)

/-- A uniform inverse-moment bound survives convergence in probability.
The proof uses Fatou along an almost-sure subsequence of any approximation. -/
theorem inversePowerMoment_le_of_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (q : ℝ) {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hm : ∀ n, AEMeasurable (X n) μ) (h : TendstoInMeasure μ X atTop Y)
    {B : ℝ≥0∞} (hB : ∀ n, inversePowerMoment μ q (X n) ≤ B) :
    inversePowerMoment μ q Y ≤ B := by
  obtain ⟨k, _, hk⟩ := h.exists_seq_tendsto_ae'
  let F (x : ℝ) := (ENNReal.ofReal x)⁻¹ ^ q
  have hF : Continuous F := continuous_invOfReal_rpow q
  have hlim : (fun ω ↦ F (Y ω)) =ᵐ[μ] fun ω ↦ atTop.liminf (fun n ↦ F (X (k n) ω)) := by
    filter_upwards [hk] with ω hω
    exact ((hF.tendsto _).comp hω).liminf_eq.symm
  change (∫⁻ ω, F (Y ω) ∂μ) ≤ B
  rw [lintegral_congr_ae hlim]
  refine (lintegral_liminf_le' (fun n ↦ hF.measurable.comp_aemeasurable (hm (k n)))).trans ?_
  rw [Filter.liminf_eq_iSup_iInf_of_nat]
  apply iSup_le
  intro n
  exact (iInf_le_of_le n (iInf_le_of_le le_rfl le_rfl)).trans (hB (k n))

/-- An inverse moment controls the small-value tail, including nonpositive values. -/
theorem measure_le_of_inversePowerMoment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X μ) (q : ℕ) {r : ℝ} (hr : 0 < r) :
    μ {ω | X ω ≤ r} ≤ inversePowerMoment μ (q:ℝ) X * (ENNReal.ofReal r)^q := by
  let F (ω : Ω) := (ENNReal.ofReal (X ω))⁻¹ ^ q
  let R := (ENNReal.ofReal r)^q
  have hF : AEMeasurable F μ := (hX.ennreal_ofReal.inv).pow_const _
  have hR : R ≠ 0 := by dsimp only [R]; positivity
  have hR' : R ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hE : μ {ω | X ω ≤ r} ≤ μ {ω | R⁻¹ ≤ F ω} := by
    apply measure_mono
    intro ω hω
    change R⁻¹ ≤ F ω
    rw [show R⁻¹ = (ENNReal.ofReal r)⁻¹ ^ q from ENNReal.inv_pow]
    exact pow_le_pow_left' (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hω)) _
  refine hE.trans ((meas_ge_le_lintegral_div hF (ENNReal.inv_ne_zero.mpr hR')
    (ENNReal.inv_ne_top.mpr hR)).trans_eq ?_)
  simp only [inversePowerMoment, ENNReal.rpow_natCast, div_eq_mul_inv, inv_inv, F, R]

/-- A finite negative moment controls a pointwise lower tail. The almost-sure
positivity premise ensures the negative power is evaluated at positive inputs. -/
theorem measure_le_of_lintegral_neg_rpow {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X : Ω → ℝ} (hm : Measurable X) (hpos : ∀ᵐ ω ∂μ, 0 < X ω)
    {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    μ {ω | X ω ≤ r} ≤ (∫⁻ ω, ENNReal.ofReal (X ω ^ (-q)) ∂μ) / ENNReal.ofReal (r ^ (-q)) := by
  let f (ω : Ω) := ENNReal.ofReal (X ω ^ (-q))
  have hf : AEMeasurable f μ := by
    refine (((Real.continuous_rpow_const hq.le).measurable.comp hm).inv.ennreal_ofReal).aemeasurable.congr ?_
    exact hpos.mono fun ω hω ↦ congrArg ENNReal.ofReal (Real.rpow_neg hω.le q).symm
  have ht : ENNReal.ofReal (r ^ (-q)) ≠ 0 := by positivity
  refine (measure_mono_ae ?_).trans (meas_ge_le_lintegral_div hf ht ENNReal.ofReal_ne_top)
  filter_upwards [hpos] with ω hω hx
  change ENNReal.ofReal (r ^ (-q)) ≤ ENNReal.ofReal (X ω ^ (-q))
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hω hx (neg_nonpos.mpr hq.le))

/-- Lower-tail estimates on covering grids give strict positivity everywhere
on a single event when the pathwise spatial modulus is Hölder. The grid
thresholds must decay more slowly than the Hölder error of the grid. -/
theorem ae_forall_pos_of_holder_of_grids
    {D Ω : Type*} [PseudoMetricSpace D] [MeasurableSpace Ω] {μ : Measure Ω}
    {X : D → Ω → ℝ} (K : Set D) {N : ℕ → ℕ} (grid : ∀ n, Fin (N n) → D)
    (radius threshold : ℕ → ℝ) (α : ℝ) (hα : 0 ≤ α)
    (ht : ∀ n, 0 < threshold n) (hr : ∀ n, radius n ≤ 1)
    (hgrid : ∀ n, ∀ j, grid n j ∈ K)
    (hcover : ∀ n x, x ∈ K → ∃ j, dist (grid n j) x ≤ radius n)
    (hhold : ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K,
      dist x y ≤ 1 → |X x ω - X y ω| ≤ C * dist x y ^ α)
    (hRatio : Tendsto (fun n ↦ radius n ^ α / threshold n) atTop (𝓝 0))
    (hSum : (∑' n, ∑' j, μ {ω | X (grid n j) ω ≤ threshold n}) ≠ ∞) :
    ∀ᵐ ω ∂μ, ∀ x ∈ K, 0 < X x ω := by
  let A (n : ℕ) := ⋃ j, {ω | X (grid n j) ω ≤ threshold n}
  have hA : (∑' n, μ (A n)) ≠ ∞ :=
    ne_top_of_le_ne_top hSum (tsum_le_tsum fun n ↦ measure_iUnion_le _)
  filter_upwards [ae_eventually_notMem hA, hhold] with ω hgood hh
  obtain ⟨C, hC, hh⟩ := hh
  have hsmall : ∀ᶠ n in atTop, C * (radius n ^ α / threshold n) < 1 := by
    have h := hRatio.const_mul C
    rw [mul_zero] at h
    exact h.eventually_lt_const zero_lt_one
  obtain ⟨n, hn, hn'⟩ := (hgood.and hsmall).exists
  have hsmall' : C * radius n ^ α < threshold n := by
    rwa [← mul_div_assoc, div_lt_one (ht n)] at hn'
  intro x hx
  obtain ⟨j, hj⟩ := hcover n x hx
  have hjpos : threshold n < X (grid n j) ω :=
    lt_of_not_ge (fun h ↦ hn (mem_iUnion.mpr ⟨j,h⟩))
  have hmod : X (grid n j) ω - X x ω ≤ C * radius n ^ α :=
    (le_abs_self _).trans ((hh _ (hgrid n j) x hx (hj.trans (hr n))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hj hα) hC))
  linarith only [hmod, hjpos, hsmall']

end HalfSpaceKPZ

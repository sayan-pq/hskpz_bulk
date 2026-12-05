module

public import HalfSpaceKPZ.Polymer.UnboundPhaseStoppedWindow
public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Sequences

/-! # Uniform lower bounds for the finite-grid Brownian bridge comparison -/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- An eventual property on each convergent subsequence of a compact
parameter set holds eventually uniformly on that set. -/
theorem eventually_forall_mem_compact_of_subseq {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {K : Set X} (hK : IsCompact K) (P : ℕ → X → Prop)
    (h : ∀ (s : ℕ → ℕ), StrictMono s → ∀ (x : ℕ → X), (∀ n, x n ∈ K) → ∀ z ∈ K,
      Tendsto x atTop (𝓝 z) → ∀ᶠ n in atTop, P (s n) (x n)) :
    ∀ᶠ n in atTop, ∀ x ∈ K, P n x := by
  classical
  by_contra hBad
  have hFreq : ∃ᶠ n in atTop, ∃ x ∈ K, ¬ P n x := by
    simpa only [not_forall,not_imp,exists_prop] using (not_eventually.mp hBad)
  obtain ⟨s,hs,hBad⟩ := extraction_of_frequently_atTop hFreq
  choose x hx hxBad using hBad
  obtain ⟨z,hz,f,hf,hLim⟩ := hK.isSeqCompact hx
  have hGood := h (s ∘ f) (hs.comp hf) (x ∘ f) (fun n ↦ hx (f n)) z hz hLim
  obtain ⟨n,hn⟩ := hGood.exists
  exact hxBad (f n) hn

/-- A uniform positive margin is available in the finite-grid bridge
comparison with the two ordered endpoints. -/
theorem three_fifths_le_measure_brownianBridgePath_strict_window {r T : ℝ≥0}
    (hr : r ≤ 1/6) (hT₁ : 1 ≤ T) (hT₂ : T ≤ 1+r) {K a b : ℝ}
    (hK : 2 ≤ K) (ha : 2*K-1/16 ≤ a) (hb : -K ≤ b) :
    (3/5:ℝ≥0∞) ≤ brownianPathLaw {p | ∀ y ≤ r, K < brownianBridgePath T a b p y} := by
  have hT : 0 < T := zero_lt_one.trans_le hT₁
  have hT' : 0 < (T:ℝ) := NNReal.coe_pos.mpr hT
  have hT₁' : 1 ≤ (T:ℝ) := by exact_mod_cast hT₁
  have hr' : (r:ℝ) ≤ 1/6 := by exact_mod_cast hr
  have hT₂' : (T:ℝ) ≤ 7/6 := by
    have h : (T:ℝ) ≤ 1+(r:ℝ) := by exact_mod_cast hT₂
    linarith
  let L := K/2-1/8
  have hL : 0 < L := by dsimp only [L]; linarith
  let A := {p : C(ℝ≥0,ℝ) | ∀ y ≤ T, 0 ≤ brownianBridgePath T L L p y}
  have hPr : (3/5:ℝ≥0∞) ≤ brownianPathLaw A := by
    rw [show brownianPathLaw A = _ from measure_brownianBridgePath_nonneg hL hL hT]
    have hExp : exp (-2*L*L/(T:ℝ)) ≤ 2/5 := by
      refine (exp_le_exp.mpr (show -2*L*L/(T:ℝ) ≤ -1 from (div_le_iff₀ hT').mpr ?_)).trans ?_
      · have hL' : 7/8 ≤ L := by dsimp only [L]; linarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hL') (show 0 ≤ L+7/8 by positivity)]
      · rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num : (0:ℝ) < 2/5)]
        norm_num
        linarith [Real.quadratic_le_exp_of_nonneg zero_le_one]
    have hExp' : ENNReal.ofReal (exp (-2*L*L/(T:ℝ))) ≤ 2/5 :=
      (ENNReal.ofReal_le_ofReal hExp).trans_eq (by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 5)]; norm_num)
    exact (ENNReal.eq_sub_of_add_eq (by finiteness : (2/5:ℝ≥0∞) ≠ ∞)
      (by
        have h₁ : ENNReal.ofReal (3/5) = 3/5 := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<5)]
          norm_num
        have h₂ : ENNReal.ofReal (2/5) = 2/5 := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<5)]
          norm_num
        rw [← h₁,← h₂,← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num : (3/5:ℝ≥0∞)+2/5=1)).le.trans (tsub_le_tsub_left hExp' 1)
  refine hPr.trans (measure_mono ?_)
  intro p hp y hy
  have hY : (y:ℝ) ≤ (r:ℝ) := by exact_mod_cast hy
  have hq₀ : 0 ≤ (y:ℝ)/(T:ℝ) := div_nonneg y.property hT'.le
  have hq₁ : (y:ℝ)/(T:ℝ) ≤ 1/6 := (div_le_iff₀ hT').mpr (by linarith)
  have hYT : y ≤ T := by exact_mod_cast (show (y:ℝ) ≤ (T:ℝ) from by linarith)
  let q := (y:ℝ)/(T:ℝ)
  have hAffine : (1-q)*(2*K-1/16)+q*(-K) ≤ (1-q)*a+q*b := by
    exact add_le_add (mul_le_mul_of_nonneg_left ha (by dsimp only [q]; linarith)) (mul_le_mul_of_nonneg_left hb hq₀)
  have hMin : K+L+1/16 ≤ (1-q)*(2*K-1/16)+q*(-K) := by
    have hProd := mul_le_mul_of_nonneg_right hq₁ (show 0 ≤ 3*K by positivity)
    dsimp only [q,L]
    nlinarith only [hProd,hq₀]
  have hPath := hp y hYT
  change 0 ≤ centeredBridge T (fun y (p : C(ℝ≥0,ℝ)) ↦ p y) y p+(L+q*(L-L)) at hPath
  change K < centeredBridge T (fun y (p : C(ℝ≥0,ℝ)) ↦ p y) y p+(a+q*(b-a))
  rw [sub_self,mul_zero,add_zero] at hPath
  linarith [hAffine,hMin,hPath]

/-- The strict survival bound also holds when only finitely many left
observation points are tested. -/
theorem three_fifths_le_measure_brownianBridgePath_strict_grid {r T : ℝ≥0} (hr : r ≤ 1/6)
    (hT₁ : 1 ≤ T) (hT₂ : T ≤ 1+r) {K a b : ℝ} (hK : 2 ≤ K) (ha : 2*K-1/16 ≤ a) (hb : -K ≤ b)
    {n : ℕ} (u : Fin n → ℝ≥0) (hu : ∀ j, u j ≤ r) :
    (3/5:ℝ≥0∞) ≤ brownianPathLaw {p | ∀ j, K < brownianBridgePath T a b p (u j)} :=
  (three_fifths_le_measure_brownianBridgePath_strict_window hr hT₁ hT₂ hK ha hb).trans
    (measure_mono fun _ h j ↦ h (u j) (hu j))

/-- Weak convergence for every convergent sequence of endpoint
parameters gives uniform eventual lower bounds on open tests. -/
theorem eventually_uniform_open_probability_le_of_subseq {X Y : Type*}
    [TopologicalSpace X] [FirstCountableTopology X] [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [HasOuterApproxClosed Y]
    {K : Set X} (hK : IsCompact K) (μs : ℕ → X → ProbabilityMeasure Y) (μ : X → ProbabilityMeasure Y)
    {G : Set Y} (hG : IsOpen G) {c C : ℝ≥0∞} (hc : c < C) (hLower : ∀ x ∈ K, C ≤ (μ x : Measure Y) G)
    (h : ∀ (s : ℕ → ℕ), StrictMono s → ∀ (x : ℕ → X), (∀ n, x n ∈ K) → ∀ z ∈ K,
      Tendsto x atTop (𝓝 z) → Tendsto (fun n ↦ μs (s n) (x n)) atTop (𝓝 (μ z))) :
    ∀ᶠ n in atTop, ∀ x ∈ K, c ≤ (μs n x : Measure Y) G := by
  apply eventually_forall_mem_compact_of_subseq hK
  intro s hs x hx z hz hLim
  have hGlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (h s hs x hx z hz hLim) hG
  exact (eventually_lt_of_lt_liminf (hc.trans_le ((hLower z hz).trans hGlim))).mono fun _ hn ↦ hn.le

end HalfSpaceKPZ.Polymer

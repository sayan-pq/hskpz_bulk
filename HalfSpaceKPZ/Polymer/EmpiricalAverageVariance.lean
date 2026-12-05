module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Empirical averages from decay of pair correlations -/

public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace HalfSpaceKPZ.Polymer

private theorem card_range_filter_natDist_le (n i m : ℕ) :
    ((Finset.range n).filter fun j ↦ i-j+(j-i) ≤ m).card ≤ 2*m+1 := by
  have h : ((Finset.range n).filter fun j ↦ i-j+(j-i) ≤ m) ⊆ Finset.Icc (i-m) (i+m) := by
    intro j hj
    have hd := (Finset.mem_filter.mp hj).2
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hc := Finset.card_le_card h
  rw [Nat.card_Icc] at hc
  omega

/-- Bounded centered observations with vanishing long-distance pair
correlations have empirical averages converging to zero in mean square. -/
theorem tendsto_integral_sq_empiricalAverage_of_pairDecay {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (mX : ∀ i, Measurable (X i)) (hX : ∀ i ω, |X i ω| ≤ 1)
    (hPair : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ i j : ℕ, m < i-j+(j-i) →
      |∫ ω, X i ω*X j ω ∂μ| ≤ ε) :
    Tendsto (fun n : ℕ ↦ ∫ ω, ((∑ i ∈ Finset.range n, X i ω)/(n:ℝ))^2 ∂μ) atTop (𝓝 0) := by
  let C (i j : ℕ) := ∫ ω, X i ω*X j ω ∂μ
  have hIntegrable (i j : ℕ) : Integrable (fun ω ↦ X i ω*X j ω) μ := by
    apply (integrable_const (1:ℝ)).mono' ((mX i).mul (mX j)).aestronglyMeasurable
    exact Eventually.of_forall fun ω ↦ by
      change ‖X i ω*X j ω‖ ≤ 1
      rw [Real.norm_eq_abs,abs_mul,← one_mul (1:ℝ)]
      exact mul_le_mul (hX i ω) (hX j ω) (abs_nonneg _) zero_le_one
  have hC (i j : ℕ) : |C i j| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    unfold C
    calc
      _ ≤ ∫ ω, ‖X i ω*X j ω‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Ω, (1:ℝ) ∂μ := integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const _) (Eventually.of_forall fun ω ↦ by
          change ‖X i ω*X j ω‖ ≤ 1
          rw [Real.norm_eq_abs,abs_mul,← one_mul (1:ℝ)]
          exact mul_le_mul (hX i ω) (hX j ω) (abs_nonneg _) zero_le_one)
      _ = _ := by simp
  let W (n : ℕ) := ∫ ω, ((∑ i ∈ Finset.range n, X i ω)/(n:ℝ))^2 ∂μ
  have hW (n : ℕ) : W n =
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, C i j)/(n:ℝ)^2 := by
    let I := Finset.range n
    have hprod (ω : Ω) : (∑ i ∈ I, X i ω)^2 =
        ∑ i ∈ I, ∑ j ∈ I, X i ω*X j ω := by rw [pow_two,Finset.sum_mul_sum]
    have hI (i : ℕ) : Integrable (fun ω ↦ ∑ j ∈ I, X i ω*X j ω) μ :=
      integrable_finsetSum _ fun j _ ↦ hIntegrable i j
    unfold W
    simp_rw [div_pow]
    rw [integral_div]
    change (∫ ω, (∑ i ∈ I, X i ω)^2 ∂μ)/(n:ℝ)^2 = _
    simp_rw [hprod]
    rw [integral_finsetSum I (fun i _ ↦ hI i)]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum I (fun j _ ↦ hIntegrable i j)
  rw [show (fun n : ℕ ↦ ∫ ω, ((∑ i ∈ Finset.range n, X i ω)/(n:ℝ))^2 ∂μ) = W from rfl,tendsto_order]
  refine ⟨fun a ha ↦ Eventually.of_forall fun _ ↦ ha.trans_le (integral_nonneg fun _ ↦ sq_nonneg _),?_⟩
  intro a ha
  obtain ⟨m,hm⟩ := hPair (a/2) (by positivity)
  have hRatio : Tendsto (fun n : ℕ ↦ ((2*m+1:ℕ):ℝ)/(n:ℝ)+a/2) atTop (𝓝 (a/2)) := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop ((2*m+1:ℕ):ℝ) |>.add_const (a/2)
    simpa only [zero_add] using h
  filter_upwards [eventually_gt_atTop (0:ℕ),hRatio.eventually_lt_const (show a/2<a by linarith)] with n hn hna
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hSum (i : ℕ) : ∑ j ∈ Finset.range n, C i j ≤ (2*m+1:ℕ)+(n:ℝ)*(a/2) := by
    calc
      _ ≤ ∑ j ∈ Finset.range n, ((if i-j+(j-i) ≤ m then (1:ℝ) else 0)+a/2) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases h : i-j+(j-i) ≤ m
        · rw [ite_eq_left h]
          linarith [le_abs_self (C i j),hC i j]
        · rw [ite_eq_right h,zero_add]
          exact (le_abs_self _).trans (hm i j (lt_of_not_ge h))
      _ = (((Finset.range n).filter fun j ↦ i-j+(j-i) ≤ m).card:ℝ)+(n:ℝ)*(a/2) := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
          Finset.card_range,nsmul_eq_mul,nsmul_eq_mul,mul_one]
      _ ≤ _ := add_le_add (by exact_mod_cast card_range_filter_natDist_le n i m) le_rfl
  have hOuter : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, C i j ≤
      (n:ℝ)*(((2*m+1:ℕ):ℝ)+(n:ℝ)*(a/2)) := by
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
      (Finset.sum_le_sum (fun i (_ : i ∈ Finset.range n) ↦ hSum i))
  rw [hW]
  calc
    _ ≤ ((n:ℝ)*(((2*m+1:ℕ):ℝ)+(n:ℝ)*(a/2)))/(n:ℝ)^2 :=
      div_le_div_of_nonneg_right hOuter (sq_nonneg _)
    _ = ((2*m+1:ℕ):ℝ)/(n:ℝ)+a/2 := by field_simp [hn'.ne']
    _ < _ := hna

end HalfSpaceKPZ.Polymer

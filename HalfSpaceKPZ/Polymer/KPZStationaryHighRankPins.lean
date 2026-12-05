module

public import HalfSpaceKPZ.Polymer.KPZRankedClusterMarginals
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! # Two high pins from a stationary one-time lower bound -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- A finite family of events of probability at least `p` contains two
distinct events with joint probability at least `p²/2` as soon as the
number of events exceeds `2/p²`. No dependence assumptions are needed. -/
theorem exists_fin_pair_measureReal_inter_ge_of_marginal_ge
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} {p : ℝ} (hp : 0 < p) (hn : 2 < (n:ℝ)*p^2)
    (A : Fin n → Set Ω) (mA : ∀ i, MeasurableSet (A i)) (hA : ∀ i, p ≤ μ.real (A i)) :
    ∃ i j : Fin n, i < j ∧ p^2/2 ≤ μ.real (A i ∩ A j) := by
  classical
  let X (i : Fin n) := (A i).indicator (fun _ : Ω ↦ (1:ℝ))
  let S (ω : Ω) := ∑ i : Fin n, X i ω
  have mX (i : Fin n) : Measurable (X i) := measurable_const.indicator (mA i)
  have bX (i : Fin n) (ω : Ω) : X i ω ∈ Icc 0 1 := by
    by_cases h : ω ∈ A i <;> simp [X,h]
  have hS (ω : Ω) : 0 ≤ S ω ∧ S ω ≤ n := by
    refine ⟨Finset.sum_nonneg (fun i _ ↦ (bX i ω).1),?_⟩
    exact (Finset.sum_le_sum (fun i _ ↦ (bX i ω).2)).trans_eq (by simp)
  have mS : Measurable S := Finset.measurable_fun_sum _ fun i _ ↦ mX i
  have iX (i : Fin n) : Integrable (X i) μ := by
    apply Integrable.of_bound (mX i).aestronglyMeasurable 1
    exact ae_of_all _ fun ω ↦ by simpa only [Real.norm_of_nonneg (bX i ω).1] using (bX i ω).2
  have iPair (i j : Fin n) : Integrable (fun ω ↦ X i ω*X j ω) μ := by
    apply Integrable.of_bound ((mX i).mul (mX j)).aestronglyMeasurable 1
    exact ae_of_all _ fun ω ↦ by
      change ‖X i ω*X j ω‖ ≤ 1
      rw [Real.norm_of_nonneg (mul_nonneg (bX i ω).1 (bX j ω).1)]
      exact (mul_le_of_le_one_right (bX i ω).1 (bX j ω).2).trans (bX i ω).2
  have iS : Integrable S μ := integrable_finsetSum _ fun i _ ↦ iX i
  have iS₂ : Integrable (fun ω ↦ S ω^2) μ := by
    apply Integrable.of_bound (mS.pow_const 2).aestronglyMeasurable ((n:ℝ)^2)
    exact ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hS ω).1 (hS ω).2 2
  have hMean : (n:ℝ)*p ≤ ∫ ω, S ω ∂μ := by
    unfold S
    rw [integral_finsetSum _ (fun i _ ↦ iX i)]
    calc
      _ = ∑ _i : Fin n, p := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun i _ ↦ by
        rw [show (∫ ω, X i ω ∂μ) = μ.real (A i) from integral_indicator_one (mA i)]
        exact hA i)
  have hSquare : ((n:ℝ)*p)^2 ≤ ∫ ω, S ω^2 ∂μ := by
    have hJ := (convexOn_pow (𝕜 := ℝ) 2).map_integral_le
      (continuous_id.pow 2).continuousOn isClosed_Ici (ae_of_all _ fun ω ↦ (hS ω).1) iS iS₂
    exact (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hp.le) hMean 2).trans hJ
  have hPair (i j : Fin n) : (∫ ω, X i ω*X j ω ∂μ) = μ.real (A i ∩ A j) := by
    have h : (fun ω ↦ X i ω*X j ω) = (A i ∩ A j).indicator (fun _ ↦ (1:ℝ)) := by
      funext ω
      by_cases hi : ω ∈ A i <;> by_cases hj : ω ∈ A j <;> simp [X,hi,hj]
    rw [h]
    exact integral_indicator_one ((mA i).inter (mA j))
  have hSum : (∫ ω, S ω^2 ∂μ) = ∑ i : Fin n, ∑ j : Fin n, μ.real (A i ∩ A j) := by
    have h (ω : Ω) : S ω^2 = ∑ i : Fin n, ∑ j : Fin n, X i ω*X j ω := by
      rw [pow_two]
      unfold S
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    simp_rw [h]
    rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ iPair i j)]
    simp_rw [integral_finsetSum _ (fun j _ ↦ iPair _ j),hPair]
  by_contra! hNo
  have hOff (i j : Fin n) (hij : i ≠ j) : μ.real (A i ∩ A j) ≤ p^2/2 := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hNo i j h).le
    · rw [inter_comm]
      exact (hNo j i h).le
  have hUp (i : Fin n) : (∑ j : Fin n, μ.real (A i ∩ A j)) ≤ 1+(n:ℝ)*(p^2/2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    apply add_le_add (show μ.real (A i ∩ A i) ≤ 1 by
      exact (measureReal_mono (subset_univ _)).trans_eq (by simp [Measure.real]))
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase i, p^2/2 :=
        Finset.sum_le_sum (fun j hj ↦ hOff i j (Finset.mem_erase.mp hj).1.symm)
      _ = ((Finset.univ.erase i).card:ℝ)*(p^2/2) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show (Finset.univ.erase i).card ≤ n by
          simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_le_card (Finset.erase_subset i Finset.univ)))
        (by positivity)
  have hBound : (∑ i : Fin n, ∑ j : Fin n, μ.real (A i ∩ A j)) ≤ (n:ℝ)*(1+(n:ℝ)*(p^2/2)) :=
    (Finset.sum_le_sum (fun i _ ↦ hUp i)).trans_eq (by simp only [Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul])
  have hlt : 0 < (n:ℝ) := by
    by_contra! h
    have hh := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg p)
    linarith only [hn,hh]
  rw [hSum] at hSquare
  have hFalse : (n:ℝ)*(1+(n:ℝ)*(p^2/2)) < ((n:ℝ)*p)^2 := by
    have h : 1+(n:ℝ)*(p^2/2) < (n:ℝ)*p^2 := by linarith only [hn]
    convert mul_lt_mul_of_pos_left h hlt using 1
    ring
  exact (hSquare.trans hBound).not_gt hFalse

/-- The event of a high rank at two locations in restored coordinates. -/
@[expose] def kpzRestoredRankHighPair (m : ℕ) (b s t : ℝ) : Set (ℕ → C(ℝ,ℝ)) :=
  {f | b ≤ f m s+s^2 ∧ b ≤ f m t+t^2}

/-- Stationarity transfers every restored rank upper tail to its law at zero. -/
theorem measure_kpzRestoredRank_ge_eq_of_stationary
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ)))
    (hStationary : ∀ a : ℝ, μ.map (kpzRestoredRankedPathShift a) = μ.map (kpzRestoredRankedPathShift 0))
    (m : ℕ) (b s : ℝ) :
    μ.toMeasure {f | b ≤ f m s+s^2} = μ.toMeasure {f | b ≤ f m 0} := by
  let I : Set (ℕ → C(ℝ,ℝ)) := {f | b ≤ f m 0}
  have mI : MeasurableSet I :=
    measurableSet_le measurable_const ((ContinuousMap.measurable_eval 0).comp (measurable_pi_apply m))
  have h := congrArg (fun ν : ProbabilityMeasure (ℕ → C(ℝ,ℝ)) ↦ ν.toMeasure I) (hStationary s)
  have he (a : ℝ) : (kpzRestoredRankedPathShift a) ⁻¹' I = {f | b ≤ f m a+a^2} := by
    ext f
    simp [I,kpzRestoredRankedPathShift]
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (continuous_kpzRestoredRankedPathShift s).measurable mI,
    Measure.map_apply (continuous_kpzRestoredRankedPathShift 0).measurable mI,he,he] at h
  simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero] using h

/-- If a stationary restored ranked law places mass `p` above a given
rank threshold, any positive-length observation interval has two
deterministic pins with separation at least its length divided by `n`
and joint mass at least `p²/2`. -/
theorem exists_kpzRestoredRankHighPair_of_stationary
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ)))
    (hStationary : ∀ a : ℝ, μ.map (kpzRestoredRankedPathShift a) = μ.map (kpzRestoredRankedPathShift 0))
    (m : ℕ) (b : ℝ) {p : ℝ} (hp : 0 < p)
    (hHigh : p ≤ μ.toMeasure.real {f | b ≤ f m 0})
    {n : ℕ} (hn : 2 < (n:ℝ)*p^2) {R : ℝ} (hR : 0 < R) :
    ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ R ∧ R/n ≤ t-s ∧
      p^2/2 ≤ μ.toMeasure.real (kpzRestoredRankHighPair m b s t) := by
  have hn' : 0 < (n:ℝ) := by
    by_contra! h
    have hh := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg p)
    linarith only [hn,hh]
  let r (i : Fin n) : ℝ := (R/n)*i.val
  let E (s : ℝ) : Set (ℕ → C(ℝ,ℝ)) := {f | b ≤ f m s+s^2}
  have mE (s : ℝ) : MeasurableSet (E s) :=
    measurableSet_le measurable_const (((ContinuousMap.measurable_eval s).comp
      (measurable_pi_apply m)).add_const _)
  have hE (s : ℝ) : p ≤ μ.toMeasure.real (E s) := by
    unfold Measure.real
    rw [show μ.toMeasure (E s) = _ from measure_kpzRestoredRank_ge_eq_of_stationary μ hStationary m b s]
    exact hHigh
  obtain ⟨i,j,hij,hBoth⟩ :=
    exists_fin_pair_measureReal_inter_ge_of_marginal_ge μ.toMeasure hp hn (E ∘ r)
      (fun i ↦ mE _) (fun i ↦ hE _)
  have hD : 0 < R/n := div_pos hR hn'
  have hi : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hij)
  have hh : R/n ≤ r j-r i := by
    have h := mul_le_mul_of_nonneg_left hi hD.le
    unfold r at *
    linarith only [h]
  refine ⟨r i,r j,mul_nonneg hD.le (Nat.cast_nonneg _),sub_pos.mp (hD.trans_le hh),?_,hh,hBoth⟩
  calc
    r j ≤ (R/n)*n := mul_le_mul_of_nonneg_left (by exact_mod_cast j.isLt.le) hD.le
    _ = R := div_mul_cancel₀ _ hn'.ne'

end HalfSpaceKPZ.Polymer

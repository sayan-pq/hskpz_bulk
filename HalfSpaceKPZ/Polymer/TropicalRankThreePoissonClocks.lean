module

public import HalfSpaceKPZ.Polymer.TropicalRankThreePoissonGrid
public import HalfSpaceKPZ.Polymer.FiniteCountGeneratingLaw
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Poisson thinning for the actual rank-three random words -/

noncomputable section
public section

open Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped Classical NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- A finite word together with its length. -/
structure RankThreeWord where
  length : ℕ
  letters : Fin length → Fin 3

instance : MeasurableSpace RankThreeWord := ⊤
instance : DiscreteMeasurableSpace RankThreeWord := ⟨fun _ ↦ trivial⟩

/-- Choose the length from a Poisson law and then choose each letter
independently and uniformly. -/
def rankThreePoissonWordLaw (total : ℝ≥0) : Measure RankThreeWord :=
  Measure.sum (fun n : ℕ ↦ Measure.sum (fun w : Fin n → Fin 3 ↦
    ((poissonMeasure total) {n} / (3:ℝ≥0∞)^n) • Measure.dirac ⟨n,w⟩))

instance (total : ℝ≥0) : IsProbabilityMeasure (rankThreePoissonWordLaw total) := by
  constructor
  rw [rankThreePoissonWordLaw,Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.sum_apply _ MeasurableSet.univ,smul_apply,Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul,mul_one,tsum_fintype,Finset.sum_const,Fintype.card_fun,Fintype.card_fin,Finset.card_univ,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hPow (n : ℕ) : (3:ℝ≥0∞)^n*((poissonMeasure total) {n}/(3:ℝ≥0∞)^n) = (poissonMeasure total) {n} := by
    rw [mul_comm,ENNReal.div_mul_cancel (pow_ne_zero _ (by norm_num)) (ENNReal.pow_ne_top (by norm_num))]
  simp_rw [hPow]
  have h := measure_iUnion (μ := poissonMeasure total) (f := fun n : ℕ ↦ {n})
    (fun _ _ h ↦ disjoint_singleton.mpr h) (fun _ ↦ measurableSet_singleton _)
  simpa only [iUnion_of_singleton,measure_univ] using h.symm

/-- Integrating against the word law is summing the conditional finite
uniform word means against the Poisson probabilities. -/
theorem integral_rankThreePoissonWordLaw (total : ℝ≥0) (F : RankThreeWord → ℝ)
    (hF : ∀ w, F w ∈ Icc (0:ℝ) 1) :
    (∫ w, F w ∂rankThreePoissonWordLaw total) =
      ∑' n : ℕ, (poissonMeasure total).real {n} *
        ((∑ w : Fin n → Fin 3, F ⟨n,w⟩)/(3:ℝ)^n) := by
  have hInt : Integrable F (rankThreePoissonWordLaw total) := (integrable_const (1:ℝ)).mono'
    (Measurable.of_discrete : Measurable F).aestronglyMeasurable
    (ae_of_all _ fun w ↦ by rw [Real.norm_of_nonneg (hF w).1]; exact (hF w).2)
  unfold rankThreePoissonWordLaw at hInt ⊢
  rw [integral_sum_measure hInt]
  apply tsum_congr
  intro n
  rw [integral_sum_dirac (fun _ ↦ ENNReal.div_ne_top (measure_ne_top _ _) (pow_ne_zero _ (by norm_num))),
    tsum_fintype]
  simp only [ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_ofNat,smul_eq_mul]
  rw [← Finset.mul_sum,mul_comm_div]
  rfl

/-- The backward Poissonized word operator integrates the actual
insertion of the chosen word. -/
theorem rankThreePoissonWordStep_eq_integral (total : ℝ≥0) (F : RankThreeIntegralArray → ℝ)
    (hF : ∀ x, F x ∈ Icc (0:ℝ) 1) (x : RankThreeIntegralArray) :
    rankThreePoissonWordStep total F x =
      ∫ w, F (rankThreeInsertWord x (List.ofFn w.2)) ∂rankThreePoissonWordLaw total := by
  rw [integral_rankThreePoissonWordLaw _ _ (fun _ ↦ hF _)]
  unfold rankThreePoissonWordStep
  simp_rw [rankThreeWordStep_iterate_eq_wordAverage]

/-- The number of occurrences of each label in a word. -/
@[expose] def rankThreeWordCounts (w : RankThreeWord) (i : Fin 3) : ℕ :=
  (univ.filter fun j : Fin w.1 ↦ w.2 j=i).card

private theorem rankThreeWord_product_pow (w : RankThreeWord) (z : Fin 3 → ℝ) :
    (∏ i, z i ^ rankThreeWordCounts w i) = ∏ j : Fin w.1, z (w.2 j) := by
  calc
    _ = ∏ i : Fin 3, ∏ _j ∈ univ.filter (fun j : Fin w.1 ↦ w.2 j=i), z i := by
      simp only [rankThreeWordCounts,Finset.prod_const]
    _ = _ := Finset.prod_fiberwise_of_maps_to' (t := univ) (fun j _ ↦ mem_univ (w.2 j)) z

private theorem poissonMeasure_integral_pow (r : ℝ≥0) (z : ℝ) :
    (∫ n : ℕ, z^n ∂poissonMeasure r) = exp ((r:ℝ)*(z-1)) := by
  rw [integral_poissonMeasure]
  have h : (∑' n : ℕ, ((r:ℝ)*z)^n/(n.factorial:ℝ)) = exp ((r:ℝ)*z) := by
    simpa only [← Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp ((r:ℝ)*z)).tsum_eq
  calc
    _ = exp (-(r:ℝ)) * ∑' n : ℕ, ((r:ℝ)*z)^n/(n.factorial:ℝ) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      rw [smul_eq_mul,mul_pow]
      ring
    _ = _ := by rw [h,← exp_add]; congr 1; ring

/-- The raw counts carried by a Poissonized uniform word are independent
Poisson variables, each of mean `total / 3`. -/
theorem map_rankThreeWordCounts_poissonWordLaw (total : ℝ≥0) :
    (rankThreePoissonWordLaw total).map rankThreeWordCounts =
      Measure.pi (fun _ : Fin 3 ↦ poissonMeasure (total/3)) := by
  rw [← Measure.map_id (μ := Measure.pi (fun _ : Fin 3 ↦ poissonMeasure (total/3)))]
  refine map_eq_of_jointCountGenerating_eq Measurable.of_discrete measurable_id ?_
  intro z hz
  have hUnit (w : RankThreeWord) : (∏ i, z i ^ rankThreeWordCounts w i) ∈ Icc (0:ℝ) 1 :=
    ⟨prod_nonneg fun i _ ↦ pow_nonneg (hz i).1.le _,
      prod_le_one₀ (fun i _ ↦ pow_nonneg (hz i).1.le _) (fun i _ ↦ pow_le_one₀ (hz i).1.le (hz i).2.le)⟩
  rw [integral_rankThreePoissonWordLaw _ _ hUnit]
  simp only [id_eq]
  rw [integral_fintype_prod_eq_prod (fun j (n : ℕ) ↦ z j^n)]
  have hWord (n : ℕ) : (∑ w : Fin n → Fin 3, ∏ i, z i ^ rankThreeWordCounts ⟨n,w⟩ i) =
      (∑ i, z i)^n := by
    simp_rw [rankThreeWord_product_pow]
    exact (Fintype.prod_sum (fun _ : Fin n ↦ z)).symm.trans (by simp)
  simp_rw [hWord,← div_pow,poissonMeasure_integral_pow]
  let q := (∑ i, z i)/3
  change (∑' n : ℕ, (poissonMeasure total).real {n}*q^n) = _
  have hSum : (∑' n : ℕ, (poissonMeasure total).real {n}*q^n) =
      ∫ n : ℕ, q^n ∂poissonMeasure total := by
    simp_rw [poissonMeasure_real_singleton]
    rw [integral_poissonMeasure]
    rfl
  rw [hSum,poissonMeasure_integral_pow,← exp_sum]
  congr 1
  simp only [q,NNReal.coe_div,NNReal.coe_ofNat,mul_sub,mul_one,sum_sub_distrib,← mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end HalfSpaceKPZ.Polymer

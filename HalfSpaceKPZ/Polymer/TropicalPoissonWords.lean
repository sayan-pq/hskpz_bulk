module

public import HalfSpaceKPZ.Polymer.FiniteCountGeneratingLaw
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Poisson thinning for the words on finite alphabets -/

noncomputable section
public section

open Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped Classical NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- A finite word together with its length. -/
structure TropicalWord (d : ℕ) where
  length : ℕ
  letters : Fin length → Fin (d+1)

instance (d : ℕ) : MeasurableSpace (TropicalWord d) := ⊤
instance (d : ℕ) : DiscreteMeasurableSpace (TropicalWord d) := ⟨fun _ ↦ trivial⟩

instance (d : ℕ) : Countable (TropicalWord d) := by
  let f (w : TropicalWord d) : Σ n : ℕ, Fin n → Fin (d+1) := ⟨w.length,w.letters⟩
  refine Function.Injective.countable (f := f) ?_
  rintro ⟨m,u⟩ ⟨n,v⟩ h
  obtain ⟨h₀,h₁⟩ := Sigma.mk.inj h
  change m=n at h₀
  subst n
  cases h₁
  rfl

/-- Choose the length from a Poisson law and then choose each letter
independently and uniformly. -/
@[expose] def tropicalPoissonWordLaw (d : ℕ) (total : ℝ≥0) : Measure (TropicalWord d) :=
  Measure.sum (fun n : ℕ ↦ Measure.sum (fun w : Fin n → Fin (d+1) ↦
    ((poissonMeasure total) {n} / ((d+1:ℕ):ℝ≥0∞)^n) • Measure.dirac ⟨n,w⟩))

instance (d : ℕ) (total : ℝ≥0) : IsProbabilityMeasure (tropicalPoissonWordLaw d total) := by
  constructor
  rw [tropicalPoissonWordLaw,Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.sum_apply _ MeasurableSet.univ,smul_apply,Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul,mul_one,tsum_fintype,Finset.sum_const,Fintype.card_fun,Fintype.card_fin,Finset.card_univ,
    nsmul_eq_mul,Nat.cast_pow]
  have hPow (n : ℕ) : ((d+1:ℕ):ℝ≥0∞)^n*((poissonMeasure total) {n}/((d+1:ℕ):ℝ≥0∞)^n) = (poissonMeasure total) {n} := by
    rw [mul_comm,ENNReal.div_mul_cancel (pow_ne_zero _ (by norm_num)) (ENNReal.pow_ne_top (by norm_num))]
  simp_rw [hPow]
  have h := measure_iUnion (μ := poissonMeasure total) (f := fun n : ℕ ↦ {n})
    (fun _ _ h ↦ disjoint_singleton.mpr h) (fun _ ↦ measurableSet_singleton _)
  simpa only [iUnion_of_singleton,measure_univ] using h.symm

/-- Integrating against the word law is summing the conditional finite
uniform word means against the Poisson probabilities. -/
theorem integral_tropicalPoissonWordLaw {d : ℕ} (total : ℝ≥0) (F : TropicalWord d → ℝ)
    (hF : ∀ w, F w ∈ Icc (0:ℝ) 1) :
    (∫ w, F w ∂tropicalPoissonWordLaw d total) =
      ∑' n : ℕ, (poissonMeasure total).real {n} *
        ((∑ w : Fin n → Fin (d+1), F ⟨n,w⟩)/((d+1:ℕ):ℝ)^n) := by
  have hInt : Integrable F (tropicalPoissonWordLaw d total) := (integrable_const (1:ℝ)).mono'
    (Measurable.of_discrete : Measurable F).aestronglyMeasurable
    (ae_of_all _ fun w ↦ by rw [Real.norm_of_nonneg (hF w).1]; exact (hF w).2)
  unfold tropicalPoissonWordLaw at hInt ⊢
  rw [integral_sum_measure hInt]
  apply tsum_congr
  intro n
  rw [integral_sum_dirac (fun _ ↦ ENNReal.div_ne_top (measure_ne_top _ _) (pow_ne_zero _ (by norm_num))),
    tsum_fintype]
  simp only [ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_natCast,smul_eq_mul]
  rw [← Finset.mul_sum,mul_comm_div]
  rfl

/-- The number of occurrences of each label in a word. -/
@[expose] def tropicalWordCounts {d : ℕ} (w : TropicalWord d) (i : Fin (d+1)) : ℕ :=
  (univ.filter fun j : Fin w.1 ↦ w.2 j=i).card

private theorem tropicalWord_product_pow {d : ℕ} (w : TropicalWord d) (z : Fin (d+1) → ℝ) :
    (∏ i, z i ^ tropicalWordCounts w i) = ∏ j : Fin w.1, z (w.2 j) := by
  calc
    _ = ∏ i : Fin (d+1), ∏ _j ∈ univ.filter (fun j : Fin w.1 ↦ w.2 j=i), z i := by
      simp only [tropicalWordCounts,Finset.prod_const]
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
Poisson variables, each of mean `total / (d + 1)`. -/
theorem map_tropicalWordCounts_poissonWordLaw (d : ℕ) (total : ℝ≥0) :
    (tropicalPoissonWordLaw d total).map tropicalWordCounts =
      Measure.pi (fun _ : Fin (d+1) ↦ poissonMeasure (total/((d+1:ℕ):ℝ≥0))) := by
  rw [← Measure.map_id (μ := Measure.pi (fun _ : Fin (d+1) ↦ poissonMeasure (total/((d+1:ℕ):ℝ≥0))))]
  refine map_eq_of_jointCountGenerating_eq Measurable.of_discrete measurable_id ?_
  intro z hz
  have hUnit (w : TropicalWord d) : (∏ i, z i ^ tropicalWordCounts w i) ∈ Icc (0:ℝ) 1 :=
    ⟨prod_nonneg fun i _ ↦ pow_nonneg (hz i).1.le _,
      prod_le_one₀ (fun i _ ↦ pow_nonneg (hz i).1.le _) (fun i _ ↦ pow_le_one₀ (hz i).1.le (hz i).2.le)⟩
  rw [integral_tropicalPoissonWordLaw _ _ hUnit]
  simp only [id_eq]
  rw [integral_fintype_prod_eq_prod (fun j (n : ℕ) ↦ z j^n)]
  have hWord (n : ℕ) : (∑ w : Fin n → Fin (d+1), ∏ i, z i ^ tropicalWordCounts ⟨n,w⟩ i) =
      (∑ i, z i)^n := by
    simp_rw [tropicalWord_product_pow]
    exact (Fintype.prod_sum (fun _ : Fin n ↦ z)).symm.trans (by simp)
  simp_rw [hWord,← div_pow,poissonMeasure_integral_pow]
  let q := (∑ i, z i)/((d+1:ℕ):ℝ)
  change (∑' n : ℕ, (poissonMeasure total).real {n}*q^n) = _
  have hSum : (∑' n : ℕ, (poissonMeasure total).real {n}*q^n) =
      ∫ n : ℕ, q^n ∂poissonMeasure total := by
    simp_rw [poissonMeasure_real_singleton]
    rw [integral_poissonMeasure]
    rfl
  rw [hSum,poissonMeasure_integral_pow,← exp_sum]
  congr 1
  simp only [q,NNReal.coe_div,NNReal.coe_natCast,mul_sub,mul_one,sum_sub_distrib,← mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hD : ((d+1:ℕ):ℝ) ≠ 0 := by positivity
  field_simp

end HalfSpaceKPZ.Polymer

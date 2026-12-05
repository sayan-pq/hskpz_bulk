module

public import HalfSpaceKPZ.Polymer.TropicalRankThreeDoob
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! # Finite-grid disintegration of the Poissonized rank-three word insertion -/

noncomputable section
public section

open Finset Function MeasureTheory ProbabilityTheory Set
open scoped Classical NNReal

namespace HalfSpaceKPZ.Polymer

/-- Insertion of a finite word, reading its letters from the left. -/
@[expose] def rankThreeInsertWord (x : RankThreeIntegralArray) : List (Fin 3) → RankThreeIntegralArray
  | [] => x
  | i::w => rankThreeInsertWord (x.insert i).1 w

/-- The iterated letter operator is uniform expectation over all words
of the stated length. -/
theorem rankThreeWordStep_iterate_eq_wordAverage (n : ℕ) (F : RankThreeIntegralArray → ℝ)
    (x : RankThreeIntegralArray) : rankThreeWordStep^[n] F x =
      (∑ w : Fin n → Fin 3, F (rankThreeInsertWord x (List.ofFn w)))/(3:ℝ)^n := by
  induction n generalizing x with
  | zero =>
    let _ : Unique (Fin 0 → Fin 3) := ⟨⟨fun i ↦ Fin.elim0 i⟩,fun _ ↦ funext fun i ↦ Fin.elim0 i⟩
    rw [iterate_zero_apply,Fintype.sum_unique,List.ofFn_zero,rankThreeInsertWord,pow_zero,div_one]
  | succ n ih =>
    rw [iterate_succ_apply',rankThreeWordStep,← (Fin.consEquiv (fun _ : Fin (n+1) ↦ Fin 3)).sum_comp,
      Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,rankThreeInsertWord,ih]
    rw [← Finset.sum_div,div_div,pow_succ]

/-- Independent Poisson number of uniformly chosen letters. `total` is
the total mean count, including all three labels. -/
@[expose] def rankThreePoissonWordStep (total : ℝ≥0) (F : RankThreeIntegralArray → ℝ)
    (x : RankThreeIntegralArray) : ℝ :=
  ∑' n : ℕ, (poissonMeasure total).real {n} * rankThreeWordStep^[n] F x

private theorem rankThreeWordStep_unit {F : RankThreeIntegralArray → ℝ}
    (hF : ∀ x, F x ∈ Icc (0:ℝ) 1) (x : RankThreeIntegralArray) :
    rankThreeWordStep F x ∈ Icc (0:ℝ) 1 := by
  unfold rankThreeWordStep
  refine ⟨div_nonneg (sum_nonneg fun i _ ↦ (hF _).1) (by norm_num),?_⟩
  apply (div_le_iff₀ (by norm_num : 0<(3:ℝ))).mpr
  have h := sum_le_sum (s := (univ : Finset (Fin 3))) fun i _ ↦ (hF (x.insert i).1).2
  simpa using h

private theorem rankThreeWordStep_iterate_unit {F : RankThreeIntegralArray → ℝ}
    (hF : ∀ x, F x ∈ Icc (0:ℝ) 1) (n : ℕ) (x : RankThreeIntegralArray) :
    rankThreeWordStep^[n] F x ∈ Icc (0:ℝ) 1 := by
  induction n generalizing x with
  | zero => exact hF x
  | succ n ih => simpa only [iterate_succ_apply'] using rankThreeWordStep_unit ih x

private theorem poissonSingleton_summable (total : ℝ≥0) :
    Summable (fun n : ℕ ↦ (poissonMeasure total).real {n}) :=
  summable_measure_toReal (fun _ ↦ measurableSet_singleton _) (fun _ _ h ↦ disjoint_singleton.mpr h)

private theorem poissonSingleton_tsum (total : ℝ≥0) :
    (∑' n : ℕ, (poissonMeasure total).real {n}) = 1 := by
  have h := measure_iUnion (μ := poissonMeasure total) (f := fun n : ℕ ↦ {n})
    (fun _ _ h ↦ disjoint_singleton.mpr h) (fun _ ↦ measurableSet_singleton _)
  rw [iUnion_of_singleton,measure_univ] at h
  simp only [measureReal_def,← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _),← h,ENNReal.toReal_one]

private theorem poissonWordSummable (total : ℝ≥0) {F : RankThreeIntegralArray → ℝ}
    (hF : ∀ x, F x ∈ Icc (0:ℝ) 1) (x : RankThreeIntegralArray) :
    Summable (fun n : ℕ ↦ (poissonMeasure total).real {n} * rankThreeWordStep^[n] F x) :=
  (poissonSingleton_summable total).of_nonneg_of_le
    (fun n ↦ mul_nonneg measureReal_nonneg (rankThreeWordStep_iterate_unit hF n x).1)
    (fun n ↦ mul_le_of_le_one_right measureReal_nonneg (rankThreeWordStep_iterate_unit hF n x).2)

private theorem rankThreePoissonWordStep_unit (total : ℝ≥0) {F : RankThreeIntegralArray → ℝ}
    (hF : ∀ x, F x ∈ Icc (0:ℝ) 1) (x : RankThreeIntegralArray) :
    rankThreePoissonWordStep total F x ∈ Icc (0:ℝ) 1 := by
  refine ⟨tsum_nonneg (fun n ↦ mul_nonneg measureReal_nonneg (rankThreeWordStep_iterate_unit hF n x).1),?_⟩
  rw [← poissonSingleton_tsum total]
  exact (poissonWordSummable total hF x).tsum_le_tsum
    (fun n ↦ mul_le_of_le_one_right measureReal_nonneg (rankThreeWordStep_iterate_unit hF n x).2)
    (poissonSingleton_summable total)

/-- Mixing over the number of letters preserves the full hidden-fiber
intertwining, with the exact Poissonized Dyson backward operator. -/
theorem rankThreeFiberMean_poissonWordStep (total : ℝ≥0) (a : OYParticleConfiguration 3)
    (F : RankThreeIntegralArray → ℝ) (hF : ∀ x, F x ∈ Icc (0:ℝ) 1) :
    rankThreeFiberMean a (rankThreePoissonWordStep total F) =
      oyPoissonizedDyson total (fun b ↦ rankThreeFiberMean b F) a := by
  unfold rankThreeFiberMean rankThreePoissonWordStep oyPoissonizedDyson
  rw [← Summable.tsum_finsetSum (fun x _ ↦ poissonWordSummable total hF x),← tsum_div_const]
  apply tsum_congr
  intro n
  rw [← Finset.mul_sum,mul_div_assoc]
  exact congrArg ((poissonMeasure total).real {n} * ·) (rankThreeFiberMean_wordStep_iterate n a F)

/-- Keep the terminal test only when the specified upper configuration
is observed. -/
@[expose] def rankThreeObserve (b : OYParticleConfiguration 3)
    (F : RankThreeIntegralArray → ℝ) (x : RankThreeIntegralArray) : ℝ :=
  if rankThreeUpperParticleLevels x=b.level then F x else 0

/-- Observing the upper row multiplies the hidden fiber average by the
Dirac test on the observed configuration. -/
theorem rankThreeFiberMean_observe (a b : OYParticleConfiguration 3) (F : RankThreeIntegralArray → ℝ) :
    rankThreeFiberMean a (rankThreeObserve b F) =
      oyDysonDirac b a * rankThreeFiberMean a F := by
  have h (x : RankThreeIntegralArray) (hx : x ∈ rankThreeParticleFiber a) :
      rankThreeObserve b F x = oyDysonDirac b a*F x := by
    rw [rankThreeObserve, rankThreeUpperParticleLevels_eq_of_mem_fiber a hx,oyDysonDirac_apply]
    by_cases he : a=b
    · subst b; simp
    · have hne : a.level ≠ b.level := fun hl ↦ he (OYParticleConfiguration.ext hl)
      simp [he,hne]
  unfold rankThreeFiberMean
  rw [sum_congr rfl h,← Finset.mul_sum,mul_div_assoc]

private theorem rankThreeObserve_unit (b : OYParticleConfiguration 3) {F : RankThreeIntegralArray → ℝ}
    (hF : ∀ x, F x ∈ Icc (0:ℝ) 1) (x : RankThreeIntegralArray) :
    rankThreeObserve b F x ∈ Icc (0:ℝ) 1 := by
  unfold rankThreeObserve
  split
  · exact hF x
  · exact ⟨le_rfl,zero_le_one⟩

/-- Test the final array after one Poissonized duration while recording
the final upper row. This gives the determinant transition times the
uniform conditional fiber. -/
theorem rankThreeFiberMean_poissonWordStep_observe (rate d : ℝ≥0)
    (a b : OYParticleConfiguration 3) (F : RankThreeIntegralArray → ℝ)
    (hF : ∀ x, F x ∈ Icc (0:ℝ) 1) :
    rankThreeFiberMean a (rankThreePoissonWordStep (3*rate*d) (rankThreeObserve b F)) =
      oyPoissonDysonTransition rate d a b * rankThreeFiberMean b F := by
  rw [rankThreeFiberMean_poissonWordStep _ _ _ (rankThreeObserve_unit b hF)]
  have hTest (v : OYParticleConfiguration 3) :
      rankThreeFiberMean v (rankThreeObserve b F) = rankThreeFiberMean b F * oyDysonDirac b v := by
    rw [rankThreeFiberMean_observe,oyDysonDirac_apply]
    split <;> simp [*]
  simp_rw [hTest]
  have hTransition : oyPoissonDysonTransition rate (d:ℝ) a b =
      oyPoissonizedDyson (3*rate*d) (oyDysonDirac b) a := by
    simpa only [Real.toNNReal_coe,Nat.cast_ofNat] using
      (oyPoissonDysonTransition_eq_poissonized (m := 3) (by decide) rate (d := (d:ℝ)) d.2 a b)
  rw [hTransition]
  unfold oyPoissonizedDyson
  simp only [oyDysonStep_iterate_const_mul]
  simp_rw [mul_left_comm ((poissonMeasure (3*rate*d)).real {_}) (rankThreeFiberMean b F)]
  rw [tsum_mul_left,mul_comm]

/-- Backward test on successive observed upper rows, with their positive
or zero durations and a terminal test on the full hidden array. -/
@[expose] def rankThreePoissonGridTest (rate : ℝ≥0) :
    List (ℝ≥0 × OYParticleConfiguration 3) → (RankThreeIntegralArray → ℝ) → RankThreeIntegralArray → ℝ
  | [],F => F
  | (d,b)::grid,F => rankThreePoissonWordStep (3*rate*d)
      (rankThreeObserve b (rankThreePoissonGridTest rate grid F))

/-- Product of the exact Doob endpoint masses at the observed grid. -/
@[expose] def rankThreePoissonGridMass (rate : ℝ≥0) :
    List (ℝ≥0 × OYParticleConfiguration 3) → OYParticleConfiguration 3 → ℝ
  | [],_ => 1
  | (d,b)::grid,a => oyPoissonDysonTransition rate d a b * rankThreePoissonGridMass rate grid b

/-- The final observed configuration, defaulting to the initial one
when the observation grid is empty. -/
@[expose] def rankThreePoissonGridTerminal :
    List (ℝ≥0 × OYParticleConfiguration 3) → OYParticleConfiguration 3 → OYParticleConfiguration 3
  | [],a => a
  | (_,b)::grid,_ => rankThreePoissonGridTerminal grid b

private theorem rankThreePoissonGridTest_unit (rate : ℝ≥0) (grid : List (ℝ≥0 × OYParticleConfiguration 3))
    {F : RankThreeIntegralArray → ℝ} (hF : ∀ x, F x ∈ Icc (0:ℝ) 1) (x : RankThreeIntegralArray) :
    rankThreePoissonGridTest rate grid F x ∈ Icc (0:ℝ) 1 := by
  induction grid generalizing x with
  | nil => exact hF x
  | cons p grid ih =>
    obtain ⟨d,b⟩ := p
    exact rankThreePoissonWordStep_unit _ (rankThreeObserve_unit b ih) x

/-- Joint finite-grid law of the visible row and final full array. In
particular, at every grid prefix the hidden conditional law is the
uniform fiber of its last row, on each event of positive probability. -/
theorem rankThreeFiberMean_poissonGridTest (rate : ℝ≥0) (grid : List (ℝ≥0 × OYParticleConfiguration 3))
    (a : OYParticleConfiguration 3) (F : RankThreeIntegralArray → ℝ) (hF : ∀ x, F x ∈ Icc (0:ℝ) 1) :
    rankThreeFiberMean a (rankThreePoissonGridTest rate grid F) =
      rankThreePoissonGridMass rate grid a * rankThreeFiberMean (rankThreePoissonGridTerminal grid a) F := by
  induction grid generalizing a with
  | nil => simp [rankThreePoissonGridTest,rankThreePoissonGridMass,rankThreePoissonGridTerminal]
  | cons p grid ih =>
    obtain ⟨d,b⟩ := p
    rw [rankThreePoissonGridTest,rankThreeFiberMean_poissonWordStep_observe rate d a b _
      (rankThreePoissonGridTest_unit rate grid hF),ih b,rankThreePoissonGridMass,rankThreePoissonGridTerminal]
    ring

end HalfSpaceKPZ.Polymer

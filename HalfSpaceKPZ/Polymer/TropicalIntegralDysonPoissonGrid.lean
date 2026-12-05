module

public import HalfSpaceKPZ.Polymer.TropicalIntegralDysonWord
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! # The exact Poisson grid filter at arbitrary tropical width -/

noncomputable section
public section

open Finset Function MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer.IntegralTropicalTriangle

/-- Insert the letters of a finite word in chronological order. -/
@[expose] def insertWord {m : ℕ} (x : IntegralTropicalTriangle m) :
    List (Fin m) → IntegralTropicalTriangle m
  | [] => x
  | i::w => insertWord (x.insert i).1 w

theorem wordStep_iterate_eq_wordAverage {m : ℕ} (n : ℕ) (F : IntegralTropicalTriangle m → ℝ)
    (x : IntegralTropicalTriangle m) : wordStep^[n] F x =
      (∑ w : Fin n → Fin m, F (x.insertWord (List.ofFn w)))/(m:ℝ)^n := by
  induction n generalizing x with
  | zero =>
    let _ : Unique (Fin 0 → Fin m) := ⟨⟨fun i ↦ Fin.elim0 i⟩,fun _ ↦ funext fun i ↦ Fin.elim0 i⟩
    rw [iterate_zero_apply,Fintype.sum_unique,List.ofFn_zero,insertWord,pow_zero,div_one]
  | succ n ih =>
    rw [iterate_succ_apply',wordStep,← (Fin.consEquiv (fun _ : Fin (n+1) ↦ Fin m)).sum_comp,
      Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,insertWord,ih]
    rw [← Finset.sum_div,div_div,pow_succ]

/-- A Poisson number of independent uniform input letters. -/
@[expose] def poissonWordStep {m : ℕ} (total : ℝ≥0) (F : IntegralTropicalTriangle m → ℝ)
    (x : IntegralTropicalTriangle m) : ℝ :=
  ∑' n : ℕ, (poissonMeasure total).real {n} * wordStep^[n] F x

private theorem wordStep_unit {m : ℕ} (hm : 0 < m) {F : IntegralTropicalTriangle m → ℝ}
    (hF : ∀ x, F x ∈ Icc (0:ℝ) 1) (x : IntegralTropicalTriangle m) :
    wordStep F x ∈ Icc (0:ℝ) 1 := by
  unfold wordStep
  refine ⟨div_nonneg (sum_nonneg fun i _ ↦ (hF _).1) (Nat.cast_nonneg _),?_⟩
  apply (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr
  simpa using sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ ↦ (hF (x.insert i).1).2)

private theorem wordStep_iterate_unit {m : ℕ} (hm : 0 < m) {F : IntegralTropicalTriangle m → ℝ}
    (hF : ∀ x, F x ∈ Icc (0:ℝ) 1) (n : ℕ) (x : IntegralTropicalTriangle m) :
    wordStep^[n] F x ∈ Icc (0:ℝ) 1 := by
  induction n generalizing x with
  | zero => exact hF x
  | succ n ih => simpa only [iterate_succ_apply'] using wordStep_unit hm ih x

private theorem poissonCount_summable (total : ℝ≥0) :
    Summable (fun n : ℕ ↦ (poissonMeasure total).real {n}) :=
  summable_measure_toReal (fun _ ↦ measurableSet_singleton _) (fun _ _ h ↦ disjoint_singleton.mpr h)

private theorem poissonCount_tsum (total : ℝ≥0) :
    (∑' n : ℕ, (poissonMeasure total).real {n}) = 1 := by
  have h := measure_iUnion (μ := poissonMeasure total) (f := fun n : ℕ ↦ {n})
    (fun _ _ h ↦ disjoint_singleton.mpr h) (fun _ ↦ measurableSet_singleton _)
  rw [iUnion_of_singleton,measure_univ] at h
  simp only [measureReal_def,← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _),← h,ENNReal.toReal_one]

private theorem poissonWordSummable {m : ℕ} (hm : 0 < m) (total : ℝ≥0)
    {F : IntegralTropicalTriangle m → ℝ}
    (hF : ∀ x, F x ∈ Icc (0:ℝ) 1) (x : IntegralTropicalTriangle m) :
    Summable (fun n : ℕ ↦ (poissonMeasure total).real {n} * wordStep^[n] F x) :=
  (poissonCount_summable total).of_nonneg_of_le
    (fun n ↦ mul_nonneg measureReal_nonneg (wordStep_iterate_unit hm hF n x).1)
    (fun n ↦ mul_le_of_le_one_right measureReal_nonneg (wordStep_iterate_unit hm hF n x).2)

theorem poissonWordStep_unit {m : ℕ} (hm : 0 < m) (total : ℝ≥0)
    {F : IntegralTropicalTriangle m → ℝ}
    (hF : ∀ x, F x ∈ Icc (0:ℝ) 1) (x : IntegralTropicalTriangle m) :
    poissonWordStep total F x ∈ Icc (0:ℝ) 1 := by
  refine ⟨tsum_nonneg (fun n ↦ mul_nonneg measureReal_nonneg (wordStep_iterate_unit hm hF n x).1),?_⟩
  rw [← poissonCount_tsum total]
  exact (poissonWordSummable hm total hF x).tsum_le_tsum
    (fun n ↦ mul_le_of_le_one_right measureReal_nonneg (wordStep_iterate_unit hm hF n x).2)
    (poissonCount_summable total)

/-- The uniform-fiber intertwining commutes with Poissonization. -/
theorem dysonFiberMean_poissonWordStep {n : ℕ} (total : ℝ≥0) (a : OYParticleConfiguration (n+1))
    (F : IntegralTropicalTriangle (n+1) → ℝ) (hF : ∀ x, F x ∈ Icc (0:ℝ) 1) :
    dysonFiberMean a (poissonWordStep total F) =
      oyPoissonizedDyson total (fun b ↦ dysonFiberMean b F) a := by
  unfold dysonFiberMean poissonWordStep oyPoissonizedDyson
  rw [← Summable.tsum_finsetSum (fun x _ ↦ poissonWordSummable (Nat.succ_pos n) total hF x),← tsum_div_const]
  apply tsum_congr
  intro k
  rw [← Finset.mul_sum,mul_div_assoc]
  exact congrArg ((poissonMeasure total).real {k} * ·) (dysonFiberMean_wordStep_iterate k a F)

/-- Retain the test only at the specified visible configuration. -/
@[expose] def observe {m : ℕ} (b : OYParticleConfiguration m)
    (F : IntegralTropicalTriangle m → ℝ) (x : IntegralTropicalTriangle m) : ℝ :=
  if dysonUpperLevels x=b.level then F x else 0

theorem dysonFiberMean_observe {m : ℕ} (a b : OYParticleConfiguration m)
    (F : IntegralTropicalTriangle m → ℝ) :
    dysonFiberMean a (observe b F) = oyDysonDirac b a*dysonFiberMean a F := by
  classical
  have h (x : IntegralTropicalTriangle m) (hx : x ∈ dysonFiber a) :
      observe b F x = oyDysonDirac b a*F x := by
    rw [observe,dysonUpperLevels_eq_of_mem_dysonFiber a hx,oyDysonDirac_apply]
    by_cases he : a=b
    · subst b
      simp
    · have hne : a.level ≠ b.level := fun hl ↦ he (OYParticleConfiguration.ext hl)
      simp [he,hne]
  unfold dysonFiberMean
  rw [sum_congr rfl h,← Finset.mul_sum,mul_div_assoc]

theorem observe_unit {m : ℕ} (b : OYParticleConfiguration m) {F : IntegralTropicalTriangle m → ℝ}
    (hF : ∀ x, F x ∈ Icc (0:ℝ) 1) (x : IntegralTropicalTriangle m) :
    observe b F x ∈ Icc (0:ℝ) 1 := by
  unfold observe
  split
  · exact hF x
  · exact ⟨le_rfl,zero_le_one⟩

/-- Record one visible observation after the stated independent Poisson block. -/
theorem dysonFiberMean_poissonWordStep_observe {n : ℕ} (rate d : ℝ≥0)
    (a b : OYParticleConfiguration (n+1)) (F : IntegralTropicalTriangle (n+1) → ℝ)
    (hF : ∀ x, F x ∈ Icc (0:ℝ) 1) :
    dysonFiberMean a (poissonWordStep ((n+1:ℕ)*rate*d) (observe b F)) =
      oyPoissonDysonTransition rate d a b * dysonFiberMean b F := by
  rw [dysonFiberMean_poissonWordStep _ _ _ (observe_unit b hF)]
  have hTest (v : OYParticleConfiguration (n+1)) :
      dysonFiberMean v (observe b F) = dysonFiberMean b F * oyDysonDirac b v := by
    rw [dysonFiberMean_observe,oyDysonDirac_apply]
    split <;> simp [*]
  simp_rw [hTest]
  have hTransition : oyPoissonDysonTransition rate (d:ℝ) a b =
      oyPoissonizedDyson ((n+1:ℕ)*rate*d) (oyDysonDirac b) a := by
    simpa only [Real.toNNReal_coe] using
      (oyPoissonDysonTransition_eq_poissonized (m := n+1) (Nat.succ_pos n) rate (d := (d:ℝ)) d.2 a b)
  rw [hTransition]
  unfold oyPoissonizedDyson
  simp only [oyDysonStep_iterate_const_mul]
  simp_rw [mul_left_comm ((poissonMeasure ((n+1:ℕ)*rate*d)).real {_}) (dysonFiberMean b F)]
  rw [tsum_mul_left,mul_comm]

/-- Backward evaluation on observed visible rows with a final array test. -/
@[expose] def poissonGridTest {m : ℕ} (rate : ℝ≥0) :
    List (ℝ≥0 × OYParticleConfiguration m) → (IntegralTropicalTriangle m → ℝ) → IntegralTropicalTriangle m → ℝ
  | [],F => F
  | (d,b)::grid,F => poissonWordStep ((m:ℝ≥0)*rate*d) (observe b (poissonGridTest rate grid F))

/-- The exact product of Dyson masses along a visible observation grid. -/
@[expose] def poissonGridMass {m : ℕ} (rate : ℝ≥0) :
    List (ℝ≥0 × OYParticleConfiguration m) → OYParticleConfiguration m → ℝ
  | [],_ => 1
  | (d,b)::grid,a => oyPoissonDysonTransition rate d a b * poissonGridMass rate grid b

/-- The most recently observed row, including the supplied start. -/
@[expose] def poissonGridTerminal {m : ℕ} :
    List (ℝ≥0 × OYParticleConfiguration m) → OYParticleConfiguration m → OYParticleConfiguration m
  | [],a => a
  | (_,b)::grid,_ => poissonGridTerminal grid b

theorem poissonGridTest_unit {m : ℕ} (hm : 0 < m) (rate : ℝ≥0)
    (grid : List (ℝ≥0 × OYParticleConfiguration m))
    {F : IntegralTropicalTriangle m → ℝ} (hF : ∀ x, F x ∈ Icc (0:ℝ) 1)
    (x : IntegralTropicalTriangle m) : poissonGridTest rate grid F x ∈ Icc (0:ℝ) 1 := by
  induction grid generalizing x with
  | nil => exact hF x
  | cons p grid ih =>
    obtain ⟨d,b⟩ := p
    exact poissonWordStep_unit hm _ (observe_unit b ih) x

/-- The conditional full hidden array after any finite observed grid is
uniform within the last interlacing fiber. -/
theorem dysonFiberMean_poissonGridTest {n : ℕ} (rate : ℝ≥0)
    (grid : List (ℝ≥0 × OYParticleConfiguration (n+1))) (a : OYParticleConfiguration (n+1))
    (F : IntegralTropicalTriangle (n+1) → ℝ) (hF : ∀ x, F x ∈ Icc (0:ℝ) 1) :
    dysonFiberMean a (poissonGridTest rate grid F) =
      poissonGridMass rate grid a * dysonFiberMean (poissonGridTerminal grid a) F := by
  induction grid generalizing a with
  | nil => simp [poissonGridTest,poissonGridMass,poissonGridTerminal]
  | cons p grid ih =>
    obtain ⟨d,b⟩ := p
    rw [poissonGridTest,dysonFiberMean_poissonWordStep_observe rate d a b _
      (poissonGridTest_unit (Nat.succ_pos n) rate grid hF),ih b,poissonGridMass,poissonGridTerminal]
    ring

end HalfSpaceKPZ.Polymer.IntegralTropicalTriangle

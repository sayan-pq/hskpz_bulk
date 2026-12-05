module

public import HalfSpaceKPZ.Polymer.OConnellYorDysonPoissonization

/-! # Finite-marginal occupation bounds for the killed Poisson Doob chain -/

noncomputable section

public section

open Finset Function MeasureTheory ProbabilityTheory Real
open scoped Classical NNReal

namespace HalfSpaceKPZ.Polymer

private theorem summable_poisson_real_singleton (total : ℝ≥0) :
    Summable fun n : ℕ ↦ (poissonMeasure total).real {n} :=
  summable_measure_toReal (fun _ ↦ measurableSet_singleton _) (fun _ _ h ↦ Set.disjoint_singleton.mpr h)

private theorem tsum_poisson_real_singleton (total : ℝ≥0) :
    (∑' n : ℕ, (poissonMeasure total).real {n}) = 1 := by
  have h := measure_iUnion (μ := poissonMeasure total) (f := fun n : ℕ ↦ {n})
    (fun _ _ h ↦ Set.disjoint_singleton.mpr h) (fun _ ↦ measurableSet_singleton _)
  rw [Set.iUnion_of_singleton, measure_univ] at h
  simp only [measureReal_def, ← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _),← h,ENNReal.toReal_one]

private theorem oyDysonStep_iterate_le_one {m : ℕ} (hm : 0 < m)
    {f : OYParticleConfiguration m → ℝ} (hf : f ≤ fun _ ↦ 1) (n : ℕ) :
    oyDysonStep^[n] f ≤ fun _ ↦ 1 := by
  simpa only [oyDysonStep_iterate_const hm] using oyDysonStep_monotone.iterate n hf

private theorem summable_oyPoissonizedDyson {m : ℕ} (hm : 0 < m) {f : OYParticleConfiguration m → ℝ}
    (hf₀ : 0 ≤ f) (hf₁ : f ≤ fun _ ↦ 1) (total : ℝ≥0) (a : OYParticleConfiguration m) :
    Summable fun n : ℕ ↦ (poissonMeasure total).real {n} * oyDysonStep^[n] f a := by
  apply (summable_poisson_real_singleton total).of_nonneg_of_le
  · exact fun n ↦ mul_nonneg measureReal_nonneg (oyDysonStep_iterate_nonneg hm hf₀ n a)
  · intro n
    exact mul_le_of_le_one_right measureReal_nonneg (oyDysonStep_iterate_le_one hm hf₁ n a)

/-- The unpinned Doob transition evaluated on a finite set of configurations
is bounded by the Poissonized jump expectation over all configurations. -/
theorem sum_oyPoissonDysonTransition_mul_le_poissonized {m : ℕ} (hm : 0 < m)
    (rate : ℝ≥0) {d : ℝ} (hd : 0 ≤ d) (a : OYParticleConfiguration m)
    (S : Finset (OYParticleConfiguration m)) {f : OYParticleConfiguration m → ℝ}
    (hf₀ : 0 ≤ f) (hf₁ : f ≤ fun _ ↦ 1) :
    (∑ b ∈ S, oyPoissonDysonTransition rate d a b * f b) ≤
      oyPoissonizedDyson ((m:ℝ≥0)*rate*d.toNNReal) f a := by
  let total := (m:ℝ≥0)*rate*d.toNNReal
  let F (b : OYParticleConfiguration m) := fun c ↦ f b * oyDysonDirac b c
  let fS := ∑ b ∈ S, F b
  have hF (b : OYParticleConfiguration m) : 0 ≤ F b := by
    intro c
    change 0 ≤ f b * oyDysonDirac b c
    rw [oyDysonDirac_apply]
    split
    · exact mul_nonneg (hf₀ _) zero_le_one
    · simp
  have hFU (b : OYParticleConfiguration m) : F b ≤ fun _ ↦ 1 := by
    intro c
    change f b * oyDysonDirac b c ≤ 1
    rw [oyDysonDirac_apply]
    split
    · simpa only [mul_one] using hf₁ b
    · simp
  have hfS (c : OYParticleConfiguration m) : fS c = if c ∈ S then f c else 0 := by
    simp only [fS,F,Finset.sum_apply,oyDysonDirac_apply,mul_ite,mul_one,mul_zero,sum_ite_eq]
  have hfS₀ : 0 ≤ fS := by
    intro c
    change 0 ≤ fS c
    rw [hfS]
    split
    · exact hf₀ c
    · rfl
  have hfSle : fS ≤ f := by
    intro c
    rw [hfS]
    split
    · rfl
    · exact hf₀ c
  have hProd (b : OYParticleConfiguration m) :
      oyPoissonDysonTransition rate d a b * f b = oyPoissonizedDyson total (F b) a := by
    rw [oyPoissonDysonTransition_eq_poissonized hm rate hd]
    unfold oyPoissonizedDyson
    change (∑' n : ℕ, _) * f b = ∑' n : ℕ, (poissonMeasure total).real {n} * oyDysonStep^[n] (F b) a
    rw [← tsum_mul_right]
    apply tsum_congr
    intro n
    simp only [F,oyDysonStep_iterate_const_mul]
    ring
  have hSum : (∑ b ∈ S, oyPoissonizedDyson total (F b) a) = oyPoissonizedDyson total fS a := by
    unfold oyPoissonizedDyson
    rw [← Summable.tsum_finsetSum (fun b _ ↦ summable_oyPoissonizedDyson hm (hF b) (hFU b) total a)]
    apply tsum_congr
    intro n
    simp only [fS,oyDysonStep_iterate_sum,Finset.sum_apply,mul_sum]
  simp_rw [hProd]
  rw [hSum]
  unfold oyPoissonizedDyson
  exact Summable.tsum_le_tsum
    (fun n ↦ mul_le_mul_of_nonneg_left (oyDysonStep_monotone.iterate n hfSle a) measureReal_nonneg)
    (summable_oyPoissonizedDyson hm hfS₀ (hfSle.trans hf₁) total a)
    (summable_oyPoissonizedDyson hm hf₀ hf₁ total a)

/-- Finite restrictions of the positive-time Doob transition have mass at
most one. -/
theorem sum_oyPoissonDysonTransition_le_one {m : ℕ} (hm : 0 < m)
    (rate : ℝ≥0) {d : ℝ} (hd : 0 ≤ d) (a : OYParticleConfiguration m)
    (S : Finset (OYParticleConfiguration m)) :
    (∑ b ∈ S, oyPoissonDysonTransition rate d a b) ≤ 1 := by
  have h := sum_oyPoissonDysonTransition_mul_le_poissonized hm rate hd a S
    (f := fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
  simpa only [mul_one,oyPoissonizedDyson,oyDysonStep_iterate_const hm,tsum_poisson_real_singleton] using h

/-- Uniform local occupation for the actual unpinned killed-Poisson Doob
transition, independently of the initial configuration and finite cutoff. -/
theorem exists_sum_oyPoissonDysonTransition_atLevel_le_inv_sqrt {m : ℕ} (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (rate : ℝ≥0), 0 < rate → ∀ {d : ℝ}, 0 < d →
      ∀ (a : OYParticleConfiguration m) (S : Finset (OYParticleConfiguration m))
        (i : Fin m) (y : ℕ),
        (∑ b ∈ S, oyPoissonDysonTransition rate d a b * oyDysonAtLevel i y b) ≤ C/√((rate:ℝ)*d) := by
  obtain ⟨C,hC,hLoc⟩ := exists_oyPoissonizedDyson_atLevel_le_inv_sqrt hm
  refine ⟨C,hC,?_⟩
  intro rate hRate d hd a S i y
  let total := (m:ℝ≥0)*rate*d.toNNReal
  have hm' : 0 < (m:ℝ≥0) := Nat.cast_pos.mpr hm
  have hTotal : 0 < total := mul_pos (mul_pos hm' hRate) (Real.toNNReal_pos.mpr hd)
  have hF : oyDysonAtLevel i y ≤ fun _ ↦ 1 := by
    intro b; unfold oyDysonAtLevel; split <;> norm_num
  have hd' : 0 < (rate:ℝ)*d := mul_pos hRate hd
  have hCompare : (rate:ℝ)*d ≤ total := by
    change (rate:ℝ)*d ≤ (((m:ℝ≥0)*rate*d.toNNReal):ℝ)
    simp only [NNReal.coe_natCast,Real.coe_toNNReal _ hd.le, mul_assoc]
    exact le_mul_of_one_le_left hd'.le (Nat.one_le_cast.mpr hm)
  exact (sum_oyPoissonDysonTransition_mul_le_poissonized hm rate hd.le a S
    (oyDysonAtLevel_nonneg i y) hF).trans ((hLoc total hTotal a i y).trans
      (div_le_div_of_nonneg_left hC.le (sqrt_pos.mpr hd') (sqrt_le_sqrt hCompare)))

end HalfSpaceKPZ.Polymer

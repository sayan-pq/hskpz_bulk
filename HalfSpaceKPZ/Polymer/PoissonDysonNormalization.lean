module

public import HalfSpaceKPZ.Polymer.OConnellYorDysonPoissonization

/-! # Exact total mass of the Poissonized Dyson endpoint transition -/

noncomputable section
public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

private theorem oyDysonSkeletonMass_mem_Icc {m : ℕ} (hm : 0<m) (n : ℕ)
    (a b : OYParticleConfiguration m) : oyDysonSkeletonMass n a b ∈ Icc (0:ℝ) 1 := by
  have h₀ : 0 ≤ oyDysonDirac b := fun q ↦ by rw [oyDysonDirac_apply]; split <;> norm_num
  have h₁ : oyDysonDirac b ≤ fun _ ↦ (1:ℝ) := fun q ↦ by rw [oyDysonDirac_apply]; split <;> norm_num
  refine ⟨oyDysonStep_iterate_nonneg hm h₀ n a,?_⟩
  have h := (oyDysonStep_monotone.iterate n h₁) a
  rwa [oyDysonStep_iterate_const hm] at h

/-- The fixed-number Dyson jump chain has total mass exactly one. -/
theorem tsum_ofReal_oyDysonSkeletonMass {m : ℕ} (hm : 0<m) (n : ℕ)
    (a : OYParticleConfiguration m) :
    (∑' b : OYParticleConfiguration m, ENNReal.ofReal (oyDysonSkeletonMass n a b))=1 := by
  induction n generalizing a with
  | zero =>
    rw [tsum_eq_single a]
    · simp
    · intro b hb
      simp [Ne.symm hb]
  | succ n ih =>
    let W (i : Fin m) (h : StrictMono (oySuccessorLevels a i)) : ℝ :=
      oyParticleVandermonde ⟨oySuccessorLevels a i,h⟩/((m:ℝ)*oyParticleVandermonde a)
    let F (i : Fin m) (b : OYParticleConfiguration m) : ℝ≥0∞ :=
      if h : StrictMono (oySuccessorLevels a i) then ENNReal.ofReal (W i h)*
        ENNReal.ofReal (oyDysonSkeletonMass n ⟨oySuccessorLevels a i,h⟩ b) else 0
    have hW (i : Fin m) (h : StrictMono (oySuccessorLevels a i)) : 0≤W i h :=
      div_nonneg (oyParticleVandermonde_pos _).le (mul_nonneg (Nat.cast_nonneg _) (oyParticleVandermonde_pos _).le)
    have hF (b : OYParticleConfiguration m) :
        ENNReal.ofReal (oyDysonSkeletonMass (n+1) a b)=∑ i : Fin m, F i b := by
      simp only [oyDysonSkeletonMass,iterate_succ_apply',oyDysonStep]
      rw [ENNReal.ofReal_sum_of_nonneg]
      · apply sum_congr rfl
        intro i _
        by_cases hi : StrictMono (oySuccessorLevels a i)
        · simp only [F,dite_eq_left hi,← ENNReal.ofReal_mul (hW i hi)]
          rfl
        · simp [F,hi]
      · intro i _
        split
        · rename_i hi
          exact mul_nonneg (hW i hi) (oyDysonSkeletonMass_mem_Icc hm n _ _).1
        · rfl
    simp_rw [hF]
    rw [Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
    have hSum (i : Fin m) : (∑' b, F i b) =
        ENNReal.ofReal (if h : StrictMono (oySuccessorLevels a i) then W i h else 0) := by
      by_cases hi : StrictMono (oySuccessorLevels a i)
      · simp only [F,dite_eq_left hi,ENNReal.tsum_mul_left,ih,mul_one]
      · simp [F,hi]
    simp_rw [hSum]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by split; exact hW i ‹_›; rfl)]
    have h : (∑ i : Fin m, if h : StrictMono (oySuccessorLevels a i) then W i h else 0) =
        oyDysonStep (fun _ ↦ 1) a := by
      unfold oyDysonStep
      apply sum_congr rfl
      intro i _
      split <;> simp [W, *]
    rw [h,oyDysonStep_const hm,ENNReal.ofReal_one]

/-- The exact Poisson Dyson transition is a probability mass function. -/
theorem tsum_ofReal_oyPoissonDysonTransition {m : ℕ} (hm : 0<m) (rate : ℝ≥0) {d : ℝ} (hd : 0≤d)
    (a : OYParticleConfiguration m) :
    (∑' b : OYParticleConfiguration m, ENNReal.ofReal (oyPoissonDysonTransition rate d a b))=1 := by
  let total := (m:ℝ≥0)*rate*d.toNNReal
  have hp : Summable fun n : ℕ ↦ (poissonMeasure total).real {n} :=
    summable_measure_toReal (fun _ ↦ measurableSet_singleton _) (fun _ _ h ↦ disjoint_singleton.mpr h)
  have hMix (b : OYParticleConfiguration m) :
      ENNReal.ofReal (oyPoissonDysonTransition rate d a b) = ∑' n : ℕ,
        (poissonMeasure total) {n} * ENNReal.ofReal (oyDysonSkeletonMass n a b) := by
    have hn (n : ℕ) : 0≤(poissonMeasure total).real {n} * oyDysonSkeletonMass n a b :=
      mul_nonneg measureReal_nonneg (oyDysonSkeletonMass_mem_Icc hm n a b).1
    have hSum := hp.of_nonneg_of_le hn (fun n ↦
      mul_le_of_le_one_right measureReal_nonneg (oyDysonSkeletonMass_mem_Icc hm n a b).2)
    rw [oyPoissonDysonTransition_eq_poissonized hm rate hd a b]
    change ENNReal.ofReal (∑' n, (poissonMeasure total).real {n} * oyDysonSkeletonMass n a b) = _
    rw [ENNReal.ofReal_tsum_of_nonneg hn hSum]
    apply tsum_congr
    intro n
    rw [ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal]
  simp_rw [hMix]
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left,tsum_ofReal_oyDysonSkeletonMass hm,mul_one]
  have h := measure_iUnion (μ := poissonMeasure total) (f := fun n : ℕ ↦ {n})
    (fun _ _ hn ↦ disjoint_singleton.mpr hn) (fun _ ↦ measurableSet_singleton _)
  simpa only [iUnion_of_singleton,measure_univ] using h.symm

end HalfSpaceKPZ.Polymer

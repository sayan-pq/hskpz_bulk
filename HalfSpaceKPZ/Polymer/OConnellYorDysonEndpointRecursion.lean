module

public import HalfSpaceKPZ.Polymer.OConnellYorDysonSkeleton

/-! # Terminal-jump recursion for the Vandermonde jump chain -/

noncomputable section

public section

open Finset Function
open scoped Classical

namespace HalfSpaceKPZ.Polymer

private theorem oySuccessorLevels_eq_iff_predecessor {m : ℕ}
    (a b : OYParticleConfiguration m) (i : Fin m) :
    oySuccessorLevels a i = b.level ↔ 0 < b.level i ∧ oyPredecessorLevels b i = a.level := by
  constructor
  · intro h
    have h₀ := congrFun h i
    simp only [oySuccessorLevels, Function.update_self] at h₀
    refine ⟨by omega,?_⟩
    funext j
    by_cases hj : j = i
    · subst j
      rw [oyPredecessorLevels, Function.update_self]
      omega
    · rw [oyPredecessorLevels,Function.update_of_ne hj]
      have hh := congrFun h j
      simpa [oySuccessorLevels,Function.update_of_ne hj] using hh.symm
  · rintro ⟨hpos,h⟩
    have h₀ := congrFun h i
    simp only [oyPredecessorLevels,Function.update_self] at h₀
    funext j
    by_cases hj : j = i
    · subst j
      rw [oySuccessorLevels,Function.update_self]
      omega
    · rw [oySuccessorLevels,Function.update_of_ne hj]
      have hh := congrFun h j
      simpa [oyPredecessorLevels,Function.update_of_ne hj] using hh.symm

theorem sum_level_oyDysonPredecessor_add_one {m : ℕ} (b : OYParticleConfiguration m) (i : Fin m)
    (hi : oyAllowedPredecessor b i) : (∑ j, (oyPredecessor b i hi).level j)+1 = ∑ j, b.level j := by
  have he : (∑ j ∈ univ.erase i, (oyPredecessor b i hi).level j) = ∑ j ∈ univ.erase i, b.level j := by
    exact sum_congr rfl fun j hj ↦ Function.update_of_ne (ne_of_mem_erase hj) _ _
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ _ (mem_univ i),he]
  change _ + oyPredecessorLevels b i i+1 = _
  rw [oyPredecessorLevels,Function.update_self]
  exact Nat.sub_add_cancel (Nat.succ_le_of_lt hi.1) ▸ (Nat.add_assoc _ _ _)

/-- The indicator of a particular ordered configuration. -/
@[expose] def oyDysonDirac {m : ℕ} (b a : OYParticleConfiguration m) : ℝ := by
  classical
  exact if a=b then 1 else 0

@[simp] theorem oyDysonDirac_apply {m : ℕ} (b a : OYParticleConfiguration m) :
    oyDysonDirac b a = if a=b then 1 else 0 := rfl

theorem oyDysonStep_sum {ι : Type*} {m : ℕ} (s : Finset ι)
    (F : ι → OYParticleConfiguration m → ℝ) :
    oyDysonStep (∑ i ∈ s, F i) = ∑ i ∈ s, oyDysonStep (F i) := by
  classical
  funext a
  rw [Finset.sum_apply]
  unfold oyDysonStep
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  split
  · simp only [*,Finset.sum_apply,mul_sum]
  · simp only [*,sum_const_zero]

theorem oyDysonStep_iterate_sum {ι : Type*} {m : ℕ} (s : Finset ι)
    (F : ι → OYParticleConfiguration m → ℝ) (n : ℕ) :
    oyDysonStep^[n] (∑ i ∈ s, F i) = ∑ i ∈ s, oyDysonStep^[n] (F i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate_succ_apply',ih,oyDysonStep_sum]

private theorem oyDysonStep_dirac {m : ℕ} (b : OYParticleConfiguration m) :
    oyDysonStep (oyDysonDirac b) = ∑ i : Fin m,
      if h : oyAllowedPredecessor b i then
        fun a ↦ oyParticleVandermonde b / ((m:ℝ)*oyParticleVandermonde (oyPredecessor b i h))*
          oyDysonDirac (oyPredecessor b i h) a else 0 := by
  classical
  funext a
  unfold oyDysonStep
  rw [Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  by_cases he : oySuccessorLevels a i = b.level
  · obtain ⟨hpos,hprev⟩ := (oySuccessorLevels_eq_iff_predecessor a b i).mp he
    have hi : StrictMono (oySuccessorLevels a i) := he ▸ b.strictMono
    have hs : (⟨oySuccessorLevels a i,hi⟩ : OYParticleConfiguration m) = b := OYParticleConfiguration.ext he
    have hj : oyAllowedPredecessor b i := ⟨hpos,hprev ▸ a.strictMono⟩
    have hp : oyPredecessor b i hj = a := OYParticleConfiguration.ext hprev
    simp [hi,hj,hs,hp]
  · have hL : (if h : StrictMono (oySuccessorLevels a i) then
        oyParticleVandermonde ⟨oySuccessorLevels a i,h⟩ / ((m:ℝ)*oyParticleVandermonde a)*
          oyDysonDirac b ⟨oySuccessorLevels a i,h⟩ else 0) = 0 := by
      split
      · have hne : (⟨oySuccessorLevels a i,‹_›⟩ : OYParticleConfiguration m) ≠ b :=
          fun h ↦ he (congrArg OYParticleConfiguration.level h)
        simp [hne]
      · rfl
    have hR : (if h : oyAllowedPredecessor b i then
        fun c ↦ oyParticleVandermonde b / ((m:ℝ)*oyParticleVandermonde (oyPredecessor b i h))*
          oyDysonDirac (oyPredecessor b i h) c else 0) a = 0 := by
      split
      · have hj : oyAllowedPredecessor b i := ‹_›
        have hne : a ≠ oyPredecessor b i hj := fun h ↦ he ((oySuccessorLevels_eq_iff_predecessor a b i).mpr
          ⟨hj.1, congrArg OYParticleConfiguration.level h.symm⟩)
        simp [hne]
      · rfl
    exact hL.trans hR.symm

/-- The probability of any endpoint after a specified number of Dyson jumps. -/
@[expose] def oyDysonSkeletonMass {m : ℕ} (n : ℕ) (a b : OYParticleConfiguration m) : ℝ :=
  oyDysonStep^[n] (oyDysonDirac b) a

/-- A terminal jump gives the same weighted recursion as the killed history,
with the Vandermonde ratio and the normalization by the number of particles. -/
theorem oyDysonSkeletonMass_succ {m : ℕ} (n : ℕ) (a b : OYParticleConfiguration m) :
    oyDysonSkeletonMass (n+1) a b = ∑ i : Fin m,
      if h : oyAllowedPredecessor b i then
        oyParticleVandermonde b / ((m:ℝ)*oyParticleVandermonde (oyPredecessor b i h))*
          oyDysonSkeletonMass n a (oyPredecessor b i h) else 0 := by
  classical
  simp only [oyDysonSkeletonMass,iterate_succ_apply,oyDysonStep_dirac,oyDysonStep_iterate_sum,Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  split
  · rw [oyDysonStep_iterate_const_mul]
  · have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
    change oyDysonStep^[n] (fun _ ↦ 0) a = 0
    rw [oyDysonStep_iterate_const hm]

@[simp] theorem oyDysonSkeletonMass_zero {m : ℕ} (a b : OYParticleConfiguration m) :
    oyDysonSkeletonMass 0 a b = oyDysonDirac b a := rfl

/-- Each jump increases the total level by exactly one. -/
theorem oyDysonSkeletonMass_eq_zero_of_sum_ne {m : ℕ} (n : ℕ)
    (a b : OYParticleConfiguration m) (h : (∑ i, a.level i)+n ≠ ∑ i, b.level i) :
    oyDysonSkeletonMass n a b = 0 := by
  classical
  induction n generalizing b with
  | zero =>
    have hne : a ≠ b := by rintro rfl; simp at h
    simp [hne]
  | succ n ih =>
    rw [oyDysonSkeletonMass_succ]
    apply sum_eq_zero
    intro i _
    split
    · rename_i hi
      have he := sum_level_oyDysonPredecessor_add_one b i hi
      rw [ih _ (by omega),mul_zero]
    · rfl

end HalfSpaceKPZ.Polymer

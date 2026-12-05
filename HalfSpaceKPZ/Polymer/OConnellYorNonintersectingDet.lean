module

public import HalfSpaceKPZ.Polymer.OConnellYorMultiParticleKernel
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Instances.Matrix

/-! # Determinant for finite O'Connell–Yor nonintersecting jumps -/

noncomputable section

public section

open Finset MeasureTheory
open scoped Classical

namespace HalfSpaceKPZ.Polymer

theorem hasDerivAt_det_columns {m : ℕ} (A : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun q ↦ A q i j) (B i j) t) :
    HasDerivAt (fun q ↦ (A q).det)
      (∑ j, ((A t).updateCol j (fun i ↦ B i j)).det) t := by
  have hProd (σ : Equiv.Perm (Fin m)) (j : Fin m) :
      (∏ i, ((A t).updateCol j (fun k ↦ B k j)) (σ i) i) =
        (∏ i ∈ univ.erase j, A t (σ i) i)*B (σ j) j := by
    rw [← Finset.prod_erase_mul _ _ (mem_univ j),Matrix.updateCol_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ Matrix.updateCol_ne (ne_of_mem_erase hi)
  simp only [Matrix.det_apply',hProd]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  simpa only [smul_eq_mul] using (HasDerivAt.fun_finsetProd
    (u := univ) (fun i _ ↦ hA (σ i) i))

private def oyWeightedJumpMatrix {m : ℕ} (g : ℕ → C(ℝ,ℝ)) (s : ℝ)
    (a : OYParticleConfiguration m) (b : Fin m → ℕ) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ oyWeightedJumpKernel g s (a.level i) (b j) t

private theorem continuous_det_oyWeightedJumpMatrix {m : ℕ} (g : ℕ → C(ℝ,ℝ)) (s : ℝ)
    (a : OYParticleConfiguration m) (b : Fin m → ℕ) :
    Continuous (fun t ↦ (oyWeightedJumpMatrix g s a b t).det) :=
  (continuous_matrix (fun i j ↦ continuous_oyWeightedJumpKernel g s (a.level i) (b j))).matrix_det

private theorem det_oyWeightedJumpMatrix_sameTime {m : ℕ} (g : ℕ → C(ℝ,ℝ)) (s : ℝ)
    (a b : OYParticleConfiguration m) :
    (oyWeightedJumpMatrix g s a b.level s).det = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl]
    suffices oyWeightedJumpMatrix g s a a.level s = 1 by rw [this,Matrix.det_one]
    ext i j
    simp [oyWeightedJumpMatrix,oyWeightedJumpKernel_sameTime,Matrix.one_apply,
      a.strictMono.injective.eq_iff]
  · rw [ite_eq_right hab,Matrix.det_apply']
    apply Finset.sum_eq_zero
    intro σ _
    obtain ⟨i,hi⟩ : ∃ i, a.level (σ i) ≠ b.level i := by
      by_contra! hσ
      have hStrict : StrictMono σ := by
        intro i j hij
        apply lt_of_not_ge
        intro hle
        have h := a.strictMono.monotone hle
        rw [hσ i,hσ j] at h
        exact (not_lt_of_ge h) (b.strictMono hij)
      have hOne := (Equiv.Perm.monotone_iff σ).mp hStrict.monotone
      apply hab
      apply OYParticleConfiguration.ext
      funext i
      simpa [hOne] using hσ i
    rw [Finset.prod_eq_zero (mem_univ i),mul_zero]
    simp [oyWeightedJumpMatrix,oyWeightedJumpKernel_sameTime,hi]

private theorem hasDerivAt_det_oyWeightedJumpMatrix {m : ℕ} (g : ℕ → C(ℝ,ℝ)) (s t : ℝ)
    (a b : OYParticleConfiguration m) :
    HasDerivAt (fun q ↦ (oyWeightedJumpMatrix g s a b.level q).det)
      (∑ j, if h : oyAllowedPredecessor b j then
        g (b.level j-1) t*(oyWeightedJumpMatrix g s a (oyPredecessor b j h).level t).det
        else 0) t := by
  let A (q : ℝ) := oyWeightedJumpMatrix g s a b.level q
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦
    if 0 < b.level j then g (b.level j-1) t*oyWeightedJumpKernel g s (a.level i) (b.level j-1) t
    else 0
  have hD := hasDerivAt_det_columns A D t (fun i j ↦ hasDerivAt_oyWeightedJumpKernel g s
    (a.level i) (b.level j) t)
  convert hD using 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hb : 0 < b.level j
  · let B := oyWeightedJumpMatrix g s a (oyPredecessorLevels b j) t
    have hEq : (A t).updateCol j (fun i ↦ D i j) =
        (A t).updateCol j (g (b.level j-1) t • fun i ↦ B i j) := by
      congr 1
      funext i
      simp [D,B,oyWeightedJumpMatrix,oyPredecessorLevels,hb]
    have hB : (A t).updateCol j (fun i ↦ B i j) = B := by
      ext i l
      by_cases hl : l = j
      · subst l
        simp
      · rw [Matrix.updateCol_ne hl]
        simp [A,B,oyWeightedJumpMatrix,oyPredecessorLevels,hl]
    rw [hEq,Matrix.det_updateCol_smul,hB]
    by_cases h : oyAllowedPredecessor b j
    · rw [dite_eq_left h]
      rfl
    · have h' : ¬ StrictMono (oyPredecessorLevels b j) := fun hm ↦ h ⟨hb,hm⟩
      obtain ⟨i,l,hil,hval⟩ : ∃ i l, i < l ∧ oyPredecessorLevels b j l ≤ oyPredecessorLevels b j i := by
        simpa [StrictMono] using h'
      have he := le_antisymm (monotone_oyPredecessorLevels b j hil.le) hval
      have hZero : B.det = 0 := Matrix.det_zero_of_column_eq hil.ne (fun i' ↦ by
        simp [B,oyWeightedJumpMatrix,he])
      rw [dite_eq_right h,hZero,mul_zero]
  · rw [dite_eq_right (fun h ↦ hb h.1)]
    symm
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    simp [D,hb]

private theorem det_oyWeightedJumpMatrix_eq_lastJump {m : ℕ} (g : ℕ → C(ℝ,ℝ)) (s t : ℝ)
    (a b : OYParticleConfiguration m) :
    (oyWeightedJumpMatrix g s a b.level t).det =
      (if a = b then 1 else 0) + ∑ j : Fin m,
        if h : oyAllowedPredecessor b j then
          ∫ q in s..t, g (b.level j-1) q*(oyWeightedJumpMatrix g s a (oyPredecessor b j h).level q).det
        else 0 := by
  let F (j : Fin m) (q : ℝ) := if h : oyAllowedPredecessor b j then
    g (b.level j-1) q*(oyWeightedJumpMatrix g s a (oyPredecessor b j h).level q).det else 0
  have hC (j : Fin m) : Continuous (F j) := by
    by_cases h : oyAllowedPredecessor b j
    · have he : F j = (g (b.level j-1) : ℝ → ℝ) *
          (fun q ↦ (oyWeightedJumpMatrix g s a (oyPredecessor b j h).level q).det) := by
        funext q
        simp only [F,dite_eq_left h,Pi.mul_apply]
      rw [he]
      exact (g (b.level j-1)).continuous.mul
        (continuous_det_oyWeightedJumpMatrix g s a (oyPredecessor b j h).level)
    · simpa only [F,dite_eq_right h] using (continuous_const : Continuous fun _ : ℝ ↦ (0:ℝ))
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun q _ ↦ hasDerivAt_det_oyWeightedJumpMatrix g s q a b)
    ((continuous_finsetSum univ (fun j _ ↦ hC j)).intervalIntegrable s t)
  have hSum : (∫ q in s..t, ∑ j, F j q) = ∑ j : Fin m, ∫ q in s..t, F j q :=
    intervalIntegral.integral_finsetSum (fun j _ ↦ (hC j).intervalIntegrable s t)
  rw [hSum,det_oyWeightedJumpMatrix_sameTime] at hInt
  have hAdd : (oyWeightedJumpMatrix g s a b.level t).det =
      (if a = b then 1 else 0) + ∑ j, ∫ q in s..t, F j q := by linarith
  rw [hAdd]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : oyAllowedPredecessor b j <;> simp [F,h]

/-- The determinant of the single-particle weighted jump kernels is the
partition of strictly ordered multiparticle paths. -/
theorem det_oyWeightedJumpKernel_eq_nonintersecting {m : ℕ} (g : ℕ → C(ℝ,ℝ)) (s : ℝ)
    (a b : OYParticleConfiguration m) (t : ℝ) :
    (Matrix.of fun i j ↦ oyWeightedJumpKernel g s (a.level i) (b.level j) t).det =
      oyNonintersectingJumpKernel g s a b t := by
  change (oyWeightedJumpMatrix g s a b.level t).det = _
  rw [det_oyWeightedJumpMatrix_eq_lastJump,oyNonintersectingJumpKernel_eq_lastJump]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : oyAllowedPredecessor b j
  · simp only [dite_eq_left h]
    apply intervalIntegral.integral_congr
    intro q _
    apply congrArg (g (b.level j-1) q * ·)
    exact det_oyWeightedJumpKernel_eq_nonintersecting g s a (oyPredecessor b j h) q
  · simp [h]
termination_by ∑ i, b.level i
decreasing_by exact sum_level_oyPredecessor_lt b j h

end HalfSpaceKPZ.Polymer

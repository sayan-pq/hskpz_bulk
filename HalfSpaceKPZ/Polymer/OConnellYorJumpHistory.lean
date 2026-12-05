module

public import HalfSpaceKPZ.Polymer.OConnellYorNonintersectingPositivity
import Mathlib.Data.Fintype.Sigma
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Sum

/-! # Legal finite histories of a strictly ordered multiparticle configuration -/

noncomputable section

public section

open Finset MeasureTheory
open scoped Classical

namespace HalfSpaceKPZ.Polymer

/-- A jump history records one particle per jump, and requires strict order
after each jump. Time coordinates are added separately on its simplex. -/
inductive OYJumpHistory {m : ℕ} (a : OYParticleConfiguration m) : OYParticleConfiguration m → Type
  | empty : OYJumpHistory a a
  | snoc {b : OYParticleConfiguration m} (j : Fin m) (h : oyAllowedPredecessor b j) :
    OYJumpHistory a (oyPredecessor b j h) → OYJumpHistory a b

namespace OYJumpHistory

variable {m : ℕ} {a b : OYParticleConfiguration m}

/-- The total number of jumps across the whole particle system. -/
@[expose] def length : {b : OYParticleConfiguration m} → OYJumpHistory a b → ℕ
  | _, .empty => 0
  | _, .snoc _ _ p => p.length+1

/-- Successive particle configurations on the holding intervals. -/
@[expose] def states : {b : OYParticleConfiguration m} →
    (p : OYJumpHistory a b) → Fin (p.length+1) → OYParticleConfiguration m
  | _, .empty => fun _ ↦ a
  | b, .snoc _ _ p => Fin.snoc (α := fun _ ↦ OYParticleConfiguration m) p.states b

theorem states_last (p : OYJumpHistory a b) : p.states (Fin.last p.length) = b := by
  cases p with
  | empty => rfl
  | snoc j h p =>
    exact Fin.snoc_last _ _

/-- Each visited particle level is at most its terminal level. -/
theorem states_level_le (p : OYJumpHistory a b) (j : Fin (p.length+1)) (i : Fin m) :
    (p.states j).level i ≤ b.level i := by
  induction p with
  | empty => exact le_rfl
  | @snoc b j' h p ih =>
    change Fin (p.length+1+1) at j
    change (Fin.snoc (α := fun _ ↦ OYParticleConfiguration m) p.states b j).level i ≤ b.level i
    refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · rw [Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
      exact (ih j).trans (oyPredecessorLevels_le _ j' i)

private def lastJumpEquiv (a b : OYParticleConfiguration m) :
    OYJumpHistory a b ≃ (PLift (a = b)) ⊕
      (Σ j : Fin m, Σ h : PLift (oyAllowedPredecessor b j), OYJumpHistory a (oyPredecessor b j h.down)) where
  toFun := fun p ↦ by
    cases p with
    | empty => exact Sum.inl ⟨rfl⟩
    | snoc j h p => exact Sum.inr ⟨j,⟨h⟩,p⟩
  invFun := fun p ↦ by
    rcases p with ⟨⟨h⟩⟩ | ⟨j,⟨h⟩,p⟩
    · subst b
      exact .empty
    · exact .snoc j h p
  left_inv p := by cases p <;> rfl
  right_inv p := by rcases p with ⟨⟨rfl⟩⟩ | ⟨j,⟨h⟩,p⟩ <;> rfl

theorem finite (a b : OYParticleConfiguration m) : Finite (OYJumpHistory a b) := by
  classical
  have hA : Finite (PLift (a = b)) :=
    Finite.of_injective (fun _ : PLift (a = b) ↦ ()) (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hB (j : Fin m) :
      Finite (Σ h : PLift (oyAllowedPredecessor b j), OYJumpHistory a (oyPredecessor b j h.down)) := by
    by_cases h : oyAllowedPredecessor b j
    · have hFin := finite a (oyPredecessor b j h)
      let π : (Σ h' : PLift (oyAllowedPredecessor b j), OYJumpHistory a (oyPredecessor b j h'.down)) →
          OYJumpHistory a (oyPredecessor b j h) := fun p ↦ p.2
      apply Finite.of_injective π
      rintro ⟨h₀,p⟩ ⟨h₁,q⟩ he
      have heq : h₁ = h₀ := Subsingleton.elim _ _
      subst h₁
      exact congrArg (Sigma.mk h₀) (show p = q from he)
    · exact Finite.of_injective (fun _ ↦ ()) (fun p _ _ ↦ (h p.1.down).elim)
  exact Finite.of_injective _ (lastJumpEquiv a b).injective
termination_by ∑ i, b.level i
decreasing_by exact sum_level_oyPredecessor_lt b j h

instance : Fintype (OYJumpHistory a b) := by
  letI := finite a b
  exact Fintype.ofFinite _

theorem sum_eq_empty_add_snoc (F : OYJumpHistory a b → ℝ) :
    (∑ p : OYJumpHistory a b, F p) =
      (if h : a = b then F (h ▸ OYJumpHistory.empty (a := a)) else 0) +
      ∑ j : Fin m, if h : oyAllowedPredecessor b j then
        ∑ p : OYJumpHistory a (oyPredecessor b j h), F (.snoc j h p) else 0 := by
  let e := lastJumpEquiv a b
  have hE : (∑ p : OYJumpHistory a b, F p) = ∑ p, F (e.symm p) :=
    Fintype.sum_equiv e _ _ (fun p ↦ by rw [e.symm_apply_apply])
  rw [hE,Fintype.sum_sum_type,Fintype.sum_sigma]
  congr 1
  · by_cases hab : a = b
    · subst b
      simp [e,lastJumpEquiv]
    · let _ : IsEmpty (PLift (a = b)) := ⟨fun h ↦ hab h.down⟩
      simp [hab]
  · apply sum_congr rfl
    intro j _
    by_cases h : oyAllowedPredecessor b j
    · let _ : Unique (PLift (oyAllowedPredecessor b j)) := ⟨⟨⟨h⟩⟩,fun _ ↦ Subsingleton.elim _ _⟩
      rw [Fintype.sum_sigma,Fintype.sum_unique,dite_eq_left h]
      rfl
    · let _ : IsEmpty (PLift (oyAllowedPredecessor b j)) := ⟨fun q ↦ h q.down⟩
      simp [h]

/-- Time-integrated weight of one history. Its interval integral includes
the last jump time when the terminal history is nonempty. -/
@[expose] def weightedIntegral (g : ℕ → C(ℝ,ℝ)) (s : ℝ) :
    {b : OYParticleConfiguration m} → OYJumpHistory a b → ℝ → ℝ
  | _, .empty, _ => 1
  | b, .snoc j _ p, t => ∫ q in s..t, g (b.level j-1) q * weightedIntegral g s p q

theorem continuous_weightedIntegral (g : ℕ → C(ℝ,ℝ)) (s : ℝ) (p : OYJumpHistory a b) :
    Continuous (p.weightedIntegral g s) := by
  induction p with
  | empty => exact (continuous_const : Continuous (fun _ : ℝ ↦ (1:ℝ)))
  | snoc j h p ih =>
    change Continuous (fun t : ℝ ↦ ∫ q in s..t, g (_-1) q * p.weightedIntegral g s q)
    exact (intervalIntegral.differentiable_integral_of_continuous ((g _).continuous.mul ih)).continuous

/-- The strictly ordered weighted transition is the sum of the weights of
the finitely many legal histories between its endpoints. -/
theorem sum_weightedIntegral (g : ℕ → C(ℝ,ℝ)) (s t : ℝ) (a b : OYParticleConfiguration m) :
    (∑ p : OYJumpHistory a b, p.weightedIntegral g s t) = oyNonintersectingJumpKernel g s a b t := by
  rw [sum_eq_empty_add_snoc,oyNonintersectingJumpKernel_eq_lastJump]
  congr 1
  · split
    · subst b
      rfl
    · rfl
  · apply sum_congr rfl
    intro j _
    by_cases h : oyAllowedPredecessor b j
    · simp only [dite_eq_left h,weightedIntegral]
      let I (p : OYJumpHistory a (oyPredecessor b j h)) (q : ℝ) :=
        g (b.level j-1) q * p.weightedIntegral g s q
      change (∑ p : OYJumpHistory a (oyPredecessor b j h), ∫ q in s..t, I p q) = _
      have hI (p : OYJumpHistory a (oyPredecessor b j h)) : IntervalIntegrable (I p) volume s t :=
        ((g (b.level j-1)).continuous.mul (p.continuous_weightedIntegral g s)).intervalIntegrable s t
      rw [← intervalIntegral.integral_finsetSum (s := univ) (f := I) (fun p _ ↦ hI p)]
      apply intervalIntegral.integral_congr
      intro q _
      simp only [I]
      rw [← mul_sum,sum_weightedIntegral g s q a (oyPredecessor b j h)]
    · simp [h]
termination_by ∑ i, b.level i
decreasing_by exact sum_level_oyPredecessor_lt b j h

end OYJumpHistory

end HalfSpaceKPZ.Polymer

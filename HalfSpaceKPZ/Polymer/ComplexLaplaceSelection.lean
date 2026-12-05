module

public import HalfSpaceKPZ.Polymer.SignedLaplaceCapping

/-! # Extension of an absolutely convergent transform from real to complex arguments -/

public section

open Finset MeasureTheory Set

namespace HalfSpaceKPZ.Polymer

/-- A coordinatewise bilateral Laplace transform that vanishes on a real
box vanishes at every complex argument for which the weighted family is
absolutely integrable. The argument uses one real pushforward at a time. -/
theorem integral_eq_zero_of_coordinatewise_laplace {ι Ω : Type*} [Fintype ι]
    [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω} {F : (ι → ℂ) → Ω → ℂ}
    {Y : ι → Ω → ℝ} (mY : ∀ i, Measurable (Y i)) (mF : ∀ θ, Measurable (F θ))
    (hI : ∀ θ, Integrable (F θ) μ)
    (hUpdate : ∀ i θ z x, θ i = 1 →
      F (Function.update θ i z) x = F θ x * Complex.exp ((z-1) * (Y i x : ℂ)))
    (hZero : ∀ t : ι → ℝ, (∀ i, t i ∈ Ioo (0:ℝ) 2) → (∫ x, F (fun i ↦ (t i : ℂ)) x ∂μ) = 0)
    (z : ι → ℂ) : (∫ x, F z x ∂μ) = 0 := by
  classical
  suffices h : ∀ s : Finset ι, ∀ θ : ι → ℂ,
    (∀ i, i ∉ s → ∃ t : ℝ, t ∈ Ioo (0:ℝ) 2 ∧ θ i = (t : ℂ)) →
    (∫ x, F θ x ∂μ) = 0 by
    exact h univ z (fun i hi ↦ (hi (mem_univ i)).elim)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro θ hθ
    choose t ht he using fun i ↦ hθ i (notMem_empty i)
    have hEq : θ = fun i ↦ (t i : ℂ) := funext he
    rw [hEq]
    exact hZero t ht
  | @insert i s hi ih =>
    intro θ hθ
    let θ₀ := Function.update θ i 1
    have hi₀ : θ₀ i = 1 := Function.update_self i _ _
    have hAgree (a : ℂ) (j : ι) (hj : j ∉ s) (hne : j ≠ i) :
        ∃ t : ℝ, t ∈ Ioo (0:ℝ) 2 ∧ Function.update θ₀ i a j = (t : ℂ) := by
      simp only [θ₀,Function.update_of_ne hne]
      exact hθ j (fun h ↦ (Finset.mem_insert.mp h).elim hne hj)
    have hL (t : ℝ) :
        ∀ x, F (Function.update θ₀ i ((1+t:ℝ):ℂ)) x =
          F θ₀ x * (Real.exp (t*Y i x):ℂ) := by
      intro x
      rw [hUpdate i θ₀ _ x hi₀, Complex.ofReal_exp]
      push_cast
      congr 2
      ring
    have hLI (t : ℝ) (_ : t ∈ Ioo (-1:ℝ) 1) :
        Integrable (fun x ↦ F θ₀ x * (Real.exp (t*Y i x):ℂ)) μ :=
      (hI _).congr (ae_of_all _ (hL t))
    have hL0 (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) :
        (∫ x, F θ₀ x * (Real.exp (t*Y i x):ℂ) ∂μ) = 0 := by
      simp_rw [← hL t]
      apply ih
      intro j hj
      by_cases h : j = i
      · subst j
        exact ⟨1+t,⟨by linarith [ht.1],by linarith [ht.2]⟩,Function.update_self i _ _⟩
      · exact hAgree _ j hj h
    have hSet (S : Set ℝ) (hS : MeasurableSet S) :
        (∫ x in Y i ⁻¹' S, F θ₀ x ∂μ) = 0 :=
      setIntegral_complex_eq_zero_of_local_bilateralLaplace (mF θ₀) (mY i) (hI θ₀)
        zero_lt_one hLI hL0 hS
    let g (y : ℝ) : ℂ := Complex.exp ((θ i-1) * (y:ℂ))
    have mg : Measurable g := by unfold g; fun_prop
    have he (x : Ω) : F θ x = F θ₀ x * g (Y i x) := by
      rw [← hUpdate i θ₀ _ x hi₀]
      simp [θ₀,Function.update_idem,Function.update_eq_self]
    have hG : Integrable (fun x ↦ F θ₀ x * g (Y i x)) μ :=
      (hI θ).congr (ae_of_all _ he)
    exact (integral_congr_ae (ae_of_all _ he)).trans
      (integral_complex_mul_comp_eq_zero_of_level_sets (mF θ₀) (mY i) mg (hI θ₀) hG hSet)

end HalfSpaceKPZ.Polymer

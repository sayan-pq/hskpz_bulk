module

public import HalfSpaceKPZ.Polymer.AiryRankedMomentLimit
public import HalfSpaceKPZ.Polymer.AiryRankedContinuity
public import HalfSpaceKPZ.Polymer.OUPhysicalFourthMoment
public import HalfSpaceKPZ.Polymer.OUPhysicalEighthMoment
public import HalfSpaceKPZ.Polymer.OUOrderedCoordinateObservable

/-! # Fourth moments of every coordinate of the ranked Airy process -/

noncomputable section

public section

open MeasureTheory Set

namespace HalfSpaceKPZ.Polymer

/-- The same physical OU estimate gives all the ranked process increment
bounds needed for the joint continuous-path law. -/
theorem airyRankedProcess_evenMoment_of_shortOUChain (p : ℕ) (hp : 0 < p) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (i : Fin (n+1)) (r : ℕ → Ioo (0:ℝ) 1), -Real.log (r 0 : ℝ) ≤ 1 →
      Integrable (fun ω ↦ (orderedConfiguration (ω 0) i-orderedConfiguration (ω 1) i)^(2*p))
        (noncollidingOUChain (n+1) r) ∧
      (∫ ω, (orderedConfiguration (ω 0) i-orderedConfiguration (ω 1) i)^(2*p)
        ∂noncollidingOUChain (n+1) r) ≤ C*(-Real.log (r 0 : ℝ))^p)
    (rank : ℕ) (s t : ℝ) :
    Integrable (fun x : ℕ × ℝ → ℝ ↦ (x (rank,s)-x (rank,t))^(2*p)) airyRankedProcessLaw ∧
      (∫ x : ℕ × ℝ → ℝ, (x (rank,s)-x (rank,t))^(2*p) ∂airyRankedProcessLaw) ≤ C*dist s t^p := by
  have hPair (s t : ℝ) (hst : s < t) :
      Integrable (fun x : ℕ × ℝ → ℝ ↦ (x (rank,s)-x (rank,t))^(2*p)) airyRankedProcessLaw ∧
      (∫ x : ℕ × ℝ → ℝ, (x (rank,s)-x (rank,t))^(2*p) ∂airyRankedProcessLaw) ≤ C*dist s t^p := by
    let τ : Fin 2 → ℝ := ![s,t]
    have hτ : StrictMono τ := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [τ]
    let e (x : ℕ × ℝ → ℝ) (j : Fin 2) := x (rank,τ j)
    let F (x : Fin 2 → ℝ) := (x 0-x 1)^(2*p)
    have me : Measurable e := Measurable.of_eval fun j ↦ measurable_pi_apply (rank,τ j)
    have mF : Continuous F := ((continuous_apply 0).sub (continuous_apply 1)).pow (2*p)
    have hmap : airyRankedProcessLaw.map e =
        (airyRankedFiniteLaw τ hτ id (fun _ : Fin 2 ↦ rank) : Measure _) :=
      airyRankedProcessLaw_map_eval τ hτ id _
    obtain ⟨hI,hM⟩ := airyRankedFiniteLaw_pair_evenMoment_of_shortOUChain p C hC h τ hτ rank
    rw [← hmap] at hI hM
    refine ⟨(integrable_map_measure mF.aestronglyMeasurable me.aemeasurable).mp hI,?_⟩
    rw [integral_map me.aemeasurable mF.aestronglyMeasurable] at hM
    exact hM
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · exact hPair s t hlt
  · simp [Nat.ne_of_gt hp,Nat.mul_ne_zero (by decide : 2 ≠ 0) (Nat.ne_of_gt hp)]
  · have he : (fun x : ℕ × ℝ → ℝ ↦ (x (rank,s)-x (rank,t))^(2*p)) =
      fun x ↦ (x (rank,t)-x (rank,s))^(2*p) := by
      funext x
      rw [show x (rank,s)-x (rank,t) = -(x (rank,t)-x (rank,s)) by ring,pow_mul,neg_sq,← pow_mul]
    rw [he,dist_comm]
    exact hPair t s hgt

/-- The same physical OU estimate gives all the ranked process increment
bounds needed for the joint continuous-path law. -/
theorem airyRankedFourthMomentBound_of_shortOUChain (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (i : Fin (n+1)) (r : ℕ → Ioo (0:ℝ) 1), -Real.log (r 0 : ℝ) ≤ 1 →
      Integrable (fun ω ↦ (orderedConfiguration (ω 0) i-orderedConfiguration (ω 1) i)^4)
        (noncollidingOUChain (n+1) r) ∧
      (∫ ω, (orderedConfiguration (ω 0) i-orderedConfiguration (ω 1) i)^4
        ∂noncollidingOUChain (n+1) r) ≤ C*(-Real.log (r 0 : ℝ))^2) :
    AiryRankedFourthMomentBound := by
  intro rank
  exact ⟨C,hC,airyRankedProcess_evenMoment_of_shortOUChain 2 (by decide) C hC h rank⟩

/-- The actual ranked Airy process has the fourth moment estimate at
every rank, with the same constant. -/
theorem airyRankedFourthMomentBound_proved : AiryRankedFourthMomentBound := by
  apply airyRankedFourthMomentBound_of_shortOUChain (2056*ouLocalMomentConstant)
    (mul_nonneg (by norm_num) ouLocalMomentConstant_nonneg)
  intro n i r _
  exact noncollidingOUChain_observable_fourthMoment (ouOrderedObservable n i) r

/-- The physical eighth moment gives a uniform eighth moment bound at
every rank of the Airy process. -/
theorem airyRankedProcess_eighthMoment (rank : ℕ) (s t : ℝ) :
    Integrable (fun x : ℕ × ℝ → ℝ ↦ (x (rank,s)-x (rank,t))^8) airyRankedProcessLaw ∧
    (∫ x : ℕ × ℝ → ℝ, (x (rank,s)-x (rank,t))^8 ∂airyRankedProcessLaw) ≤
      (549755814016*ouLocalAbsMomentConstant 4)*dist s t^4 := by
  apply airyRankedProcess_evenMoment_of_shortOUChain 4 (by decide)
    (549755814016*ouLocalAbsMomentConstant 4)
    (mul_nonneg (by norm_num) (ouLocalAbsMomentConstant_nonneg 4)) _ rank s t
  intro n i r _
  exact noncollidingOUChain_observable_eighthMoment (ouOrderedObservable n i) r

end HalfSpaceKPZ.Polymer

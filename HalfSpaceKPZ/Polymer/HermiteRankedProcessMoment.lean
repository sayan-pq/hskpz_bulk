module

public import HalfSpaceKPZ.Polymer.HermiteRankedProcess
public import HalfSpaceKPZ.Polymer.AiryRankedMomentLimit
public import HalfSpaceKPZ.Polymer.OUOrderedCoordinateObservable
public import HalfSpaceKPZ.Polymer.OUPhysicalFourthMoment
public import HalfSpaceKPZ.Polymer.OUPhysicalEighthMoment

/-! # Path increment moments of exact finite Hermite edge cylinders -/

noncomputable section

public section

open MeasureTheory Set

namespace HalfSpaceKPZ.Polymer

private theorem hermiteSoftEdgeRankedLaw_pair_eq_dirac_of_missing {n : ℕ}
    (t : Fin 2 → ℝ) (ht : StrictMono t) (rank : ℕ) (hrank : ¬rank < n+1) :
    (hermiteSoftEdgeRankedLaw n t ht id (fun _ : Fin 2 ↦ rank) : Measure (Fin 2 → ℝ)) =
      Measure.dirac (0 : Fin 2 → ℝ) := by
  change (noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)).map
    (hermiteSoftEdgeRankedObservation n id (fun _ : Fin 2 ↦ rank)) = _
  have he : hermiteSoftEdgeRankedObservation n id (fun _ : Fin 2 ↦ rank) =
      (fun _ ↦ (0 : Fin 2 → ℝ)) := by
    funext ω j
    rw [hermiteSoftEdgeRankedObservation,dite_eq_right hrank]
    rfl
  rw [he,Measure.map_const,measure_univ,one_smul]

private theorem hermiteRankedProcess_evenMoment_of_OU (p : ℕ) (hp : 0 < p) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (i : Fin (n+1)) (r : ℕ → Ioo (0:ℝ) 1),
      Integrable (fun ω ↦ (orderedConfiguration (ω 0) i-orderedConfiguration (ω 1) i)^(2*p))
        (noncollidingOUChain (n+1) r) ∧
      (∫ ω, (orderedConfiguration (ω 0) i-orderedConfiguration (ω 1) i)^(2*p)
        ∂noncollidingOUChain (n+1) r) ≤ C*(-Real.log (r 0 : ℝ))^p)
    (n rank : ℕ) (s t : ℝ) :
    Integrable (fun x : ℕ × ℝ → ℝ ↦ (x (rank,s)-x (rank,t))^(2*p)) (hermiteRankedProcessLaw n) ∧
      (∫ x : ℕ × ℝ → ℝ, (x (rank,s)-x (rank,t))^(2*p) ∂hermiteRankedProcessLaw n) ≤ C*dist s t^p := by
  have hPair (s t : ℝ) (hst : s < t) :
      Integrable (fun x : ℕ × ℝ → ℝ ↦ (x (rank,s)-x (rank,t))^(2*p)) (hermiteRankedProcessLaw n) ∧
      (∫ x : ℕ × ℝ → ℝ, (x (rank,s)-x (rank,t))^(2*p) ∂hermiteRankedProcessLaw n) ≤ C*dist s t^p := by
    let τ : Fin 2 → ℝ := ![s,t]
    have hτ : StrictMono τ := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [τ]
    let e (x : ℕ × ℝ → ℝ) (j : Fin 2) := x (rank,τ j)
    let F (x : Fin 2 → ℝ) := (x 0-x 1)^(2*p)
    have me : Measurable e := Measurable.of_eval fun j ↦ measurable_pi_apply (rank,τ j)
    have mF : Continuous F := ((continuous_apply 0).sub (continuous_apply 1)).pow (2*p)
    have hmap : (hermiteRankedProcessLaw n).map e =
        (hermiteSoftEdgeRankedLaw n τ hτ id (fun _ : Fin 2 ↦ rank) : Measure _) :=
      hermiteRankedProcessLaw_map_eval n τ hτ id _
    have hObs : Integrable F (hermiteSoftEdgeRankedLaw n τ hτ id (fun _ : Fin 2 ↦ rank)) ∧
        (∫ x, F x ∂(hermiteSoftEdgeRankedLaw n τ hτ id (fun _ : Fin 2 ↦ rank) : Measure _)) ≤
          C*dist s t^p := by
      by_cases hrank : rank < n+1
      · let i : Fin (n+1) := ⟨rank,hrank⟩
        let r := hermiteSoftEdgeCorrelations n τ hτ
        have hTime : -Real.log (r 0 : ℝ) = hermiteSoftEdgeTimeMesh (n+1)*dist (τ 0) (τ 1) := by
          rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hτ (by decide : (0 : Fin 2) < 1)).le)]
          change -Real.log (Real.exp (-(hermiteSoftEdgeTimeMesh (n+1)*(τ 1-τ 0)))) = _
          rw [Real.log_exp,neg_neg]
        exact hermiteSoftEdgeRankedLaw_pair_evenMoment τ hτ i p C (by
          simpa only [← hTime] using h n i r)
      · change Integrable F (hermiteSoftEdgeRankedLaw n τ hτ id (fun _ : Fin 2 ↦ rank) : Measure _) ∧ _
        rw [hermiteSoftEdgeRankedLaw_pair_eq_dirac_of_missing τ hτ rank hrank]
        refine ⟨integrable_dirac (by simp),?_⟩
        rw [integral_dirac]
        have hz : F (0 : Fin 2 → ℝ) = 0 := by simp [F,Nat.ne_of_gt hp]
        rw [hz]
        exact mul_nonneg hC (pow_nonneg dist_nonneg _)
    obtain ⟨hI,hM⟩ := hObs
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

theorem hermiteRankedProcess_fourthMoment (n rank : ℕ) (s t : ℝ) :
    Integrable (fun x : ℕ × ℝ → ℝ ↦ (x (rank,s)-x (rank,t))^4) (hermiteRankedProcessLaw n) ∧
    (∫ x : ℕ × ℝ → ℝ, (x (rank,s)-x (rank,t))^4 ∂hermiteRankedProcessLaw n) ≤
      (2056*ouLocalMomentConstant)*dist s t^2 :=
  hermiteRankedProcess_evenMoment_of_OU 2 (by decide) (2056*ouLocalMomentConstant)
    (mul_nonneg (by norm_num) ouLocalMomentConstant_nonneg)
    (fun j i r ↦ noncollidingOUChain_observable_fourthMoment (ouOrderedObservable j i) r) n rank s t

theorem hermiteRankedProcess_eighthMoment (n rank : ℕ) (s t : ℝ) :
    Integrable (fun x : ℕ × ℝ → ℝ ↦ (x (rank,s)-x (rank,t))^8) (hermiteRankedProcessLaw n) ∧
    (∫ x : ℕ × ℝ → ℝ, (x (rank,s)-x (rank,t))^8 ∂hermiteRankedProcessLaw n) ≤
      (549755814016*ouLocalAbsMomentConstant 4)*dist s t^4 :=
  hermiteRankedProcess_evenMoment_of_OU 4 (by decide) (549755814016*ouLocalAbsMomentConstant 4)
    (mul_nonneg (by norm_num) (ouLocalAbsMomentConstant_nonneg 4))
    (fun j i r ↦ noncollidingOUChain_observable_eighthMoment (ouOrderedObservable j i) r) n rank s t

end HalfSpaceKPZ.Polymer

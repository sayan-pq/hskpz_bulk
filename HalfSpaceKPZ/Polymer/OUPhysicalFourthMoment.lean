module

public import HalfSpaceKPZ.Polymer.OUHomogeneousFourthMoment
public import HalfSpaceKPZ.Polymer.OUUniformEndpointMoment
public import HalfSpaceKPZ.Polymer.NoncollidingOURefinement

/-! # The rank-uniform fourth moment for a stationary OU order statistic -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set

namespace HalfSpaceKPZ.Polymer

/-- At every rank, a stationary coordinate observable has a fourth moment bounded by
a common constant times the square of the physical OU time gap. -/
theorem noncollidingOUChain_observable_fourthMoment {n : ℕ} (F : OUCoordinateObservable n) (r : ℕ → Ioo (0:ℝ) 1) :
    Integrable (fun ω ↦ (F.observe (ω 0)-F.observe (ω 1))^4)
        (noncollidingOUChain (n+1) r) ∧
      (∫ ω, (F.observe (ω 0)-F.observe (ω 1))^4
        ∂noncollidingOUChain (n+1) r) ≤
          (2056*ouLocalMomentConstant)*(-Real.log (r 0:ℝ))^2 := by
  let T := -Real.log (r 0:ℝ)
  have hT : 0 < T := neg_pos.mpr (Real.log_neg (r 0).2.1 (r 0).2.2)
  apply noncollidingOUChain_observable_fourthMoment_of_refinement F r _ T hT
  filter_upwards [eventually_noncollidingOUChain_observable_refinement_fourthMoment F hT] with m hm
  let ρ := ouRefinementCorrelation T hT m
  let s : ℕ → Ioo (0:ℝ) 1 := fun _ ↦ ρ
  let μ := noncollidingOUChain (n+1) s
  have hPow : (ρ:ℝ)^(m+1) = (r 0:ℝ) := by
    rw [ouRefinementCorrelation_pow T hT m]
    simp only [T,neg_neg,Real.exp_log (r 0).2.1]
  change μ.map (fun ω ↦ (ω 0,ω (m+1))) =
      (noncollidingOUChain (n+1) r).map (fun ω ↦ (ω 0,ω 1)) ∧ _
  refine ⟨?_,integrable_fourth_of_memLp ((memLp_ouCoordinateObservable_noncollidingOUChain F s (m+1)).sub
    (memLp_ouCoordinateObservable_noncollidingOUChain F s 0)),?_⟩
  · rw [noncollidingOUChain_map_endpoint_pair (n+1) ρ m,hPow,
      noncollidingOUChain_map_adjacent_pair (n+1) r 0]
  · let L := ouLocalMomentConstant*(T/((m:ℝ)+1))^2
    have hL : 0 ≤ L := mul_nonneg ouLocalMomentConstant_nonneg (sq_nonneg _)
    have hStep := (hm s rfl).2
    exact (integral_fourth_noncollidingOUChain_observable_homogeneous_endpoint_le F (m+1)
      (Nat.succ_pos m) ρ L hL hStep).trans_eq (by
        rw [Nat.cast_add,Nat.cast_one]
        unfold L
        have hm' : (m:ℝ)+1 ≠ 0 := by positivity
        field_simp)

/-- The stationary maximum bound with the same rank-independent constant. -/
theorem noncollidingOUChain_maximum_fourthMoment (n : ℕ) (r : ℕ → Ioo (0:ℝ) 1) :
    Integrable (fun ω ↦ (configurationMaximum (ω 0)-configurationMaximum (ω 1))^4)
        (noncollidingOUChain (n+1) r) ∧
      (∫ ω, (configurationMaximum (ω 0)-configurationMaximum (ω 1))^4
        ∂noncollidingOUChain (n+1) r) ≤
          (2056*ouLocalMomentConstant)*(-Real.log (r 0:ℝ))^2 :=
  noncollidingOUChain_observable_fourthMoment (ouMaximumObservable n) r

end HalfSpaceKPZ.Polymer

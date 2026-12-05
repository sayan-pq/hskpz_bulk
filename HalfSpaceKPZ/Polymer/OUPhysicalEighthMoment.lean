module

public import HalfSpaceKPZ.Polymer.OUHomogeneousEighthMoment
public import HalfSpaceKPZ.Polymer.OUUniformEndpointMoment
public import HalfSpaceKPZ.Polymer.NoncollidingOURefinement

/-! # The rank-uniform eighth moment for stationary OU order statistics -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set

namespace HalfSpaceKPZ.Polymer

/-- Every stationary OU order statistic has an eighth moment bounded by
a common constant times the fourth power of the physical time gap. -/
theorem noncollidingOUChain_observable_eighthMoment {n : ℕ}
    (F : OUCoordinateObservable n) (r : ℕ → Ioo (0:ℝ) 1) :
    Integrable (fun ω ↦ (F.observe (ω 0)-F.observe (ω 1))^8)
        (noncollidingOUChain (n+1) r) ∧
      (∫ ω, (F.observe (ω 0)-F.observe (ω 1))^8
        ∂noncollidingOUChain (n+1) r) ≤
          (549755814016*ouLocalAbsMomentConstant 4)*(-Real.log (r 0:ℝ))^4 := by
  let T := -Real.log (r 0:ℝ)
  have hT : 0 < T := neg_pos.mpr (Real.log_neg (r 0).2.1 (r 0).2.2)
  have hAbs (x : ℝ) : |x|^8 = x^8 :=
    (pow_abs x 8).trans (abs_of_nonneg (by positivity))
  suffices h : Integrable (fun ω ↦ |F.observe (ω 0)-F.observe (ω 1)|^8)
      (noncollidingOUChain (n+1) r) ∧
    (∫ ω, |F.observe (ω 0)-F.observe (ω 1)|^8 ∂noncollidingOUChain (n+1) r) ≤
      (549755814016*ouLocalAbsMomentConstant 4)*T^(8/2:ℕ) by
    simpa only [hAbs,show (8:ℕ)/2=4 by decide] using h
  apply noncollidingOUChain_observable_absMoment_of_refinement F 8 r _ T hT
  filter_upwards [eventually_noncollidingOUChain_observable_refinement_absMoment F
    (by decide : (4:ℕ) ≠ 0) hT] with m hm
  let ρ := ouRefinementCorrelation T hT m
  let s : ℕ → Ioo (0:ℝ) 1 := fun _ ↦ ρ
  let μ := noncollidingOUChain (n+1) s
  have hPow : (ρ:ℝ)^(m+1) = (r 0:ℝ) := by
    rw [ouRefinementCorrelation_pow T hT m]
    simp only [T,neg_neg,Real.exp_log (r 0).2.1]
  change μ.map (fun ω ↦ (ω 0,ω (m+1))) =
      (noncollidingOUChain (n+1) r).map (fun ω ↦ (ω 0,ω 1)) ∧ _
  refine ⟨?_,?_,?_⟩
  · rw [noncollidingOUChain_map_endpoint_pair (n+1) ρ m,hPow,
      noncollidingOUChain_map_adjacent_pair (n+1) r 0]
  · simp only [hAbs]
    exact integrable_eighth_of_memLp ((memLp_eighth_ouCoordinateObservable_noncollidingOUChain F s (m+1)).sub
      (memLp_eighth_ouCoordinateObservable_noncollidingOUChain F s 0))
  · simp only [hAbs,show (8:ℕ)/2=4 by decide]
    let L := ouLocalAbsMomentConstant 4*(T/((m:ℝ)+1))^4
    have hL : 0 ≤ L := mul_nonneg (ouLocalAbsMomentConstant_nonneg 4) (by positivity)
    have hStep : (∫ ω, (F.observe (ω 0)-F.observe (ω 1))^8 ∂μ) ≤ L := by
      simpa only [show (2:ℕ)*4=8 by decide,hAbs] using (hm s rfl).2
    exact (integral_eighth_noncollidingOUChain_observable_homogeneous_endpoint_le F (m+1)
      (Nat.succ_pos m) ρ L hL hStep).trans_eq (by
        rw [Nat.cast_add,Nat.cast_one]
        unfold L
        have hm' : (m:ℝ)+1 ≠ 0 := by positivity
        field_simp)

end HalfSpaceKPZ.Polymer

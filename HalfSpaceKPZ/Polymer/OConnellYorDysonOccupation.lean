module

public import HalfSpaceKPZ.Polymer.OConnellYorDysonSkeleton
public import HalfSpaceKPZ.Polymer.OConnellYorPoissonBridgeMass
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Uniform local occupation after Poissonizing the Dyson jump chain -/

noncomputable section

public section

open Finset Function MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- Move according to the normalized jump lottery for a Poisson-distributed
number of jump epochs. The input `total` is the total jump intensity times duration. -/
@[expose] def oyPoissonizedDyson {m : ℕ} (total : ℝ≥0) (f : OYParticleConfiguration m → ℝ)
    (a : OYParticleConfiguration m) : ℝ :=
  ∑' j : ℕ, (poissonMeasure total).real {j} * oyDysonStep^[j] f a

theorem oyDysonAtLevel_nonneg {m : ℕ} (i : Fin m) (y : ℕ) : 0 ≤ oyDysonAtLevel i y := by
  intro a; unfold oyDysonAtLevel; split <;> norm_num

/-- At every rank and every initial configuration, the probability that a
fixed particle occupies a given level is bounded by a constant times the
inverse square root of the Poisson parameter. -/
theorem exists_oyPoissonizedDyson_atLevel_le_inv_sqrt {m : ℕ} (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (total : ℝ≥0), 0 < total →
      ∀ (a : OYParticleConfiguration m) (i : Fin m) (y : ℕ),
        oyPoissonizedDyson total (oyDysonAtLevel i y) a ≤ C/√(total:ℝ) := by
  obtain ⟨A,hA,hAtom⟩ := exists_poissonMeasure_real_singleton_le_inv_sqrt
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  refine ⟨A*((m:ℝ)*(m:ℝ)^m), by positivity, ?_⟩
  intro total hTotal a i y
  have hNonneg (n : ℕ) : 0 ≤ oyDysonStep^[n] (oyDysonAtLevel i y) a :=
    oyDysonStep_iterate_nonneg hm (oyDysonAtLevel_nonneg i y) n a
  unfold oyPoissonizedDyson
  apply Real.tsum_le_of_sum_range_le (fun n ↦ mul_nonneg measureReal_nonneg (hNonneg n))
  intro N
  calc
    _ ≤ ∑ n ∈ range N, (A/√(total:ℝ))*oyDysonStep^[n] (oyDysonAtLevel i y) a :=
      sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right (hAtom _ _ hTotal) (hNonneg n)
    _ ≤ (A/√(total:ℝ))*((m:ℝ)*(m:ℝ)^m) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_range_oyDysonStep_atLevel_le hm a i y N) (by positivity)
    _ = A*((m:ℝ)*(m:ℝ)^m)/√(total:ℝ) := by ring

end HalfSpaceKPZ.Polymer

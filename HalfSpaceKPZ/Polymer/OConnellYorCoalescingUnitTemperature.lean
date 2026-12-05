module

public import HalfSpaceKPZ.Polymer.OConnellYorRankedTemperature
public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingRankedDuration

/-! # Unit-temperature ranked law on the spatial scale -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- The centering on the unit-temperature clock is affine in time and is
shared by all ranks in the same ambient system. -/
@[expose] def oyCoalescingUnitRankedCenter (N n : ℕ) (s : ℝ) : ℝ :=
  ((n:ℝ)+1)/2*log N - (√(N:ℝ)+1/2)*s

theorem oyCoalescingRankedLogCenter_add_dilation {N : ℕ} (hN : 0 < N) (n : ℕ)
    (i : Fin (n+1)) (t : ℝ) :
    ((n:ℝ)-2*i.val)*log ((√(N:ℝ))⁻¹) + oyCoalescingRankedLogCenter N (n-i.val) t =
      oyCoalescingUnitRankedCenter N n (√(N:ℝ)*t) := by
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  rw [log_inv,log_sqrt hN'.le,oyCoalescingRankedLogCenter,sq_oyDiffusiveTemperature,
    Nat.cast_sub (Nat.le_of_lt_succ i.isLt),oyCoalescingUnitRankedCenter]
  nlinarith only [congrArg (·*t) (sq_sqrt hN'.le)]

/-- The diffusive-temperature path law uses clock dilation by `1/√N`. -/
theorem oyRankedPathLaw_diffusive_eq_map_dilation {N : ℕ} (hN : 0 < N) (n : ℕ) :
    oyRankedPathLaw n (oyDiffusiveTemperature N) = (oyRankedPathLaw n 1).map
      (oyRankedPathDilation n (α := (√(N:ℝ))⁻¹) (inv_pos.mpr (sqrt_pos.mpr (Nat.cast_pos.mpr hN)))) := by
  let β := oyDiffusiveTemperature N
  have hβ : 0 < β := sqrt_pos.mpr (sqrt_pos.mpr (Nat.cast_pos.mpr hN))
  let c : ℝ≥0 := ⟨β⁻¹,inv_nonneg.mpr hβ.le⟩
  have hcR : (c:ℝ) = β⁻¹ := rfl
  have hc : 0 < c := by exact_mod_cast inv_pos.mpr hβ
  have hα : (c:ℝ)^2 = (√(N:ℝ))⁻¹ := by rw [hcR,inv_pow,sq_oyDiffusiveTemperature]
  have hB : β = (c:ℝ)⁻¹ := by rw [hcR,inv_inv]
  have hClock : (⟨(c:ℝ)^2,pow_pos (by exact_mod_cast hc) 2⟩ : Ioi (0:ℝ)) =
      ⟨(√(N:ℝ))⁻¹,inv_pos.mpr (sqrt_pos.mpr (Nat.cast_pos.mpr hN))⟩ := Subtype.ext hα
  calc
    _ = oyRankedPathLaw n (c:ℝ)⁻¹ := congrArg (oyRankedPathLaw n) hB
    _ = _ := (oyRankedPathLaw_eq_map_dilation n hc).trans (congrArg
      (fun a : Ioi (0:ℝ) ↦ (oyRankedPathLaw n 1).map (oyRankedPathDilation n a.property)) hClock)

end HalfSpaceKPZ.Polymer

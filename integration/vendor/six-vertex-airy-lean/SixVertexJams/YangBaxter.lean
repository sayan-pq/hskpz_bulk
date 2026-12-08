import SixVertexJams.Inhomogeneous

/-!
# The local Yang–Baxter equation

The two horizontal occupations are kept in bottom-to-top order. The
crossing operator exchanges rapidities, so it has its two outputs
swapped. For two equal horizontal boundary bits its scalar is the
straight equal-bit entry (a).
-/

namespace SixVertexJams.YangBaxter

open scoped BigOperators
open Spectral

noncomputable section

/-- The local ice transition, extended by zero on forbidden edges. -/
def transition (P : Parameters) (u : ℝ) (i o : Bool × Bool) : ℝ :=
  if i.1 = o.1 then
    if i.2 = o.2 then if i.1 = i.2 then P.aAt u else P.bAt u else 0
  else if i.1 = o.2 ∧ i.2 = o.1 then P.c else 0

private instance (o : Occupation) : Decidable o.Ice := by
  unfold Occupation.Ice
  infer_instance

theorem transition_eq_occupation (P : Parameters) (u : ℝ) (i o : Bool × Bool) :
    transition P u i o =
      if (⟨i.1, i.2, o.1, o.2⟩ : Occupation).Ice then
        Deletion.spectralWeight P u ⟨i.1, i.2, o.1, o.2⟩ else 0 := by
  rcases i with ⟨a,b⟩
  rcases o with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [transition, Occupation.Ice, Bool.toNat, Deletion.spectralWeight]

/-- The crossing with outputs re-ordered to exchange the horizontal
rapidities from left to right. -/
def crossing (P : Parameters) (d : ℝ) (i o : Bool × Bool) : ℝ :=
  transition P (d - P.gammaPlus) i o.swap

/-- A column consisting of the two adjacent horizontal lines. -/
def column (P : Parameters) (x y z : ℝ) (i o : Bool × Bool) (s n : Bool) : ℝ :=
  ∑ m : Bool, transition P (x + z) (i.1, s) (o.1, m) *
    transition P (y + z) (i.2, m) (o.2, n)

private theorem exchange_antisymmetric (P : Parameters) (x y z : ℝ) :
    P.aAt (x+z) * P.bAt (y+z) - P.aAt (y+z) * P.bAt (x+z) =
      P.bAt (y-x-P.gammaPlus) * P.c := by
  have h := sine_wedge P.regime (P.gammaMinus - (x+z)) (P.gammaPlus + (x+z)) (y-x)
  rw [show P.gammaPlus + (x+z) + (y-x) = P.gammaPlus + (y+z) by ring,
      show P.gammaMinus - (x+z) - (y-x) = P.gammaMinus - (y+z) by ring,
      show P.gammaMinus - (x+z) + (P.gammaPlus + (x+z)) = P.gammaMinus + P.gammaPlus by ring] at h
  simpa [Parameters.aAt, Parameters.bAt, Parameters.c,
    show P.gammaPlus + (y-x-P.gammaPlus) = y-x by ring] using h

private theorem exchange_mixed_a (P : Parameters) (x y z : ℝ) :
    P.aAt (y-x-P.gammaPlus) * P.aAt (x+z) - P.c * P.aAt (y+z) =
      P.bAt (y-x-P.gammaPlus) * P.bAt (x+z) := by
  have h := sine_product_shift P.regime (P.gammaMinus - (y-x-P.gammaPlus))
    (P.gammaMinus-(x+z)) (y-x)
  rw [show P.gammaMinus - (y-x-P.gammaPlus) + (y-x) = P.gammaMinus+P.gammaPlus by ring,
    show P.gammaMinus - (x+z) - (y-x) = P.gammaMinus - (y+z) by ring,
    show P.gammaMinus - (y-x-P.gammaPlus) - (P.gammaMinus - (x+z)) + (y-x) =
      P.gammaPlus + (x+z) by ring] at h
  simpa [Parameters.aAt, Parameters.bAt, Parameters.c,
    show P.gammaPlus + (y-x-P.gammaPlus) = y-x by ring] using h

private theorem exchange_mixed_b (P : Parameters) (x y z : ℝ) :
    P.aAt (y-x-P.gammaPlus) * P.bAt (y+z) - P.c * P.bAt (x+z) =
      P.bAt (y-x-P.gammaPlus) * P.aAt (y+z) := by
  have h := sine_product_shift P.regime (P.gammaMinus - (y-x-P.gammaPlus))
    (P.gammaPlus+(y+z)) (y-x)
  rw [show P.gammaMinus - (y-x-P.gammaPlus) + (y-x) = P.gammaMinus+P.gammaPlus by ring,
    show P.gammaPlus + (y+z) - (y-x) = P.gammaPlus + (x+z) by ring,
    show P.gammaMinus - (y-x-P.gammaPlus) - (P.gammaPlus + (y+z)) + (y-x) =
      P.gammaMinus - (y+z) by ring] at h
  simpa [Parameters.aAt, Parameters.bAt, Parameters.c,
    show P.gammaPlus + (y-x-P.gammaPlus) = y-x by ring] using h

set_option maxHeartbeats 1600000 in
/-- Moving the auxiliary crossing from right to left through a column. -/
theorem column_crossing (P : Parameters) (x y z : ℝ) (i o : Bool × Bool) (s n : Bool) :
    (∑ mid : Bool × Bool, column P x y z i mid s n * crossing P (y-x) mid o) =
      ∑ mid : Bool × Bool, crossing P (y-x) i mid * column P y x z mid o s n := by
  have hDiff := exchange_antisymmetric P x y z
  have hA := exchange_mixed_a P x y z
  have hB := exchange_mixed_b P x y z
  rcases i with ⟨i₁,i₂⟩
  rcases o with ⟨o₁,o₂⟩
  cases i₁ <;> cases i₂ <;> cases o₁ <;> cases o₂ <;> cases s <;> cases n <;>
    simp [Fintype.sum_prod_type, column, crossing, transition]
  all_goals
    first
    | ring1
    | linear_combination P.c * hDiff
    | linear_combination -P.c * hDiff
    | linear_combination P.c * hA
    | linear_combination -P.c * hA
    | linear_combination P.c * hB
    | linear_combination -P.c * hB

/-- On an all-equal pair the crossing contributes only its diagonal
weight; this is the boundary scalar in the train argument. -/
theorem crossing_equal_input (P : Parameters) (d : ℝ) (b : Bool) (o : Bool × Bool) :
    crossing P d (b,b) o = if o = (b,b) then P.aAt (d-P.gammaPlus) else 0 := by
  rcases o with ⟨o₁,o₂⟩
  cases b <;> cases o₁ <;> cases o₂ <;> simp [crossing, transition]

theorem crossing_equal_output (P : Parameters) (d : ℝ) (b : Bool) (i : Bool × Bool) :
    crossing P d i (b,b) = if i = (b,b) then P.aAt (d-P.gammaPlus) else 0 := by
  rcases i with ⟨i₁,i₂⟩
  cases b <;> cases i₁ <;> cases i₂ <;> simp [crossing, transition]

end

end SixVertexJams.YangBaxter

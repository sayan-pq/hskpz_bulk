module

public import HalfSpaceKPZ.Polymer.AiryGeodesicEntranceLocalization
public import HalfSpaceKPZ.Polymer.LineEnsembleRightmostGeodesic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Measurability of the finite and limsup Airy entrance events -/

noncomputable section

public section

open Filter MeasureTheory Set

namespace HalfSpaceKPZ.Polymer

/-- Select the rightmost finite optimizer at the canonical Airy source.
When the endpoints are reversed, the vector is constant at `y`. -/
@[expose] def rightmostAiryFiniteGeodesic (x y : ℝ) (n : ℕ) (f : ℕ → C(ℝ,ℝ)) : Fin (n+2) → ℝ :=
  if h : airySheetLastPassageStart x n ≤ y then rightmostLineEnsembleGeodesic f 0 n h else fun _ ↦ y

/-- The canonical rightmost Airy optimizer is a measurable random vector. -/
theorem measurable_rightmostAiryFiniteGeodesic (x y : ℝ) (n : ℕ) :
    Measurable (rightmostAiryFiniteGeodesic x y n) := by
  unfold rightmostAiryFiniteGeodesic
  split_ifs with h
  · exact measurable_rightmostLineEnsembleGeodesic 0 n h
  · exact measurable_const

/-- In the ordered endpoint regime, the canonical rightmost choice is a
maximizer and dominates every competing vector coordinatewise. -/
theorem isGreatest_rightmostAiryFiniteGeodesic (x y : ℝ) (n : ℕ) (f : ℕ → C(ℝ,ℝ))
    (h : airySheetLastPassageStart x n ≤ y) :
    IsGreatest (lineEnsembleGeodesicSet f 0 n (airySheetLastPassageStart x n) y)
      (rightmostAiryFiniteGeodesic x y n f) := by
  simpa only [rightmostAiryFiniteGeodesic,dite_eq_left h] using isGreatest_rightmostLineEnsembleGeodesic f 0 n h

end HalfSpaceKPZ.Polymer

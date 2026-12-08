import SixVertexJams.GeometricRainsIdentity

/-!
# Reflection of the finite size-biased height law
-/

namespace SixVertexJams.GeometricLPP

open MeasureTheory
open scoped ENNReal

noncomputable section

theorem reverseLastPassage_eq_lastPassage_reflect (m n : ℕ) (x : Rectangle m n) :
    reverseLastPassage m n x = lastPassage m n (reflectRectangle m n x) := by
  rw [lastPassage_eq_bottom_add_right, sweepRectangle_reflectRectangle]
  unfold reverseLastPassage reflectRectangle
  dsimp only [Function.comp_apply]
  rw [show (∑ i : Fin m, x.1 i.rev) = ∑ i : Fin m, x.1 i from Equiv.sum_comp Fin.revPerm _,
    show (∑ j : Fin n, ((rectangleBurkeEquiv m n).symm x).2.1 j.rev) =
      ∑ j : Fin n, ((rectangleBurkeEquiv m n).symm x).2.1 j from Equiv.sum_comp Fin.revPerm _]

theorem rectangleWeight_reflect (m n : ℕ) (p q d : ℝ≥0∞) (x : Rectangle m n) :
    rectangleWeight m n p q d (reflectRectangle m n x) = rectangleWeight m n p q d x := by
  unfold rectangleWeight reflectRectangle
  dsimp only [Function.comp_apply]
  rw [show (∏ i : Fin m, geometricWeight p (x.1 i.rev)) =
      ∏ i : Fin m, geometricWeight p (x.1 i) from
        Equiv.prod_comp Fin.revPerm (fun i : Fin m => geometricWeight p (x.1 i)),
    show (∏ j : Fin n, geometricWeight q (x.2.1 j.rev)) =
      ∏ j : Fin n, geometricWeight q (x.2.1 j) from
        Equiv.prod_comp Fin.revPerm (fun j : Fin n => geometricWeight q (x.2.1 j))]
  have hrow (j : Fin n) : (∏ i : Fin m, geometricWeight d (x.2.2 j.rev i.rev)) =
      ∏ i : Fin m, geometricWeight d (x.2.2 j.rev i) :=
    Equiv.prod_comp Fin.revPerm (fun i : Fin m => geometricWeight d (x.2.2 j.rev i))
  simp_rw [hrow]
  rw [show (∏ j : Fin n, ∏ i : Fin m, geometricWeight d (x.2.2 j.rev i)) =
      ∏ j : Fin n, ∏ i : Fin m, geometricWeight d (x.2.2 j i) from
        Equiv.prod_comp Fin.revPerm (fun j : Fin n => ∏ i : Fin m, geometricWeight d (x.2.2 j i))]

theorem rectangleLaw_map_reflect (m n : ℕ) (p q d : ℝ≥0∞) :
    (rectangleLaw m n p q d).map (reflectRectangle m n) = rectangleLaw m n p q d := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (measurable_of_countable _), lintegral_rectangleLaw, lintegral_rectangleLaw]
  calc
    _ = ∑' x, rectangleWeight m n p q d (reflectRectangle m n x) * f (reflectRectangle m n x) :=
      tsum_congr (fun x => by rw [rectangleWeight_reflect])
    _ = _ := (reflectRectangleEquiv m n).tsum_eq (fun x : Rectangle m n =>
      rectangleWeight m n p q d x * f x)

/-- The exact tilted height law expressed as an ordinary forward
last-passage law with the two inverse-complementary boundary factors. -/
theorem lastPassage_tilt_map_forward (m n : ℕ) (p q θ : ℝ≥0∞) (hpθ : θ * p < 1)
    (hqθ : θ * q < 1) :
    ((rectangleLaw m n p q ((θ * p) * q)).withDensity (fun x => θ ^ lastPassage m n x)).map
      (lastPassage m n) =
      (geometricTiltFactor p θ ^ m * geometricTiltFactor q θ ^ n) •
        (rectangleLaw m n (θ * p) (θ * q) ((θ * p) * q)).map (lastPassage m n) := by
  rw [lastPassage_tilt_map m n p q θ hpθ hqθ,
    show reverseLastPassage m n = lastPassage m n ∘ reflectRectangle m n from
      funext (reverseLastPassage_eq_lastPassage_reflect m n),
    ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _), rectangleLaw_map_reflect]

end

end SixVertexJams.GeometricLPP

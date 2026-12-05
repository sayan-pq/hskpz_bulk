module

public import HalfSpaceKPZ.Polymer.OConnellYorPitmanPair
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Finite-window inversion of an adjacent geometric Pitman transform -/

public section

open MeasureTheory Real Set
open scoped Interval

namespace HalfSpaceKPZ.Polymer

theorem oyPitmanGapIntegral_add (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (p : ℕ) (s t u : ℝ) :
    oyPitmanGapIntegral β f p s t + oyPitmanGapIntegral β f p t u =
      oyPitmanGapIntegral β f p s u := by
  have h : Continuous (fun v ↦ exp (β*(f (p+1) v-f p v))) :=
    continuous_exp.comp (continuous_const.mul ((f (p+1)).continuous.sub (f p).continuous))
  exact intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)

theorem strictMono_oyPitmanGapIntegral (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (p : ℕ) (s : ℝ) :
    StrictMono (oyPitmanGapIntegral β f p s) := by
  intro t u htu
  have h := oyPitmanGapIntegral_add β f p s t u
  have h' := oyPitmanGapIntegral_pos β f p htu
  linarith

theorem continuous_oyPitmanGapIntegral (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (p : ℕ) (s : ℝ) :
    Continuous (oyPitmanGapIntegral β f p s) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_oyPitmanGapIntegral β f p s u).continuousAt

private theorem oyPitmanGapIntegral_self (β : ℝ) (f : ℕ → C(ℝ,ℝ)) (p : ℕ) (s : ℝ) :
    oyPitmanGapIntegral β f p s s = 0 :=
  intervalIntegral.integral_same

/-- Move a continuous height increment from one member of an adjacent
pair to the other, leaving every other coordinate fixed. -/
@[expose] def oyPitmanShift (f : ℕ → C(ℝ,ℝ)) (p : ℕ) (H : C(ℝ,ℝ)) (i : ℕ) : C(ℝ,ℝ) :=
  if i = p then f i + H else if i = p+1 then f i - H else f i

@[simp] theorem oyPitmanShift_lower (f : ℕ → C(ℝ,ℝ)) (p : ℕ) (H : C(ℝ,ℝ)) (x : ℝ) :
    oyPitmanShift f p H p x = f p x+H x := by
  simp [oyPitmanShift]

@[simp] theorem oyPitmanShift_upper (f : ℕ → C(ℝ,ℝ)) (p : ℕ) (H : C(ℝ,ℝ)) (x : ℝ) :
    oyPitmanShift f p H (p+1) x = f (p+1) x-H x := by
  simp [oyPitmanShift]

/-- The primitive with a strictly positive value already present at
the left endpoint. -/
@[expose] noncomputable def oyPitmanPrimitive (f : ℕ → C(ℝ,ℝ)) (p : ℕ) (s α x : ℝ) : ℝ :=
  α+oyPitmanGapIntegral 1 f p s x

/-- Reciprocal hidden state recovered from the output gap and its
initial reciprocal. -/
@[expose] noncomputable def oyPitmanReciprocal (g : ℕ → C(ℝ,ℝ)) (p : ℕ) (s u x : ℝ) : ℝ :=
  u-oyPitmanGapIntegral 1 g p s x

theorem oyPitmanPrimitive_pos (f : ℕ → C(ℝ,ℝ)) (p : ℕ) {s α x : ℝ}
    (hα : 0 < α) (hx : s ≤ x) : 0 < oyPitmanPrimitive f p s α x := by
  have h := (strictMono_oyPitmanGapIntegral 1 f p s).monotone hx
  rw [oyPitmanGapIntegral_self] at h
  exact add_pos_of_pos_of_nonneg hα h

/-- The reciprocal stays positive throughout the closed window exactly
when it is positive at its right endpoint. -/
theorem oyPitmanReciprocal_pos_iff (g : ℕ → C(ℝ,ℝ)) (p : ℕ) {s t u : ℝ} (hst : s ≤ t) :
    (∀ x ∈ Icc s t, 0 < oyPitmanReciprocal g p s u x) ↔
      oyPitmanGapIntegral 1 g p s t < u := by
  constructor
  · intro h
    exact sub_pos.mp (h t ⟨hst,le_rfl⟩)
  · intro h x hx
    exact sub_pos.mpr (((strictMono_oyPitmanGapIntegral 1 g p s).monotone hx.2).trans_lt h)

/-- The geometric transform with an initial primitive `α > 0`.
The formula is used at every time at or after `s`. -/
@[expose] noncomputable def oyPitmanForwardPair (f : ℕ → C(ℝ,ℝ)) (p : ℕ) (s : ℝ)
    {α : ℝ} (hα : 0 < α) : ℕ → C(ℝ,ℝ) :=
  oyPitmanShift f p
    ⟨fun x ↦ log (oyPitmanPrimitive f p s α (max s x)),
      ((continuous_const.add (continuous_oyPitmanGapIntegral 1 f p s)).comp
        (continuous_const.max continuous_id)).log fun _ ↦
          (oyPitmanPrimitive_pos f p hα (le_max_left _ _)).ne'⟩

/-- Recover the input pair on the window from the output pair and an
admissible initial reciprocal `u`. -/
@[expose] noncomputable def oyPitmanInversePair (g : ℕ → C(ℝ,ℝ)) (p : ℕ) {s t : ℝ} (hst : s ≤ t)
    {u : ℝ} (hu : oyPitmanGapIntegral 1 g p s t < u) : ℕ → C(ℝ,ℝ) :=
  oyPitmanShift g p
    ⟨fun x ↦ log (oyPitmanReciprocal g p s u (max s (min t x))),
      ((continuous_const.sub (continuous_oyPitmanGapIntegral 1 g p s)).comp
        (continuous_const.max (continuous_const.min continuous_id))).log fun _ ↦
          ((oyPitmanReciprocal_pos_iff g p hst).2 hu _ ⟨le_max_left _ _,
            max_le hst (min_le_left _ _)⟩).ne'⟩



end HalfSpaceKPZ.Polymer

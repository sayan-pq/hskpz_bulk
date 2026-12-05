module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The local moves of geometric RSK -/

public section

open Filter MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

/-- Input weights and geometric RSK entries are strictly positive. -/
abbrev PositiveWeight := {x : ℝ // 0 < x}

/-- The four entries of an interior local move. -/
@[ext] structure GRSKSquare where
  nw : PositiveWeight
  ne : PositiveWeight
  sw : PositiveWeight
  se : PositiveWeight

private noncomputable def grskCorner (x : GRSKSquare) : PositiveWeight :=
  ⟨(x.ne.val * x.sw.val) / (x.nw.val * (x.ne.val + x.sw.val)), by
    exact div_pos (mul_pos x.ne.property x.sw.property)
      (mul_pos x.nw.property (add_pos x.ne.property x.sw.property))⟩

private noncomputable def grskSquareForward (x : GRSKSquare) : GRSKSquare :=
  ⟨grskCorner x, x.ne, x.sw,
    ⟨x.se.val * (x.ne.val + x.sw.val), mul_pos x.se.property (add_pos x.ne.property x.sw.property)⟩⟩

private noncomputable def grskSquareBackward (x : GRSKSquare) : GRSKSquare :=
  ⟨grskCorner x, x.ne, x.sw,
    ⟨x.se.val / (x.ne.val + x.sw.val), div_pos x.se.property (add_pos x.ne.property x.sw.property)⟩⟩

private theorem grskCorner_involutive (x : GRSKSquare) :
    grskCorner (grskSquareForward x) = x.nw ∧ grskCorner (grskSquareBackward x) = x.nw := by
  have hb := x.ne.property.ne'
  have hc := x.sw.property.ne'
  have ha := x.nw.property.ne'
  have hs := (add_pos x.ne.property x.sw.property).ne'
  constructor <;> apply Subtype.ext <;> simp only [grskCorner, grskSquareForward, grskSquareBackward] <;>
    field_simp [hb, hc, ha, hs]

/-- The interior move sends the northwest entry to bc/(a(b+c)) and the
southeast entry to d(b+c), leaving the other two entries fixed. -/
noncomputable def grskSquareMove : GRSKSquare ≃ GRSKSquare where
  toFun := grskSquareForward
  invFun := grskSquareBackward
  left_inv x := by
    refine GRSKSquare.ext ?_ rfl rfl ?_
    · exact (grskCorner_involutive x).1
    · exact Subtype.ext (mul_div_cancel_right₀ x.se.val (add_pos x.ne.property x.sw.property).ne')
  right_inv x := by
    refine GRSKSquare.ext ?_ rfl rfl ?_
    · exact (grskCorner_involutive x).2
    · exact Subtype.ext (div_mul_cancel₀ x.se.val (add_pos x.ne.property x.sw.property).ne')

@[simp] theorem grskSquareMove_nw (x : GRSKSquare) :
    (grskSquareMove x).nw.val = x.ne.val * x.sw.val / (x.nw.val * (x.ne.val + x.sw.val)) := by rfl

@[simp] theorem grskSquareMove_ne (x : GRSKSquare) : (grskSquareMove x).ne = x.ne := by rfl

@[simp] theorem grskSquareMove_sw (x : GRSKSquare) : (grskSquareMove x).sw = x.sw := by rfl

@[simp] theorem grskSquareMove_se (x : GRSKSquare) :
    (grskSquareMove x).se.val = x.se.val * (x.ne.val + x.sw.val) := by rfl

/-- The boundary move multiplies a cell by its preceding cell on the same
edge, and its inverse divides by that preceding cell. -/
noncomputable def grskBoundaryMove (weight : PositiveWeight) : PositiveWeight ≃ PositiveWeight where
  toFun x := ⟨x.val * weight.val, mul_pos x.property weight.property⟩
  invFun x := ⟨x.val / weight.val, div_pos x.property weight.property⟩
  left_inv x := Subtype.ext (mul_div_cancel_right₀ x.val weight.property.ne')
  right_inv x := Subtype.ext (div_mul_cancel₀ x.val weight.property.ne')

@[simp] theorem grskBoundaryMove_apply (weight x : PositiveWeight) :
    (grskBoundaryMove weight x).val = x.val * weight.val := by rfl

/-- Logarithmic coordinates with the unchanged pair first, followed by the
northwest and southeast entries. -/
@[expose] noncomputable def grskSquareLogs (x : GRSKSquare) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((log x.ne.val, log x.sw.val), (log x.nw.val, log x.se.val))

/-- The interior move in log coordinates is a reflection and translation
in each fiber over the two unchanged coordinates. -/
@[expose] noncomputable def grskLogSquareMove (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    (ℝ × ℝ) × (ℝ × ℝ) :=
  let u := log (exp x.1.1 + exp x.1.2)
  (x.1, (x.1.1 + x.1.2 - u - x.2.1, x.2.2 + u))

theorem grskSquareLogs_move (x : GRSKSquare) :
    grskSquareLogs (grskSquareMove x) = grskLogSquareMove (grskSquareLogs x) := by
  have ha := x.nw.property
  have hb := x.ne.property
  have hc := x.sw.property
  have hd := x.se.property
  have hs := add_pos hb hc
  rw [grskSquareLogs, grskLogSquareMove, grskSquareLogs]
  simp only [grskSquareMove_ne, grskSquareMove_sw, grskSquareMove_nw, grskSquareMove_se,
    exp_log hb, exp_log hc, Prod.mk.injEq, true_and]
  constructor
  · rw [log_div (mul_pos hb hc).ne' (mul_pos ha hs).ne', log_mul hb.ne' hc.ne', log_mul ha.ne' hs.ne']
    ring
  · exact log_mul hd.ne' hs.ne'

theorem grskBoundaryMove_log (weight x : PositiveWeight) :
    log (grskBoundaryMove weight x).val = log x.val + log weight.val :=
  log_mul x.property.ne' weight.property.ne'

end HalfSpaceKPZ.Polymer

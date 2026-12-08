import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Row free energy and the phase function

Here `q = c² / b²`. This file formalizes the row free energy in (1.3)–(1.4),
the double critical point equations (1.6)–(1.10), the derivative identities in
(3.18) and (3.21), and the scaling identities (1.11) and (3.23).

The phase identities state their differentiability and monotonicity hypotheses
for an arbitrary boundary free energy.
-/

namespace SixVertexJams

open scoped Interval Topology

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- The row free energy Λ of (1.3). -/
def rowEnergy (q u : ℝ) : ℝ :=
  Real.log (1 + q / (Real.exp u - 1))

/-- The slope v of the free row walk. -/
def rowSlope (q u : ℝ) : ℝ :=
  q * Real.exp u / ((Real.exp u - 1) * (Real.exp u - 1 + q))

/-- The variance ν of the free row walk, written as a rational function of exp u. -/
def rowVariance (q u : ℝ) : ℝ :=
  q * Real.exp u * (Real.exp u ^ 2 + q - 1) /
    ((Real.exp u - 1) ^ 2 * (Real.exp u - 1 + q) ^ 2)

private theorem exp_sub_one_pos {u : ℝ} (hu : 0 < u) : 0 < Real.exp u - 1 := by
  have h : Real.exp 0 < Real.exp u := Real.exp_lt_exp.mpr hu
  simpa [sub_pos] using h

theorem rowEnergy_pos {q u : ℝ} (hq : 0 < q) (hu : 0 < u) :
    0 < rowEnergy q u := by
  unfold rowEnergy
  exact Real.log_pos (lt_add_of_pos_right _ (div_pos hq (exp_sub_one_pos hu)))

theorem rowSlope_pos {q u : ℝ} (hq : 0 < q) (hu : 0 < u) :
    0 < rowSlope q u := by
  have hd := exp_sub_one_pos hu
  unfold rowSlope
  exact div_pos (mul_pos hq (Real.exp_pos u)) (mul_pos hd (add_pos hd hq))

theorem rowVariance_pos {q u : ℝ} (hq : 0 < q) (hu : 0 < u) :
    0 < rowVariance q u := by
  have hd := exp_sub_one_pos hu
  have hfactor : 0 < Real.exp u ^ 2 + q - 1 := by
    nlinarith [sq_nonneg (Real.exp u - 1)]
  unfold rowVariance
  exact div_pos (mul_pos (mul_pos hq (Real.exp_pos u)) hfactor)
    (mul_pos (pow_pos hd 2) (pow_pos (add_pos hd hq) 2))

theorem exp_rowEnergy {q u : ℝ} (hq : 0 < q) (hu : 0 < u) :
    Real.exp (rowEnergy q u) = 1 + q / (Real.exp u - 1) := by
  unfold rowEnergy
  exact Real.exp_log (by linarith [div_pos hq (exp_sub_one_pos hu)])

theorem rowEnergy_relation {q u : ℝ} (hq : 0 < q) (hu : 0 < u) :
    (Real.exp u - 1) * (Real.exp (rowEnergy q u) - 1) = q := by
  rw [exp_rowEnergy hq hu]
  calc
    (Real.exp u - 1) * (1 + q / (Real.exp u - 1) - 1) =
      q / (Real.exp u - 1) * (Real.exp u - 1) := by ring
    _ = q := div_mul_cancel₀ q (ne_of_gt (exp_sub_one_pos hu))

/-- Λ is an involution on the positive half-line. -/
theorem rowEnergy_involution {q u : ℝ} (hq : 0 < q) (hu : 0 < u) :
    rowEnergy q (rowEnergy q u) = u := by
  have hdu := exp_sub_one_pos (rowEnergy_pos hq hu)
  have h : q / (Real.exp (rowEnergy q u) - 1) = Real.exp u - 1 := by
    apply (div_eq_iff (ne_of_gt hdu)).2
    exact (rowEnergy_relation hq hu).symm
  unfold rowEnergy at ⊢
  change Real.log (1 + q / (Real.exp (rowEnergy q u) - 1)) = u
  rw [h, show 1 + (Real.exp u - 1) = Real.exp u by ring, Real.log_exp]

/-- The derivative of the row free energy is minus the free row slope. -/
theorem hasDerivAt_rowEnergy {q u : ℝ} (hq : 0 < q) (hu : 0 < u) :
    HasDerivAt (rowEnergy q) (-rowSlope q u) u := by
  have hd := exp_sub_one_pos hu
  have hb : 0 < 1 + q / (Real.exp u - 1) := by
    linarith [div_pos hq hd]
  have hExp := Real.hasDerivAt_exp u
  have hArg :=
    ((hasDerivAt_const u q).fun_div (hExp.sub_const 1) (ne_of_gt hd)).const_add 1
  have hLog := hArg.log (ne_of_gt hb)
  unfold rowEnergy
  convert hLog using 1
  unfold rowSlope
  have hfrac : 1 + q / (Real.exp u - 1) = (Real.exp u - 1 + q) / (Real.exp u - 1) := by
    field_simp [ne_of_gt hd]
  simp only [zero_mul, zero_sub]
  rw [hfrac]
  field_simp [ne_of_gt hd, ne_of_gt (add_pos hd hq)]

/-- The slope derivative is minus the free row variance. -/
theorem hasDerivAt_rowSlope {q u : ℝ} (hq : 0 < q) (hu : 0 < u) :
    HasDerivAt (rowSlope q) (-rowVariance q u) u := by
  have hd := exp_sub_one_pos hu
  have hdq := add_pos hd hq
  have hExp := Real.hasDerivAt_exp u
  have hDenom := (hExp.sub_const 1).fun_mul ((hExp.sub_const 1).add_const q)
  have hDiv := (hExp.const_mul q).fun_div hDenom (ne_of_gt (mul_pos hd hdq))
  unfold rowSlope
  convert hDiv using 1
  unfold rowVariance
  field_simp [ne_of_gt hd, ne_of_gt hdq]
  ring

theorem deriv_rowEnergy {q u : ℝ} (hq : 0 < q) (hu : 0 < u) :
    deriv (rowEnergy q) u = -rowSlope q u :=
  (hasDerivAt_rowEnergy hq hu).deriv

theorem deriv_rowSlope {q u : ℝ} (hq : 0 < q) (hu : 0 < u) :
    deriv (rowSlope q) u = -rowVariance q u :=
  (hasDerivAt_rowSlope hq hu).deriv

theorem deriv_deriv_rowEnergy {q u : ℝ} (hq : 0 < q) (hu : 0 < u) :
    deriv (deriv (rowEnergy q)) u = rowVariance q u := by
  have hEq : deriv (rowEnergy q) =ᶠ[𝓝 u] (fun z => -rowSlope q z) := by
    filter_upwards [Ioi_mem_nhds hu] with z hz
    exact deriv_rowEnergy hq hz
  rw [hEq.deriv_eq]
  simpa using (hasDerivAt_rowSlope hq hu).fun_neg.deriv

theorem differentiableAt_rowVariance {q u : ℝ} (hq : 0 < q) (hu : 0 < u) :
    DifferentiableAt ℝ (rowVariance q) u := by
  have hd := exp_sub_one_pos hu
  unfold rowVariance
  apply DifferentiableAt.fun_div
  · fun_prop
  · fun_prop
  · exact ne_of_gt (mul_pos (pow_pos hd 2) (pow_pos (add_pos hd hq) 2))

theorem rowEnergy_strictAntiOn {q : ℝ} (hq : 0 < q) :
    StrictAntiOn (rowEnergy q) (Set.Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro u hu
    exact (hasDerivAt_rowEnergy hq hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [isOpen_Ioi.interior_eq] at hu
    rw [deriv_rowEnergy hq hu]
    exact neg_lt_zero.mpr (rowSlope_pos hq hu)

theorem rowSlope_strictAntiOn {q : ℝ} (hq : 0 < q) :
    StrictAntiOn (rowSlope q) (Set.Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro u hu
    exact (hasDerivAt_rowSlope hq hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [isOpen_Ioi.interior_eq] at hu
    rw [deriv_rowSlope hq hu]
    exact neg_lt_zero.mpr (rowVariance_pos hq hu)

/-- The tangent line at a fixed height as a function of its parameter. -/
def tangentLine (q : ℝ) (F₁ : ℝ → ℝ) (y u : ℝ) : ℝ :=
  F₁ u + rowSlope q u * y

/-- The phase Φ for a boundary free energy F. -/
def phase (q : ℝ) (F : ℝ → ℝ) (x y u : ℝ) : ℝ :=
  F u - x * u - y * rowEnergy q u

/-- The free-energy symmetry (3.20) gives the reflected phase identity. -/
theorem phase_reflection {q x y u C : ℝ} {F : ℝ → ℝ}
    (hq : 0 < q) (hu : 0 < u)
    (hF : F u + F (rowEnergy q u) = u + rowEnergy q u + C) :
    phase q F x y u + phase q F (1 - y) (1 - x) (rowEnergy q u) = C := by
  simp only [phase, rowEnergy_involution hq hu]
  linarith

/-- The envelope height when F₂ specifies the second derivative of F. -/
def arcticHeight (q : ℝ) (F₂ : ℝ → ℝ) (u : ℝ) : ℝ :=
  F₂ u / rowVariance q u

/-- The envelope abscissa when F₁ and F₂ specify the derivatives of F. -/
def arcticAbscissa (q : ℝ) (F₁ F₂ : ℝ → ℝ) (u : ℝ) : ℝ :=
  tangentLine q F₁ (arcticHeight q F₂ u) u

/-- Equation (1.8). -/
theorem hasDerivAt_phase {q x y u : ℝ} {F : ℝ → ℝ} {F₁u : ℝ}
    (hq : 0 < q) (hu : 0 < u) (hF : HasDerivAt F F₁u u) :
    HasDerivAt (phase q F x y) (tangentLine q (fun _ => F₁u) y u - x) u := by
  have h :=
    (hF.fun_sub ((hasDerivAt_id' u).const_mul x)).fun_sub
      ((hasDerivAt_rowEnergy hq hu).const_mul y)
  unfold phase
  convert h using 1
  simp [tangentLine]
  ring

/-- The derivative of the tangent line in its parameter at a fixed height. -/
theorem hasDerivAt_tangentLine {q y u : ℝ} {F₁ : ℝ → ℝ} {F₂u : ℝ}
    (hq : 0 < q) (hu : 0 < u) (hF₁ : HasDerivAt F₁ F₂u u) :
    HasDerivAt (tangentLine q F₁ y) (F₂u - y * rowVariance q u) u := by
  have h := hF₁.fun_add ((hasDerivAt_rowSlope hq hu).mul_const y)
  unfold tangentLine
  convert h using 1
  ring

theorem arcticHeight_mul_variance {q u : ℝ} {F₂ : ℝ → ℝ}
    (hq : 0 < q) (hu : 0 < u) :
    arcticHeight q F₂ u * rowVariance q u = F₂ u :=
  div_mul_cancel₀ _ (ne_of_gt (rowVariance_pos hq hu))

/-- The two equations of (1.9) have the unique solution (1.10). -/
theorem double_critical_iff {q x y u : ℝ} {F₁ F₂ : ℝ → ℝ}
    (hq : 0 < q) (hu : 0 < u) :
    (tangentLine q F₁ y u - x = 0 ∧ F₂ u - y * rowVariance q u = 0) ↔
      (x = arcticAbscissa q F₁ F₂ u ∧ y = arcticHeight q F₂ u) := by
  have hv := ne_of_gt (rowVariance_pos hq hu)
  constructor
  · rintro ⟨hx, hy⟩
    have hy' : y = arcticHeight q F₂ u := by
      apply (eq_div_iff hv).2
      linarith
    exact ⟨by simpa [arcticAbscissa, hy'] using (sub_eq_zero.mp hx).symm, hy'⟩
  · rintro ⟨rfl, rfl⟩
    simp [arcticAbscissa, arcticHeight_mul_variance hq hu]

/-- The free-energy symmetry (3.20) gives the envelope symmetry (3.19). -/
theorem arctic_reflection {q u C : ℝ} {F F₁ F₂ : ℝ → ℝ}
    (hq : 0 < q) (hu : 0 < u)
    (hF : ∀ z > 0, HasDerivAt F (F₁ z) z)
    (hF₁ : ∀ z > 0, HasDerivAt F₁ (F₂ z) z)
    (hSym : ∀ z > 0, F z + F (rowEnergy q z) = z + rowEnergy q z + C) :
    arcticAbscissa q F₁ F₂ (rowEnergy q u) = 1 - arcticHeight q F₂ u ∧
      arcticHeight q F₂ (rowEnergy q u) = 1 - arcticAbscissa q F₁ F₂ u := by
  let x := arcticAbscissa q F₁ F₂ u
  let y := arcticHeight q F₂ u
  let A := phase q F x y
  let B := phase q F (1 - y) (1 - x)
  let A₁ := fun z => tangentLine q F₁ y z - x
  let B₁ := fun z => tangentLine q F₁ (1 - x) z - (1 - y)
  let A₂ := fun z => F₂ z - y * rowVariance q z
  let B₂ := fun z => F₂ z - (1 - x) * rowVariance q z
  have hA (z : ℝ) (hz : 0 < z) : HasDerivAt A (A₁ z) z :=
    hasDerivAt_phase hq hz (hF z hz)
  have hB (z : ℝ) (hz : 0 < z) : HasDerivAt B (B₁ z) z :=
    hasDerivAt_phase hq hz (hF z hz)
  have hA₁ (z : ℝ) (hz : 0 < z) : HasDerivAt A₁ (A₂ z) z :=
    (hasDerivAt_tangentLine hq hz (hF₁ z hz)).sub_const x
  have hB₁ (z : ℝ) (hz : 0 < z) : HasDerivAt B₁ (B₂ z) z :=
    (hasDerivAt_tangentLine hq hz (hF₁ z hz)).sub_const (1 - y)
  have hD (z : ℝ) (hz : 0 < z) : A₁ z + B₁ (rowEnergy q z) * (-rowSlope q z) = 0 := by
    have hLambda := hasDerivAt_rowEnergy hq hz
    have hcomp := (hB (rowEnergy q z) (rowEnergy_pos hq hz)).comp z hLambda
    have hEq : (fun w => A w + B (rowEnergy q w)) =ᶠ[𝓝 z] fun _ => C := by
      filter_upwards [Ioi_mem_nhds hz] with w hw
      exact phase_reflection hq hw (hSym w hw)
    exact ((hA z hz).fun_add hcomp).unique
      ((hasDerivAt_const z C).congr_of_eventuallyEq hEq)
  have hAcrit : A₁ u = 0 ∧ A₂ u = 0 :=
    (double_critical_iff hq hu).2 ⟨rfl, rfl⟩
  have hLambda_pos := rowEnergy_pos hq hu
  have hSlope_ne := neg_ne_zero.mpr (ne_of_gt (rowSlope_pos hq hu))
  have hBcrit₁ : B₁ (rowEnergy q u) = 0 := by
    have heq := hD u hu
    rw [hAcrit.1, zero_add] at heq
    exact (mul_eq_zero.mp heq).resolve_right hSlope_ne
  have hEq : (fun z => A₁ z + B₁ (rowEnergy q z) * (-rowSlope q z)) =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hu] with z hz
    exact hD z hz
  have hcomp := (hB₁ (rowEnergy q u) hLambda_pos).comp u (hasDerivAt_rowEnergy hq hu)
  have hProd := hcomp.fun_mul (hasDerivAt_rowSlope hq hu).fun_neg
  have hDiff := (hA₁ u hu).fun_add hProd
  have hProductZero : B₂ (rowEnergy q u) * (-rowSlope q u) * (-rowSlope q u) = 0 := by
    simpa only [Function.comp_apply, hAcrit.2, hBcrit₁, zero_mul, add_zero, zero_add] using
      hDiff.unique ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hEq)
  have hBcrit₂ : B₂ (rowEnergy q u) = 0 := by
    have hFirst := (mul_eq_zero.mp hProductZero).resolve_right hSlope_ne
    exact (mul_eq_zero.mp hFirst).resolve_right hSlope_ne
  have h := (double_critical_iff hq hLambda_pos).1 ⟨hBcrit₁, hBcrit₂⟩
  exact ⟨h.1.symm, h.2.symm⟩

/-- Equation (3.18) for x'(u). -/
theorem hasDerivAt_arcticAbscissa {q u y₁ : ℝ} {F₁ F₂ : ℝ → ℝ}
    (hq : 0 < q) (hu : 0 < u)
    (hF₁ : HasDerivAt F₁ (F₂ u) u)
    (hy : HasDerivAt (arcticHeight q F₂) y₁ u) :
    HasDerivAt (arcticAbscissa q F₁ F₂) (rowSlope q u * y₁) u := by
  have h := hF₁.fun_add ((hasDerivAt_rowSlope hq hu).fun_mul hy)
  unfold arcticAbscissa tangentLine
  convert h using 1
  linarith [arcticHeight_mul_variance (F₂ := F₂) hq hu]

/-- The centered phase Υ of (3.21). -/
def centeredPhase (q : ℝ) (F F₁ F₂ : ℝ → ℝ) (u k : ℝ) : ℝ :=
  phase q F (arcticAbscissa q F₁ F₂ u) (arcticHeight q F₂ u) (u + k) -
    phase q F (arcticAbscissa q F₁ F₂ u) (arcticHeight q F₂ u) u

/-- Equation (3.21) expresses the centered phase in terms of the two free-energy increments. -/
theorem centeredPhase_eq {q u k : ℝ} {F F₁ F₂ : ℝ → ℝ} :
    centeredPhase q F F₁ F₂ u k =
      (F (u + k) - F u - k) + (1 - arcticAbscissa q F₁ F₂ u) * k -
        arcticHeight q F₂ u * (rowEnergy q (u + k) - rowEnergy q u) := by
  unfold centeredPhase phase
  ring

/-- The first-order phase term vanishes at the envelope. -/
theorem hasDerivAt_centeredPhase_zero {q u : ℝ} {F F₁ F₂ : ℝ → ℝ}
    (hq : 0 < q) (hu : 0 < u) (hF : HasDerivAt F (F₁ u) u) :
    HasDerivAt (centeredPhase q F F₁ F₂ u) 0 0 := by
  have hphase := hasDerivAt_phase (x := arcticAbscissa q F₁ F₂ u)
    (y := arcticHeight q F₂ u) hq hu hF
  have hzero : tangentLine q (fun _ => F₁ u) (arcticHeight q F₂ u) u -
      arcticAbscissa q F₁ F₂ u = 0 := by
    simp [arcticAbscissa, tangentLine]
  rw [hzero] at hphase
  have hshift : HasDerivAt (fun k : ℝ => u + k) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add u
  have hphase' : HasDerivAt (phase q F (arcticAbscissa q F₁ F₂ u)
      (arcticHeight q F₂ u)) 0 (u + 0) := by simpa using hphase
  have hcomp := hphase'.comp 0 hshift
  unfold centeredPhase
  simpa only [Function.comp_def, zero_mul, id_eq] using
    hcomp.sub_const (phase q F (arcticAbscissa q F₁ F₂ u) (arcticHeight q F₂ u) u)

/-- The second derivative of the phase at a fixed envelope point. -/
theorem phase_second_at_arctic_point {q u w : ℝ} {F₁ F₂ : ℝ → ℝ}
    (hq : 0 < q) (hw : 0 < w) (hF₁ : HasDerivAt F₁ (F₂ w) w) :
    HasDerivAt (fun z => tangentLine q F₁ (arcticHeight q F₂ u) z -
        arcticAbscissa q F₁ F₂ u)
      (rowVariance q w * (arcticHeight q F₂ w - arcticHeight q F₂ u)) w := by
  have h := (hasDerivAt_tangentLine (y := arcticHeight q F₂ u) hq hw hF₁).sub_const
    (arcticAbscissa q F₁ F₂ u)
  convert h using 1
  linarith [arcticHeight_mul_variance (F₂ := F₂) hq hw]

/-- The cubic coefficient of the phase follows by differentiating Υ'' once. -/
theorem phase_third_at_arctic_point {q u y₁ : ℝ} {F₂ : ℝ → ℝ}
    (hq : 0 < q) (hu : 0 < u)
    (hy : HasDerivAt (arcticHeight q F₂) y₁ u) :
    HasDerivAt (fun z => rowVariance q z *
        (arcticHeight q F₂ z - arcticHeight q F₂ u))
      (rowVariance q u * y₁) u := by
  have hν := (differentiableAt_rowVariance hq hu).hasDerivAt
  simpa using hν.fun_mul (hy.sub_const (arcticHeight q F₂ u))

/-- The integral formula of Proposition 3.13. All integrals are oriented. -/
theorem centeredPhase_integral {q u k : ℝ} {F F₁ F₂ : ℝ → ℝ}
    (hq : 0 < q) (hu : 0 < u) (huk : 0 < u + k)
    (hF : ∀ z > 0, HasDerivAt F (F₁ z) z)
    (hF₁ : ∀ z > 0, HasDerivAt F₁ (F₂ z) z)
    (hy : ContinuousOn (arcticHeight q F₂) (Set.Ioi 0)) :
    centeredPhase q F F₁ F₂ u k =
      ∫ z in (0 : ℝ)..k, (k - z) * rowVariance q (u + z) *
        (arcticHeight q F₂ (u + z) - arcticHeight q F₂ u) := by
  let x := arcticAbscissa q F₁ F₂ u
  let y := arcticHeight q F₂ u
  let P := fun z => phase q F x y (u + z)
  let D := fun z => tangentLine q F₁ y (u + z) - x
  let f := fun z => (k - z) * D z + P z
  let f' := fun z => (k - z) * rowVariance q (u + z) * (arcticHeight q F₂ (u + z) - y)
  have hzpos (z : ℝ) (hz : z ∈ Set.uIcc 0 k) : 0 < u + z := by
    rcases Set.mem_uIcc.mp hz with ⟨hz, _⟩ | ⟨hz, _⟩ <;> linarith
  have hderiv (z : ℝ) (hz : z ∈ Set.uIcc 0 k) : HasDerivAt f (f' z) z := by
    have hz' := hzpos z hz
    have hshift := (hasDerivAt_id' z).const_add u
    have hP : HasDerivAt P (D z) z := by
      simpa only [P, D, tangentLine, Function.comp_def, mul_one] using
        (hasDerivAt_phase (x := x) (y := y) hq hz' (hF (u + z) hz')).comp z hshift
    have hD : HasDerivAt D (rowVariance q (u + z) * (arcticHeight q F₂ (u + z) - y)) z := by
      simpa only [D, x, y, Function.comp_def, mul_one] using
        (phase_second_at_arctic_point (u := u) hq hz' (hF₁ (u + z) hz')).comp z hshift
    have hf := (((hasDerivAt_id' z).const_sub k).fun_mul hD).fun_add hP
    unfold f f'
    convert hf using 1
    ring
  have hshiftc : ContinuousOn (fun z : ℝ => u + z) (Set.uIcc 0 k) :=
    (continuous_const.add continuous_id).continuousOn
  have hν : ContinuousOn (rowVariance q) (Set.Ioi 0) :=
    fun _ hz => (differentiableAt_rowVariance hq hz).continuousAt.continuousWithinAt
  have hc₁ : ContinuousOn (fun z : ℝ => k - z) (Set.uIcc 0 k) :=
    (continuous_const.sub continuous_id).continuousOn
  have hmap : Set.MapsTo (fun z : ℝ => u + z) (Set.uIcc 0 k) (Set.Ioi 0) :=
    fun z hz => hzpos z hz
  have hc : ContinuousOn f' (Set.uIcc 0 k) :=
    (hc₁.mul (hν.comp hshiftc hmap)).mul ((hy.comp hshiftc hmap).sub continuousOn_const)
  change P k - phase q F x y u = ∫ z in (0 : ℝ)..k, f' z
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc.intervalIntegrable]
  simp [f, P, D, x, y, arcticAbscissa]

private theorem lt_of_pos_derivative {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hf' : ∀ z ∈ Set.Ioo a b, HasDerivAt f (f' z) z)
    (hpos : ∀ z ∈ Set.Ioo a b, 0 < f' z) :
    f a < f b := by
  obtain ⟨z, hz, hs⟩ := exists_hasDerivAt_eq_slope f f' hab hf hf'
  have h := hpos z hz
  rw [hs] at h
  exact sub_pos.mp (by simpa using (lt_div_iff₀ (sub_pos.mpr hab)).mp h)

/-- At a fixed envelope height the tangent line is uniquely minimized at its envelope parameter.
This uses the strict increase of the envelope height. -/
theorem tangentLine_at_arcticHeight_gt {q u w : ℝ} {F₁ F₂ : ℝ → ℝ}
    (hq : 0 < q) (hu : 0 < u) (hw : 0 < w) (huw : u ≠ w)
    (hF₁ : ∀ z > 0, HasDerivAt F₁ (F₂ z) z)
    (hy : StrictMonoOn (arcticHeight q F₂) (Set.Ioi 0)) :
    arcticAbscissa q F₁ F₂ u < tangentLine q F₁ (arcticHeight q F₂ u) w := by
  let f := tangentLine q F₁ (arcticHeight q F₂ u)
  let f' := fun z => rowVariance q z * (arcticHeight q F₂ z - arcticHeight q F₂ u)
  change f u < f w
  have hderiv (z : ℝ) (hz : 0 < z) : HasDerivAt f (f' z) z := by
    have h := hasDerivAt_tangentLine (y := arcticHeight q F₂ u) hq hz (hF₁ z hz)
    unfold f f'
    convert h using 1
    linarith [arcticHeight_mul_variance (F₂ := F₂) hq hz]
  rcases lt_or_gt_of_ne huw with hlt | hgt
  · exact lt_of_pos_derivative hlt
      (fun z hz => (hderiv z (hu.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => hderiv z (hu.trans hz.1))
      (fun z hz => mul_pos (rowVariance_pos hq (hu.trans hz.1))
        (sub_pos.mpr (hy hu (hu.trans hz.1) hz.1)))
  · have hneg : -f w < -f u := lt_of_pos_derivative (f := fun z => -f z)
      (f' := fun z => -f' z) hgt
      (fun z hz => (hderiv z (hw.trans_le hz.1)).fun_neg.continuousAt.continuousWithinAt)
      (fun z hz => (hderiv z (hw.trans hz.1)).fun_neg)
      (fun z hz => neg_pos.mpr (mul_neg_of_pos_of_neg (rowVariance_pos hq (hw.trans hz.1))
        (sub_neg.mpr (hy (hw.trans hz.1) hu hz.2))))
    linarith

/-- The centered phase has the sign of the increment, assuming increasing envelope height. -/
theorem centeredPhase_sign {q u k : ℝ} {F F₁ F₂ : ℝ → ℝ}
    (hq : 0 < q) (hu : 0 < u) (huk : 0 < u + k)
    (hF : ∀ z > 0, HasDerivAt F (F₁ z) z)
    (hF₁ : ∀ z > 0, HasDerivAt F₁ (F₂ z) z)
    (hy : StrictMonoOn (arcticHeight q F₂) (Set.Ioi 0)) :
    (0 < k → 0 < centeredPhase q F F₁ F₂ u k) ∧
      (k < 0 → centeredPhase q F F₁ F₂ u k < 0) := by
  let x := arcticAbscissa q F₁ F₂ u
  let y := arcticHeight q F₂ u
  let f := phase q F x y
  let f' := fun z => tangentLine q F₁ y z - x
  change (0 < k → 0 < f (u + k) - f u) ∧ (k < 0 → f (u + k) - f u < 0)
  have hderiv (z : ℝ) (hz : 0 < z) : HasDerivAt f (f' z) z :=
    hasDerivAt_phase hq hz (hF z hz)
  have hpos (z : ℝ) (hz : 0 < z) (huz : u ≠ z) : 0 < f' z :=
    sub_pos.mpr (tangentLine_at_arcticHeight_gt hq hu hz huz hF₁ hy)
  constructor
  · intro hk
    have hlt : u < u + k := by linarith
    exact sub_pos.mpr (lt_of_pos_derivative hlt
      (fun z hz => (hderiv z (hu.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => hderiv z (hu.trans hz.1)) (fun z hz => hpos z (hu.trans hz.1) hz.1.ne))
  · intro hk
    have hlt : u + k < u := by linarith
    exact sub_neg.mpr (lt_of_pos_derivative hlt
      (fun z hz => (hderiv z (huk.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => hderiv z (huk.trans hz.1)) (fun z hz => hpos z (huk.trans hz.1) hz.2.ne'))

/-- Equation (3.23) characterizes the positive vertical and horizontal scales.
The inputs are the variance ν and the height derivative y'. -/
theorem arctic_scales_iff {ν y₁ χ τ : ℝ} (hy : 0 < y₁) (hχ : 0 < χ) :
    (ν * τ = 2 * χ ^ 2 ∧ (-(ν / y₁)) * τ ^ 2 / (2 * χ) = -1) ↔
      (χ ^ 3 = ν * y₁ / 2 ∧ τ = y₁ / χ) := by
  have hy₀ := ne_of_gt hy
  have hχ₀ := ne_of_gt hχ
  have h₂χ : (2 : ℝ) * χ ≠ 0 := mul_ne_zero (by norm_num) hχ₀
  constructor
  · rintro ⟨hdiffusion, hcurvature⟩
    have hcurv := (div_eq_iff h₂χ).1 hcurvature
    have hquad : ν * τ ^ 2 = 2 * χ * y₁ := by
      field_simp [hy₀] at hcurv
      linarith
    have hτeq : τ = y₁ / χ := by
      apply (eq_div_iff hχ₀).2
      have hdiffτ : (ν * τ) * τ = (2 * χ ^ 2) * τ :=
        congrArg (fun z : ℝ => z * τ) hdiffusion
      have hcancel : 2 * χ * (τ * χ - y₁) = 0 := by
        linarith [hquad, hdiffτ]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left h₂χ)
    refine ⟨?_, hτeq⟩
    rw [hτeq] at hdiffusion
    field_simp [hχ₀] at hdiffusion
    linarith
  · rintro ⟨hcube, rfl⟩
    constructor
    · field_simp [hχ₀]
      linarith
    · have hscale : ν * y₁ = 2 * χ ^ 3 := by linarith
      apply (div_eq_iff h₂χ).2
      calc
        -(ν / y₁) * (y₁ / χ) ^ 2 = -(ν * y₁) / χ ^ 2 := by
          field_simp [hχ₀, hy₀]
        _ = -(2 * χ ^ 3) / χ ^ 2 := by rw [hscale]
        _ = -1 * (2 * χ) := by field_simp [hχ₀]

/-- The positive cube root in (1.11) gives a positive solution of (3.23). -/
theorem arctic_scales_exist {ν y₁ : ℝ} (hν : 0 < ν) (hy : 0 < y₁) :
    ∃ χ τ : ℝ, 0 < χ ∧ 0 < τ ∧
      ν * τ = 2 * χ ^ 2 ∧ (-(ν / y₁)) * τ ^ 2 / (2 * χ) = -1 := by
  let χ : ℝ := (ν * y₁ / 2) ^ ((3 : ℝ)⁻¹)
  have hbase : 0 < ν * y₁ / 2 := by positivity
  have hχ : 0 < χ := Real.rpow_pos_of_pos hbase _
  have hχcube : χ ^ 3 = ν * y₁ / 2 := by
    simpa [χ] using Real.rpow_inv_natCast_pow hbase.le (n := 3) (by decide)
  exact ⟨χ, y₁ / χ, hχ, div_pos hy hχ, (arctic_scales_iff hy hχ).2 ⟨hχcube, rfl⟩⟩

/-- Positive solutions of the scaling equations are unique. -/
theorem arctic_scales_unique {ν y₁ χ₁ χ₂ τ₁ τ₂ : ℝ} (hy : 0 < y₁)
    (hχ₁ : 0 < χ₁) (hχ₂ : 0 < χ₂)
    (h₁ : ν * τ₁ = 2 * χ₁ ^ 2 ∧ (-(ν / y₁)) * τ₁ ^ 2 / (2 * χ₁) = -1)
    (h₂ : ν * τ₂ = 2 * χ₂ ^ 2 ∧ (-(ν / y₁)) * τ₂ ^ 2 / (2 * χ₂) = -1) :
    χ₁ = χ₂ ∧ τ₁ = τ₂ := by
  obtain ⟨hcube₁, hτeq₁⟩ := (arctic_scales_iff hy hχ₁).1 h₁
  obtain ⟨hcube₂, hτeq₂⟩ := (arctic_scales_iff hy hχ₂).1 h₂
  have hfactor : 0 < χ₁ ^ 2 + χ₁ * χ₂ + χ₂ ^ 2 := by positivity
  have hmul : (χ₁ - χ₂) * (χ₁ ^ 2 + χ₁ * χ₂ + χ₂ ^ 2) = 0 := by
    linear_combination hcube₁ - hcube₂
  have hχeq : χ₁ = χ₂ := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (ne_of_gt hfactor))
  exact ⟨hχeq, by rw [hτeq₁, hτeq₂, hχeq]⟩

end

end SixVertexJams

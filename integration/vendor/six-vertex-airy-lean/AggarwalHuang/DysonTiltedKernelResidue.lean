import AggarwalHuang.DysonTiltedEntireResidue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The sine residue of the off-diagonal deformed Dyson kernel
-/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped ComplexConjugate

noncomputable section

theorem dysonTiltedContour_crossing_exp_integral {a u v β : ℝ}
    (hv : 0<v) (hv' : v<(1/16:ℝ)) (ha : a<u-1/16+v/2)
    (Γ : DysonEnclosingContour a (u+v/2))
    (hLeft : ∀ q∈Icc a (u-1/16+v/2), (Γ.upper.path q).re≤u-1/16+v/2)
    (hRight : ∀ q∈Icc (u-1/16+v/2) (u+v/2),
      Γ.upper.path q=(q:ℂ)+((2*(u+v/2-q):ℝ):ℂ)*I)
    (hConj : ∀ q, Γ.lower.path q=conj (Γ.upper.path q)) :
    Γ.integral (fun z => if dysonPairDescentReal u v z.im<z.re then
      Complex.exp ((β:ℂ)*(z-(u:ℂ))) else 0) =
      if β=0 then ((2*v:ℝ):ℂ)*I else ((2*Real.sin (β*v)/β:ℝ):ℂ)*I := by
  by_cases hβ : β=0
  · subst β
    rw [if_pos rfl]
    have h := dysonTiltedContour_crossing_integral_of_primitive hv hv' ha Γ hLeft hRight hConj
      (P:=fun _ => (1:ℂ)) (H:=fun z => z) continuous_const (fun z => hasDerivAt_id z)
    simp only [Complex.ofReal_zero,zero_mul,Complex.exp_zero] at ⊢
    rw [h]
    push_cast
    ring
  · rw [if_neg hβ]
    let P (z : ℂ) := Complex.exp ((β:ℂ)*(z-(u:ℂ)))
    let H (z : ℂ) := P z/(β:ℂ)
    have hH (z : ℂ) : HasDerivAt H (P z) z := by
      have h := (((hasDerivAt_id z).sub_const (u:ℂ)).const_mul (β:ℂ)).cexp.div_const (β:ℂ)
      convert h using 1 <;> simp only [H,P,id_eq,mul_one,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hβ)]
    have h := dysonTiltedContour_crossing_integral_of_primitive hv hv' ha Γ hLeft hRight hConj
      (P:=P) (H:=H) (by unfold P; fun_prop) hH
    rw [h]
    have hUpper : (β:ℂ)*(((u:ℂ)+(v:ℂ)*I)-(u:ℂ))=((β*v:ℝ):ℂ)*I := by push_cast; ring
    have hLower : (β:ℂ)*(((u:ℂ)-(v:ℂ)*I)-(u:ℂ))=((-β*v:ℝ):ℂ)*I := by push_cast; ring
    dsimp only [H,P]
    rw [hUpper,hLower,Complex.exp_mul_I,Complex.exp_mul_I]
    rw [← Complex.ofReal_sin (β*v),← Complex.ofReal_cos (β*v),
      ← Complex.ofReal_sin (-β*v),← Complex.ofReal_cos (-β*v)]
    simp only [neg_mul,Real.sin_neg,Real.cos_neg,
      Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring

/-- The gauged off-diagonal residue has the usual inverse-distance
bound, as well as the local density bound at coincident observations. -/
theorem norm_dysonTiltedContour_crossing_exp_integral_le {a u v β : ℝ}
    (hv : 0<v) (hv' : v<(1/16:ℝ)) (ha : a<u-1/16+v/2)
    (Γ : DysonEnclosingContour a (u+v/2))
    (hLeft : ∀ q∈Icc a (u-1/16+v/2), (Γ.upper.path q).re≤u-1/16+v/2)
    (hRight : ∀ q∈Icc (u-1/16+v/2) (u+v/2),
      Γ.upper.path q=(q:ℂ)+((2*(u+v/2-q):ℝ):ℂ)*I)
    (hConj : ∀ q, Γ.lower.path q=conj (Γ.upper.path q)) :
    let R := Γ.integral (fun z => if dysonPairDescentReal u v z.im<z.re then
      Complex.exp ((β:ℂ)*(z-(u:ℂ))) else 0)
    ‖R‖≤2*v ∧ (β≠0 → ‖R‖≤2/|β|) := by
  intro R
  have h := dysonTiltedContour_crossing_exp_integral hv hv' ha Γ hLeft hRight hConj (β:=β)
  change R=_ at h
  rw [h]
  by_cases hβ : β=0
  · rw [if_pos hβ]
    refine ⟨?_,fun hne => False.elim (hne hβ)⟩
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,
      abs_of_nonneg (by positivity : 0≤2*v)]
  · rw [if_neg hβ,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,
      abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hβP : 0 < |β| := abs_pos.mpr hβ
    have hSin := Real.abs_sin_le_abs (x:=β*v)
    rw [abs_mul,abs_of_pos hv] at hSin
    constructor
    · apply (div_le_iff₀ hβP).mpr
      nlinarith only [hSin]
    · intro _
      exact div_le_div_of_nonneg_right (by nlinarith only [Real.abs_sin_le_one (β*v)]) hβP.le

end
end AggarwalHuang

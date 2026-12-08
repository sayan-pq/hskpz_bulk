import AggarwalHuang.TallRectangleExactAspect

/-!
# The scale inequalities in Section 12.4

The bounds use the lower bound on the exponent of the preliminary
coupling and the effective reference aspect, whose exponent is
`(2/3) * 2^(-3000)`.
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

@[irreducible] private def dyadicExponent (r : ℕ) : ℝ := (2:ℝ)^(-(r:ℤ))

private theorem dyadicExponent_eq (r : ℕ) :
    dyadicExponent r = (2:ℝ)^(-(r:ℤ)) := by unfold dyadicExponent; rfl

private theorem dyadicExponent_250 : dyadicExponent 250 = (2:ℝ)^(-(250:ℤ)) := by
  simpa only [Nat.cast_ofNat] using dyadicExponent_eq 250

private theorem dyadicExponent_3000 : dyadicExponent 3000 = (2:ℝ)^(-(3000:ℤ)) := by
  simpa only [Nat.cast_ofNat] using dyadicExponent_eq 3000

private theorem dyadicExponent_4000 : dyadicExponent 4000 = (2:ℝ)^(-(4000:ℤ)) := by
  simpa only [Nat.cast_ofNat] using dyadicExponent_eq 4000

private theorem dyadicExponent_5000 : dyadicExponent 5000 = (2:ℝ)^(-(5000:ℤ)) := by
  simpa only [Nat.cast_ofNat] using dyadicExponent_eq 5000

private theorem tallRectangleChi_eq_dyadic : tallRectangleChi = dyadicExponent 5000 := by
  unfold tallRectangleChi
  exact dyadicExponent_5000.symm

private theorem tallReferenceAspect_eq_dyadic (q : ℕ) :
    tallExactReferenceAspect q = tallExactAspect q ^ (dyadicExponent 3000 * (2/3 : ℝ)) := by
  exact (tallExactReferenceAspect_eq q).trans
    (congrArg (fun e : ℝ => tallExactAspect q ^ (e * (2/3 : ℝ))) dyadicExponent_3000.symm)

private theorem dyadicExponent_pos (r : ℕ) : 0 < dyadicExponent r := by
  unfold dyadicExponent
  positivity

private theorem dyadicExponent_add (r s : ℕ) :
    dyadicExponent (r+s) = dyadicExponent r*dyadicExponent s := by
  unfold dyadicExponent
  rw [Nat.cast_add,neg_add,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]

private theorem dyadicExponent_strictAnti : StrictAnti dyadicExponent := by
  intro r s hrs
  unfold dyadicExponent
  apply zpow_lt_zpow_right₀ one_lt_two
  exact neg_lt_neg (by exact_mod_cast hrs)

private theorem referenceExponent_lower :
    dyadicExponent 3001 ≤ (dyadicExponent 3000)*(2/3:ℝ) := by
  rw [show (3001:ℕ) = 3000+1 by decide,dyadicExponent_add]
  apply mul_le_mul_of_nonneg_left _ (dyadicExponent_pos _).le
  norm_num [dyadicExponent]

set_option maxRecDepth 1500 in
/-- The effective reference aspect meets the preliminary coupling's
minimum aspect requirement (12.7) for the parameters of §12.4. -/
theorem tallExactReferenceAspect_preliminary_cutoff {q : ℕ} (hq : 1 ≤ q)
    {ζ : ℝ} (hζ : (2:ℝ)^(-(250:ℤ)) ≤ ζ) :
    (tallExactAspect q)^(4*(2:ℝ)^14*tallRectangleChi/ζ) ≤ tallExactReferenceAspect q := by
  have hζ' : dyadicExponent 250 ≤ ζ := dyadicExponent_250.symm ▸ hζ
  have hζpos : 0 < ζ := (dyadicExponent_pos 250).trans_le hζ'
  have hL := tallExactAspect_one_le hq
  rw [tallReferenceAspect_eq_dyadic, tallRectangleChi_eq_dyadic]
  apply Real.rpow_le_rpow_of_exponent_le hL
  have hN : 4*(2:ℝ)^14*dyadicExponent 5000 = dyadicExponent 4734*dyadicExponent 250 := by
    rw [← dyadicExponent_add,show (4734+250:ℕ)=4984 by decide,
      show (5000:ℕ)=16+4984 by decide,dyadicExponent_add]
    have h : 4*(2:ℝ)^14*dyadicExponent 16 = 1 := by norm_num [dyadicExponent]
    rw [← mul_assoc,h,one_mul]
  apply le_trans _ referenceExponent_lower
  rw [hN,div_le_iff₀ hζpos]
  exact mul_le_mul ((dyadicExponent_strictAnti.antitone) (by decide : 3001 ≤ 4734)) hζ'
    (dyadicExponent_pos _).le (dyadicExponent_pos _).le

/-- The preliminary coupling controls at least the required number of ranks. -/
theorem tallExactComparisonCount_le_preliminary {q : ℕ} (hq : 1 ≤ q) (k : ℕ)
    {ζ : ℝ} (hζ : (2:ℝ)^(-(250:ℤ)) ≤ ζ) :
    q^2*k ≤ ⌈(tallExactReferenceAspect q)^(3*ζ/2:ℝ)*(k:ℝ)⌉₊ := by
  rw [← tallExactAspect_comparisonCount,tallRectangleComparisonCount]
  apply Nat.ceil_mono
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [tallReferenceAspect_eq_dyadic,← Real.rpow_mul (zero_le_one.trans (tallExactAspect_one_le hq))]
  apply Real.rpow_le_rpow_of_exponent_le (tallExactAspect_one_le hq)
  rw [← dyadicExponent_4000]
  rw [show (dyadicExponent 3000*(2/3:ℝ))*(3*ζ/2) = dyadicExponent 3000*ζ by ring]
  exact (dyadicExponent_strictAnti.antitone (by decide : 3250 ≤ 4000)).trans
    (by rw [dyadicExponent_add 3000 250, dyadicExponent_250]; exact mul_le_mul_of_nonneg_left hζ (dyadicExponent_pos _).le)

set_option maxRecDepth 2000 in
/-- The preliminary coupling achieves the actual error in Theorem 12.4.
The profile argument also allows the weaker error `L^(-2^(-5000))`. -/
theorem tallExactReferenceAspect_preliminary_error {K : ℝ} (hK : 0 < K) :
    ∃ C > 1, ∀ q : ℕ, C ≤ tallExactAspect q →
      ∀ ζ ≥ (2:ℝ)^(-(250:ℤ)),
        K*(tallExactReferenceAspect q)^(-ζ/8:ℝ) ≤ (tallExactAspect q)^(-((2:ℝ)^(-(4000:ℤ)))) ∧
        K*(tallExactReferenceAspect q)^(-ζ/8:ℝ) ≤ tallRectangleCouplingError (tallExactAspect q) := by
  let a := dyadicExponent 4000
  let b := dyadicExponent 3254
  have hab : 0 < b-a := sub_pos.mpr (dyadicExponent_strictAnti (by decide : 3254 < 4000))
  refine ⟨max 2 (K^(b-a)⁻¹),one_lt_two.trans_le (le_max_left _ _),?_⟩
  intro q hq ζ hζ
  let L := tallExactAspect q
  have hL : 1 ≤ L := one_le_two.trans ((le_max_left _ _).trans hq)
  have hp : K ≤ L^(b-a) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hK.le _)
      ((le_max_right (2:ℝ) (K^(b-a)⁻¹)).trans hq) hab.le
    rwa [← Real.rpow_mul hK.le,inv_mul_cancel₀ hab.ne',Real.rpow_one] at h
  have hb : b ≤ (dyadicExponent 3000*(2/3:ℝ))*(ζ/8) := by
    change dyadicExponent 3254 ≤ _
    rw [show (3254:ℕ) = (3001+250)+3 by decide,dyadicExponent_add,dyadicExponent_add 3001 250,
      show dyadicExponent 3 = (8:ℝ)⁻¹ by norm_num [dyadicExponent],mul_assoc,← div_eq_mul_inv]
    have hζ' : dyadicExponent 250 ≤ ζ := dyadicExponent_250.symm ▸ hζ
    exact mul_le_mul referenceExponent_lower (div_le_div_of_nonneg_right hζ' (by norm_num))
      (div_nonneg (dyadicExponent_pos 250).le (by norm_num))
      (mul_nonneg (dyadicExponent_pos 3000).le (by norm_num))
  have hR : (tallExactReferenceAspect q)^(-ζ/8:ℝ) ≤ L^(-b) := by
    rw [tallReferenceAspect_eq_dyadic,← Real.rpow_mul (zero_le_one.trans hL)]
    apply Real.rpow_le_rpow_of_exponent_le hL
    linarith only [hb,show (dyadicExponent 3000*(2/3:ℝ))*(-ζ/8) =
        -((dyadicExponent 3000*(2/3:ℝ))*(ζ/8)) by ring]
  have hRef : 0 ≤ tallExactReferenceAspect q := by
    rw [tallReferenceAspect_eq_dyadic]
    exact Real.rpow_nonneg (zero_le_one.trans hL) _
  have hBound : K*(tallExactReferenceAspect q)^(-ζ/8:ℝ) ≤ L^(-a) := calc
    _ ≤ L^(b-a)*L^(-b) := mul_le_mul hp hR (Real.rpow_nonneg hRef _)
      (Real.rpow_nonneg (zero_le_one.trans hL) _)
    _ = L^(-a) := by
      rw [← Real.rpow_add (zero_lt_one.trans_le hL),
        show (b-a)+(-b) = -a by ring]
  rw [← dyadicExponent_4000, tallRectangleCouplingError, tallRectangleChi_eq_dyadic]
  refine ⟨hBound,hBound.trans ?_⟩
  apply Real.rpow_le_rpow_of_exponent_le hL
  exact neg_le_neg (dyadicExponent_strictAnti.antitone (by decide : 4000 ≤ 5000))

end
end AggarwalHuang

module

public import HalfSpaceKPZ.Polymer.WhittakerBaxterAdjoint
import HalfSpaceKPZ.Polymer.WhittakerSpectralTranslation
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # The transform of the trapezoid boundary and the odd-orthogonal pairing -/

noncomputable section

public section

open MeasureTheory Finset

namespace HalfSpaceKPZ.Polymer

/-- The scalar right-trapezoid transform in the shifted spectral coordinates. -/
@[expose] def whittakerRightTrapezoidTransform {n : ℕ} (ell : Fin (n+1) → ℂ)
    (b : ℂ) (r : ℝ) : ℂ :=
  ∫ x : Fin (n+1) → ℝ, grskComplexWhittakerIntegral (fun i ↦ -ell i-2*b) (fun i ↦ -x i) *
    whittakerRightTrapezoidProfile n (2*b) r x

/-- The GL pairing with the equal-parameter odd-orthogonal boundary. -/
@[expose] def whittakerOddBoundaryPairing {n : ℕ} (ell : Fin (n+1) → ℂ)
    (b : ℂ) (r : ℝ) : ℂ :=
  ∫ x : Fin (n+1) → ℝ, grskComplexWhittakerIntegral (fun i ↦ -ell i-b) (fun i ↦ -x i) *
    whittakerOddOrthogonalBoundary n b r x

private theorem whittakerLogCharacter_mul_grskComplexWhittakerIntegral {n : ℕ} (a : ℂ)
    (ν : Fin (n+1) → ℂ) (x : Fin (n+1) → ℝ) :
    whittakerLogCharacter a x * grskComplexWhittakerIntegral ν (fun i ↦ -x i) =
      grskComplexWhittakerIntegral (fun i ↦ ν i+a) (fun i ↦ -x i) := by
  rw [grskComplexWhittakerIntegral_shift]
  unfold whittakerLogCharacter
  congr 1
  congr 1
  push_cast
  rw [Finset.sum_neg_distrib]
  ring

/-- A Baxter adjoint eigenvalue and absolute Fubini turn the orthogonal
pairing into the right-boundary transform times one Gamma factor per
spectral variable. This step does not require spectral inversion. -/
theorem whittakerOddBoundaryPairing_eq_rightTransform {n : ℕ} (ell : Fin (n+1) → ℂ) (b : ℂ) (r : ℝ)
    (hEigen : ∀ z : Fin (n+1) → ℝ,
      (∫ x : Fin (n+1) → ℝ, grskComplexWhittakerIntegral (fun i ↦ -ell i) (fun i ↦ -x i) *
        whittakerBaxterKernel (2*b) (whittakerLogCoordinates x) (whittakerLogCoordinates z)) =
          (∏ i, Complex.Gamma (ell i+2*b)) *
            grskComplexWhittakerIntegral (fun i ↦ -ell i) (fun i ↦ -z i))
    (hInt : Integrable (fun p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) ↦
      grskComplexWhittakerIntegral (fun i ↦ -ell i) (fun i ↦ -p.1 i) *
        (whittakerBaxterKernel (2*b) (whittakerLogCoordinates p.1) (whittakerLogCoordinates p.2) *
          whittakerNormalizedRightBoundary n (2*b) r p.2))
      ((volume : Measure (Fin (n+1) → ℝ)).prod volume)) :
    whittakerOddBoundaryPairing ell b r =
      (∏ i, Complex.Gamma (ell i+2*b))*whittakerRightTrapezoidTransform ell b r := by
  let X := Fin (n+1) → ℝ
  let W (v : Fin (n+1) → ℂ) (x : X) := grskComplexWhittakerIntegral v (fun i ↦ -x i)
  let Q (x z : X) := whittakerBaxterKernel (2*b) (whittakerLogCoordinates x) (whittakerLogCoordinates z)
  let S := whittakerNormalizedRightBoundary n (2*b) r
  let F (x z : X) := W (fun i ↦ -ell i) x * (Q x z*S z)
  have hW (c : ℂ) (x : X) : whittakerLogCharacter c x * W (fun i ↦ -ell i-c) x = W (fun i ↦ -ell i) x := by
    unfold W
    rw [whittakerLogCharacter_mul_grskComplexWhittakerIntegral]
    congr 1
    funext i
    ring
  have hPair (x : X) : W (fun i ↦ -ell i-b) x*whittakerOddOrthogonalBoundary n b r x = ∫ z : X, F x z := by
    unfold whittakerOddOrthogonalBoundary
    change W (fun i ↦ -ell i-b) x * (whittakerLogCharacter b x * ∫ z : X, Q x z*S z) = _
    unfold F
    rw [integral_const_mul,← mul_assoc,mul_comm (W _ x),hW]
  have hRight (z : X) : W (fun i ↦ -ell i-2*b) z * whittakerRightTrapezoidProfile n (2*b) r z =
      W (fun i ↦ -ell i) z * S z := by
    rw [whittakerRightTrapezoidProfile_eq_character,← mul_assoc,mul_comm (W _ z),hW]
  unfold whittakerOddBoundaryPairing whittakerRightTrapezoidTransform
  change (∫ x : X, W (fun i ↦ -ell i-b) x*whittakerOddOrthogonalBoundary n b r x) =
    _*(∫ z : X, W (fun i ↦ -ell i-2*b) z*whittakerRightTrapezoidProfile n (2*b) r z)
  simp_rw [hPair,hRight]
  rw [integral_integral_swap (f := F) hInt]
  have hContract (z : X) :
      (∫ x : X, F x z) = (∏ i, Complex.Gamma (ell i+2*b))*(W (fun i ↦ -ell i) z*S z) := by
    unfold F
    simp_rw [← mul_assoc,integral_mul_const]
    change (∫ x : X, W (fun i ↦ -ell i) x*Q x z)*S z = _
    rw [hEigen z,mul_assoc]
  simp_rw [hContract,integral_const_mul]

/-- The product from the odd-orthogonal pairing contains one extra
positive-root Gamma factor per spectral variable. After the adjoint
step it cancels exactly. -/
theorem whittakerRightTrapezoidTransform_eq_gamma_of_odd_pairing {n : ℕ} (ell : Fin (n+1) → ℂ)
    {b : ℂ} (hb : 0 ≤ b.re) (r : ℝ) (hell : ∀ i, 0 < (ell i).re)
    (hReduction : whittakerOddBoundaryPairing ell b r =
      (∏ i, Complex.Gamma (ell i+2*b))*whittakerRightTrapezoidTransform ell b r)
    (hPairing : whittakerOddBoundaryPairing ell b r =
      Complex.exp (-(∑ i, ell i)*(Real.log r:ℂ))*
        (∏ i, Complex.Gamma (ell i)^(n+1)*Complex.Gamma (ell i+2*b)^(n+1)) /
        (∏ p ∈ univ.filter (fun p : Fin (n+1) × Fin (n+1) ↦ p.1 < p.2),
          Complex.Gamma (ell p.1+ell p.2+2*b))) :
    whittakerRightTrapezoidTransform ell b r =
      Complex.exp (-(∑ i, ell i)*(Real.log r:ℂ))*
        (∏ i, Complex.Gamma (ell i)^(n+1)*Complex.Gamma (ell i+2*b)^n) /
        (∏ p ∈ univ.filter (fun p : Fin (n+1) × Fin (n+1) ↦ p.1 < p.2),
          Complex.Gamma (ell p.1+ell p.2+2*b)) := by
  let C := ∏ i, Complex.Gamma (ell i+2*b)
  have hC : C ≠ 0 := by
    unfold C
    exact prod_ne_zero_iff.mpr fun i _ ↦ Complex.Gamma_ne_zero_of_re_pos (by
      rw [Complex.add_re,show 2*b = b+b by ring,Complex.add_re]
      linarith [hell i])
  apply mul_left_cancel₀ hC
  rw [← hReduction,hPairing]
  have hProd : (∏ i, Complex.Gamma (ell i)^(n+1)*Complex.Gamma (ell i+2*b)^(n+1)) =
      C*(∏ i, Complex.Gamma (ell i)^(n+1)*Complex.Gamma (ell i+2*b)^n) := by
    unfold C
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [pow_succ]
    ring
  rw [hProd]
  ring

private def whittakerLogTranslate {n : ℕ} (c : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ x i+c

private theorem integral_whittakerLogTranslate {n : ℕ} (c : ℝ) (f : (Fin n → ℝ) → ℂ) :
    (∫ x, f (whittakerLogTranslate c x)) = ∫ x, f x := by
  let e := (Homeomorph.addRight (fun _ : Fin n ↦ c)).toMeasurableEquiv
  have hE : MeasurePreserving e volume volume := measurePreserving_add_right volume _
  exact hE.integral_comp' f

private theorem whittakerGiventalLink_zero_translate {n : ℕ} (c : ℝ)
    (x : Fin (n+1) → ℝ) (y : Fin n → ℝ) :
    whittakerGiventalLink 0 (whittakerLogCoordinates (whittakerLogTranslate c x))
        (whittakerLogCoordinates (whittakerLogTranslate c y)) =
      whittakerGiventalLink 0 (whittakerLogCoordinates x) (whittakerLogCoordinates y) := by
  simp only [whittakerGiventalLink,whittakerLogTranslate,whittakerLogCoordinates,zero_mul,zero_sub,
    Real.exp_add,mul_div_mul_right _ _ (Real.exp_ne_zero c)]

private theorem whittakerBaxterKernel_translate {n : ℕ} (a : ℂ) (c : ℝ) (x y : Fin n → ℝ) :
    whittakerBaxterKernel a (whittakerLogCoordinates (whittakerLogTranslate c x))
        (whittakerLogCoordinates (whittakerLogTranslate c y)) =
      whittakerBaxterKernel a (whittakerLogCoordinates x) (whittakerLogCoordinates y) := by
  simp only [whittakerBaxterKernel,whittakerLogTranslate,whittakerLogCoordinates,Real.log_exp]
  simp_rw [Real.exp_add,mul_div_mul_right _ _ (Real.exp_ne_zero c)]
  simp only [Finset.sum_add_distrib,add_sub_add_right_eq_sub]

private theorem whittakerTerminalLaplace_translate {n : ℕ} (c r : ℝ) (x : Fin (n+1) → ℝ) :
    whittakerTerminalLaplace r (whittakerLogCoordinates (whittakerLogTranslate c x)) =
      whittakerTerminalLaplace (r*Real.exp (-c)) (whittakerLogCoordinates x) := by
  simp only [whittakerTerminalLaplace,whittakerLogCoordinates,whittakerLogTranslate,Real.exp_add,Real.exp_neg]
  congr 2
  ring_nf

private theorem whittakerNormalizedRightBoundary_translate (n : ℕ) (a : ℂ) (c r : ℝ)
    (x : Fin (n+1) → ℝ) :
    whittakerNormalizedRightBoundary n a r (whittakerLogTranslate c x) =
      whittakerNormalizedRightBoundary n a (r*Real.exp (-c)) x := by
  induction n with
  | zero => simp only [whittakerNormalizedRightBoundary,whittakerTerminalLaplace_translate]
  | succ n ih =>
    simp only [whittakerNormalizedRightBoundary,whittakerTerminalLaplace_translate]
    congr 1
    conv_lhs =>
      rw [← integral_whittakerLogTranslate c]
    apply integral_congr_ae
    refine ae_of_all _ fun v ↦ ?_
    change
      whittakerGiventalLink 0 (whittakerLogCoordinates (whittakerLogTranslate c x))
          (whittakerLogCoordinates (whittakerLogTranslate c v)) *
        (∫ w : Fin (n+1) → ℝ, whittakerBaxterKernel a
          (whittakerLogCoordinates (whittakerLogTranslate c v)) (whittakerLogCoordinates w) *
            whittakerNormalizedRightBoundary n a r w) = _
    rw [whittakerGiventalLink_zero_translate]
    congr 1
    conv_lhs =>
      rw [← integral_whittakerLogTranslate c]
    simp only [whittakerBaxterKernel_translate,ih]

private theorem whittakerLogCharacter_translate {n : ℕ} (a : ℂ) (c : ℝ) (x : Fin n → ℝ) :
    whittakerLogCharacter a (whittakerLogTranslate c x) =
      Complex.exp (a*(n:ℂ)*(c:ℂ))*whittakerLogCharacter a x := by
  rw [whittakerLogCharacter,whittakerLogCharacter,← Complex.exp_add]
  congr 1
  simp only [whittakerLogTranslate,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast]
  ring

private theorem whittakerOddOrthogonalBoundary_translate (n : ℕ) (b : ℂ) (c r : ℝ)
    (x : Fin (n+1) → ℝ) :
    whittakerOddOrthogonalBoundary n b r (whittakerLogTranslate c x) =
      Complex.exp (b*((n+1:ℕ):ℂ)*(c:ℂ))*whittakerOddOrthogonalBoundary n b (r*Real.exp (-c)) x := by
  unfold whittakerOddOrthogonalBoundary
  rw [whittakerLogCharacter_translate,mul_assoc]
  congr 2
  conv_lhs => rw [← integral_whittakerLogTranslate c]
  simp only [whittakerBaxterKernel_translate,whittakerNormalizedRightBoundary_translate]

/-- The boundary rate is removed by a common translation of the log
coordinates. The retained character is the negative sum of the shifted
GL parameters. -/
theorem whittakerOddBoundaryPairing_eq_unitRate {n : ℕ} (ell : Fin (n+1) → ℂ)
    (b : ℂ) {r : ℝ} (hr : 0 < r) :
    whittakerOddBoundaryPairing ell b r =
      Complex.exp (-(∑ i, ell i)*(Real.log r:ℂ))*whittakerOddBoundaryPairing ell b 1 := by
  let c := Real.log r
  have hRate : r*Real.exp (-c) = 1 := by rw [Real.exp_neg,show Real.exp c = r from Real.exp_log hr,
    mul_inv_cancel₀ hr.ne']
  let ν (i : Fin (n+1)) := -ell i-b
  let F (x : Fin (n+1) → ℝ) :=
    grskComplexWhittakerIntegral ν (fun i ↦ -x i)*whittakerOddOrthogonalBoundary n b r x
  change (∫ x, F x) = _
  rw [← integral_whittakerLogTranslate c F,whittakerOddBoundaryPairing,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  have hW :
      grskComplexWhittakerIntegral ν (fun i ↦ -(whittakerLogTranslate c x i)) =
        Complex.exp ((c:ℂ)*∑ i, ν i)*grskComplexWhittakerIntegral ν (fun i ↦ -x i) := by
    have hh := grskComplexWhittakerIntegral_translate ν (-c) (fun i ↦ -x i)
    simpa only [whittakerLogTranslate,neg_add,Complex.ofReal_neg,neg_neg] using hh
  change grskComplexWhittakerIntegral ν (fun i ↦ -whittakerLogTranslate c x i) *
      whittakerOddOrthogonalBoundary n b r (whittakerLogTranslate c x) =
    Complex.exp (-(∑ i, ell i)*(c:ℂ)) *
      (grskComplexWhittakerIntegral ν (fun i ↦ -x i)*whittakerOddOrthogonalBoundary n b 1 x)
  rw [hW,whittakerOddOrthogonalBoundary_translate,hRate]
  have hExp :
      Complex.exp ((c:ℂ)*∑ i, ν i)*Complex.exp (b*((n+1:ℕ):ℂ)*(c:ℂ)) =
        Complex.exp (-(∑ i, ell i)*(c:ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [ν,Finset.sum_sub_distrib,Finset.sum_neg_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [mul_mul_mul_comm,hExp]

end HalfSpaceKPZ.Polymer

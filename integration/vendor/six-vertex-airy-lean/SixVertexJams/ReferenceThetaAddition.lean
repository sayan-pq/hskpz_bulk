import SixVertexJams.ReferenceThetaKernel

/-!
# The Jacobi addition identity for the antiferroelectric reference functions

The proof uses a quotient whose apparent singularities are removed by
dividing both numerator and denominator by the corresponding linear factor.
-/

namespace SixVertexJams.Spectral.Reference

open Complex Filter Set
open scoped Topology

noncomputable section

def regularizedQuotient (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  if g z = 0 then deriv f z / deriv g z else f z / g z

def simpleCanceled (f g : ℂ → ℂ) (z : ℂ) : Prop :=
  g z = 0 → f z = 0 ∧ deriv g z ≠ 0

private theorem differentiable_dslope' {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) :
    Differentiable ℂ (dslope f a) :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope (s := univ) univ_mem).mpr hf.differentiableOn)

theorem differentiableAt_regularizedQuotient {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) {z : ℂ} (hz : simpleCanceled f g z) :
    DifferentiableAt ℂ (regularizedQuotient f g) z := by
  by_cases hgz : g z = 0
  · obtain ⟨hfz, hd⟩ := hz hgz
    have hd' : dslope g z z ≠ 0 := by simpa only [dslope_same] using hd
    have hN : ∀ᶠ w in 𝓝 z, dslope g z w ≠ 0 :=
      (differentiable_dslope' hg z z).continuousAt.eventually_ne hd'
    apply ((differentiable_dslope' hf z z).div (differentiable_dslope' hg z z) hd').congr_of_eventuallyEq
    filter_upwards [hN] with w hw
    change regularizedQuotient f g w = dslope f z w / dslope g z w
    by_cases hwz : w = z
    · subst w
      simp only [regularizedQuotient, hgz, if_pos, dslope_same]
    have hFs : dslope f z w = f w / (w - z) := by
      rw [dslope_of_ne _ hwz, slope, hfz, vsub_eq_sub, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
    have hGs : dslope g z w = g w / (w - z) := by
      rw [dslope_of_ne _ hwz, slope, hgz, vsub_eq_sub, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
    have hGnw : g w ≠ 0 := fun h0 => hw (by rw [hGs, h0, zero_div])
    rw [regularizedQuotient, if_neg hGnw, hFs, hGs]
    exact (div_div_div_cancel_right₀ (sub_ne_zero.mpr hwz) _ _).symm
  · apply ((hf z).div (hg z) hgz).congr_of_eventuallyEq
    exact ((hg z).continuousAt.eventually_ne hgz).mono fun w hw => if_neg hw

private theorem deriv_shift_of_eq_mul_at_zero {f a : ℂ → ℂ} (hf : Differentiable ℂ f)
    (ha : Differentiable ℂ a) {t z : ℂ} (h : ∀ x, f (x + t) = a x * f x)
    (hz : f z = 0) : deriv f (z + t) = a z * deriv f z := by
  rw [← deriv_comp_add_const, show (fun x => f (x + t)) = a * f from funext h,
    ((ha z).hasDerivAt.mul (hf z).hasDerivAt).deriv, hz, mul_zero, zero_add]

theorem simpleCanceled_shift {f g a b : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hb : Differentiable ℂ b)
    {t z : ℂ} (hF : ∀ x, f (x + t) = a x * f x) (hG : ∀ x, g (x + t) = b x * g x)
    (ha₀ : a z ≠ 0) (hb₀ : b z ≠ 0) :
    simpleCanceled f g (z + t) ↔ simpleCanceled f g z := by
  have hzG : g (z + t) = 0 ↔ g z = 0 := by rw [hG, mul_eq_zero]; exact or_iff_right hb₀
  have hzF : f (z + t) = 0 ↔ f z = 0 := by rw [hF, mul_eq_zero]; exact or_iff_right ha₀
  constructor
  · intro h h0
    obtain ⟨hf, hd⟩ := h (hzG.mpr h0)
    refine ⟨hzF.mp hf, ?_⟩
    rwa [deriv_shift_of_eq_mul_at_zero hg hb hG h0, mul_ne_zero_iff, and_iff_right hb₀] at hd
  · intro h h0
    obtain ⟨hf, hd⟩ := h (hzG.mp h0)
    refine ⟨hzF.mpr hf, ?_⟩
    rw [deriv_shift_of_eq_mul_at_zero hg hb hG (hzG.mp h0)]
    exact mul_ne_zero hb₀ hd

theorem regularizedQuotient_shift {f g a b : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (ha : Differentiable ℂ a) (hb : Differentiable ℂ b)
    {t z : ℂ} (hF : ∀ x, f (x + t) = a x * f x) (hG : ∀ x, g (x + t) = b x * g x)
    (hb₀ : b z ≠ 0) (hz : simpleCanceled f g z) :
    regularizedQuotient f g (z + t) = (a z / b z) * regularizedQuotient f g z := by
  unfold regularizedQuotient
  by_cases hzG : g z = 0
  · have h : g (z + t) = 0 := by rw [hG, hzG, mul_zero]
    rw [if_pos h, if_pos hzG, deriv_shift_of_eq_mul_at_zero hf ha hF (hz hzG).1,
      deriv_shift_of_eq_mul_at_zero hg hb hG hzG, mul_div_mul_comm]
  · have h : g (z + t) ≠ 0 := by rw [hG]; exact mul_ne_zero hb₀ hzG
    rw [if_neg h, if_neg hzG, hF, hG, mul_div_mul_comm]

private def thetaAdditionResidual (P : Parameters) (β z y x : ℂ) : ℂ :=
  afH P (β + x) * afH P (β + y) * thetaFourProduct P z * thetaFourProduct P (z + x + y) -
    afH P β * afH P (β + x + y) * thetaFourProduct P (z + x) * thetaFourProduct P (z + y) -
    afH P x * afH P y * thetaFourProduct P (z - β) * thetaFourProduct P (z + β + x + y)

private def thetaAdditionDenominator (P : Parameters) (β x : ℂ) : ℂ :=
  afH P x * afH P (β + x)

private theorem differentiable_thetaAdditionResidual (P : Parameters) (β z y : ℂ) :
    Differentiable ℂ (thetaAdditionResidual P β z y) := by
  unfold thetaAdditionResidual
  have hH := differentiable_afH P
  have hT := differentiable_thetaFourProduct P
  fun_prop

private theorem differentiable_thetaAdditionDenominator (P : Parameters) (β : ℂ) :
    Differentiable ℂ (thetaAdditionDenominator P β) := by
  unfold thetaAdditionDenominator
  have hH := differentiable_afH P
  fun_prop

private theorem thetaAdditionResidual_zero (P : Parameters) (β z y : ℂ) :
    thetaAdditionResidual P β z y 0 = 0 := by
  simp [thetaAdditionResidual, afH_zero]

private theorem thetaAdditionResidual_neg_beta (P : Parameters) (β z y : ℂ) :
    thetaAdditionResidual P β z y (-β) = 0 := by
  simp [thetaAdditionResidual, afH_zero, afH_neg]
  ring

private theorem thetaAdditionResidual_antiperiod (P : Parameters) (β z y : ℂ) :
    Function.Antiperiodic (thetaAdditionResidual P β z y) (2 * (gamma P : ℂ)) := by
  let p := 2 * (gamma P : ℂ)
  intro x
  unfold thetaAdditionResidual
  rw [show β + (x + p) = (β + x) + p by ring,
    show z + (x + p) + y = (z + x + y) + p by ring,
    show β + x + p + y = (β + x + y) + p by ring,
    show z + (x + p) = (z + x) + p by ring,
    show z + β + (x + p) + y = (z + β + x + y) + p by ring]
  simp only [p, afH_antiperiod, thetaFourProduct_period]
  ring

private theorem thetaAdditionDenominator_period (P : Parameters) (β : ℂ) :
    Function.Periodic (thetaAdditionDenominator P β) (2 * (gamma P : ℂ)) := by
  intro x
  unfold thetaAdditionDenominator
  rw [show β + (x + 2 * (gamma P : ℂ)) = β + x + 2 * (gamma P : ℂ) by ring]
  simp only [afH_antiperiod, neg_mul_neg]

private def imaginaryMultiplier (P : Parameters) (x : ℂ) : ℂ :=
  -thetaPhase P (-x) / (afNome P : ℂ)

private theorem imaginaryMultiplier_apply (P : Parameters) (x : ℂ) :
    imaginaryMultiplier P x = -thetaPhase P (-x) / (afNome P : ℂ) := rfl

private theorem imaginaryMultiplier_ne_zero (P : Parameters) (x : ℂ) :
    imaginaryMultiplier P x ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr (thetaPhase_ne_zero P _))
    (Complex.ofReal_ne_zero.mpr (afNome_pos P).ne')

private theorem differentiable_imaginaryMultiplier (P : Parameters) :
    Differentiable ℂ (imaginaryMultiplier P) := by
  unfold imaginaryMultiplier thetaPhase
  fun_prop

private theorem imaginaryMultiplier_mul_eq_of_add_eq (P : Parameters) {a b c d : ℂ}
    (h : a + b = c + d) : imaginaryMultiplier P a * imaginaryMultiplier P b =
      imaginaryMultiplier P c * imaginaryMultiplier P d := by
  simp only [imaginaryMultiplier, div_mul_div_comm, neg_mul_neg, ← thetaPhase_add, ← neg_add, h]

private theorem thetaAdditionResidual_imaginary_shift (P : Parameters) (β z y x : ℂ) :
    thetaAdditionResidual P β z y (x + (Real.pi : ℂ) * I) =
      (imaginaryMultiplier P x * imaginaryMultiplier P (z + β + x + y)) *
        thetaAdditionResidual P β z y x := by
  let p := (Real.pi : ℂ) * I
  unfold thetaAdditionResidual
  rw [show β + (x + p) = (β + x) + p by ring,
    show z + (x + p) + y = (z + x + y) + p by ring,
    show β + x + p + y = (β + x + y) + p by ring,
    show z + (x + p) = (z + x) + p by ring,
    show z + β + (x + p) + y = (z + β + x + y) + p by ring]
  simp only [p, afH_ipi, thetaFourProduct_ipi, ← imaginaryMultiplier_apply]
  have hA : imaginaryMultiplier P (β + x) * imaginaryMultiplier P (z + x + y) =
      imaginaryMultiplier P x * imaginaryMultiplier P (z + β + x + y) :=
    imaginaryMultiplier_mul_eq_of_add_eq P (by ring)
  have hB : imaginaryMultiplier P (β + x + y) * imaginaryMultiplier P (z + x) =
      imaginaryMultiplier P x * imaginaryMultiplier P (z + β + x + y) :=
    imaginaryMultiplier_mul_eq_of_add_eq P (by ring)
  linear_combination
    (afH P (β + x) * afH P (β + y) * thetaFourProduct P z * thetaFourProduct P (z + x + y)) * hA -
      (afH P β * afH P (β + x + y) * thetaFourProduct P (z + x) * thetaFourProduct P (z + y)) * hB

private theorem thetaAdditionDenominator_imaginary_shift (P : Parameters) (β x : ℂ) :
    thetaAdditionDenominator P β (x + (Real.pi : ℂ) * I) =
      (imaginaryMultiplier P x * imaginaryMultiplier P (β + x)) *
        thetaAdditionDenominator P β x := by
  unfold thetaAdditionDenominator
  rw [show β + (x + (Real.pi : ℂ) * I) = (β + x) + (Real.pi : ℂ) * I by ring]
  simp only [afH_ipi, ← imaginaryMultiplier_apply]
  ring

private theorem thetaAddition_multiplier_ratio (P : Parameters) (β z y x : ℂ) :
    (imaginaryMultiplier P x * imaginaryMultiplier P (z + β + x + y)) /
      (imaginaryMultiplier P x * imaginaryMultiplier P (β + x)) = thetaPhase P (-(z + y)) := by
  rw [mul_div_mul_left _ _ (imaginaryMultiplier_ne_zero P _)]
  have h : imaginaryMultiplier P (z + β + x + y) =
      thetaPhase P (-(z + y)) * imaginaryMultiplier P (β + x) := by
    rw [show z + β + x + y = (z + y) + (β + x) by ring]
    unfold imaginaryMultiplier
    rw [neg_add, thetaPhase_add]
    ring
  rw [h, mul_div_cancel_right₀ _ (imaginaryMultiplier_ne_zero P _)]

private theorem afH_ne_zero_in_centered_rectangle (P : Parameters) {z : ℂ}
    (hRe : |z.re| < 2 * gamma P) (hIm : |z.im| < Real.pi) (hz : z ≠ 0) : afH P z ≠ 0 := by
  by_cases h0 : z.re = 0
  · apply afH_ne_zero_of_sin_ne_zero P hIm
    apply Complex.sin_ne_zero_iff.mpr
    intro m hm
    have hi := congrArg Complex.im hm
    simp [Complex.mul_im] at hi
    have hIm0 := hi.resolve_left (kappa_pos P).ne'
    exact hz (Complex.ext (by simpa only [Complex.zero_re] using h0)
      (by simpa only [Complex.zero_im] using hIm0))
  rcases lt_or_gt_of_ne h0 with hn | hp
  · have hR : (-z).re ∈ Ioo 0 (2 * gamma P) := by
      simp only [Complex.neg_re]
      exact ⟨neg_pos.mpr hn, by linarith [(abs_lt.mp hRe).1]⟩
    have hIn : |(-z).im| < Real.pi := by simpa only [Complex.neg_im, abs_neg] using hIm
    have h := afH_ne_zero_of_sin_ne_zero P hIn (sin_kappa_mul_ne_zero_of_re_mem P hR)
    rwa [afH_neg, neg_ne_zero] at h
  · exact afH_ne_zero_of_sin_ne_zero P hIm
      (sin_kappa_mul_ne_zero_of_re_mem P ⟨hp, (abs_lt.mp hRe).2⟩)

private theorem thetaAddition_cancellation_in_rectangle (P : Parameters) {β : ℝ}
    (hβ : β ∈ Ioo 0 (2 * gamma P)) (z y : ℂ) {x : ℂ}
    (hx : x.re ∈ Ico (-β) (-β + 2 * gamma P)) (hy : |x.im| < Real.pi) :
    simpleCanceled (thetaAdditionResidual P β z y) (thetaAdditionDenominator P β) x := by
  let H := afH P
  let G := thetaAdditionDenominator P β
  have hGDeriv (w : ℂ) : deriv G w =
      deriv H w * H ((β : ℂ) + w) + H w * deriv H ((β : ℂ) + w) := by
    have hA := (differentiable_afH P w).hasDerivAt
    have hB : HasDerivAt (fun t => H ((β : ℂ) + t)) (deriv H ((β : ℂ) + w)) w := by
      simpa only [mul_one] using!
        ((differentiable_afH P ((β : ℂ) + w)).hasDerivAt.comp w ((hasDerivAt_id w).const_add (β : ℂ)))
    exact (hA.mul hB).deriv
  have hβ₀ : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.1.ne'
  have hHβ : H β ≠ 0 := afH_ne_zero_in_centered_rectangle P
    (by simpa only [Complex.ofReal_re, abs_of_pos hβ.1] using hβ.2)
    (by simpa only [Complex.ofReal_im, abs_zero] using Real.pi_pos) hβ₀
  have h₀ := afH_zero P
  have hD₀ := (afH_hasDerivAt_zero P).deriv
  intro hG
  change H x * H ((β : ℂ) + x) = 0 at hG
  have hX : |x.re| < 2 * gamma P := abs_lt.mpr ⟨by linarith [hx.1, hβ.2], by linarith [hx.2, hβ.1]⟩
  have hY : |((β : ℂ) + x).re| < 2 * gamma P := by
    simp only [Complex.add_re, Complex.ofReal_re]
    apply abs_lt.mpr
    constructor <;> linarith [hx.1, hx.2, hβ.1, gamma_pos P]
  have hYi : |((β : ℂ) + x).im| < Real.pi := by simpa only [Complex.add_im, Complex.ofReal_im, zero_add]
  rcases mul_eq_zero.mp hG with h1 | h2
  · have hx0 : x = 0 := by
      by_contra h
      exact afH_ne_zero_in_centered_rectangle P hX hy h h1
    subst x
    refine ⟨thetaAdditionResidual_zero P _ _ _, ?_⟩
    change deriv G 0 ≠ 0
    rw [hGDeriv, add_zero]
    simpa only [H, hD₀, h₀, one_mul, zero_mul, add_zero] using hHβ
  · have hx0 : (β : ℂ) + x = 0 := by
      by_contra h
      exact afH_ne_zero_in_centered_rectangle P hY hYi h h2
    have hx' : x = -(β : ℂ) := eq_neg_of_add_eq_zero_right hx0
    subst x
    refine ⟨thetaAdditionResidual_neg_beta P _ _ _, ?_⟩
    change deriv G (-(β : ℂ)) ≠ 0
    rw [hGDeriv]
    simpa only [H, add_neg_cancel, hD₀, h₀, mul_zero, mul_one, zero_add, afH_neg, neg_ne_zero] using hHβ

set_option maxHeartbeats 700000 in
private theorem thetaAdditionResidual_eq_zero_of_real_y (P : Parameters) {β : ℝ}
    (hβ : β ∈ Ioo 0 (2 * gamma P)) (z y : ℝ) (x : ℂ) :
    thetaAdditionResidual P β z y x = 0 := by
  let F := thetaAdditionResidual P (β : ℂ) (z : ℂ) (y : ℂ)
  let G := thetaAdditionDenominator P (β : ℂ)
  let a := 2 * gamma P
  let b := Real.pi
  let M := imaginaryMultiplier P
  let A := fun x => M x * M ((z : ℂ) + (β : ℂ) + x + (y : ℂ))
  let B := fun x => M x * M ((β : ℂ) + x)
  have ha : 0 < a := mul_pos (by norm_num) (gamma_pos P)
  have hb : 0 < b := Real.pi_pos
  have hF : Differentiable ℂ F := differentiable_thetaAdditionResidual P _ _ _
  have hG : Differentiable ℂ G := differentiable_thetaAdditionDenominator P _
  have hA : Differentiable ℂ A := (differentiable_imaginaryMultiplier P).mul
    ((differentiable_imaginaryMultiplier P).comp (by fun_prop))
  have hB : Differentiable ℂ B := (differentiable_imaginaryMultiplier P).mul
    ((differentiable_imaginaryMultiplier P).comp (by fun_prop))
  have hAN (x : ℂ) : A x ≠ 0 :=
    mul_ne_zero (imaginaryMultiplier_ne_zero P _) (imaginaryMultiplier_ne_zero P _)
  have hBN (x : ℂ) : B x ≠ 0 :=
    mul_ne_zero (imaginaryMultiplier_ne_zero P _) (imaginaryMultiplier_ne_zero P _)
  have hFRe (x : ℂ) : F (x + (a : ℂ)) = (-1 : ℂ) * F x := by
    simp only [neg_one_mul, a, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact thetaAdditionResidual_antiperiod P _ _ _ x
  have hGRe (x : ℂ) : G (x + (a : ℂ)) = (1 : ℂ) * G x := by
    simp only [one_mul, a, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact thetaAdditionDenominator_period P _ x
  have hFIm (x : ℂ) : F (x + (b : ℂ) * I) = A x * F x :=
    thetaAdditionResidual_imaginary_shift P _ _ _ x
  have hGIm (x : ℂ) : G (x + (b : ℂ) * I) = B x * G x :=
    thetaAdditionDenominator_imaginary_shift P _ x
  have hRe : Function.Periodic (simpleCanceled F G) (a : ℂ) := fun x =>
    propext (simpleCanceled_shift (a := fun _ => -1) (b := fun _ => 1) (z := x)
      hG (differentiable_const 1) hFRe hGRe (by norm_num) one_ne_zero)
  have hIm : Function.Periodic (simpleCanceled F G) ((b : ℂ) * I) := fun x =>
    propext (simpleCanceled_shift hG hB hFIm hGIm (hAN x) (hBN x))
  have hS (x : ℂ) : simpleCanceled F G x := by
    obtain ⟨u, hu, v, hv, he⟩ := exists_eq_on_period_rectangle (simpleCanceled F G) ha hb hRe hIm
      (-β) (-b / 2) x
    rw [he]
    apply thetaAddition_cancellation_in_rectangle P hβ (z : ℂ) (y : ℂ)
    · simpa using hu
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
      apply abs_lt.mpr
      constructor <;> dsimp [b] at hv <;> linarith [hv.1, hv.2, Real.pi_pos]
  let Q := regularizedQuotient F G
  have hQ : Differentiable ℂ Q := fun x => differentiableAt_regularizedQuotient hF hG (hS x)
  have hQRe : Function.Antiperiodic Q (a : ℂ) := by
    intro x
    have h := regularizedQuotient_shift (a := fun _ => -1) (b := fun _ => 1) hF hG
      (differentiable_const (-1)) (differentiable_const 1) hFRe hGRe one_ne_zero (hS x)
    simpa only [div_one, neg_one_mul] using h
  have hQIm (x : ℂ) : Q (x + (b : ℂ) * I) = thetaPhase P (-((z : ℂ) + (y : ℂ))) * Q x := by
    have h := regularizedQuotient_shift hF hG hA hB hFIm hGIm (hBN x) (hS x)
    change Q (x + (b : ℂ) * I) = (A x / B x) * Q x at h
    rwa [show A x / B x = thetaPhase P (-((z : ℂ) + (y : ℂ))) from
      thetaAddition_multiplier_ratio P _ _ _ _] at h
  have hNR : Function.Periodic (fun x => ‖Q x‖) (a : ℂ) := fun x => by
    change ‖Q (x + (a : ℂ))‖ = ‖Q x‖
    rw [hQRe x, norm_neg]
  have hNI : Function.Periodic (fun x => ‖Q x‖) ((b : ℂ) * I) := fun x => by
    change ‖Q (x + (b : ℂ) * I)‖ = ‖Q x‖
    rw [hQIm, norm_mul, norm_thetaPhase]
    simp only [Complex.neg_im, Complex.add_im, Complex.ofReal_im, add_zero, neg_zero, mul_zero,
      Real.exp_zero, one_mul]
  let q := fun p : ℝ × ℝ => Q ((p.1 : ℂ) + (p.2 : ℂ) * I)
  have hCont : Continuous q := by
    apply hQ.continuous.comp
    try dsimp [q]
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) b) hCont.continuousOn
  have hBound : Bornology.IsBounded (range Q) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨C, ?_⟩
    rintro _ ⟨w, rfl⟩
    obtain ⟨u, hu, v, hv, he⟩ := exists_eq_on_period_rectangle (fun x => ‖Q x‖) ha hb hNR hNI 0 0 w
    rw [he]
    exact hC (u, v) ⟨Ico_subset_Icc_self (by simpa only [zero_add] using hu),
      Ico_subset_Icc_self (by simpa only [zero_add] using hv)⟩
  have hr := hQ.apply_eq_apply_of_bounded hBound (x + (a : ℂ)) x
  rw [hQRe x] at hr
  have h0 : Q x = 0 := by linear_combination -hr / 2
  change F x = 0
  by_cases h : G x = 0
  · exact (hS x h).1
  · change regularizedQuotient F G x = 0 at h0
    rw [regularizedQuotient, if_neg h] at h0
    exact (div_eq_zero_iff.mp h0).resolve_right h

/-- The theta addition identity used in Lemma 3.3, in the normalized products. -/
theorem af_theta_addition_identity (P : Parameters) {β : ℝ}
    (hβ : β ∈ Ioo 0 (2 * gamma P)) (z : ℝ) (x y : ℂ) :
    afH P ((β : ℂ) + x) * afH P ((β : ℂ) + y) * thetaFourProduct P z * thetaFourProduct P (z + x + y) -
      afH P β * afH P ((β : ℂ) + x + y) * thetaFourProduct P (z + x) * thetaFourProduct P (z + y) =
      afH P x * afH P y * thetaFourProduct P ((z : ℂ) - β) * thetaFourProduct P (z + β + x + y) := by
  let f := fun w : ℂ => thetaAdditionResidual P (β : ℂ) (z : ℂ) w x
  have hD : Differentiable ℂ f := by
    dsimp [f, thetaAdditionResidual]
    have hH := differentiable_afH P
    have hT := differentiable_thetaFourProduct P
    fun_prop
  have hT : Tendsto ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.mono_left
          (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Complex.ofReal_ne_zero.mpr hx
  have hEq : f = fun _ => 0 := AnalyticOnNhd.eq_of_frequently_eq
    (fun w _ => hD.analyticAt w) (fun _ _ => analyticAt_const) (z₀ := 0)
    (hT.frequently (Frequently.of_forall fun t => thetaAdditionResidual_eq_zero_of_real_y P hβ z t x))
  exact sub_eq_zero.mp (congrFun hEq y)

/-- Lemma 3.3 in the antiferroelectric regime, at all points away from its poles. -/
theorem afK_sub_product_eq (P : Parameters) (n : ℕ) (u v : ℂ)
    (hu : afH P ((P.gammaPlus : ℂ) + u) ≠ 0)
    (hv : afH P ((P.gammaPlus : ℂ) + v) ≠ 0)
    (huv : afH P ((P.gammaPlus : ℂ) + (u + v)) ≠ 0) :
    afK P n (u + v) - afK P n u * afK P n v / afK P n 0 =
      afPhi P u * afPhi P v * afK P (n + 1) (u + v) := by
  let β : ℂ := P.gammaPlus
  let z : ℂ := ((n : ℂ) + 1) * β
  let H := afH P
  let T := thetaFourProduct P
  let t : ℂ := (n : ℂ) * β
  have hβ : P.gammaPlus ∈ Ioo 0 (2 * gamma P) := by
    refine ⟨P.gammaPlus_pos, ?_⟩
    unfold gamma
    linarith [P.gammaMinus_pos]
  have hDirect := af_theta_addition_identity P hβ (((n : ℝ) + 1) * P.gammaPlus) u v
  push_cast at hDirect
  change H (β + u) * H (β + v) * T z * T (z + u + v) -
    H β * H (β + u + v) * T (z + u) * T (z + v) =
    H u * H v * T (z - β) * T (z + β + u + v) at hDirect
  have ht : z - β = t := by dsimp [z, t]; ring
  have hHβ : H β ≠ 0 := fun h => (afH_real_pos P hβ).ne' (by change (H β).re = 0; rw [h, Complex.zero_re])
  have hT₀ : T t ≠ 0 := by
    have h := thetaFourProduct_real_pos P ((n : ℝ) * P.gammaPlus)
    push_cast at h
    exact fun e => h.ne' (by change (T t).re = 0; rw [e, Complex.zero_re])
  have hT₁ : T z ≠ 0 := by
    have h := thetaFourProduct_real_pos P (((n : ℝ) + 1) * P.gammaPlus)
    push_cast at h
    exact fun e => h.ne' (by change (T z).re = 0; rw [e, Complex.zero_re])
  have hNonzero : H (β + u + v) ≠ 0 := by simpa only [H, β, add_assoc] using huv
  have hU : H (β + u) ≠ 0 := hu
  have hV : H (β + v) ≠ 0 := hv
  have hzNext : ((n : ℂ) + 1 + 1) * β = z + β := by
    dsimp [z]
    ring
  rw [ht] at hDirect
  simp only [afK, afPhi, add_zero, Nat.cast_succ]
  change T (z + (u + v)) / (H (β + (u + v)) * T t) -
    (T (z + u) / (H (β + u) * T t)) * (T (z + v) / (H (β + v) * T t)) /
      (T z / (H β * T t)) =
    (H u / H (β + u)) * (H v / H (β + v)) *
      (T (((n : ℂ) + 1 + 1) * β + (u + v)) / (H (β + (u + v)) * T z))
  rw [hzNext, ← add_assoc z u v, ← add_assoc β u v, ← add_assoc (z + β) u v]
  field_simp [hU, hV, hNonzero, hHβ, hT₀, hT₁]
  linear_combination hDirect

end

end SixVertexJams.Spectral.Reference

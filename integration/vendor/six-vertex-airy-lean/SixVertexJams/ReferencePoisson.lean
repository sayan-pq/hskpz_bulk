import SixVertexJams.AntiferroelectricReference
import Mathlib.Analysis.Fourier.PoissonSummation

/-!
# Poisson summation for the antiferroelectric reference transform

The two series in Lemma 3.2 agree by the one-dimensional Poisson formula.
The bounds below check the decay on both sides of that formula.
-/

namespace SixVertexJams.Spectral.Reference

open Complex Filter Set MeasureTheory ProbabilityTheory Asymptotics
open scoped Topology FourierTransform InnerProductSpace

noncomputable section

private theorem referenceDensity_le_exp_gammaPlus (P : Parameters) (x : ℝ) :
    referenceDensity P x ≤ Real.exp (P.gammaPlus * x) := by
  rw [referenceDensity_eq_logistic]
  exact div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (2 * gamma P * x)])

private theorem referenceDensity_le_exp_gammaMinus (P : Parameters) (x : ℝ) :
    referenceDensity P x ≤ Real.exp (-P.gammaMinus * x) := by
  rw [referenceDensity_eq_logistic]
  calc
    _ ≤ Real.exp (P.gammaPlus * x) / Real.exp (2 * gamma P * x) := by
      apply div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _)
      linarith
    _ = _ := by
      rw [← Real.exp_sub]
      congr 1
      unfold gamma
      ring

private theorem norm_tiltedReferenceDensity_le_exp (P : Parameters) (z : ℂ) (x : ℝ) :
    ‖tiltedReferenceDensity P z x‖ ≤
      Real.exp (-(min (P.gammaPlus + z.re) (P.gammaMinus - z.re)) * |x|) := by
  simp only [tiltedReferenceDensity, norm_mul, Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    norm_real, Real.norm_eq_abs, abs_of_pos (referenceDensity_pos P x)]
  rcases le_total 0 x with hx | hx
  · calc
      _ ≤ Real.exp (z.re * x) * Real.exp (-P.gammaMinus * x) :=
        mul_le_mul_of_nonneg_left (referenceDensity_le_exp_gammaMinus P x) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add, abs_of_nonneg hx]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_right
          (min_le_right (P.gammaPlus + z.re) (P.gammaMinus - z.re)) hx]
  · calc
      _ ≤ Real.exp (z.re * x) * Real.exp (P.gammaPlus * x) :=
        mul_le_mul_of_nonneg_left (referenceDensity_le_exp_gammaPlus P x) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add, abs_of_nonpos hx]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonpos_right
          (min_le_left (P.gammaPlus + z.re) (P.gammaMinus - z.re)) hx]

private theorem isBigO_of_exp_abs {f : ℝ → ℂ} {a C : ℝ} (ha : 0 < a)
    (hF : ∀ᶠ x in cocompact ℝ, ‖f x‖ ≤ C * Real.exp (-a * |x|)) :
    f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
  have hAbs : Tendsto (fun x : ℝ => |x|) (cocompact ℝ) atTop := by
    simpa only [Real.norm_eq_abs] using! (tendsto_norm_cocompact_atTop (E := ℝ))
  refine (IsBigO.of_bound C ?_).trans
    ((isLittleO_exp_neg_mul_rpow_atTop ha (-2)).isBigO.comp_tendsto hAbs)
  exact hF.mono fun x hx => by
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hx

theorem norm_sin_ge_exp_of_abs_im_ge_one {w : ℂ} (hw : 1 ≤ |w.im|) :
    Real.exp |w.im| / 4 ≤ ‖Complex.sin w‖ := by
  have h1 : |w.im| + 1 ≤ Real.exp |w.im| := by
    linarith [Real.add_one_le_exp |w.im|]
  have h2 : Real.exp (-|w.im|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have h3 : Real.exp |w.im| / 2 ≤ Real.exp |w.im| - Real.exp (-|w.im|) := by
    linarith
  have hEq : ‖Complex.sin w‖ =
      ‖Complex.exp (-(w * I)) - Complex.exp (w * I)‖ / 2 := by
    rw [Complex.sin, norm_div, norm_mul]
    norm_num
  rw [hEq]
  suffices Real.exp |w.im| - Real.exp (-|w.im|) ≤
      ‖Complex.exp (-(w * I)) - Complex.exp (w * I)‖ by linarith
  rcases le_total 0 w.im with hp | hp
  · simpa only [abs_of_nonneg hp, Complex.norm_exp, Complex.neg_re, Complex.mul_I_re, neg_neg]
      using norm_sub_norm_le (Complex.exp (-(w * I))) (Complex.exp (w * I))
  · simpa only [abs_of_nonpos hp, Complex.norm_exp, Complex.neg_re, Complex.mul_I_re, neg_neg,
      norm_sub_rev]
      using norm_sub_norm_le (Complex.exp (w * I)) (Complex.exp (-(w * I)))

private def rescaledReference (P : Parameters) (z : ℂ) (x : ℝ) : ℂ :=
  2 * tiltedReferenceDensity P z (2 * x)

private theorem fourier_rescaledReference (P : Parameters) {z : ℂ}
    (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) (y : ℝ) :
    𝓕 (rescaledReference P z) y = continuousKernel P (z - (Real.pi : ℂ) * y * I) := by
  let w := z - (Real.pi : ℂ) * y * I
  have hw : w.re ∈ Ioo (-P.gammaPlus) P.gammaMinus := by
    simpa [w, Complex.mul_I_re, Complex.mul_im] using hz
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hEq (x : ℝ) : Complex.exp (↑(-2 * Real.pi * x * y) * I) • rescaledReference P z x =
      2 * tiltedReferenceDensity P w (2 * x) := by
    rw [smul_eq_mul, rescaledReference, mul_left_comm]
    congr 1
    rw [tiltedReferenceDensity, tiltedReferenceDensity, ← mul_assoc, ← Complex.exp_add]
    congr 2
    dsimp [w]
    push_cast
    ring
  simp_rw [hEq]
  rw [integral_const_mul, Measure.integral_comp_mul_left, (continuous_reference_laplace P hw).2]
  try norm_num [Complex.real_smul]
  ring

private theorem rescaledReference_decay (P : Parameters) {z : ℂ}
    (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    rescaledReference P z =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
  let a := min (P.gammaPlus + z.re) (P.gammaMinus - z.re)
  have ha : 0 < a := lt_min (by linarith [hz.1]) (sub_pos.mpr hz.2)
  apply isBigO_of_exp_abs (a := 2 * a) (C := 2) (by positivity)
  refine Eventually.of_forall fun x => ?_
  rw [rescaledReference, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have h := norm_tiltedReferenceDensity_le_exp P z (2 * x)
  rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 from by norm_num),
    show -a * (2 * |x|) = -(2 * a) * |x| by ring] at h
  linarith

private theorem fourier_rescaledReference_decay (P : Parameters) {z : ℂ}
    (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    𝓕 (rescaledReference P z) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
  let k := kappa P
  let a := k * Real.pi / 2
  have hk : 0 < k := kappa_pos P
  have ha : 0 < a := by dsimp [a]; positivity
  apply isBigO_of_exp_abs (a := a) (C := 4 * k) ha
  have hAbs : Tendsto (fun y : ℝ => |y|) (cocompact ℝ) atTop := by
    simpa only [Real.norm_eq_abs] using! (tendsto_norm_cocompact_atTop (E := ℝ))
  filter_upwards [hAbs.eventually_ge_atTop (max (|z.im| / (Real.pi / 2)) (1 / a))] with y hy
  let w := (k : ℂ) * ((P.gammaPlus : ℂ) + (z - (Real.pi : ℂ) * y * I))
  have hwIm : w.im = k * (z.im - Real.pi * y) := by
    simp [w, Complex.mul_im]
  have hyIm : |z.im| ≤ Real.pi / 2 * |y| := by
    have h := (div_le_iff₀ (by positivity : 0 < Real.pi / 2)).mp ((le_max_left _ _).trans hy)
    simpa only [mul_comm] using h
  have hLower : a * |y| ≤ |w.im| := by
    rw [hwIm, abs_mul, abs_of_pos hk, show a * |y| = k * (Real.pi / 2 * |y|) by dsimp [a]; ring]
    apply mul_le_mul_of_nonneg_left _ hk.le
    have hTri := abs_sub_abs_le_abs_sub (Real.pi * y) z.im
    rw [abs_mul, abs_of_pos Real.pi_pos, abs_sub_comm] at hTri
    linarith
  have hOne : 1 ≤ |w.im| := ((div_le_iff₀ ha).mp ((le_max_right _ _).trans hy)).trans
    (by simpa only [mul_comm] using hLower)
  have hS := norm_sin_ge_exp_of_abs_im_ge_one hOne
  have hP : 0 < ‖Complex.sin w‖ := (by positivity : 0 < Real.exp |w.im| / 4).trans_le hS
  rw [fourier_rescaledReference P hz, continuousKernel]
  change ‖(k : ℂ) / Complex.sin w‖ ≤ _
  rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hk]
  calc
    _ ≤ k / (Real.exp |w.im| / 4) :=
      div_le_div_of_nonneg_left hk.le (by positivity) hS
    _ = 4 * k * Real.exp (-|w.im|) := by rw [Real.exp_neg]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

/-- The equality of the two absolutely convergent lattice sums in Lemma 3.2. -/
theorem antiferroelectric_reference_poisson (P : Parameters) (h : P.regime = .antiferroelectric)
    {z : ℂ} (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    complexMGF id (referenceMeasure P) z =
      ∑' j : ℤ, continuousKernel P (z - (Real.pi : ℂ) * (j : ℂ) * I) := by
  rw [complexMGF_referenceMeasure_eq_lattice P h hz]
  have hCosh (x : ℝ) : 2 * Real.cosh (gamma P * (2 * x)) ≠ 0 := by positivity
  have hCont : Continuous (rescaledReference P z) := by
    have hA : Continuous (fun x : ℝ => Real.exp (alpha P * (2 * x))) := by fun_prop
    have hB : Continuous (fun x : ℝ => 2 * Real.cosh (gamma P * (2 * x))) := by fun_prop
    have hD := Complex.continuous_ofReal.comp (hA.div hB hCosh)
    have hE : Continuous (fun x : ℝ => Complex.exp (z * ↑(2 * x))) := by fun_prop
    exact continuous_const.mul (hE.mul hD)
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay hCont
    (show (1 : ℝ) < 2 from by norm_num) (rescaledReference_decay P hz)
    (fourier_rescaledReference_decay P hz) 0
  have hEq (j : ℤ) : rescaledReference P z j = latticeReferenceTerm P z j :=
    two_mul_tiltedReferenceDensity_evenSite P z j
  simpa [hEq, fourier_rescaledReference P hz] using hP

end

end SixVertexJams.Spectral.Reference

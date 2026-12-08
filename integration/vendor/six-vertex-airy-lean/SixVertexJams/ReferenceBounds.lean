import SixVertexJams.ReferenceOrthogonal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Bounds on the continuous reference kernel

The real-axis estimates, pole formula, and integral bound in Lemma 3.5
for the disordered and critical regimes.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace SixVertexJams.Spectral.Reference

noncomputable section

private theorem sin_norm_sq (z : ℂ) :
    ‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sin_eq]
  simp only [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, ← Complex.ofReal_mul, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, sub_zero, zero_add]
  have hCos := Real.sin_sq_add_cos_sq z.re
  have hH := Real.cosh_sq_sub_sinh_sq z.im
  linear_combination (Real.sin z.re ^ 2) * hH + (Real.sinh z.im ^ 2) * hCos

private theorem angle_mem_pi (P : Parameters) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    kappa P * (P.gammaPlus + ξ) ∈ Ioo (0 : ℝ) Real.pi := by
  have hκ := kappa_pos P
  constructor
  · exact mul_pos hκ (by linarith [hξ.1])
  · rw [← kappa_mul_gamma_sum P]
    exact mul_lt_mul_of_pos_left (by linarith [hξ.2]) hκ

private theorem sin_angle_pos (P : Parameters) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    0 < Real.sin (kappa P * (P.gammaPlus + ξ)) :=
  Real.sin_pos_of_pos_of_lt_pi (angle_mem_pi P hξ).1 (angle_mem_pi P hξ).2

private theorem zero_mem_real_strip (P : Parameters) :
    (0 : ℝ) ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
  ⟨neg_neg_of_pos P.gammaPlus_pos, P.gammaMinus_pos⟩

/-- The real-axis kernel is the positive reciprocal sine kernel. -/
theorem continuousKernel_ofReal (P : Parameters) (ξ : ℝ) :
    continuousKernel P ξ =
      ((kappa P / Real.sin (kappa P * (P.gammaPlus + ξ)) : ℝ) : ℂ) := by
  unfold continuousKernel
  push_cast
  rfl

private theorem exists_sine_lower (P : Parameters) (S : Set ℝ)
    (hS : IsCompact S) (h₀ : S.Nonempty)
    (hSub : S ⊆ Ioo (-P.gammaPlus) P.gammaMinus) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ ξ ∈ S, s ≤ Real.sin (kappa P * (P.gammaPlus + ξ)) := by
  let f := fun ξ : ℝ => Real.sin (kappa P * (P.gammaPlus + ξ))
  have hCont : Continuous f := by unfold f; fun_prop
  obtain ⟨ξ, hξ, hMin⟩ := hS.exists_isMinOn h₀ hCont.continuousOn
  refine ⟨f ξ, sin_angle_pos P (hSub hξ), Real.sin_le_one _, ?_⟩
  exact fun η hη => hMin hη

/-- Lemma 3.5(i), for any compact set of real tilts in the strip. -/
theorem continuousKernel_uniform_real (P : Parameters) (S : Set ℝ) (hS : IsCompact S)
    (hSub : S ⊆ Ioo (-P.gammaPlus) P.gammaMinus) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ξ ∈ insert 0 S,
      C⁻¹ ≤ (continuousKernel P ξ).re ∧ (continuousKernel P ξ).re ≤ C := by
  have hSub' : insert 0 S ⊆ Ioo (-P.gammaPlus) P.gammaMinus :=
    insert_subset (zero_mem_real_strip P) hSub
  obtain ⟨s, hs, hs₁, hLower⟩ :=
    exists_sine_lower P (insert 0 S) (hS.insert 0) (insert_nonempty _ _) hSub'
  let C := max 1 (max (kappa P)⁻¹ (kappa P / s))
  have hC : (1 : ℝ) ≤ C := le_max_left ..
  refine ⟨C, hC, fun ξ hξ => ?_⟩
  rw [continuousKernel_ofReal, Complex.ofReal_re]
  have hκ := kappa_pos P
  have hSin := sin_angle_pos P (hSub' hξ)
  have hCκ : (kappa P)⁻¹ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCmax : kappa P / s ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  constructor
  · have hInv : C⁻¹ ≤ kappa P := by
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hκ) hCκ
    exact hInv.trans ((le_div_iff₀ hSin).2 (by
      simpa using mul_le_mul_of_nonneg_left (Real.sin_le_one _) hκ.le))
  · exact (div_le_div_of_nonneg_left hκ.le hs (hLower ξ hξ)).trans hCmax

/-- Lemma 3.5(iii) in the continuous regimes, where the theta ratio is one. -/
theorem continuousKernel_at_pole_shift (P : Parameters) (δ : ℂ) :
    continuousKernel P ((P.gammaMinus : ℂ) + δ) = -1 / continuousH P δ := by
  have hArg : (kappa P : ℂ) * ((P.gammaPlus : ℂ) + ((P.gammaMinus : ℂ) + δ)) =
      (kappa P : ℂ) * δ + (Real.pi : ℂ) := by
    have hCast : (kappa P : ℂ) * ((P.gammaMinus : ℂ) + (P.gammaPlus : ℂ)) = (Real.pi : ℂ) := by
      exact_mod_cast kappa_mul_gamma_sum P
    rw [← hCast]
    ring
  rw [continuousKernel, hArg, Complex.sin_add_pi, div_neg, continuousH, div_div_eq_mul_div]
  ring

private theorem cosh_exp_bounds (t : ℝ) :
    Real.exp |t| / 2 ≤ Real.cosh t ∧ Real.cosh t ≤ Real.exp |t| := by
  rw [← Real.cosh_abs t, Real.cosh_eq]
  have hn := Real.exp_pos (-|t|)
  have he : Real.exp (-|t|) ≤ Real.exp |t| := Real.exp_le_exp.mpr (neg_le_self (abs_nonneg t))
  constructor <;> linarith

private theorem sin_sq_le_one (x : ℝ) : Real.sin x ^ 2 ≤ 1 := by
  nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x)]

private theorem sin_sq_angle_pos (P : Parameters) :
    0 < Real.sin (kappa P * P.gammaPlus) ^ 2 := by
  have h := sin_angle_pos P (zero_mem_real_strip P)
  rw [add_zero] at h
  exact pow_pos h 2

private theorem norm_sq_continuousPhi_imag (P : Parameters) (y : ℝ) :
    ‖continuousPhi P (-(y : ℂ) * Complex.I)‖ ^ 2 =
      Real.sinh (kappa P * y) ^ 2 /
        (Real.sin (kappa P * P.gammaPlus) ^ 2 + Real.sinh (kappa P * y) ^ 2) := by
  have hκ : (kappa P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (kappa_pos P).ne'
  unfold continuousPhi continuousH
  rw [div_div_div_cancel_right₀ hκ, norm_div, div_pow, sin_norm_sq, sin_norm_sq]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Real.sinh_neg,
    even_two.neg_pow]

private theorem norm_sq_continuousKernel_vert (P : Parameters) (ξ y : ℝ) :
    ‖continuousKernel P ((ξ : ℂ) - (y : ℂ) * Complex.I)‖ ^ 2 =
      kappa P ^ 2 /
        (Real.sin (kappa P * (P.gammaPlus + ξ)) ^ 2 + Real.sinh (kappa P * y) ^ 2) := by
  unfold continuousKernel
  rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (kappa_pos P), sin_norm_sq]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Real.sinh_neg,
    even_two.neg_pow]

private theorem exp_abs_sq (P : Parameters) (y : ℝ) :
    Real.exp |kappa P * y| ^ 2 = Real.exp (2 * kappa P * |y|) := by
  rw [← Real.rpow_two, ← Real.exp_mul, abs_mul, abs_of_pos (kappa_pos P)]
  congr 1
  ring

/-- The imaginary-axis contraction estimate used in the continuous proof of
Lemma 3.5(ii). -/
theorem continuousPhi_imag_norm_sq_le (P : Parameters) (y : ℝ) :
    ‖continuousPhi P (-(y : ℂ) * Complex.I)‖ ^ 2 ≤
      1 - Real.sin (kappa P * P.gammaPlus) ^ 2 * Real.exp (-2 * kappa P * |y|) := by
  rw [norm_sq_continuousPhi_imag]
  let a := Real.sin (kappa P * P.gammaPlus) ^ 2
  let t := kappa P * y
  have ha : 0 < a := sin_sq_angle_pos P
  have hab : a ≤ 1 := sin_sq_le_one (kappa P * P.gammaPlus)
  have hDen : 0 < a + Real.sinh t ^ 2 := by positivity
  have hCosh := (cosh_exp_bounds t).2
  have hSq := pow_le_pow_left₀ (Real.cosh_pos t).le hCosh 2
  have hh := Real.cosh_sq_sub_sinh_sq t
  have hDenBound : a + Real.sinh t ^ 2 ≤ Real.exp (2 * kappa P * |y|) := by
    have he : Real.exp |t| ^ 2 = Real.exp (2 * kappa P * |y|) := exp_abs_sq P y
    rw [he] at hSq
    linarith
  have hExpProd : Real.exp (-2 * kappa P * |y|) * Real.exp (2 * kappa P * |y|) = 1 := by
    rw [← Real.exp_add, show -2 * kappa P * |y| + 2 * kappa P * |y| = 0 by ring, Real.exp_zero]
  have hFac : Real.exp (-2 * kappa P * |y|) * (a + Real.sinh t ^ 2) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left hDenBound (Real.exp_pos _).le).trans_eq hExpProd
  change Real.sinh t ^ 2 / (a + Real.sinh t ^ 2) ≤
    1 - a * Real.exp (-2 * kappa P * |y|)
  apply (div_le_iff₀ hDen).mpr
  nlinarith [mul_le_mul_of_nonneg_left hFac ha.le]

/-- The vertical-line norm estimate, uniform under a uniform lower bound on
the real-axis sine. -/
theorem continuousKernel_vert_norm_sq_le (P : Parameters) {ξ s : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hξ : s ≤ Real.sin (kappa P * (P.gammaPlus + ξ)))
    (y : ℝ) : ‖continuousKernel P ((ξ : ℂ) - (y : ℂ) * Complex.I)‖ ^ 2 ≤
      (4 * kappa P ^ 2 / s ^ 2) * Real.exp (-2 * kappa P * |y|) := by
  rw [norm_sq_continuousKernel_vert]
  let t := kappa P * y
  let a := Real.sin (kappa P * (P.gammaPlus + ξ))
  have ht : (Real.exp |t| / 2) ^ 2 ≤ Real.cosh t ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) (cosh_exp_bounds t).1 2
  have hE : Real.exp |t| ^ 2 = Real.exp (2 * kappa P * |y|) := exp_abs_sq P y
  rw [div_pow, hE] at ht
  have hh := Real.cosh_sq_sub_sinh_sq t
  have hsSq : s ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hs.le hξ 2
  have hsSq₁ : s ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hs.le hs₁ 2
  have hLower : s ^ 2 * (Real.exp (2 * kappa P * |y|) / 4) ≤ a ^ 2 + Real.sinh t ^ 2 := by
    calc
      _ ≤ s ^ 2 * Real.cosh t ^ 2 := by norm_num at ht; gcongr
      _ = s ^ 2 + s ^ 2 * Real.sinh t ^ 2 := by nlinarith
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hsSq₁ (sq_nonneg (Real.sinh t))]
  have hPos : 0 < s ^ 2 * (Real.exp (2 * kappa P * |y|) / 4) := by positivity
  calc
    _ ≤ kappa P ^ 2 / (s ^ 2 * (Real.exp (2 * kappa P * |y|) / 4)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hPos hLower
    _ = _ := by
      rw [show -2 * kappa P * |y| = -(2 * kappa P * |y|) by ring, Real.exp_neg]
      field_simp [hs.ne', Real.exp_ne_zero]

private theorem integral_one_sub_mul_pow_le {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (n : ℕ) :
    (∫ u in Ioo (0 : ℝ) 1, (1 - c * u) ^ n) ≤ (((n : ℝ) + 1) * c)⁻¹ := by
  let F := fun u : ℝ => -((1 - c * u) ^ (n + 1)) / (((n : ℝ) + 1) * c)
  have hd (u : ℝ) : HasDerivAt F ((1 - c * u) ^ n) u := by
    have hInner : HasDerivAt (fun u : ℝ => 1 - c * u) (-c) u := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id u).const_mul c).const_sub 1
    have hF := ((hInner.pow (n + 1)).neg).div_const (((n : ℝ) + 1) * c)
    convert hF using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hc.ne', hn]
  have hInt : IntervalIntegrable (fun u : ℝ => (1 - c * u) ^ n) volume 0 1 :=
    (show Continuous (fun u : ℝ => (1 - c * u) ^ n) by fun_prop).intervalIntegrable 0 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun u _ => hd u) hInt]
  have hD : 0 < ((n : ℝ) + 1) * c := by positivity
  have hN : 0 ≤ (1 - c) ^ (n + 1) := pow_nonneg (sub_nonneg.mpr hc₁) _
  unfold F
  simp only [mul_one, mul_zero, sub_zero, one_pow, ← sub_div, neg_sub_neg]
  rw [← one_div]
  exact div_le_div_of_nonneg_right (sub_le_self _ hN) hD.le

theorem integrable_exp_neg_abs {r : ℝ} (hr : 0 < r) :
    Integrable (fun y : ℝ => Real.exp (-r * |y|)) := by
  have ha : IntegrableOn (fun y : ℝ => Real.exp (-r * |y|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0).congr_fun
      (fun y hy => by rw [abs_of_pos hy]) measurableSet_Ioi
  have hb : IntegrableOn (fun y : ℝ => Real.exp (-r * |y|)) (Iic 0) :=
    (integrableOn_exp_mul_Iic hr 0).congr_fun
      (fun y hy => by rw [abs_of_nonpos hy, mul_neg, neg_mul, neg_neg]) measurableSet_Iic
  rw [← integrableOn_univ, ← (Iic_union_Ioi : Iic (0 : ℝ) ∪ Ioi 0 = univ), integrableOn_union]
  exact ⟨hb, ha⟩

theorem continuousPhi_imag_norm_le_one (P : Parameters) (y : ℝ) :
    ‖continuousPhi P (-(y : ℂ) * Complex.I)‖ ≤ 1 := by
  have h := (continuousPhi_imag_norm_sq_le P y).trans
    (sub_le_self _ (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] using Real.sqrt_le_sqrt h

theorem continuousKernel_vert_norm_le (P : Parameters) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) (y : ℝ) :
    ‖continuousKernel P ((ξ : ℂ) - (y : ℂ) * Complex.I)‖ ≤
      Real.sqrt (4 * kappa P ^ 2 / Real.sin (kappa P * (P.gammaPlus + ξ)) ^ 2) *
        Real.exp (-kappa P * |y|) := by
  let s := Real.sin (kappa P * (P.gammaPlus + ξ))
  have hs : 0 < s := sin_angle_pos P hξ
  have hs₁ : s ≤ 1 := Real.sin_le_one _
  let B := 4 * kappa P ^ 2 / s ^ 2
  have hB : 0 ≤ B := by unfold B; positivity
  have h := Real.sqrt_le_sqrt (continuousKernel_vert_norm_sq_le P hs hs₁ le_rfl y)
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hB, ← Real.exp_half] at h
  rw [show (-2 * kappa P * |y|) / 2 = -kappa P * |y| by ring] at h
  exact h

private def decayEnvelope (r c : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  (1 - c * Real.exp (-r * y)) ^ n * Real.exp (-r * y)

private theorem envelope_base_nonneg {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (hc₁ : c ≤ 1)
    {y : ℝ} (hy : 0 ≤ y) : 0 ≤ 1 - c * Real.exp (-r * y) := by
  have hExp : Real.exp (-r * y) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) hy)
  have ha := (mul_le_mul_of_nonneg_left hExp hc.le).trans (mul_one c ▸ hc₁)
  exact sub_nonneg.mpr ha

private theorem integrable_decayEnvelope_abs {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hc₁ : c ≤ 1) (n : ℕ) :
    Integrable (fun y : ℝ => decayEnvelope r c n |y|) := by
  have hm : Measurable (fun y : ℝ => decayEnvelope r c n |y|) := by unfold decayEnvelope; fun_prop
  refine (integrable_exp_neg_abs hr).mono' hm.aestronglyMeasurable (.of_forall fun y => ?_)
  have hz := envelope_base_nonneg hr hc hc₁ (abs_nonneg y)
  have hle : 1 - c * Real.exp (-r * |y|) ≤ 1 := sub_le_self _ (mul_nonneg hc.le (Real.exp_pos _).le)
  unfold decayEnvelope
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hz _) (Real.exp_pos _).le)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ hz hle)

private theorem exp_neg_mul_image (r : ℝ) (hr : 0 < r) :
    (fun y : ℝ => Real.exp (-r * y)) '' Ioi (0 : ℝ) = Ioo 0 1 := by
  ext u
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (neg_neg_of_pos hr) hy)⟩
  · intro hu
    have hlog : Real.log u < 0 := Real.log_neg hu.1 hu.2
    refine ⟨Real.log u / (-r), div_pos_of_neg_of_neg hlog (neg_neg_of_pos hr), ?_⟩
    change Real.exp (-r * (Real.log u / (-r))) = u
    rw [mul_comm (-r), div_mul_cancel₀ _ (neg_ne_zero.mpr hr.ne'), Real.exp_log hu.1]

private theorem integral_decayEnvelope_abs_le {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hc₁ : c ≤ 1) (n : ℕ) :
    (∫ y : ℝ, decayEnvelope r c n |y|) ≤ (2 / (r * c)) / ((n : ℝ) + 1) := by
  let f := fun y : ℝ => Real.exp (-r * y)
  let g := fun u : ℝ => (1 - c * u) ^ n
  have hDeriv (y : ℝ) (_ : y ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt f (-r * f y) (Ioi (0 : ℝ)) y := by
    have hD : HasDerivAt (fun y : ℝ => -r * y) (-r) y := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id y).const_mul (-r)
    simpa only [f, mul_comm] using hD.exp.hasDerivWithinAt
  have hf : InjOn f (Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    exact mul_left_cancel₀ (neg_ne_zero.mpr hr.ne') (Real.exp_injective hxy)
  have hJ := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hDeriv hf g
  have hPoint (y : ℝ) (_ : y ∈ Ioi (0 : ℝ)) :
      |-r * f y| • g (f y) = r * decayEnvelope r c n y := by
    simp only [abs_mul, abs_neg, abs_of_pos hr, f, abs_of_pos (Real.exp_pos _),
      smul_eq_mul, g, decayEnvelope]
    ring
  rw [show f '' Ioi (0 : ℝ) = Ioo 0 1 from exp_neg_mul_image r hr,
    setIntegral_congr_fun measurableSet_Ioi hPoint, integral_const_mul] at hJ
  have hHalf : r * (∫ y in Ioi (0 : ℝ), decayEnvelope r c n y) ≤
      (((n : ℝ) + 1) * c)⁻¹ := by
    rw [← hJ]
    exact integral_one_sub_mul_pow_le hc hc₁ n
  rw [integral_comp_abs]
  calc
    _ ≤ 2 * ((((n : ℝ) + 1) * c)⁻¹ / r) := by
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hr).mpr (by simpa only [mul_comm] using hHalf))
        (by norm_num)
    _ = _ := by
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hr.ne', hc.ne', hn]

/-- Lemma 3.5(ii) for the continuous regimes, including integrability
and one constant valid for all positive degrees and all tilts in the compact set. -/
theorem continuousKernel_L2_bound (P : Parameters) (S : Set ℝ) (hS : IsCompact S)
    (hSub : S ⊆ Ioo (-P.gammaPlus) P.gammaMinus) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ ∈ insert 0 S, ∀ n : ℕ, 0 < n →
      let f := fun y : ℝ =>
        ‖continuousPhi P (-(y : ℂ) * Complex.I)‖ ^ (2 * n) *
          ‖continuousKernel P ((ξ : ℂ) - (y : ℂ) * Complex.I)‖ ^ 2
      Integrable f ∧ (∫ y : ℝ, f y) ≤ C / (n : ℝ) := by
  have hSub' : insert 0 S ⊆ Ioo (-P.gammaPlus) P.gammaMinus :=
    insert_subset (zero_mem_real_strip P) hSub
  obtain ⟨s, hs, hs₁, hLower⟩ :=
    exists_sine_lower P (insert 0 S) (hS.insert 0) (insert_nonempty _ _) hSub'
  let r := 2 * kappa P
  let c := Real.sin (kappa P * P.gammaPlus) ^ 2
  let A := 4 * kappa P ^ 2 / s ^ 2
  have hr : 0 < r := mul_pos (by norm_num) (kappa_pos P)
  have hc : 0 < c := sin_sq_angle_pos P
  have hc₁ : c ≤ 1 := sin_sq_le_one _
  have hA : 0 < A := div_pos (mul_pos (by norm_num) (pow_pos (kappa_pos P) _)) (pow_pos hs _)
  let C := A * (2 / (r * c))
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, fun ξ hξ n hn => ?_⟩
  dsimp only
  let f := fun y : ℝ =>
    ‖continuousPhi P (-(y : ℂ) * Complex.I)‖ ^ (2 * n) *
      ‖continuousKernel P ((ξ : ℂ) - (y : ℂ) * Complex.I)‖ ^ 2
  have hf₀ (y : ℝ) : 0 ≤ f y := by unfold f; positivity
  have hDom (y : ℝ) : f y ≤ A * decayEnvelope r c n |y| := by
    have hExpArg : -r * |y| = -2 * kappa P * |y| := by unfold r; ring
    have hPhi : ‖continuousPhi P (-(y : ℂ) * Complex.I)‖ ^ 2 ≤
        1 - c * Real.exp (-r * |y|) := by
      rw [hExpArg]
      exact continuousPhi_imag_norm_sq_le P y
    have hK : ‖continuousKernel P ((ξ : ℂ) - (y : ℂ) * Complex.I)‖ ^ 2 ≤
        A * Real.exp (-r * |y|) := by
      rw [hExpArg]
      exact continuousKernel_vert_norm_sq_le P hs hs₁ (hLower ξ hξ) y
    unfold f decayEnvelope
    rw [pow_mul]
    calc
      _ ≤ (1 - c * Real.exp (-r * |y|)) ^ n * (A * Real.exp (-r * |y|)) :=
        mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) hPhi _) hK (sq_nonneg _)
          (pow_nonneg (envelope_base_nonneg hr hc hc₁ (abs_nonneg y)) _)
      _ = _ := by ring
  have hm : Measurable f := by
    unfold f continuousPhi continuousH continuousKernel
    fun_prop
  have hEnvelope := integrable_decayEnvelope_abs hr hc hc₁ n
  have hInt : Integrable f :=
    (hEnvelope.const_mul A).mono' hm.aestronglyMeasurable (.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf₀ y)]
      exact hDom y)
  refine ⟨hInt, ?_⟩
  change (∫ y : ℝ, f y) ≤ C / (n : ℝ)
  calc
    _ ≤ ∫ y : ℝ, A * decayEnvelope r c n |y| :=
      integral_mono hInt (hEnvelope.const_mul A) hDom
    _ ≤ A * ((2 / (r * c)) / ((n : ℝ) + 1)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_decayEnvelope_abs_le hr hc hc₁ n) hA.le
    _ = C / ((n : ℝ) + 1) := by unfold C; rw [mul_div_assoc]
    _ ≤ _ := div_le_div_of_nonneg_left hC.le (by exact_mod_cast hn) (by linarith)

end

end SixVertexJams.Spectral.Reference

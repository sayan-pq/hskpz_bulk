import SixVertexJams.ReferenceThetaKernel
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Algebra.Field.Periodic

/-!
# Uniform bounds for the antiferroelectric reference functions

On the real axis the periodic theta factor is bounded away from zero and is
globally Lipschitz. This gives the uniform pole-factor estimate in Lemma 3.5.
-/

namespace SixVertexJams.Spectral.Reference

open Complex Filter Set MeasureTheory
open scoped BigOperators

noncomputable section

theorem thetaFourProduct_norm_pos (P : Parameters) (x : ℝ) :
    0 < ‖thetaFourProduct P x‖ :=
  (thetaFourProduct_real_pos P x).trans_le (Complex.re_le_norm _)

private theorem thetaFourProduct_periodic_on_real (P : Parameters) :
    Function.Periodic (fun x : ℝ => thetaFourProduct P x) (2 * gamma P) := by
  intro x
  push_cast
  exact thetaFourProduct_period P x

/-- Uniform positive lower and upper bounds for the periodic real theta factor. -/
theorem exists_thetaFourProduct_norm_bounds (P : Parameters) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ x : ℝ, m ≤ ‖thetaFourProduct P x‖ ∧ ‖thetaFourProduct P x‖ ≤ M := by
  let c := 2 * gamma P
  have hc : 0 < c := mul_pos (by norm_num) (gamma_pos P)
  have hNonempty : (Icc (0 : ℝ) c).Nonempty := ⟨0, le_refl _, hc.le⟩
  have hCont : Continuous (fun x : ℝ => thetaFourProduct P x) :=
    (differentiable_thetaFourProduct P).continuous.comp Complex.continuous_ofReal
  obtain ⟨x₀, hx₀, hMin⟩ := isCompact_Icc.exists_isMinOn hNonempty hCont.norm.continuousOn
  obtain ⟨x₁, hx₁, hMax⟩ := isCompact_Icc.exists_isMaxOn hNonempty hCont.norm.continuousOn
  refine ⟨‖thetaFourProduct P x₀‖, ‖thetaFourProduct P x₁‖, thetaFourProduct_norm_pos P x₀,
    thetaFourProduct_norm_pos P x₁, fun x => ?_⟩
  obtain ⟨y, hy, hEq⟩ := (thetaFourProduct_periodic_on_real P).exists_mem_Ioc hc x 0
  have hy' : y ∈ Icc (0 : ℝ) c := Ioc_subset_Icc_self (by simpa only [zero_add] using hy)
  rw [hEq]
  exact ⟨hMin hy', hMax hy'⟩

theorem exists_thetaFourProduct_lipschitz (P : Parameters) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, ‖thetaFourProduct P y - thetaFourProduct P x‖ ≤ C * |y - x| := by
  let c := 2 * gamma P
  have hc : 0 < c := mul_pos (by norm_num) (gamma_pos P)
  let f := fun x : ℝ => thetaFourProduct P x
  have hp : Function.Periodic f c := thetaFourProduct_periodic_on_real P
  have hD (x : ℝ) : HasDerivAt f (deriv (thetaFourProduct P) x) x :=
    ((differentiable_thetaFourProduct P x).hasDerivAt).comp_ofReal
  have hCont : Continuous (deriv f) := by
    rw [show deriv f = (fun x : ℝ => deriv (thetaFourProduct P) x) from funext fun x => (hD x).deriv]
    have hComplex : Continuous (deriv (thetaFourProduct P)) :=
      continuous_iff_continuousAt.mpr fun x =>
        ((differentiable_thetaFourProduct P).analyticAt x).deriv.continuousAt
    exact hComplex.comp Complex.continuous_ofReal
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) c) hCont.continuousOn
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_refl _, hc.le⟩)
  have hpD : Function.Periodic (deriv f) c := by
    intro x
    rw [← deriv_comp_add_const, show (fun y => f (y + c)) = f from funext hp]
  have hB (x : ℝ) : ‖deriv f x‖ ≤ C := by
    obtain ⟨y, hy, hEq⟩ := hpD.exists_mem_Ioc hc x 0
    rw [hEq]
    exact hC y (Ioc_subset_Icc_self (by simpa only [zero_add] using hy))
  refine ⟨C, hC₀, fun x y => ?_⟩
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (s := (univ : Set ℝ)) (fun x _ => (hD x).differentiableAt)
    (fun x _ => hB x) convex_univ (mem_univ x) (mem_univ y)

/-- The uniform real pole-factor estimate in Lemma 3.5(iii). -/
theorem exists_afTheta_norm_sub_one_le (P : Parameters) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (δ : ℝ), ‖afTheta P n δ - 1‖ ≤ C * |δ| := by
  obtain ⟨m, M, hm, _, hB⟩ := exists_thetaFourProduct_norm_bounds P
  obtain ⟨C, hC, hL⟩ := exists_thetaFourProduct_lipschitz P
  refine ⟨C / m, div_nonneg hC hm.le, fun n δ => ?_⟩
  let x := (n : ℝ) * P.gammaPlus
  let d := thetaFourProduct P x
  have hd : d ≠ 0 := norm_pos_iff.mp (thetaFourProduct_norm_pos P x)
  have hEq : afTheta P n δ - 1 =
      (thetaFourProduct P ((x + δ : ℝ) : ℂ) - d) / d := by
    have hd' : thetaFourProduct P ((n : ℂ) * (P.gammaPlus : ℂ)) ≠ 0 := by
      try dsimp [d, x] at hd
      exact_mod_cast hd
    try dsimp [afTheta, x, d]
    push_cast
    rw [sub_div, div_self hd']
  rw [hEq, norm_div]
  calc
    _ ≤ (C * |δ|) / ‖d‖ := by
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      simpa only [add_sub_cancel_left] using hL x (x + δ)
    _ ≤ (C * |δ|) / m :=
      div_le_div_of_nonneg_left (mul_nonneg hC (abs_nonneg _)) hm (hB x).1
    _ = _ := by ring

theorem afH_ne_zero_on_rectangle (P : Parameters) {z : ℂ}
    (hRe : z.re ∈ Ioo 0 (2 * gamma P)) (hIm : |z.im| < Real.pi) : afH P z ≠ 0 :=
  afH_ne_zero_of_sin_ne_zero P hIm (sin_kappa_mul_ne_zero_of_re_mem P hRe)

theorem exists_thetaFourProduct_strip_bound (P : Parameters) (b : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x y : ℝ, y ∈ Icc (-b) b →
      ‖thetaFourProduct P ((x : ℂ) + (y : ℂ) * I)‖ ≤ M := by
  let c := 2 * gamma P
  let f := fun p : ℝ × ℝ => thetaFourProduct P ((p.1 : ℂ) + (p.2 : ℂ) * I)
  have hc : 0 < c := mul_pos (by norm_num) (gamma_pos P)
  have hf : Continuous f := by
    apply (differentiable_thetaFourProduct P).continuous.comp
    try dsimp [f]
    fun_prop
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) c ×ˢ Icc (-b) b) hf.continuousOn
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x y hy => ?_⟩
  have hp : Function.Periodic (fun x : ℝ => f (x, y)) c := by
    intro x
    try dsimp [f, c]
    push_cast
    rw [show (x : ℂ) + 2 * (gamma P : ℂ) + (y : ℂ) * I =
        (x : ℂ) + (y : ℂ) * I + 2 * (gamma P : ℂ) by ring, thetaFourProduct_period]
  obtain ⟨x₀, hx₀, hEq⟩ := hp.exists_mem_Ioc hc x 0
  change ‖f (x, y)‖ ≤ _
  rw [hEq]
  exact (hB (x₀, y) ⟨Ioc_subset_Icc_self (by simpa only [zero_add] using hx₀), hy⟩).trans
    (le_max_left _ _)

/-- The reference kernels are uniformly bounded on the compact vertical strips in Lemma 3.5. -/
theorem exists_afK_compact_strip_bound (P : Parameters) {J : Set ℝ} (hJ : IsCompact J)
    (hRange : J ⊆ Ioo (-P.gammaPlus) P.gammaMinus) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x y : ℝ), x ∈ J → y ∈ Icc (-Real.pi / 2) (Real.pi / 2) →
      ‖afK P n ((x : ℂ) + (y : ℂ) * I)‖ ≤ C := by
  let b := Real.pi / 2
  let R := J ×ˢ Icc (-b) b
  let z := fun p : ℝ × ℝ => (P.gammaPlus : ℂ) + ((p.1 : ℂ) + (p.2 : ℂ) * I)
  have hz : Continuous z := by dsimp [z]; fun_prop
  have hH (p : ℝ × ℝ) (hp : p ∈ R) : afH P (z p) ≠ 0 := by
    apply afH_ne_zero_on_rectangle P
    · have h := hRange hp.1
      simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
      unfold gamma
      constructor <;> linarith [h.1, h.2]
    · simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
      have hY : p.2 ∈ Icc (-b) b := hp.2
      apply abs_lt.mpr
      constructor <;> dsimp [b] at hY <;> linarith [hY.1, hY.2, Real.pi_pos]
  have hC : ContinuousOn (fun p => (afH P (z p))⁻¹) R :=
    ((differentiable_afH P).continuous.comp hz).continuousOn.inv₀ hH
  obtain ⟨B, hB⟩ := (hJ.prod isCompact_Icc).exists_bound_of_continuousOn hC
  obtain ⟨m, _, hm, _, hMin⟩ := exists_thetaFourProduct_norm_bounds P
  obtain ⟨M, hM, hMax⟩ := exists_thetaFourProduct_strip_bound P b
  refine ⟨M * max B 1 / m, by positivity, fun n x y hx hy => ?_⟩
  have hy' : y ∈ Icc (-b) b := by simpa only [b, neg_div] using hy
  let x₀ := ((n : ℝ) + 1) * P.gammaPlus + x
  let x₁ := (n : ℝ) * P.gammaPlus
  have hEq : ‖afK P n ((x : ℂ) + (y : ℂ) * I)‖ =
      ‖thetaFourProduct P ((x₀ : ℂ) + (y : ℂ) * I)‖ * ‖(afH P (z (x, y)))⁻¹‖ /
        ‖thetaFourProduct P x₁‖ := by
    rw [afK, div_eq_mul_inv, mul_inv_rev]
    simp only [norm_mul, norm_inv, div_eq_mul_inv]
    try dsimp [x₀, x₁, z]
    push_cast
    rw [add_assoc]
    ring
  rw [hEq]
  calc
    _ ≤ M * max B 1 / ‖thetaFourProduct P x₁‖ := by
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul (hMax x₀ y hy') ((hB (x, y) ⟨hx, hy'⟩).trans (le_max_left _ _))
        (norm_nonneg _) hM.le
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hm (hMin x₁).1

private theorem thetaPhase_pure_imaginary (P : Parameters) (y : ℝ) :
    thetaPhase P ((y : ℂ) * I) = (Real.exp (-2 * kappa P * y) : ℂ) := by
  rw [thetaPhase, Complex.ofReal_exp]
  congr 1
  push_cast
  calc
    _ = (2 * (kappa P : ℂ) * y) * I ^ 2 := by ring
    _ = _ := by rw [I_sq]; ring

private theorem norm_qProduct_le_of_termwise_le {q z w : ℂ} (hq : ‖q‖ < 1)
    (h : ∀ n : ℕ, ‖1 - q ^ (n + 1) * z‖ ≤ ‖1 - q ^ (n + 1) * w‖) :
    ‖qProduct q z‖ ≤ ‖qProduct q w‖ := by
  have hZ := ((multipliable_qProduct hq z).hasProd.norm).tendsto_prod_nat
  have hW := ((multipliable_qProduct hq w).hasProd.norm).tendsto_prod_nat
  exact le_of_tendsto_of_tendsto hZ hW
    (.of_forall fun n => Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h i))

private theorem norm_qProduct_phase_vertical_le (P : Parameters) (x : ℝ) {y : ℝ}
    (hy : |y| ≤ Real.pi / 2) :
    ‖qProduct ((afNome P : ℂ) ^ 2) (thetaPhase P ((y : ℂ) * I))‖ ≤
      ‖qProduct ((afNome P : ℂ) ^ 2) (thetaPhase P ((x : ℂ) + (y : ℂ) * I))‖ := by
  let Q := afNome P ^ 2
  let r := Real.exp (-2 * kappa P * y)
  have hQ : 0 < Q := pow_pos (afNome_pos P) _
  have hQ₁ : Q < 1 := pow_lt_one₀ (afNome_pos P).le (afNome_lt_one P) (by norm_num)
  have hQr : Q * r < 1 := by
    try dsimp [Q, r]
    rw [afNome, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_lt_one_iff.mpr
    norm_num
    have hyLo := (abs_le.mp hy).1
    nlinarith [mul_pos (kappa_pos P) (show 0 < Real.pi + y by linarith [Real.pi_pos])]
  have hQCast : ((Q : ℝ) : ℂ) = (afNome P : ℂ) ^ 2 := by
    try dsimp [Q]
    exact Complex.ofReal_pow _ _
  rw [← hQCast]
  apply norm_qProduct_le_of_termwise_le (hQCast ▸ norm_afNome_sq_lt_one P)
  intro n
  have hLt : Q ^ (n + 1) * r < 1 := by
    rw [pow_succ, mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg hQ.le (Real.exp_pos _).le)
      (pow_le_one₀ hQ.le hQ₁.le)).trans_lt hQr
  have hZ : ‖thetaPhase P ((x : ℂ) + (y : ℂ) * I)‖ = r := by
    rw [norm_thetaPhase]
    simp [r]
  rw [thetaPhase_pure_imaginary, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, norm_real, Real.norm_eq_abs]
  change |1 - Q ^ (n + 1) * r| ≤ _
  rw [abs_of_pos (sub_pos.mpr hLt)]
  simpa only [norm_one, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hQ, hZ,
    Complex.ofReal_one, Complex.ofReal_pow] using
    norm_sub_norm_le (1 : ℂ) (((Q : ℂ) ^ (n + 1)) * thetaPhase P ((x : ℂ) + (y : ℂ) * I))

private theorem complex_sin_norm_sq (z : ℂ) :
    ‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sin_eq]
  simp only [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, zero_add, Complex.I_re, Complex.I_im,
    mul_one]
  have h1 := Real.sin_sq_add_cos_sq z.re
  have h2 := Real.cosh_sq_sub_sinh_sq z.im
  linear_combination (Real.sinh z.im ^ 2) * h1 + (Real.sin z.re ^ 2) * h2

private theorem norm_sin_vertical_strict (P : Parameters) (y : ℝ) :
    ‖Complex.sin ((kappa P : ℂ) * ((y : ℂ) * I))‖ <
      ‖Complex.sin ((kappa P : ℂ) * ((P.gammaPlus : ℂ) + (y : ℂ) * I))‖ := by
  have hk := kappa_pos P
  have hπ : kappa P * (2 * gamma P) = Real.pi := by exact_mod_cast kappa_mul_period P
  have hInside : kappa P * P.gammaPlus < Real.pi := by
    rw [← hπ]
    apply mul_lt_mul_of_pos_left _ hk
    unfold gamma
    linarith [P.gammaMinus_pos]
  have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos hk P.gammaPlus_pos) hInside
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  simp only [complex_sin_norm_sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
    zero_add, mul_one, Real.sin_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  nlinarith [sq_pos_of_pos hs]

private theorem norm_afH_eq (P : Parameters) (z : ℂ) :
    ‖afH P z‖ =
      (‖Complex.sin ((kappa P : ℂ) * z)‖ / kappa P) *
        (‖qProduct ((afNome P : ℂ) ^ 2) (thetaPhase P z)‖ *
          ‖qProduct ((afNome P : ℂ) ^ 2) (thetaPhase P (-z))‖ /
            ‖qProduct ((afNome P : ℂ) ^ 2) 1‖ ^ 2) := by
  simp only [afH, norm_mul, norm_div, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos (kappa_pos P)]

/-- The AF reference function contracts on the entire imaginary integration interval. -/
theorem norm_afPhi_pure_imaginary_lt_one (P : Parameters) {y : ℝ} (hy : |y| ≤ Real.pi / 2) :
    ‖afPhi P ((y : ℂ) * I)‖ < 1 := by
  let z := (y : ℂ) * I
  let w := (P.gammaPlus : ℂ) + z
  let q := (afNome P : ℂ) ^ 2
  let A := fun z => ‖qProduct q (thetaPhase P z)‖
  let D := ‖qProduct q 1‖ ^ 2
  have hA : A z ≤ A w := norm_qProduct_phase_vertical_le P P.gammaPlus hy
  have hA' : A (-z) ≤ A (-w) := by
    have h := norm_qProduct_phase_vertical_le P (-P.gammaPlus) (y := -y) (by rwa [abs_neg])
    simp only [Complex.ofReal_neg] at h
    simpa [A, q, z, w, neg_add, neg_mul, add_comm] using h
  have hP : A z * A (-z) / D ≤ A w * A (-w) / D :=
    div_le_div_of_nonneg_right (mul_le_mul hA hA' (norm_nonneg _) (norm_nonneg _)) (sq_nonneg _)
  have hw : |w.im| < Real.pi := by
    have h : |w.im| = |y| := by simp [w, z]
    rw [h]
    linarith [Real.pi_pos]
  have hwNeg : |(-w).im| < Real.pi := by simpa only [Complex.neg_im, abs_neg] using hw
  have hPos : 0 < A w * A (-w) / D := by
    apply div_pos
    · exact mul_pos (norm_pos_iff.mpr (qProduct_thetaPhase_ne_zero P hw))
        (norm_pos_iff.mpr (qProduct_thetaPhase_ne_zero P hwNeg))
    · exact pow_pos (norm_pos_iff.mpr (qProduct_one_ne_zero_of_norm_lt_one
        (norm_afNome_sq_lt_one P))) _
  have hSin := div_lt_div_of_pos_right (norm_sin_vertical_strict P y) (kappa_pos P)
  rw [afPhi, norm_div, norm_afH_eq, norm_afH_eq]
  change ((‖Complex.sin ((kappa P : ℂ) * z)‖ / kappa P) * (A z * A (-z) / D)) /
    ((‖Complex.sin ((kappa P : ℂ) * w)‖ / kappa P) * (A w * A (-w) / D)) < 1
  have hDen : 0 < (‖Complex.sin ((kappa P : ℂ) * w)‖ / kappa P) * (A w * A (-w) / D) :=
    mul_pos ((div_nonneg (norm_nonneg _) (kappa_pos P).le).trans_lt hSin) hPos
  apply (div_lt_one hDen).mpr
  exact (mul_le_mul_of_nonneg_left hP (div_nonneg (norm_nonneg _) (kappa_pos P).le)).trans_lt
    (mul_lt_mul_of_pos_right hSin hPos)

private theorem afH_shift_ne_zero_on_vertical (P : Parameters) {x y : ℝ}
    (hx : x ∈ Ioo (-P.gammaPlus) P.gammaMinus) (hy : y ∈ Icc (-Real.pi / 2) (Real.pi / 2)) :
    afH P ((P.gammaPlus : ℂ) + ((x : ℂ) - (y : ℂ) * I)) ≠ 0 := by
  apply afH_ne_zero_on_rectangle P
  · simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, sub_zero]
    unfold gamma
    constructor <;> linarith [hx.1, hx.2]
  · simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_I_im,
      Complex.ofReal_re, zero_sub, zero_add, abs_neg]
    apply abs_lt.mpr
    constructor <;> linarith [hy.1, hy.2, Real.pi_pos]

set_option maxHeartbeats 800000 in
private theorem afPhi_continuousOn_imaginary_interval (P : Parameters) :
    ContinuousOn (fun y : ℝ => afPhi P (-(y : ℂ) * I)) (Icc (-Real.pi / 2) (Real.pi / 2)) := by
  let z (y : ℝ) := -(y : ℂ) * I
  have hZ : Continuous z := by unfold z; fun_prop
  have hShift : Continuous (fun y : ℝ => (P.gammaPlus : ℂ) + z y) :=
    continuous_const.add hZ
  have hN : Continuous (fun y => afH P (z y)) := (differentiable_afH P).continuous.comp hZ
  have hD : Continuous (fun y => afH P ((P.gammaPlus : ℂ) + z y)) :=
    (differentiable_afH P).continuous.comp hShift
  change ContinuousOn (fun y => afH P (z y) / afH P ((P.gammaPlus : ℂ) + z y)) _
  apply ContinuousOn.div hN.continuousOn hD.continuousOn
  intro y hy
  have h0 : (0 : ℝ) ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
      ⟨neg_neg_of_pos P.gammaPlus_pos, P.gammaMinus_pos⟩
  simpa only [z, Complex.ofReal_zero, zero_sub, neg_mul] using afH_shift_ne_zero_on_vertical P h0 hy

theorem exists_afPhi_norm_contraction (P : Parameters) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ y ∈ Icc (-Real.pi / 2) (Real.pi / 2),
      ‖afPhi P (-(y : ℂ) * I)‖ ≤ r := by
  have hT : (Icc (-Real.pi / 2) (Real.pi / 2)).Nonempty :=
    ⟨0, by constructor <;> linarith [Real.pi_pos]⟩
  obtain ⟨y, hy, hMax⟩ := isCompact_Icc.exists_isMaxOn hT (afPhi_continuousOn_imaginary_interval P).norm
  refine ⟨‖afPhi P (-(y : ℂ) * I)‖, norm_nonneg _, ?_, fun v hv => hMax hv⟩
  have hy' : |-y| ≤ Real.pi / 2 := by
    rw [abs_neg, abs_le]
    exact ⟨by linarith [hy.1], hy.2⟩
  simpa only [Complex.ofReal_neg] using norm_afPhi_pure_imaginary_lt_one P hy'

/-- The real reference kernels are uniformly bounded away from zero on compact subsets of the strip. -/
theorem exists_afK_compact_real_lower_bound (P : Parameters) {J : Set ℝ} (hJ : IsCompact J)
    (hRange : J ⊆ Ioo (-P.gammaPlus) P.gammaMinus) :
    ∃ m : ℝ, 0 < m ∧ ∀ (n : ℕ) (x : ℝ), x ∈ J → m ≤ ‖afK P n x‖ := by
  have hC : Continuous (fun x : ℝ => afH P ((P.gammaPlus : ℂ) + x)) :=
    (differentiable_afH P).continuous.comp (by fun_prop)
  obtain ⟨B, hB⟩ := hJ.exists_bound_of_continuousOn hC.continuousOn
  obtain ⟨m, M, hm, hM, hT⟩ := exists_thetaFourProduct_norm_bounds P
  refine ⟨m / (max B 1 * M), by positivity, fun n x hx => ?_⟩
  have hHPos : 0 < ‖afH P ((P.gammaPlus : ℂ) + x)‖ := by
    have hx' := hRange hx
    have hStrip : P.gammaPlus + x ∈ Ioo 0 (2 * gamma P) := by
      unfold gamma
      constructor <;> linarith [hx'.1, hx'.2]
    have h := (afH_real_pos P hStrip).trans_le (Complex.re_le_norm _)
    simpa only [Complex.ofReal_add] using h
  let u := ((n : ℝ) + 1) * P.gammaPlus + x
  let v := (n : ℝ) * P.gammaPlus
  have hEq : ‖afK P n x‖ =
      ‖thetaFourProduct P u‖ /
        (‖afH P ((P.gammaPlus : ℂ) + x)‖ * ‖thetaFourProduct P v‖) := by
    rw [afK, norm_div, norm_mul]
    try dsimp [u, v]
    push_cast
    rfl
  rw [hEq]
  have hD : 0 < ‖afH P ((P.gammaPlus : ℂ) + x)‖ * ‖thetaFourProduct P v‖ :=
    mul_pos hHPos (thetaFourProduct_norm_pos P v)
  calc
    _ ≤ m / (‖afH P ((P.gammaPlus : ℂ) + x)‖ * ‖thetaFourProduct P v‖) := by
      apply div_le_div_of_nonneg_left hm.le hD
      exact mul_le_mul ((hB x hx).trans (le_max_left _ _)) (hT v).2 (norm_nonneg _) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_right (hT u).1 hD.le

theorem afK_real_pos_and_norm (P : Parameters) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-P.gammaPlus) P.gammaMinus) : 0 < (afK P n x).re ∧
      ‖afK P n x‖ = (afK P n x).re := by
  let u := ((n : ℝ) + 1) * P.gammaPlus + x
  let v := (n : ℝ) * P.gammaPlus
  let w := P.gammaPlus + x
  let R := (thetaFourProduct P u).re / ((afH P w).re * (thetaFourProduct P v).re)
  have hT (ξ : ℝ) : ((thetaFourProduct P ξ).re : ℂ) = thetaFourProduct P ξ := by
    rw [thetaFourProduct_real, Complex.ofReal_re]
  have hR : afK P n x = (R : ℂ) := by
    dsimp only [R]
    push_cast
    rw [hT, hT, afH_ofReal_re]
    rw [afK]
    try dsimp [u, v, w]
    push_cast
    rfl
  have hw : w ∈ Ioo 0 (2 * gamma P) := by
    try dsimp [w, gamma]
    constructor <;> linarith [hx.1, hx.2]
  have hRpos : 0 < R := div_pos (thetaFourProduct_real_pos P u)
    (mul_pos (afH_real_pos P hw) (thetaFourProduct_real_pos P v))
  rw [hR, Complex.ofReal_re, norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
  exact ⟨hRpos, rfl⟩

/-- Lemma 3.5(i), with the AF reference kernels taken on the real axis. -/
theorem exists_afK_real_uniform_bounds (P : Parameters) {J : Set ℝ} (hJ : IsCompact J)
    (hRange : J ⊆ Ioo (-P.gammaPlus) P.gammaMinus) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (x : ℝ), x ∈ J →
      C⁻¹ ≤ (afK P n x).re ∧ (afK P n x).re ≤ C := by
  obtain ⟨K, _, hK⟩ := exists_afK_compact_strip_bound P hJ hRange
  obtain ⟨m, hm, hM⟩ := exists_afK_compact_real_lower_bound P hJ hRange
  let C := max K (max 1 m⁻¹)
  have hC : 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hInv : C⁻¹ ≤ m := by
    have h : m⁻¹ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    simpa only [inv_inv] using (inv_le_inv₀ (zero_lt_one.trans_le hC) (inv_pos.mpr hm)).2 h
  refine ⟨C, hC, fun n x hx => ?_⟩
  rw [← (afK_real_pos_and_norm P n (hRange hx)).2]
  refine ⟨hInv.trans (hM n x hx), ?_⟩
  have hZero : (0 : ℝ) ∈ Icc (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hUpper := hK n x 0 hx hZero
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hUpper
  exact hUpper.trans (le_max_left _ _)

set_option maxHeartbeats 1000000 in
/-- The exponentially decaying integral in the AF case of Lemma 3.5(ii). -/
theorem exists_af_imaginary_integral_bound (P : Parameters) {J : Set ℝ} (hJ : IsCompact J)
    (hRange : J ⊆ Ioo (-P.gammaPlus) P.gammaMinus) :
    ∃ C r : ℝ, 0 < C ∧ 0 ≤ r ∧ r < 1 ∧ ∀ (n : ℕ) (x : ℝ), x ∈ J →
      (∫ y in Icc (-Real.pi / 2) (Real.pi / 2),
        ‖afPhi P (-(y : ℂ) * I)‖ ^ (2 * n) * ‖afK P n ((x : ℂ) - (y : ℂ) * I)‖ ^ 2) ≤
        C * r ^ (2 * n) := by
  obtain ⟨r, hr₀, hr, hPhi⟩ := exists_afPhi_norm_contraction P
  obtain ⟨K, hK, hBK⟩ := exists_afK_compact_strip_bound P hJ hRange
  refine ⟨Real.pi * K ^ 2, r, by positivity, hr₀, hr, fun n x hx => ?_⟩
  let T := Icc (-Real.pi / 2) (Real.pi / 2)
  let f := fun y : ℝ =>
    ‖afPhi P (-(y : ℂ) * I)‖ ^ (2 * n) * ‖afK P n ((x : ℂ) - (y : ℂ) * I)‖ ^ 2
  have hKCont : ContinuousOn (fun y : ℝ => afK P n ((x : ℂ) - (y : ℂ) * I)) T := by
    let z (y : ℝ) := (x : ℂ) - (y : ℂ) * I
    have hZ : Continuous z := by unfold z; fun_prop
    have hShift : Continuous (fun y : ℝ => (P.gammaPlus : ℂ) + z y) :=
      continuous_const.add hZ
    have hArg : Continuous (fun y : ℝ => (((n : ℂ) + 1) * (P.gammaPlus : ℂ)) + z y) :=
      continuous_const.add hZ
    have hN : Continuous (fun y => thetaFourProduct P ((((n : ℂ) + 1) * (P.gammaPlus : ℂ)) + z y)) :=
      (differentiable_thetaFourProduct P).continuous.comp hArg
    have hD : Continuous (fun y => afH P ((P.gammaPlus : ℂ) + z y) *
        thetaFourProduct P ((n : ℂ) * (P.gammaPlus : ℂ))) :=
      ((differentiable_afH P).continuous.comp hShift).mul continuous_const
    change ContinuousOn (fun y => thetaFourProduct P ((((n : ℂ) + 1) * (P.gammaPlus : ℂ)) + z y) /
      (afH P ((P.gammaPlus : ℂ) + z y) * thetaFourProduct P ((n : ℂ) * (P.gammaPlus : ℂ)))) T
    apply ContinuousOn.div hN.continuousOn hD.continuousOn
    intro y hy
    have h := thetaFourProduct_norm_pos P ((n : ℝ) * P.gammaPlus)
    push_cast at h
    exact mul_ne_zero (afH_shift_ne_zero_on_vertical P (hRange hx) hy) (norm_pos_iff.mp h)
  have hf : ContinuousOn f T :=
    ((afPhi_continuousOn_imaginary_interval P).norm.pow _).mul (hKCont.norm.pow _)
  have hfI : IntegrableOn f T := hf.integrableOn_compact isCompact_Icc
  have hconst : IntegrableOn (fun _ : ℝ => r ^ (2 * n) * K ^ 2) T :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have hPoint (y : ℝ) (hy : y ∈ T) : f y ≤ r ^ (2 * n) * K ^ 2 := by
    have hyn : -y ∈ T := by
      try dsimp [T] at hy ⊢
      constructor <;> linarith [hy.1, hy.2]
    have hNormK : ‖afK P n ((x : ℂ) - (y : ℂ) * I)‖ ≤ K := by
      simpa only [Complex.ofReal_neg, neg_mul, sub_eq_add_neg] using hBK n x (-y) hx hyn
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hPhi y hy) _)
      (pow_le_pow_left₀ (norm_nonneg _) hNormK _) (sq_nonneg _) (pow_nonneg hr₀ _)
  change (∫ y in T, f y) ≤ _
  calc
    _ ≤ ∫ _y in T, r ^ (2 * n) * K ^ 2 :=
      setIntegral_mono_on hfI hconst measurableSet_Icc hPoint
    _ = _ := by
      dsimp only [T]
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
      ring

end

end SixVertexJams.Spectral.Reference

module

public import HalfSpaceKPZ.Polymer.WhittakerSklyaninWeight
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! # Absolute bounds for vertical Gamma factors -/

public section

open Filter Finset Real
open Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem norm_GammaSeq_vertical (u y : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖Complex.GammaSeq ((u:ℂ)+(y:ℂ)*Complex.I) n‖ =
      (n:ℝ)^u*n.factorial /
        ∏ k ∈ range (n+1), ‖(((u+k:ℝ):ℂ)+(y:ℂ)*Complex.I)‖ := by
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  unfold Complex.GammaSeq
  rw [norm_div,norm_mul,norm_prod,Complex.norm_natCast]
  have hpow : ‖(n:ℂ)^((u:ℂ)+(y:ℂ)*Complex.I)‖ = (n:ℝ)^u := by
    rw [show (n:ℂ) = ((n:ℝ):ℂ) by simp,Complex.norm_cpow_eq_rpow_re_of_pos hN]
    simp [Complex.add_re,Complex.mul_re]
  rw [hpow]
  congr 1
  apply prod_congr rfl
  intro k _
  rw [Complex.ofReal_add,Complex.ofReal_natCast]
  congr 1
  ring

private theorem norm_vertical_factor (u y : ℝ) :
    ‖(u:ℂ)+(y:ℂ)*Complex.I‖^2 = u^2+y^2 := by
  rw [Complex.sq_norm,Complex.normSq_add_mul_I]

/-- At a fixed imaginary coordinate, the norm relative to the Gamma value
at the real part is monotone along the positive real axis. -/
theorem norm_Gamma_vertical_div_Gamma_le {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (y : ℝ) :
    ‖Complex.Gamma ((u:ℂ)+(y:ℂ)*Complex.I)‖ / Real.Gamma u ≤
      ‖Complex.Gamma ((v:ℂ)+(y:ℂ)*Complex.I)‖ / Real.Gamma v := by
  have hv := hu.trans_le huv
  let q (w : ℝ) (n : ℕ) := ‖Complex.GammaSeq ((w:ℂ)+(y:ℂ)*Complex.I) n‖ /
    ‖Complex.GammaSeq (w:ℂ) n‖
  have hlim (w : ℝ) (hw : 0 < w) :
      Tendsto (q w) atTop
        (𝓝 (‖Complex.Gamma ((w:ℂ)+(y:ℂ)*Complex.I)‖ / Real.Gamma w)) := by
    have hG : ‖Complex.Gamma (w:ℂ)‖ = Real.Gamma w := by
      rw [Complex.Gamma_ofReal,Complex.norm_of_nonneg (Real.Gamma_pos_of_pos hw).le]
    have hne : ‖Complex.Gamma (w:ℂ)‖ ≠ 0 := by
      rw [hG]
      exact (Real.Gamma_pos_of_pos hw).ne'
    rw [← hG]
    exact ((Complex.GammaSeq_tendsto_Gamma _).norm).div
      ((Complex.GammaSeq_tendsto_Gamma _).norm) hne
  apply le_of_tendsto_of_tendsto (hlim u hu) (hlim v hv)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hform (w : ℝ) (hw : 0 < w) :
      q w n = ∏ k ∈ range (n+1), (w+k) / ‖(((w+k:ℝ):ℂ)+(y:ℂ)*Complex.I)‖ := by
    have hpos (k : ℕ) : 0 < w+k := by positivity
    have hnorm (k : ℕ) : 0 < ‖(((w+k:ℝ):ℂ)+(y:ℂ)*Complex.I)‖ := by
      have hn2 := norm_vertical_factor (w+k) y
      nlinarith [sq_pos_of_pos (hpos k),norm_nonneg (((w+k:ℝ):ℂ)+(y:ℂ)*Complex.I)]
    have hB : (∏ k ∈ range (n+1), (w+k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hpos k).ne'
    have hD : (∏ k ∈ range (n+1), ‖(((w+k:ℝ):ℂ)+(y:ℂ)*Complex.I)‖) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hnorm k).ne'
    have hA : (n:ℝ)^w*n.factorial ≠ 0 := by positivity
    unfold q
    rw [norm_GammaSeq_vertical w y hn,
      show (w:ℂ) = (w:ℂ)+((0:ℝ):ℂ)*Complex.I by simp, norm_GammaSeq_vertical w 0 hn]
    simp only [Complex.ofReal_zero,zero_mul,add_zero]
    simp_rw [Complex.norm_of_nonneg (hpos _).le]
    rw [prod_div_distrib]
    field_simp
  rw [hform u hu,hform v hv]
  apply prod_le_prod₀ (fun k _ ↦ by positivity)
  intro k _
  let a := u+k
  let b := v+k
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp [a,b]; gcongr
  have hb := ha.trans_le hab
  have hna := norm_vertical_factor a y
  have hnb := norm_vertical_factor b y
  have hpa : 0 < ‖(a:ℂ)+(y:ℂ)*Complex.I‖ := by
    nlinarith [sq_pos_of_pos ha,norm_nonneg ((a:ℂ)+(y:ℂ)*Complex.I)]
  have hpb : 0 < ‖(b:ℂ)+(y:ℂ)*Complex.I‖ := by
    nlinarith [sq_pos_of_pos hb,norm_nonneg ((b:ℂ)+(y:ℂ)*Complex.I)]
  change a / _ ≤ b / _
  rw [div_le_div_iff₀ hpa hpb]
  apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
  rw [← pow_two,← pow_two,mul_pow,mul_pow,hna,hnb]
  have hsq : a^2*y^2 ≤ b^2*y^2 := by gcongr
  linarith only [hsq]

/-- A bound on the unit vertical line with the full exponential rate. -/
theorem norm_Gamma_one_add_imag_le (y : ℝ) :
    ‖Complex.Gamma (1+(y:ℂ)*Complex.I)‖ ≤ (1+π*|y|)*exp (-(π*|y|)/2) := by
  by_cases hy : y = 0
  · simp [hy,Complex.Gamma_one]
  let z := (y:ℂ)*Complex.I
  let t := π*|y|
  have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy) Complex.I_ne_zero
  have ht : 0 < t := mul_pos pi_pos (abs_pos.mpr hy)
  have hSin : y*sinh (π*y) = |y| * sinh t := by
    rcases lt_or_gt_of_ne hy with h | h
    · rw [abs_of_neg h]
      unfold t
      rw [abs_of_neg h,mul_neg,sinh_neg,neg_mul_neg]
    · simp [t,abs_of_pos h]
  have hΓ : Complex.Gamma z ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro k hk
    have hIm := congrArg Complex.im hk
    exact hy (by simpa [z,Complex.mul_im] using hIm)
  have hP : ‖Complex.Gamma z‖^2*(|y| * sinh t) = π := by
    have h := sq_inv_norm_Gamma_pureImag_eq y
    change (‖Complex.Gamma z‖⁻¹)^2 = _ at h
    rw [hSin,inv_pow] at h
    have he := congrArg (fun w : ℝ ↦ w*π) h
    rw [div_mul_cancel₀ _ pi_ne_zero] at he
    rw [← he,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hΓ)),one_mul]
  have hRec : ‖Complex.Gamma (1+z)‖^2 = y^2*‖Complex.Gamma z‖^2 := by
    rw [add_comm 1 z,Complex.Gamma_add_one _ hz,norm_mul,mul_pow]
    rw [norm_mul,mul_pow]
    unfold z
    simp only [Complex.norm_I,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hE : ‖Complex.Gamma (1+z)‖^2*sinh t = t := by
    calc
      _ = |y| * (‖Complex.Gamma z‖^2*(|y| * sinh t)) := by rw [hRec,← sq_abs y]; ring
      _ = t := by rw [hP]; exact mul_comm _ _
  have hExp : (1+2*t)*exp (-t) ≤ exp t := by
    calc
      _ ≤ exp (2*t)*exp (-t) := mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (2*t)]) (exp_nonneg _)
      _ = exp t := by rw [← exp_add]; congr 1; ring
  have hLower : t*exp t ≤ (1+2*t)*sinh t := by
    rw [sinh_eq]
    linarith only [hExp]
  have hNorm : ‖Complex.Gamma (1+z)‖^2*exp t ≤ 1+2*t := by
    have h := mul_le_mul_of_nonneg_left hLower (sq_nonneg ‖Complex.Gamma (1+z)‖)
    rw [show ‖Complex.Gamma (1+z)‖^2*((1+2*t)*sinh t) =
      (1+2*t)*(‖Complex.Gamma (1+z)‖^2*sinh t) by ring,hE] at h
    exact (mul_le_mul_iff_right₀ ht).mp (by simpa only [mul_comm t,mul_assoc] using h)
  have hSq : ‖Complex.Gamma (1+z)‖^2 ≤ ((1+t)*exp (-t/2))^2 := by
    have h := (le_div_iff₀ (exp_pos t)).mpr hNorm
    rw [div_eq_mul_inv,← exp_neg] at h
    rw [mul_pow,← exp_natCast_mul,Nat.cast_ofNat,show (2:ℝ)*(-t/2) = -t by ring]
    exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg t]) (exp_nonneg _))
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [pow_two] using hSq)

private theorem norm_Gamma_nat_add_one_add_imag_le (n : ℕ) (y : ℝ) :
    ‖Complex.Gamma ((((n:ℝ)+1:ℝ):ℂ)+(y:ℂ)*Complex.I)‖ ≤
      ((n:ℝ)+1+|y|)^n * ‖Complex.Gamma (1+(y:ℂ)*Complex.I)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    let z := ((((n:ℝ)+1:ℝ):ℂ)+(y:ℂ)*Complex.I)
    have hz : z.re = (n:ℝ)+1 := by simp [z,Complex.add_re,Complex.mul_re]
    have hp : 0 < z.re := by rw [hz]; positivity
    have hne : z ≠ 0 := by intro he; rw [he,Complex.zero_re] at hp; exact (lt_irrefl _ hp)
    have hG : ‖Complex.Gamma (z+1)‖ = ‖z‖*‖Complex.Gamma z‖ := by
      rw [Complex.Gamma_add_one _ hne,norm_mul]
    have hZ : ‖z‖ ≤ (n:ℝ)+1+|y| := by
      have h := norm_add_le ((((n:ℝ)+1:ℝ):ℂ)) ((y:ℂ)*Complex.I)
      rw [Complex.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1),
        norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at h
      exact h
    rw [show ((((n.succ:ℝ)+1:ℝ):ℂ)+(y:ℂ)*Complex.I) = z+1 by
      simp only [Nat.cast_succ,Complex.ofReal_add,Complex.ofReal_one,z]; ring,hG]
    refine (mul_le_mul hZ ih (norm_nonneg _) (by positivity)).trans ?_
    rw [← mul_assoc,← pow_succ']
    exact mul_le_mul_of_nonneg_right (by gcongr; linarith [Nat.cast_succ (R := ℝ) n]) (norm_nonneg _)

/-- A polynomial times the full vertical exponential rate bounds the
Gamma function on any positive real line. -/
theorem norm_Gamma_add_imag_le {u : ℝ} (hu : 0 < u) {n : ℕ} (hn : u ≤ (n:ℝ)+1) (y : ℝ) :
    ‖Complex.Gamma ((u:ℂ)+(y:ℂ)*Complex.I)‖ ≤
      (Real.Gamma u/Real.Gamma ((n:ℝ)+1)) *
        (((n:ℝ)+1+|y|)^n * (1+π*|y|)) * exp (-(π*|y|)/2) := by
  have hv : 0 < (n:ℝ)+1 := by positivity
  have h := norm_Gamma_vertical_div_Gamma_le hu hn y
  have hΓu := Real.Gamma_pos_of_pos hu
  have hΓv := Real.Gamma_pos_of_pos hv
  rw [div_le_div_iff₀ hΓu hΓv] at h
  have h₀ := (le_div_iff₀ hΓv).mpr h
  calc
    _ ≤ ‖Complex.Gamma ((((n:ℝ)+1:ℝ):ℂ)+(y:ℂ)*Complex.I)‖ * Real.Gamma u /
      Real.Gamma ((n:ℝ)+1) := h₀
    _ ≤ (((n:ℝ)+1+|y|)^n*((1+π*|y|)*exp (-(π*|y|)/2))) * Real.Gamma u /
      Real.Gamma ((n:ℝ)+1) := by
        apply div_le_div_of_nonneg_right _ hΓv.le
        apply mul_le_mul_of_nonneg_right _ hΓu.le
        exact (norm_Gamma_nat_add_one_add_imag_le n y).trans
          (mul_le_mul_of_nonneg_left (norm_Gamma_one_add_imag_le y) (by positivity))
    _ = _ := by ring

/-- The polynomial-exponential Gamma bound is uniform on any compact
interval of positive real parts. -/
theorem exists_norm_Gamma_add_imag_bound_Icc {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ u ∈ Icc a b, ∀ y : ℝ,
      ‖Complex.Gamma ((u:ℂ)+(y:ℂ)*Complex.I)‖ ≤ C*(1+|y|)^k*exp (-(π*|y|)/2) := by
  obtain ⟨n,hn⟩ := exists_nat_gt b
  let D := Real.Gamma ((n:ℝ)+1)
  have hD : 0 < D := Real.Gamma_pos_of_pos (by positivity)
  have hcont : ContinuousOn Real.Gamma (Icc a b) := by
    intro u hu
    exact (Real.differentiableAt_Gamma (fun m hm ↦ by
      have hpos : 0 < u := ha.trans_le hu.1
      linarith [Nat.cast_nonneg (α := ℝ) m])).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hcont
  let B := ((n:ℝ)+1)^n*(1+π)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨(1+|M|)/D*B,by positivity,n+1,?_⟩
  intro u hu y
  have hΓ : Real.Gamma u ≤ 1+|M| := (hM (mem_image_of_mem _ hu)).trans (by linarith [le_abs_self M])
  have hP : (n:ℝ)+1+|y| ≤ ((n:ℝ)+1)*(1+|y|) := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) (abs_nonneg y)]
  have hQ : 1+π*|y| ≤ (1+π)*(1+|y|) := by
    nlinarith only [pi_pos,abs_nonneg y]
  refine (norm_Gamma_add_imag_le (ha.trans_le hu.1) (show u ≤ (n:ℝ)+1 by linarith [hu.2]) y).trans ?_
  calc
    _ ≤ ((1+|M|)/D) * ((((n:ℝ)+1)*(1+|y|))^n*((1+π)*(1+|y|))) *
        exp (-(π*|y|)/2) := by
      gcongr
    _ = _ := by
      unfold B
      rw [mul_pow,pow_succ]
      ring

end HalfSpaceKPZ.Polymer

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The centered Gamma ratio at the square log-gamma saddle -/

noncomputable section

public section

open Filter Finset
open scoped BigOperators Topology

namespace HalfSpaceKPZ.Polymer

/-- The logarithmic correction contributed by one step of the Gamma
recurrence at the symmetric square saddle. -/
@[expose] def squareSaddleIncrement (r : ℝ) (z : ℂ) : ℂ :=
  2*z*Complex.log (1+(r:ℂ)⁻¹) -
    (Complex.log (1+(1/2+z)*(r:ℂ)⁻¹) - Complex.log (1+(1/2-z)*(r:ℂ)⁻¹))

/-- The analytic logarithmic correction to the power-normalized Gamma ratio. -/
@[expose] def squareSaddlePhase (r : ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, squareSaddleIncrement (r+k) z

/-- The limiting polynomial for the centered square Gamma ratio. -/
@[expose] def squareSaddleCubic (z : ℂ) : ℂ := z/12-z^3/3

private def logQuartic (z : ℂ) : ℂ := z-z^2/2+z^3/3-z^4/4

private theorem logTaylor_five_eq_quartic (z : ℂ) : Complex.logTaylor 5 z = logQuartic z := by
  norm_num [Complex.logTaylor,Finset.sum_range_succ,logQuartic]
  ring

private theorem norm_log_sub_quartic_le {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖Complex.log (1+z) - logQuartic z‖ ≤ ‖z‖^5 := by
  have h := Complex.norm_log_sub_logTaylor_le 4 (lt_of_le_of_lt hz (by norm_num))
  rw [logTaylor_five_eq_quartic] at h
  refine h.trans ?_
  have hi : (1-‖z‖)⁻¹ ≤ (2:ℝ) := by
    simpa using inv_anti₀ (show (0:ℝ) < 1/2 by norm_num)
      (show (1:ℝ)/2 ≤ 1-‖z‖ by linarith)
  have h' : ‖z‖^5*(1-‖z‖)⁻¹ ≤ ‖z‖^5*2 := mul_le_mul_of_nonneg_left hi (by positivity)
  exact (div_le_div_of_nonneg_right h' (by norm_num)).trans (by linarith [pow_nonneg (norm_nonneg z) 5])

private theorem logQuartic_squareSaddleIncrement (u z : ℂ) :
    2*z*logQuartic u -
      (logQuartic ((1/2+z)*u)-logQuartic ((1/2-z)*u)) =
      (2*u^3-3*u^4)*squareSaddleCubic z := by
  unfold logQuartic squareSaddleCubic
  ring

private theorem norm_squareSaddleCubic_le {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖squareSaddleCubic z‖ ≤ R/12+R^3/3 := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  unfold squareSaddleCubic
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,norm_div,norm_pow,Complex.norm_ofNat,Complex.norm_ofNat]
  gcongr

private theorem norm_squareSaddleIncrement_sub_quartic_le {R r : ℝ} (hR : 0 ≤ R)
    (hr : 2*(R+1) ≤ r) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖squareSaddleIncrement r z -
      (2*((r:ℂ)⁻¹)^3-3*((r:ℂ)⁻¹)^4)*squareSaddleCubic z‖ ≤
      (2*R+2*(R+1)^5)/r^5 := by
  let u := (r:ℂ)⁻¹
  let a := (1/2+z : ℂ)
  let b := (1/2-z : ℂ)
  have hr₀ : 0 < r := by linarith
  have hu : ‖u‖ = r⁻¹ := by simp [u,Real.norm_of_nonneg hr₀.le]
  have hnA : ‖a‖ ≤ R+1 := (norm_add_le _ _).trans (by
    rw [norm_div,norm_one,Complex.norm_ofNat]; linarith)
  have hnB : ‖b‖ ≤ R+1 := (norm_sub_le _ _).trans (by
    rw [norm_div,norm_one,Complex.norm_ofNat]; linarith)
  have hsmall : (R+1)*r⁻¹ ≤ 1/2 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hr₀]
    linarith
  have hU : ‖u‖ ≤ 1/2 := by
    rw [hu]
    exact (le_mul_of_one_le_left (inv_nonneg.mpr hr₀.le) (by linarith)).trans hsmall
  have hA : ‖a*u‖ ≤ 1/2 := by
    rw [norm_mul,hu]
    exact (mul_le_mul_of_nonneg_right hnA (inv_nonneg.mpr hr₀.le)).trans hsmall
  have hB : ‖b*u‖ ≤ 1/2 := by
    rw [norm_mul,hu]
    exact (mul_le_mul_of_nonneg_right hnB (inv_nonneg.mpr hr₀.le)).trans hsmall
  have hdiff : squareSaddleIncrement r z -
      (2*u^3-3*u^4)*squareSaddleCubic z =
      2*z*(Complex.log (1+u)-logQuartic u) -
        ((Complex.log (1+a*u)-logQuartic (a*u)) -
          (Complex.log (1+b*u)-logQuartic (b*u))) := by
    rw [← logQuartic_squareSaddleIncrement]
    unfold squareSaddleIncrement a b u
    ring
  change ‖squareSaddleIncrement r z - (2*u^3-3*u^4)*squareSaddleCubic z‖ ≤ _
  rw [hdiff]
  calc
    _ ≤ ‖2*z*(Complex.log (1+u)-logQuartic u)‖ +
          (‖Complex.log (1+a*u)-logQuartic (a*u)‖ +
            ‖Complex.log (1+b*u)-logQuartic (b*u)‖) :=
      (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    _ ≤ (2*R)*‖u‖^5 + (‖a*u‖^5 + ‖b*u‖^5) := by
      rw [norm_mul,norm_mul,Complex.norm_ofNat]
      gcongr
      · exact norm_log_sub_quartic_le hU
      · exact norm_log_sub_quartic_le hA
      · exact norm_log_sub_quartic_le hB
    _ ≤ (2*R)*r⁻¹^5 + (((R+1)*r⁻¹)^5+((R+1)*r⁻¹)^5) := by
      rw [norm_mul,norm_mul,hu]
      gcongr
    _ = _ := by rw [mul_pow,div_eq_mul_inv,inv_pow]; ring

private def inverseDifference (p : ℕ) (r : ℝ) : ℝ := (r^p)⁻¹-((r+1)^p)⁻¹

private theorem inverseDifference_nonneg (p : ℕ) {r : ℝ} (hr : 0 < r) :
    0 ≤ inverseDifference p r :=
  sub_nonneg.mpr (inv_anti₀ (pow_pos hr p) (by gcongr; linarith))

private theorem hasSum_inverseDifference (p : ℕ) (hp : p ≠ 0) {r : ℝ} (hr : 0 < r) :
    HasSum (fun n : ℕ => inverseDifference p (r+n)) (r^p)⁻¹ := by
  have htel (n : ℕ) : ∑ i ∈ range n, inverseDifference p (r+i) = (r^p)⁻¹-((r+n)^p)⁻¹ := by
    simpa only [inverseDifference, Nat.cast_add, Nat.cast_one, add_assoc, Nat.cast_zero, add_zero]
      using sum_range_sub' (fun i : ℕ => ((r+i)^p)⁻¹) n
  have hs := summable_of_sum_range_le (f := fun n : ℕ => inverseDifference p (r+n))
    (fun n => inverseDifference_nonneg p (by positivity)) (c := (r^p)⁻¹)
    (fun n => by rw [htel]; exact sub_le_self _ (by positivity))
  apply (hasSum_iff_tendsto_nat_of_summable_norm hs.norm).mpr
  simp_rw [htel]
  have ht : Tendsto (fun n : ℕ => ((r+n)^p)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hp).comp
      (tendsto_atTop_add_const_left _ r tendsto_natCast_atTop_atTop))
  simpa using tendsto_const_nhds.sub ht

private theorem abs_squareSaddle_quartic_sub_inverseDifference {r : ℝ} (hr : 1 ≤ r) :
    |2*r⁻¹^3-3*r⁻¹^4-inverseDifference 2 r| ≤ 7/r^5 := by
  have hr₀ : 0 < r := by linarith
  have h : 2*r⁻¹^3-3*r⁻¹^4-inverseDifference 2 r = -(4*r+3)/(r^4*(r+1)^2) := by
    unfold inverseDifference
    field_simp [hr₀.ne', (show r+1 ≠ 0 by positivity)]; ring
  rw [h,abs_div,abs_neg,abs_of_nonneg (show 0 ≤ 4*r+3 by positivity),
    abs_of_nonneg (show 0 ≤ r^4*(r+1)^2 by positivity)]
  calc
    _ ≤ (7*r)/(r^4*(r+1)^2) := by gcongr; linarith
    _ ≤ (7*r)/(r^4*r^2) := by gcongr; linarith
    _ = 7/r^5 := by field_simp [hr₀.ne']

private theorem inverse_pow_five_le_inverseDifference {r : ℝ} (hr : 1 ≤ r) :
    (r^5)⁻¹ ≤ 16 * inverseDifference 4 r := by
  have hr₀ : 0 < r := by linarith
  have h : inverseDifference 4 r = (4*r^3+6*r^2+4*r+1)/(r^4*(r+1)^4) := by
    unfold inverseDifference
    field_simp [hr₀.ne', (show r+1 ≠ 0 by positivity)]; ring
  have hden : (r+1)^4 ≤ 16*r^4 := by
    calc
      _ ≤ (2*r)^4 := by gcongr; linarith
      _ = _ := by ring
  rw [h]
  calc
    _ = 16*(r^3/(r^4*(16*r^4))) := by field_simp [hr₀.ne']
    _ ≤ 16*(r^3/(r^4*(r+1)^4)) := by gcongr
    _ ≤ _ := by gcongr; linarith [show 0 ≤ r^3 by positivity, sq_nonneg r]

private def squareSaddleErrorConstant (R : ℝ) : ℝ :=
  2*R + 2*(R+1)^5 + 7*(R/12+R^3/3)

private theorem norm_squareSaddleIncrement_sub_inverseDifference_le {R r : ℝ} (hR : 0 ≤ R)
    (hr : 2*(R+1) ≤ r) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖squareSaddleIncrement r z - (inverseDifference 2 r:ℂ)*squareSaddleCubic z‖ ≤
      squareSaddleErrorConstant R/r^5 := by
  let q : ℝ := 2*r⁻¹^3-3*r⁻¹^4
  have hq : (q:ℂ) = 2*((r:ℂ)⁻¹)^3-3*((r:ℂ)⁻¹)^4 := by unfold q; push_cast; rfl
  have hsplit : squareSaddleIncrement r z - (inverseDifference 2 r:ℂ)*squareSaddleCubic z =
      (squareSaddleIncrement r z - (q:ℂ)*squareSaddleCubic z) +
        ((q-inverseDifference 2 r:ℝ):ℂ)*squareSaddleCubic z := by push_cast; ring
  have hr₀ : 0 < r := by linarith
  rw [hsplit]
  calc
    _ ≤ ‖squareSaddleIncrement r z - (q:ℂ)*squareSaddleCubic z‖ +
          |q-inverseDifference 2 r| * ‖squareSaddleCubic z‖ := by
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
        norm_add_le (squareSaddleIncrement r z - (q:ℂ)*squareSaddleCubic z)
          (((q-inverseDifference 2 r:ℝ):ℂ)*squareSaddleCubic z)
    _ ≤ (2*R+2*(R+1)^5)/r^5 + (7/r^5)*(R/12+R^3/3) := by
      gcongr
      · rw [hq]
        exact norm_squareSaddleIncrement_sub_quartic_le hR hr hz
      · exact abs_squareSaddle_quartic_sub_inverseDifference (by linarith)
      · exact norm_squareSaddleCubic_le hz
    _ = _ := by unfold squareSaddleErrorConstant; ring

private theorem squareSaddlePhase_hasSum_and_bound {R r : ℝ} (hR : 0 ≤ R)
    (hr : 2*(R+1) ≤ r) {z : ℂ} (hz : ‖z‖ ≤ R) :
    Summable (fun n : ℕ => squareSaddleIncrement (r+n) z) ∧
    ‖squareSaddlePhase r z - (((r:ℂ)^2)⁻¹)*squareSaddleCubic z‖ ≤
      16*squareSaddleErrorConstant R/r^4 := by
  let err := fun n : ℕ => squareSaddleIncrement (r+n) z -
    (inverseDifference 2 (r+n):ℂ)*squareSaddleCubic z
  have hr₀ : 0 < r := by linarith
  have hC : 0 ≤ squareSaddleErrorConstant R := by unfold squareSaddleErrorConstant; positivity
  have hmaj (n : ℕ) : ‖err n‖ ≤ 16*squareSaddleErrorConstant R*inverseDifference 4 (r+n) := by
    have hn : 2*(R+1) ≤ r+n := hr.trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
    calc
      _ ≤ squareSaddleErrorConstant R/(r+n)^5 :=
        norm_squareSaddleIncrement_sub_inverseDifference_le hR hn hz
      _ ≤ _ := by
        rw [div_eq_mul_inv, mul_comm (16:ℝ), mul_assoc]
        exact mul_le_mul_of_nonneg_left (inverse_pow_five_le_inverseDifference (by linarith)) hC
  have hsum := (hasSum_inverseDifference 4 (by decide) hr₀).mul_left
    (16*squareSaddleErrorConstant R)
  have herr : Summable err := hsum.summable.of_norm_bounded hmaj
  have htel := (Complex.hasSum_ofReal.mpr (hasSum_inverseDifference 2 (by decide) hr₀)).mul_right
    (squareSaddleCubic z)
  have htotal := (herr.hasSum.add htel).congr_fun fun (n : ℕ) =>
    show squareSaddleIncrement (r+n) z = _ by unfold err; exact (sub_add_cancel _ _).symm
  refine ⟨htotal.summable, ?_⟩
  unfold squareSaddlePhase
  rw [htotal.tsum_eq, Complex.ofReal_inv, Complex.ofReal_pow, add_sub_cancel_right]
  simpa only [div_eq_mul_inv] using herr.hasSum.norm_le_of_bounded hsum hmaj

/-- On any fixed bounded set of complex contour coordinates, the logarithmic Gamma correction
is its cubic saddle polynomial divided by `r²`, to uniform error of order `r⁻⁴`. -/
theorem norm_squareSaddlePhase_sub_cubic_le (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃r : ℝ⦄, 2*(R+1) ≤ r → ∀ ⦃z : ℂ⦄, ‖z‖ ≤ R →
      ‖squareSaddlePhase r z - (((r:ℂ)^2)⁻¹)*squareSaddleCubic z‖ ≤ C/r^4 := by
  refine ⟨16*squareSaddleErrorConstant R, ?_, fun _ hr _ hz =>
    (squareSaddlePhase_hasSum_and_bound hR hr hz).2⟩
  unfold squareSaddleErrorConstant
  positivity

private theorem squareSaddle_arg_pos {r : ℝ} {z : ℂ} (hz : |z.re| < r+1/2) :
    0 < ((r:ℂ)+1/2+z).re ∧ 0 < ((r:ℂ)+1/2-z).re := by
  have hre := abs_lt.mp hz
  constructor <;> simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re,
    Complex.div_ofNat_re, Complex.one_re] <;> linarith

private theorem exp_squareSaddleIncrement {r : ℝ} {z : ℂ} (hr : 0 < r)
    (hz : |z.re| < r+1/2) :
    Complex.exp (squareSaddleIncrement r z) =
      Complex.exp (2*z*((Real.log (r+1)-Real.log r:ℝ):ℂ)) *
        (((r:ℂ)+1/2-z)/((r:ℂ)+1/2+z)) := by
  have hrC : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hre := squareSaddle_arg_pos hz
  have hplus : (r:ℂ)+1/2+z ≠ 0 := fun h => hre.1.ne' (by rw [h, Complex.zero_re])
  have hminus : (r:ℂ)+1/2-z ≠ 0 := fun h => hre.2.ne' (by rw [h, Complex.zero_re])
  have hReal : Complex.log (1+(r:ℂ)⁻¹) = ((Real.log (r+1)-Real.log r:ℝ):ℂ) := by
    rw [← Real.log_div (by positivity : r+1 ≠ 0) hr.ne', Complex.ofReal_log (by positivity)]
    congr 1
    push_cast
    field_simp [hrC]
  have hplus' : 1+(1/2+z)*(r:ℂ)⁻¹ = ((r:ℂ)+1/2+z)/(r:ℂ) := by
    field_simp [hrC]; ring
  have hminus' : 1+(1/2-z)*(r:ℂ)⁻¹ = ((r:ℂ)+1/2-z)/(r:ℂ) := by
    field_simp [hrC]; ring
  rw [squareSaddleIncrement, hReal, hplus',hminus',Complex.exp_sub,Complex.exp_sub,
    Complex.exp_log (div_ne_zero hplus hrC), Complex.exp_log (div_ne_zero hminus hrC)]
  field_simp [hrC,hplus,hminus]

private theorem exp_sum_squareSaddleIncrement {r : ℝ} {z : ℂ} (hr : 0 < r)
    (hz : |z.re| < r+1/2) (n : ℕ) :
    Complex.exp (∑ k ∈ range n, squareSaddleIncrement (r+k) z) =
      Complex.exp (2*z*((Real.log (r+n)-Real.log r:ℝ):ℂ)) *
        (∏ k ∈ range n, ((r:ℂ)+1/2-z+k)) / (∏ k ∈ range n, ((r:ℂ)+1/2+z+k)) := by
  have hshift (k : ℕ) : |z.re| < (r+k)+1/2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpos (k : ℕ) : 0 < (r+k:ℝ) := by positivity
  rw [Complex.exp_sum]
  simp_rw [exp_squareSaddleIncrement (hpos _) (hshift _)]
  simp only [Complex.ofReal_add, Complex.ofReal_natCast]
  rw [prod_mul_distrib, ← Complex.exp_sum, ← mul_sum, prod_div_distrib]
  have hlog : ∑ k ∈ range n, ((Real.log (r+(k:ℝ)+1)-Real.log (r+k):ℝ):ℂ) =
      ((Real.log (r+n)-Real.log r:ℝ):ℂ) := by
    rw [← Complex.ofReal_sum]
    apply congrArg Complex.ofReal
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, add_assoc] using
      sum_range_sub (fun k : ℕ => Real.log (r+k)) n
  rw [hlog, mul_div_assoc]
  congr 2
  · refine prod_congr rfl fun k _ => ?_
    ring
  · refine prod_congr rfl fun k _ => ?_
    ring

private theorem exp_sum_squareSaddleIncrement_eq_GammaSeq {r : ℝ} {z : ℂ} (hr : 0 < r)
    (hz : |z.re| < r+1/2) {n : ℕ} (hn : n ≠ 0) :
    Complex.exp (∑ k ∈ range (n+1), squareSaddleIncrement (r+k) z) =
      Complex.exp (-2*z*(Real.log r:ℂ)) *
        Complex.exp (2*z*((Real.log (r+(n+1:ℕ))-Real.log n:ℝ):ℂ)) *
        (Complex.GammaSeq ((r:ℂ)+1/2+z) n / Complex.GammaSeq ((r:ℂ)+1/2-z) n) := by
  let a : ℂ := (r:ℂ)+1/2+z
  let b : ℂ := (r:ℂ)+1/2-z
  have hre := squareSaddle_arg_pos hz
  have ha : ∏ k ∈ range (n+1), (a+k) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro k _ h
    have hpos : 0 < (a+k).re := by
      simpa only [a,Complex.add_re,Complex.natCast_re] using
        add_pos_of_pos_of_nonneg hre.1 (Nat.cast_nonneg k)
    simp [h] at hpos
  have hb : ∏ k ∈ range (n+1), (b+k) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro k _ h
    have hpos : 0 < (b+k).re := by
      simpa only [b,Complex.add_re,Complex.natCast_re] using
        add_pos_of_pos_of_nonneg hre.2 (Nat.cast_nonneg k)
    simp [h] at hpos
  have hnC : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hfac : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnlog : Complex.log (n:ℂ) = (Real.log n:ℂ) := by
    rw [Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_natCast]
  have hpow : (n:ℂ)^a / (n:ℂ)^b = Complex.exp (2*z*(Real.log n:ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hnC, Complex.cpow_def_of_ne_zero hnC, ← Complex.exp_sub, hnlog]
    congr 1
    unfold a b
    ring
  have hratio : Complex.GammaSeq a n / Complex.GammaSeq b n =
      Complex.exp (2*z*(Real.log n:ℂ)) *
      ((∏ k ∈ range (n+1), (b+k)) / (∏ k ∈ range (n+1), (a+k))) := by
    rw [← hpow, Complex.GammaSeq, Complex.GammaSeq]
    field_simp [ha,hb,hfac,Complex.cpow_ne_zero_iff.mpr (Or.inl hnC)]
  change _ = _ * _ * (Complex.GammaSeq a n / Complex.GammaSeq b n)
  rw [exp_sum_squareSaddleIncrement hr hz, hratio]
  have hexp : Complex.exp (2*z*((Real.log (r+(n+1:ℕ))-Real.log r:ℝ):ℂ)) =
      Complex.exp (-2*z*(Real.log r:ℂ)) *
        Complex.exp (2*z*((Real.log (r+(n+1:ℕ))-Real.log n:ℝ):ℂ)) *
        Complex.exp (2*z*(Real.log n:ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [hexp, mul_div_assoc]
  ring

/-- The logarithmic phase exponentiates to the normalized ratio of the two Gamma factors
at the symmetric square saddle. The definition specifies the branch directly. -/
theorem exp_squareSaddlePhase_eq_gammaRatio {R r : ℝ} (hR : 0 ≤ R)
    (hr : 2*(R+1) ≤ r) {z : ℂ} (hz : ‖z‖ ≤ R) :
    Complex.exp (squareSaddlePhase r z) = Complex.exp (-2*z*(Real.log r:ℂ)) *
      (Complex.Gamma ((r:ℂ)+1/2+z) / Complex.Gamma ((r:ℂ)+1/2-z)) := by
  have hr₀ : 0 < r := by linarith
  have hzre : |z.re| < r+1/2 := (Complex.abs_re_le_norm z).trans_lt (hz.trans_lt (by linarith))
  have hs := (squareSaddlePhase_hasSum_and_bound hR hr hz).1.hasSum.tendsto_sum_nat
  have hsucc : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  have hleft : Tendsto (fun n : ℕ => Complex.exp (∑ k ∈ range (n+1),
      squareSaddleIncrement (r+k) z)) atTop (𝓝 (Complex.exp (squareSaddlePhase r z))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp (hs.comp hsucc)
  have hlog : Tendsto (fun n : ℕ => Real.log (r+(n+1:ℕ))-Real.log n) atTop (𝓝 0) := by
    convert (Real.tendsto_log_comp_add_sub_log (r+1)).comp tendsto_natCast_atTop_atTop using 1
    ext n
    simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one]
    congr 2
    ring
  have hsmall : Tendsto (fun n : ℕ =>
      Complex.exp (2*z*((Real.log (r+(n+1:ℕ))-Real.log n:ℝ):ℂ))) atTop (𝓝 1) := by
    have hC := Complex.continuous_ofReal.continuousAt.tendsto.comp hlog
    simpa [Function.comp_def] using Complex.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := 2*z)).mul hC)
  have hGamma := (Complex.GammaSeq_tendsto_Gamma ((r:ℂ)+1/2+z)).div
    (Complex.GammaSeq_tendsto_Gamma ((r:ℂ)+1/2-z))
    (Complex.Gamma_ne_zero_of_re_pos (squareSaddle_arg_pos hzre).2)
  have hright := ((tendsto_const_nhds (x := Complex.exp (-2*z*(Real.log r:ℂ)))).mul hsmall).mul hGamma
  have heq : (fun n : ℕ => Complex.exp (∑ k ∈ range (n+1), squareSaddleIncrement (r+k) z))
      =ᶠ[atTop] _ := (eventually_ne_atTop (0:ℕ)).mono fun n hn =>
        exp_sum_squareSaddleIncrement_eq_GammaSeq hr₀ hzre hn
  exact tendsto_nhds_unique hleft (by simpa using hright.congr' heq.symm)

/-- The logarithmic saddle phase of a square with side length `m`, when `m/r² → a`. -/
theorem tendsto_natCast_mul_squareSaddlePhase {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    {m : ι → ℕ} {z : ι → ℂ} {a : ℝ} {w : ℂ} (hr : Tendsto r l atTop)
    (hm : Tendsto (fun i => (m i:ℝ)/(r i)^2) l (𝓝 a)) (hz : Tendsto z l (𝓝 w)) :
    Tendsto (fun i => (m i:ℂ)*squareSaddlePhase (r i) (z i)) l
      (𝓝 ((a:ℂ)*squareSaddleCubic w)) := by
  let R := ‖w‖+1
  have hR : 0 ≤ R := by unfold R; positivity
  obtain ⟨C,hC,hbound⟩ := norm_squareSaddlePhase_sub_cubic_le R hR
  have hlarge := hr.eventually_ge_atTop (2*(R+1))
  have hbounded := hz.norm.eventually_le_const (show ‖w‖ < R by unfold R; linarith)
  have hdecay : Tendsto (fun i => ((r i)^2)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hr)
  have hmaj : Tendsto (fun i => (m i:ℝ)/(r i)^2 * (C*((r i)^2)⁻¹)) l (𝓝 0) := by
    simpa only [mul_zero] using hm.mul (hdecay.const_mul C)
  let err := fun i => (m i:ℂ)*(squareSaddlePhase (r i) (z i) -
    (((r i:ℂ)^2)⁻¹)*squareSaddleCubic (z i))
  have herr : Tendsto err l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun i => norm_nonneg (err i)) ?_ hmaj
    filter_upwards [hlarge,hbounded] with i hi hzi
    have hri : 0 < r i := by linarith
    calc
      ‖err i‖ ≤ (m i:ℝ)*(C/(r i)^4) := by
        dsimp only [err]
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (hbound hi hzi) (Nat.cast_nonneg _)
      _ = (m i:ℝ)/(r i)^2 * (C*((r i)^2)⁻¹) := by
        field_simp [hri.ne']
  have hpoly : Tendsto (fun i => squareSaddleCubic (z i)) l (𝓝 (squareSaddleCubic w)) := by
    have hc : Continuous squareSaddleCubic := by unfold squareSaddleCubic; fun_prop
    exact hc.continuousAt.tendsto.comp hz
  have hlead : Tendsto (fun i => (m i:ℂ)*(((r i:ℂ)^2)⁻¹)*squareSaddleCubic (z i)) l
      (𝓝 ((a:ℂ)*squareSaddleCubic w)) := by
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hm
    simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow,
      ← div_eq_mul_inv] using hc.mul hpoly
  have heq (i : ι) : err i + (m i:ℂ)*(((r i:ℂ)^2)⁻¹)*squareSaddleCubic (z i) =
      (m i:ℂ)*squareSaddlePhase (r i) (z i) := by unfold err; ring
  simpa only [zero_add, heq] using herr.add hlead

/-- The powered Gamma ratio on bounded moving contour coordinates. In the square log-gamma
scaling, `r = √N` and `a = t/2`, so the limiting exponent is `tz/24 - tz³/6`. -/
theorem tendsto_pow_squareSaddle_gammaRatio {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    {m : ι → ℕ} {z : ι → ℂ} {a : ℝ} {w : ℂ} (hr : Tendsto r l atTop)
    (hm : Tendsto (fun i => (m i:ℝ)/(r i)^2) l (𝓝 a)) (hz : Tendsto z l (𝓝 w)) :
    Tendsto (fun i => (Complex.exp (-2*z i*(Real.log (r i):ℂ)) *
      (Complex.Gamma ((r i:ℂ)+1/2+z i)/Complex.Gamma ((r i:ℂ)+1/2-z i)))^m i) l
      (𝓝 (Complex.exp ((a:ℂ)*squareSaddleCubic w))) := by
  have hlim := Complex.continuous_exp.continuousAt.tendsto.comp
    (tendsto_natCast_mul_squareSaddlePhase hr hm hz)
  refine hlim.congr' ?_
  let R := ‖w‖+1
  filter_upwards [hr.eventually_ge_atTop (2*(R+1)),
    hz.norm.eventually_le_const (show ‖w‖ < R by unfold R; linarith)] with i hri hzi
  change Complex.exp ((m i:ℂ)*squareSaddlePhase (r i) (z i)) = _
  rw [Complex.exp_natCast_mul, exp_squareSaddlePhase_eq_gammaRatio (show 0 ≤ R by unfold R; positivity)
    hri hzi]

/-- For the inclusive square of side `⌊tN/2⌋ + 1`, the `t/24` centering removes the
linear term of the power-normalized Gamma phase. -/
theorem tendsto_centered_pow_squareSaddle_gammaRatio {t : ℝ} (ht : 0 ≤ t)
    {z : ℕ → ℂ} {w : ℂ} (hz : Tendsto z atTop (𝓝 w)) :
    Tendsto (fun N : ℕ =>
      let r := √(N:ℝ)
      let m := ⌊t*(N:ℝ)/2⌋.toNat+1
      Complex.exp (-(t:ℂ)*z N/24) *
        (Complex.exp (-2*z N*(Real.log r:ℂ)) *
          (Complex.Gamma ((r:ℂ)+1/2+z N)/Complex.Gamma ((r:ℂ)+1/2-z N)))^m) atTop
      (𝓝 (Complex.exp (-(t:ℂ)*w^3/6))) := by
  let r : ℕ → ℝ := fun N => √(N:ℝ)
  let m : ℕ → ℕ := fun N => ⌊t*(N:ℝ)/2⌋.toNat+1
  have hr : Tendsto r atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun N => (m N:ℝ)/(r N)^2) atTop (𝓝 (t/2)) := by
    have hfloor := (tendsto_nat_floor_mul_div_atTop (show 0 ≤ t/2 by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hone := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have heq (N : ℕ) : ((⌊(t/2)*(N:ℝ)⌋₊:ℝ)/(N:ℝ)) + (N:ℝ)⁻¹ = (m N:ℝ)/(r N)^2 := by
      dsimp only [m,r]
      rw [Real.sq_sqrt (Nat.cast_nonneg N), Int.floor_toNat, Nat.cast_add, Nat.cast_one, add_div,
        one_div, show t*(N:ℝ)/2 = (t/2)*(N:ℝ) by ring]
    simpa only [Function.comp_def, add_zero, heq] using hfloor.add hone
  have hc : Continuous (fun v : ℂ => Complex.exp (-(t:ℂ)*v/24)) := by fun_prop
  have hlim := (hc.continuousAt.tendsto.comp hz).mul
    (tendsto_pow_squareSaddle_gammaRatio hr hm hz)
  have hexp : Complex.exp (-(t:ℂ)*w/24) * Complex.exp ((↑(t/2):ℂ)*squareSaddleCubic w) =
      Complex.exp (-(t:ℂ)*w^3/6) := by
    rw [← Complex.exp_add]
    congr 1
    unfold squareSaddleCubic
    push_cast
    ring
  simpa only [m,r, Function.comp_def, hexp] using hlim

end HalfSpaceKPZ.Polymer

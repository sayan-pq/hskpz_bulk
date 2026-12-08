import AggarwalHuang.HermiteComplexMoments
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Hermite coefficient contour

The complex Gaussian moment formula gives an exponential generating
series. A circular Fourier coefficient then gives the contour to use
at the coalescing saddle of the Hermite edge asymptotics.
-/

namespace AggarwalHuang

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal Interval

noncomputable section

private theorem expSeriesComplex_hasSum (z : ℂ) :
    HasSum (fun n : ℕ => z^n/(n.factorial:ℂ)) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z

private theorem expSeriesReal_hasSum (x : ℝ) :
    HasSum (fun n : ℕ => x^n/(n.factorial:ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private theorem integrable_exp_mul_abs_gaussian (a : ℝ) :
    Integrable (fun z : ℝ => Real.exp (a*|z|)) (gaussianReal 0 1) := by
  have h := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) a).add
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-a))
  apply h.mono' (by fun_prop)
  filter_upwards with z
  rw [Real.norm_eq_abs,Real.abs_exp]
  rcases le_or_gt 0 z with hz|hz
  · rw [abs_of_nonneg hz]
    exact le_add_of_nonneg_right (Real.exp_nonneg _)
  · rw [abs_of_neg hz,mul_neg,← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_nonneg _)

private theorem integral_cexp_mul_gaussian (c : ℂ) :
    (∫ x : ℝ, Complex.exp (c*(x:ℂ)) ∂gaussianReal 0 1) = Complex.exp (c^2/2) := by
  simpa [complexMGF] using (complexMGF_id_gaussianReal (μ := 0) (v := 1) c)

/-- An absolutely summable family of pointwise power series can be
integrated term-by-term under an integrable norm-sum envelope. -/
private theorem hasSum_integral_of_pointwise_abs {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : ℕ → α → ℂ) {F : α → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hF : Integrable F μ)
    (hPoint : ∀ z, HasSum (fun n => ‖f n z‖) (F z)) :
    HasSum (fun n => ∫ z, f n z ∂μ) (∫ z, ∑' n, f n z ∂μ) := by
  have hFn (n : ℕ) : Integrable (f n) μ := by
    apply hF.mono' (hf n)
    exact Filter.Eventually.of_forall fun z => by
      have h := (hPoint z).summable.sum_le_tsum {n} (fun _ _ => norm_nonneg _)
      simpa only [Finset.sum_singleton,(hPoint z).tsum_eq] using h
  have hSum : Summable (fun n => ∫ z, ‖f n z‖ ∂μ) := by
    apply summable_of_sum_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (c := ∫ z, F z ∂μ)
    intro s
    rw [← integral_finsetSum _ (fun n _ => (hFn n).norm)]
    apply integral_mono (integrable_finsetSum _ (fun n _ => (hFn n).norm)) hF
    intro z
    have h := (hPoint z).summable.sum_le_tsum s (fun _ _ => norm_nonneg _)
    rwa [(hPoint z).tsum_eq] at h
  exact hasSum_integral_of_summable_integral_norm hFn hSum

theorem hasSum_hermite_generating (x : ℝ) (z : ℂ) :
    HasSum (fun n : ℕ => (((realHermite n).eval x : ℝ):ℂ)*z^n/(n.factorial:ℂ))
      (Complex.exp ((x:ℂ)*z-z^2/2)) := by
  let F (y : ℝ) := z*((x:ℂ)+I*(y:ℂ))
  let f (n : ℕ) (y : ℝ) := (F y)^n/(n.factorial:ℂ)
  have hF : Integrable (fun y => Real.exp ‖F y‖) (gaussianReal 0 1) := by
    apply ((integrable_exp_mul_abs_gaussian ‖z‖).const_mul (Real.exp (‖z‖*|x|))).mono'
      (by dsimp only [F]; fun_prop)
    filter_upwards with y
    rw [Real.norm_eq_abs,Real.abs_exp,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp only [F]
    rw [norm_mul]
    have h : ‖(x:ℂ)+I*(y:ℂ)‖ ≤ |x|+|y| := by
      simpa only [Complex.norm_real,norm_mul,norm_I,one_mul,Real.norm_eq_abs] using
        norm_add_le (x:ℂ) (I*(y:ℂ))
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)
  have h := hasSum_integral_of_pointwise_abs (gaussianReal 0 1) f
    (fun n => (show Continuous (f n) by dsimp only [f,F]; fun_prop).aestronglyMeasurable)
    hF (fun y => by
      simpa only [f,norm_div,norm_pow,Complex.norm_natCast] using expSeriesReal_hasSum ‖F y‖)
  have hSum (y : ℝ) : (∑' n, f n y) = Complex.exp (F y) := (expSeriesComplex_hasSum _).tsum_eq
  simp_rw [hSum] at h
  have hExp : (∫ y, Complex.exp (F y) ∂gaussianReal 0 1) =
      Complex.exp ((x:ℂ)*z-z^2/2) := by
    have he : (fun y : ℝ => Complex.exp (F y)) = (fun y : ℝ =>
        Complex.exp (z*(x:ℂ))*Complex.exp ((z*I)*(y:ℂ))) := by
      funext y
      rw [← Complex.exp_add]
      congr 1
      dsimp only [F]
      ring
    rw [he,integral_const_mul,integral_cexp_mul_gaussian,← Complex.exp_add]
    congr 1
    rw [mul_pow,I_sq]
    ring
  have hInt (n : ℕ) : (∫ y, f n y ∂gaussianReal 0 1) =
      (((realHermite n).eval x : ℝ):ℂ)*z^n/(n.factorial:ℂ) := by
    simp only [f,F,mul_pow,integral_div,integral_const_mul,integral_complexGaussianPower]
    ring
  simpa only [hInt,hExp] using h


private theorem hermiteGeneratingNormSeries (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, HasSum (fun n : ℕ => |(realHermite n).eval x| *r^n/n.factorial) C := by
  let B (y : ℝ) := (x:ℂ)+I*(y:ℂ)
  let g (n : ℕ) (y : ℝ) := (r*‖B y‖)^n/(n.factorial:ℝ)
  have hI : Integrable (fun y => Real.exp (r*‖B y‖)) (gaussianReal 0 1) := by
    apply ((integrable_exp_mul_abs_gaussian r).const_mul (Real.exp (r*|x|))).mono'
      (by dsimp only [B]; fun_prop)
    filter_upwards with y
    rw [Real.norm_eq_abs,Real.abs_exp,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h : ‖B y‖ ≤ |x|+|y| := by
      simpa only [B,Complex.norm_real,norm_mul,norm_I,one_mul,Real.norm_eq_abs] using
        norm_add_le (x:ℂ) (I*(y:ℂ))
    exact (mul_le_mul_of_nonneg_left h hr).trans_eq (by ring)
  have hG (n : ℕ) : Integrable (g n) (gaussianReal 0 1) := by
    have h := ((integrable_complexGaussianPower n x).norm.const_mul
      (r^n/(n.factorial:ℝ)))
    convert h using 1
    ext y
    simp only [g,B,mul_pow,norm_pow]
    ring
  have hS : Summable (fun n => ∫ y, g n y ∂gaussianReal 0 1) := by
    apply summable_of_sum_le (fun n => integral_nonneg (fun y => by dsimp only [g]; positivity))
      (c := ∫ y, Real.exp (r*‖B y‖) ∂gaussianReal 0 1)
    intro s
    rw [← integral_finsetSum _ (fun n _ => hG n)]
    apply integral_mono (integrable_finsetSum _ (fun n _ => hG n)) hI
    intro y
    have h := expSeriesReal_hasSum (r*‖B y‖)
    exact (h.summable.sum_le_tsum s (fun n _ => by positivity)).trans_eq h.tsum_eq
  have hCoeff (n : ℕ) : |(realHermite n).eval x| *r^n/n.factorial ≤
      ∫ y, g n y ∂gaussianReal 0 1 := by
    have h := norm_integral_le_integral_norm (μ := gaussianReal 0 1) (fun y => B y^n)
    have he : (∫ y, B y^n ∂gaussianReal 0 1) = (((realHermite n).eval x:ℝ):ℂ) :=
      integral_complexGaussianPower n x
    rw [he,Complex.norm_real,Real.norm_eq_abs] at h
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ r^n/(n.factorial:ℝ) by positivity)
    have hInt : (∫ y, g n y ∂gaussianReal 0 1) =
        (r^n/(n.factorial:ℝ))*(∫ y, ‖B y^n‖ ∂gaussianReal 0 1) := by
      simp only [g,mul_pow,norm_pow,← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by ring
    rw [hInt]
    exact (le_of_eq (by ring)).trans h'
  have hN : Summable (fun n : ℕ => |(realHermite n).eval x| *r^n/n.factorial) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hCoeff hS
  exact ⟨_,hN.hasSum⟩

private theorem integral_integerMode (k : ℤ) :
    (∫ θ in (0:ℝ)..2*Real.pi, Complex.exp ((k:ℂ)*(θ:ℂ)*I)) =
      if k = 0 then ((2*Real.pi:ℝ):ℂ) else 0 := by
  split_ifs with hk
  · simp [hk]
  have hC : (k:ℂ)*I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) I_ne_zero
  have he : (fun θ : ℝ => Complex.exp ((k:ℂ)*(θ:ℂ)*I)) =
      fun θ : ℝ => Complex.exp (((k:ℂ)*I)*(θ:ℂ)) := by funext θ; ring_nf
  rw [he,integral_exp_mul_complex hC]
  rw [show ((k:ℂ)*I)*((2*Real.pi:ℝ):ℂ) = (k:ℂ)*(2*(Real.pi:ℂ)*I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]
  simp

/-- Circular contour formula for the probabilists' Hermite polynomial. -/
theorem hermite_circle_coefficient (n : ℕ) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ θ in (0:ℝ)..2*Real.pi, Complex.exp ((x:ℂ)*circleMap 0 r θ -
        (circleMap 0 r θ)^2/2 - ((n:ℂ)*(θ:ℂ)*I))) =
      ((2*Real.pi:ℝ):ℂ) * (((realHermite n).eval x : ℝ):ℂ) *
        (r:ℂ)^n / (n.factorial:ℂ) := by
  let d (k : ℕ) := (((realHermite k).eval x:ℝ):ℂ)*(r:ℂ)^k/(k.factorial:ℂ)
  let f (k : ℕ) (θ : ℝ) := d k * Complex.exp (((k:ℤ)-(n:ℤ):ℤ)*(θ:ℂ)*I)
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2*Real.pi))
  haveI : IsFiniteMeasure μ := by dsimp only [μ]; infer_instance
  obtain ⟨C,hC⟩ := hermiteGeneratingNormSeries x hr.le
  have hF (k : ℕ) : Continuous (f k) := by dsimp only [f]; fun_prop
  have hNorm (k : ℕ) (θ : ℝ) : ‖f k θ‖ = |(realHermite k).eval x| *r^k/k.factorial := by
    have hMode : ‖Complex.exp (((k:ℤ)-(n:ℤ):ℤ)*(θ:ℂ)*I)‖ = 1 := by
      rw [Complex.norm_exp]
      push_cast
      simp [Complex.mul_re,Complex.mul_im]
    dsimp only [f]
    rw [norm_mul,hMode,mul_one]
    dsimp only [d]
    rw [norm_div,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,Complex.norm_natCast,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr]
  have hInt := hasSum_integral_of_pointwise_abs μ f (fun k => (hF k).aestronglyMeasurable)
    (integrable_const C) (fun θ => by simpa only [hNorm] using hC)
  have hPoint (θ : ℝ) : (∑' k, f k θ) =
      Complex.exp ((x:ℂ)*circleMap 0 r θ-(circleMap 0 r θ)^2/2-((n:ℂ)*(θ:ℂ)*I)) := by
    have h := (hasSum_hermite_generating x (circleMap 0 r θ)).mul_right
      (Complex.exp (-((n:ℂ)*(θ:ℂ)*I)))
    rw [← Complex.exp_add,sub_eq_add_neg] at h
    have he (k : ℕ) : (((realHermite k).eval x:ℝ):ℂ) * (circleMap 0 r θ)^k /
        (k.factorial:ℂ) * Complex.exp (-((n:ℂ)*(θ:ℂ)*I)) = f k θ := by
      rw [circleMap,zero_add,mul_pow,← Complex.exp_nat_mul]
      have hMode : Complex.exp ((k:ℂ)*((θ:ℂ)*I))*Complex.exp (-((n:ℂ)*(θ:ℂ)*I)) =
          Complex.exp (((k:ℤ)-(n:ℤ):ℤ)*(θ:ℂ)*I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [show (((realHermite k).eval x:ℝ):ℂ)*((r:ℂ)^k*Complex.exp ((k:ℂ)*((θ:ℂ)*I))) /
        (k.factorial:ℂ)*Complex.exp (-((n:ℂ)*(θ:ℂ)*I)) =
          d k*(Complex.exp ((k:ℂ)*((θ:ℂ)*I))*Complex.exp (-((n:ℂ)*(θ:ℂ)*I))) by dsimp only [d]; ring,
        hMode]
    simpa only [he, sub_eq_add_neg] using h.tsum_eq
  have hTerm (k : ℕ) : (∫ θ, f k θ ∂μ) =
      if k = n then d n*((2*Real.pi:ℝ):ℂ) else 0 := by
    rw [← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)]
    simp only [f,intervalIntegral.integral_const_mul,integral_integerMode]
    split_ifs with hZ hK hK
    · rw [hK]
    · exact (hK (by omega)).elim
    · exact (hZ (by omega)).elim
    · rw [mul_zero]
  have h := hInt.tsum_eq
  simp_rw [hPoint,hTerm] at h
  rw [tsum_eq_single n (fun k hk => if_neg hk),if_pos rfl] at h
  rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)]
  rw [← h]
  dsimp only [d]
  ring

end

end AggarwalHuang

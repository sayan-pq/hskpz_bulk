import AggarwalHuang.HermiteMehlerBounds
import AggarwalHuang.DysonOrnsteinUhlenbeck

/-!
# The scalar Mehler identity

The Hermite spectral series equals the Gaussian OU transition density
relative to the stationary Gaussian measure.
-/

namespace AggarwalHuang

open MeasureTheory ProbabilityTheory Complex SixVertexJams.Dyson
open scoped ENNReal NNReal

noncomputable section

def mehlerKernel (ρ x y : ℝ) : ℝ :=
  heatDensity (1-ρ^2) (y-ρ*x) / heatDensity 1 y

private theorem heatDensity_one_pos (x : ℝ) : 0 < heatDensity 1 x := by
  unfold heatDensity
  positivity

theorem mehlerKernel_explicit {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    mehlerKernel ρ x y = (Real.sqrt (1-ρ^2))⁻¹ *
      Real.exp ((2*ρ*x*y-ρ^2*(x^2+y^2))/(2*(1-ρ^2))) := by
  have hv : 0 < 1-ρ^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hρ)
  unfold mehlerKernel heatDensity
  simp only [mul_one]
  rw [Real.sqrt_mul (show 0 ≤ 2*Real.pi by positivity),mul_inv,div_eq_mul_inv,
    mul_inv,inv_inv,← Real.exp_neg]
  have hπ : (Real.sqrt (2*Real.pi)) ≠ 0 := by positivity
  rw [show (Real.sqrt (2*Real.pi))⁻¹ * (Real.sqrt (1-ρ^2))⁻¹ *
      Real.exp (-(y-ρ*x)^2/(2*(1-ρ^2))) *
      (Real.sqrt (2*Real.pi)*Real.exp (-(-y^2/2))) =
      (Real.sqrt (1-ρ^2))⁻¹ * (Real.exp (-(y-ρ*x)^2/(2*(1-ρ^2))) *
        Real.exp (-(-y^2/2))) by field_simp [hπ]]
  rw [← Real.exp_add]
  congr 2
  field_simp [hv.ne']
  ring

private def complexMehlerArgument (ρ x y : ℝ) (z : ℝ × ℝ) : ℂ :=
  (ρ:ℂ)*((x:ℂ)+I*(z.1:ℂ))*((y:ℂ)+I*(z.2:ℂ))

private theorem integral_cexp_mul_gaussian (c : ℂ) :
    (∫ x : ℝ, Complex.exp (c*(x:ℂ)) ∂gaussianReal 0 1) = Complex.exp (c^2/2) := by
  simpa [complexMGF] using (complexMGF_id_gaussianReal (μ := 0) (v := 1) c)

private theorem integral_cexp_mehler_quadratic {ρ : ℝ} (hρ : |ρ| < 1) (c d : ℂ) :
    (∫ x : ℝ, Complex.exp (((ρ:ℂ)^2/2)*(x:ℂ)^2 + c*(x:ℂ)+d) ∂gaussianReal 0 1) =
      ((Real.sqrt (1-ρ^2):ℝ):ℂ)⁻¹ * Complex.exp (d + c^2/(2*((1-ρ^2:ℝ):ℂ))) := by
  have hv : 0 < 1-ρ^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hρ)
  let b : ℂ := -((1-ρ^2:ℝ):ℂ)/2
  have hb : b.re < 0 := by
    have he : b = ((-(1-ρ^2)/2:ℝ):ℂ) := by dsimp only [b]; push_cast; ring
    rw [he,ofReal_re]
    linarith only [hv]
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0)]
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,Complex.real_smul,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_exp]
  simp_rw [mul_assoc,← Complex.exp_add,integral_const_mul]
  have he : (fun x : ℝ => Complex.exp (((-x^2/2:ℝ):ℂ) +
      (((ρ:ℂ)^2/2)*(x:ℂ)^2+c*(x:ℂ)+d))) =
      fun x : ℝ => Complex.exp (b*(x:ℂ)^2+c*(x:ℂ)+d) := by
    funext x
    congr 1
    dsimp only [b]
    push_cast
    ring
  rw [he,integral_cexp_quadratic hb]
  have hDen : (((1-ρ^2:ℝ):ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have hC : d-c^2/(4*b) = d+c^2/(2*((1-ρ^2:ℝ):ℂ)) := by
    dsimp only [b]
    field_simp
    ring
  rw [hC]
  have hF : ((Real.pi:ℂ)/(-b)) = ((2*Real.pi/(1-ρ^2):ℝ):ℂ) := by
    dsimp only [b]
    push_cast
    have hv' : (1-(ρ:ℂ)^2) ≠ 0 := by exact_mod_cast hv.ne'
    field_simp
  rw [hF,show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,
    ← Complex.ofReal_cpow (by positivity : 0 ≤ 2*Real.pi/(1-ρ^2))]
  rw [← Real.sqrt_eq_rpow,Real.sqrt_div (by positivity : 0 ≤ 2*Real.pi),Complex.ofReal_div]
  have hπ : ((Real.sqrt (2*Real.pi):ℝ):ℂ) ≠ 0 := by
    norm_cast
    positivity
  rw [← mul_assoc]
  congr 1
  field_simp [hπ]

set_option maxHeartbeats 1200000 in
private theorem integral_complexMehlerArgument_exp {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    (∫ z, Complex.exp (complexMehlerArgument ρ x y z)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) = (mehlerKernel ρ x y:ℂ) := by
  have hI : Integrable (fun z => Complex.exp (complexMehlerArgument ρ x y z))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    apply (integrable_mehler_absolute_series hρ x y).mono' (by unfold complexMehlerArgument; fun_prop)
    exact Filter.Eventually.of_forall fun z => by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      exact (Complex.abs_re_le_norm _).trans' (le_abs_self _)
  rw [integral_prod _ hI]
  let r : ℂ := (ρ:ℂ)
  let c : ℂ := I*(r*(y:ℂ)-r^2*(x:ℂ))
  let d : ℂ := r*(x:ℂ)*(y:ℂ)-r^2*(x:ℂ)^2/2
  have hSquare : (I ^ 2 : ℂ) = -1 := I_sq
  have hInner (a : ℝ) :
      (∫ b : ℝ, Complex.exp (complexMehlerArgument ρ x y (a,b)) ∂gaussianReal 0 1) =
      Complex.exp ((r^2/2)*(a:ℂ)^2+c*(a:ℂ)+d) := by
    let v := r*((x:ℂ)+I*(a:ℂ))
    have he : (fun b : ℝ => Complex.exp (complexMehlerArgument ρ x y (a,b))) =
        fun b : ℝ => Complex.exp (v*(y:ℂ))*Complex.exp ((v*I)*(b:ℂ)) := by
      funext b
      rw [← Complex.exp_add]
      congr 1
      dsimp only [complexMehlerArgument,v,r]
      ring
    rw [he,integral_const_mul,integral_cexp_mul_gaussian,← Complex.exp_add]
    congr 1
    dsimp only [v,c,d]
    calc
      _ = r*(x:ℂ)*y + r*I*(a:ℂ)*y + (I^2*(r*(x:ℂ))^2 +
          2*I^3*r^2*(x:ℂ)*(a:ℂ)+I^4*(r*(a:ℂ))^2)/2 := by ring
      _ = _ := by rw [show I^3=I^2*I by ring,show I^4=(I^2)^2 by ring,hSquare]; ring
  simp_rw [hInner]
  rw [integral_cexp_mehler_quadratic hρ,mehlerKernel_explicit hρ]
  push_cast
  congr 1
  congr 1
  have hv : 1-(ρ:ℂ)^2 ≠ 0 := by
    exact_mod_cast (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hρ)).ne'
  dsimp only [c,d,r]
  rw [mul_pow,hSquare,neg_one_mul]
  field_simp [hv]
  ring


private theorem expSeriesComplex_hasSum (z : ℂ) :
    HasSum (fun n : ℕ => z^n/(n.factorial:ℂ)) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z

private theorem expSeriesReal_hasSum (x : ℝ) :
    HasSum (fun n : ℕ => x^n/(n.factorial:ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private theorem hasSum_mehler_series_complex {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    HasSum (fun n : ℕ => ((ρ:ℂ))^n *
      (((realHermite n).eval x:ℝ):ℂ)*(((realHermite n).eval y:ℝ):ℂ) /
      (n.factorial:ℂ)) (mehlerKernel ρ x y:ℂ) := by
  let μ := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let f (n : ℕ) (z : ℝ × ℝ) := (complexMehlerArgument ρ x y z)^n/(n.factorial:ℂ)
  have hf (n : ℕ) : Continuous (f n) := by dsimp only [f,complexMehlerArgument]; fun_prop
  have hExp (z : ℝ × ℝ) : (∑' n : ℕ, f n z) = Complex.exp (complexMehlerArgument ρ x y z) :=
    (expSeriesComplex_hasSum _).tsum_eq
  have hPoint (z : ℝ × ℝ) : HasSum (fun n => ‖f n z‖) (Real.exp ‖complexMehlerArgument ρ x y z‖) := by
    simpa only [f,norm_div,norm_pow,Complex.norm_natCast] using
      expSeriesReal_hasSum ‖complexMehlerArgument ρ x y z‖
  have hBoundInt := integrable_mehler_absolute_series hρ x y
  have hNonneg (n : ℕ) : 0 ≤ ∫ z, ‖f n z‖ ∂μ := integral_nonneg (fun _ => norm_nonneg _)
  have hFn (n : ℕ) : Integrable (f n) μ := by
    apply hBoundInt.mono' (hf n).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      have h := (hPoint z).summable.sum_le_tsum {n} (fun _ _ => norm_nonneg _)
      change ‖f n z‖ ≤ Real.exp ‖complexMehlerArgument ρ x y z‖
      simpa only [Finset.sum_singleton, (hPoint z).tsum_eq] using h
  have hSum : Summable (fun n => ∫ z, ‖f n z‖ ∂μ) := by
    apply summable_of_sum_le hNonneg (c := ∫ z, Real.exp ‖complexMehlerArgument ρ x y z‖ ∂μ)
    intro s
    rw [← integral_finsetSum _ (fun n _ => (hFn n).norm)]
    apply integral_mono (integrable_finsetSum _ (fun n _ => (hFn n).norm)) hBoundInt
    intro z
    have h := (hPoint z).summable.sum_le_tsum s (fun _ _ => norm_nonneg _)
    rwa [(hPoint z).tsum_eq] at h
  have hSwap := hasSum_integral_of_summable_integral_norm hFn hSum
  simp_rw [hExp] at hSwap
  rw [integral_complexMehlerArgument_exp hρ] at hSwap
  have hfInt (n : ℕ) :
      (∫ z, f n z ∂μ) = (ρ:ℂ)^n * (((realHermite n).eval x:ℝ):ℂ) *
        (((realHermite n).eval y:ℝ):ℂ)/(n.factorial:ℂ) := by
    have he : f n = fun z : ℝ × ℝ => ((ρ:ℂ)^n/(n.factorial:ℂ)) *
        (((x:ℂ)+I*(z.1:ℂ))^n * ((y:ℂ)+I*(z.2:ℂ))^n) := by
      funext z
      simp only [f,complexMehlerArgument,mul_pow]
      ring
    dsimp only [μ]
    rw [he,integral_const_mul,
      integral_prod_mul (fun a : ℝ => ((x:ℂ)+I*(a:ℂ))^n)
        (fun b : ℝ => ((y:ℂ)+I*(b:ℂ))^n),integral_complexGaussianPower,
      integral_complexGaussianPower]
    ring
  simpa only [hfInt] using hSwap

/-- The normalized Mehler expansion of the scalar OU transition. -/
theorem hasSum_gaussianHermite_eq_mehlerKernel {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    HasSum (fun n : ℕ => ρ^n*gaussianHermite n x*gaussianHermite n y) (mehlerKernel ρ x y) := by
  let f (n : ℕ) : ℝ := ρ^n*gaussianHermite n x*gaussianHermite n y
  have he (n : ℕ) : (f n : ℂ) = (ρ:ℂ)^n * (((realHermite n).eval x:ℝ):ℂ) *
      (((realHermite n).eval y:ℝ):ℂ)/(n.factorial:ℂ) := by
    have hN : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hS : Real.sqrt (n.factorial:ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
    norm_cast
    dsimp only [f,gaussianHermite]
    have hNN : (n.factorial:ℝ) ≠ 0 := hN.ne'
    field_simp [hS,hNN]
    rw [Real.sq_sqrt hN.le]
    ring
  have hS : HasSum (fun n => (f n:ℂ)) (mehlerKernel ρ x y:ℂ) := by
    simp_rw [he]
    exact hasSum_mehler_series_complex hρ x y
  have h := Complex.reCLM.hasSum hS
  simpa only [Complex.reCLM_apply,Complex.ofReal_re] using h

theorem tsum_gaussianHermite_eq_mehlerKernel {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    (∑' n : ℕ, ρ^n*gaussianHermite n x*gaussianHermite n y) = mehlerKernel ρ x y :=
  (hasSum_gaussianHermite_eq_mehlerKernel hρ x y).tsum_eq

end

end AggarwalHuang

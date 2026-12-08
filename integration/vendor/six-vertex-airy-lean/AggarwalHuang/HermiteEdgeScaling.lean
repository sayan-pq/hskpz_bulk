import AggarwalHuang.HermiteContourAiry
import AggarwalHuang.HermiteGaussian
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# The Hermite edge normalization and its Airy limit

The normalization uses probabilists' Hermite functions, centered at
(2sqrt n) and with spatial scale (n^{-1/6}).
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory
open SixVertexJams.Airy SixVertexJams.Dyson
open scoped Topology Interval

noncomputable section

def hermiteLebesgue (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (heatDensity 1 x) * gaussianHermite n x

def hermiteEdgeStep (n : ℕ) : ℝ := (n:ℝ)^(-(1/3:ℝ))

def hermiteEdgeSpace (n : ℕ) (u : ℝ) : ℝ :=
  2*Real.sqrt (n:ℝ)+(n:ℝ)^(-(1/6:ℝ))*u

def hermiteEdgeNorm (n : ℕ) (u : ℝ) : ℝ :=
  (n:ℝ)^(1/12:ℝ)*hermiteLebesgue n (hermiteEdgeSpace n u)

theorem hermiteEdgeStep_pos {n : ℕ} (hn : 0 < n) : 0 < hermiteEdgeStep n :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _

private theorem hermiteEdgeStep_cube (n : ℕ) :
    hermiteEdgeStep n ^ 3 = (n:ℝ)⁻¹ := by
  unfold hermiteEdgeStep
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num [Real.rpow_neg_one]

theorem tendsto_hermiteEdgeStep :
    Tendsto hermiteEdgeStep atTop (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨(tendsto_rpow_neg_atTop (by norm_num : 0 < (1/3:ℝ))).comp
    tendsto_natCast_atTop_atTop, (eventually_gt_atTop 0).mono fun n hn => hermiteEdgeStep_pos hn⟩

private def hermiteAngularExponent (n : ℕ) (x r θ : ℝ) : ℂ :=
  (x:ℂ)*circleMap 0 r θ - (circleMap 0 r θ)^2/2 - (n:ℂ)*(θ:ℂ)*I

private theorem hermiteAngularExponent_periodic (n : ℕ) (x r : ℝ) :
    Function.Periodic (fun θ => Complex.exp (hermiteAngularExponent n x r θ)) (2*Real.pi) := by
  intro θ
  simp only [hermiteAngularExponent,periodic_circleMap 0 r θ]
  rw [show (x:ℂ)*circleMap 0 r θ-(circleMap 0 r θ)^2/2-(n:ℂ)*((θ+2*Real.pi:ℝ):ℂ)*I =
      (x:ℂ)*circleMap 0 r θ-(circleMap 0 r θ)^2/2-(n:ℂ)*(θ:ℂ)*I +
        -(n:ℂ)*(2*(Real.pi:ℂ)*I) by push_cast; ring,Complex.exp_add,
    neg_mul,Complex.exp_neg,Complex.exp_nat_mul_two_pi_mul_I,inv_one,mul_one]

private theorem integral_hermiteAngular_shift (n : ℕ) (x r : ℝ) :
    (∫ θ in (-Real.pi)..Real.pi, Complex.exp (hermiteAngularExponent n x r θ)) =
      ∫ θ in (0:ℝ)..(2*Real.pi), Complex.exp (hermiteAngularExponent n x r θ) := by
  let f := fun θ => Complex.exp (hermiteAngularExponent n x r θ)
  have hF : Continuous f := by
    dsimp only [f,hermiteAngularExponent]
    fun_prop
  have hPeriod := hermiteAngularExponent_periodic n x r
  have hShift : (∫ θ in (-Real.pi)..(0:ℝ), f θ) = ∫ θ in Real.pi..(2*Real.pi), f θ := by
    have h := intervalIntegral.integral_comp_add_right (a := -Real.pi) (b := (0:ℝ)) f (2*Real.pi)
    have he : (fun θ => f (θ+2*Real.pi)) = f := funext hPeriod
    rwa [he,zero_add,show -Real.pi+2*Real.pi=Real.pi by ring] at h
  change (∫ θ in (-Real.pi)..Real.pi, f θ) = ∫ θ in (0:ℝ)..(2*Real.pi), f θ
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0:ℝ))
    (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _),hShift,add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)]

private theorem hermiteAngularExponent_eq_phase {n : ℕ} (hn : 0 < n) (u v : ℝ) :
    let h := hermiteEdgeStep n
    let r := Real.sqrt (n:ℝ)*(1-h)
    hermiteAngularExponent n (hermiteEdgeSpace n u) r (h*v) =
      hermiteSaddlePhase h u v/(h:ℂ)^3 +
        (((3/2:ℝ)*(n:ℝ)+(n:ℝ)*Real.log (1-h)+u*(n:ℝ)^(1/3:ℝ):ℝ):ℂ) := by
  dsimp only
  let h := hermiteEdgeStep n
  let q := (n:ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr hn
  have hh3 : h^3 = q⁻¹ := hermiteEdgeStep_cube n
  have hD : (h:ℂ)^3 = (q:ℂ)⁻¹ := by exact_mod_cast hh3
  have hScale : q^(1/3:ℝ) = q*h^2 := by
    have hE : h^2 = q^(-(2/3:ℝ)) := by
      change ((q^(-(1/3:ℝ)))^2) = _
      rw [← Real.rpow_mul_natCast hq.le]
      norm_num
    rw [hE]
    calc
      q^(1/3:ℝ) = q^((1:ℝ)+(-(2/3:ℝ))) := by norm_num
      _ = q*q^(-(2/3:ℝ)) := by rw [Real.rpow_add hq,Real.rpow_one]
  have hSpace : hermiteEdgeSpace n u*Real.sqrt q = 2*q+u*q^(1/3:ℝ) := by
    unfold hermiteEdgeSpace
    rw [add_mul, mul_assoc, ← sq, Real.sq_sqrt hq.le, Real.sqrt_eq_rpow]
    rw [mul_right_comm _ u _,← Real.rpow_add hq]
    norm_num
    ring
  have hSq : ((Real.sqrt q:ℝ):ℂ)^2 = (q:ℂ) := by exact_mod_cast Real.sq_sqrt hq.le
  change hermiteAngularExponent n (hermiteEdgeSpace n u) (Real.sqrt q*(1-h)) (h*v) =
    hermiteSaddlePhase h u v/(h:ℂ)^3 + ((((3/2:ℝ)*q+q*Real.log (1-h)+u*q^(1/3:ℝ)):ℝ):ℂ)
  rw [hD,div_inv_eq_mul,hermiteAngularExponent,hermiteSaddlePhase,circleMap,zero_add]
  push_cast
  let w : ℂ := (1-(h:ℂ))*Complex.exp ((h:ℂ)*(v:ℂ)*I)
  have hW : (Real.sqrt q:ℂ)*(1-(h:ℂ))*Complex.exp ((h:ℂ)*(v:ℂ)*I) =
      (Real.sqrt q:ℂ)*w := by dsimp only [w]; ring
  rw [hW,mul_pow,hSq,← mul_assoc,← Complex.ofReal_mul,hSpace,hScale]
  push_cast
  dsimp only [w,q]
  simp only [Complex.ofReal_natCast]
  ring

private theorem hermiteAngularIntegral_eq_local {n : ℕ} (hn : 0 < n) (u : ℝ) :
    let h := hermiteEdgeStep n
    let r := Real.sqrt (n:ℝ)*(1-h)
    let e := (3/2:ℝ)*(n:ℝ)+(n:ℝ)*Real.log (1-h)+u*(n:ℝ)^(1/3:ℝ)
    (∫ θ in (0:ℝ)..(2*Real.pi), Complex.exp (hermiteAngularExponent n (hermiteEdgeSpace n u) r θ)) =
      ((h*Real.exp e:ℝ):ℂ)*hermiteLocalIntegral h u := by
  dsimp only
  let h := hermiteEdgeStep n
  let r := Real.sqrt (n:ℝ)*(1-h)
  let x := hermiteEdgeSpace n u
  let e := (3/2:ℝ)*(n:ℝ)+(n:ℝ)*Real.log (1-h)+u*(n:ℝ)^(1/3:ℝ)
  have hh : 0 < h := hermiteEdgeStep_pos hn
  let f := fun θ => Complex.exp (hermiteAngularExponent n x r θ)
  have hE : (fun v : ℝ => f (h*v)) =
      (fun v : ℝ => (Real.exp e:ℂ)*hermiteLocalIntegrand h u v) := by
    funext v
    dsimp only [f]
    rw [hermiteAngularExponent_eq_phase hn,Complex.exp_add,Complex.ofReal_exp,hermiteLocalIntegrand,mul_comm]
  have hChange := intervalIntegral.smul_integral_comp_mul_left
    (a := -Real.pi/h) (b := Real.pi/h) f h
  have hL : h*(-Real.pi/h) = -Real.pi := by field_simp [hh.ne']
  have hR : h*(Real.pi/h) = Real.pi := by field_simp [hh.ne']
  rw [hL,hR,hE,intervalIntegral.integral_const_mul] at hChange
  change (∫ θ in (0:ℝ)..(2*Real.pi), f θ) = ((h*Real.exp e:ℝ):ℂ)*hermiteLocalIntegral h u
  rw [← integral_hermiteAngular_shift]
  rw [← hChange,hermiteLocalIntegral,Complex.real_smul,Complex.ofReal_mul, mul_assoc]

private theorem hermiteEdgePrefactor_eq {n : ℕ} (hn : 0 < n) (hu : hermiteEdgeStep n < 1) (u : ℝ) :
    let q := (n:ℝ)
    let h := hermiteEdgeStep n
    let r := Real.sqrt q*(1-h)
    let x := hermiteEdgeSpace n u
    let e := (3/2:ℝ)*q+q*Real.log (1-h)+u*q^(1/3:ℝ)
    q^(1/12:ℝ)*Real.sqrt (heatDensity 1 x) * Real.sqrt (n.factorial:ℝ) *
      h*Real.exp e/r^n =
      Real.sqrt (Stirling.stirlingSeq n/Real.sqrt Real.pi) * Real.exp (-(u^2*h/4)) := by
  dsimp only
  let q := (n:ℝ)
  let h := hermiteEdgeStep n
  let r := Real.sqrt q*(1-h)
  let x := hermiteEdgeSpace n u
  let e := (3/2:ℝ)*q+q*Real.log (1-h)+u*q^(1/3:ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr hn
  have hh : 0 < h := hermiteEdgeStep_pos hn
  have h1 : 0 < 1-h := sub_pos.mpr hu
  have hS : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hr : 0 < r := mul_pos hS h1
  have hπ : 0 < Real.pi := Real.pi_pos
  have hSπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hπ
  have hRad : r^n = (Real.sqrt q)^n * Real.exp (q*Real.log (1-h)) := by
    dsimp only [r]
    rw [mul_pow,Real.exp_natCast_mul n (Real.log (1-h)),Real.exp_log h1]
  have hPosS : 0 ≤ Stirling.stirlingSeq n := by unfold Stirling.stirlingSeq; positivity
  have hFac : (n.factorial:ℝ) =
      Stirling.stirlingSeq n * (Real.sqrt (2*q) * (q/Real.exp 1)^n) := by
    rw [Stirling.stirlingSeq,div_mul_cancel₀ _ (by positivity)]
  have hSqFac : Real.sqrt (n.factorial:ℝ) =
      Real.sqrt (Stirling.stirlingSeq n) * Real.sqrt (Real.sqrt (2*q)) *
        (Real.sqrt q)^n * Real.exp (-q/2) := by
    have hPow : Real.sqrt ((q/Real.exp 1)^n) = (Real.sqrt (q/Real.exp 1))^n := by
      rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_natCast_mul (by positivity),
        ← Real.rpow_mul_natCast (by positivity),mul_comm]
    rw [hFac,Real.sqrt_mul hPosS,Real.sqrt_mul (Real.sqrt_nonneg _),hPow,
      Real.sqrt_div hq.le,div_pow,show (Real.sqrt (Real.exp 1))^n = Real.exp (q/2) by
        rw [Real.sqrt_eq_rpow,← Real.exp_mul,← Real.exp_nat_mul]
        dsimp only [q]
        congr 1
        ring,show -q/2 = -(q/2) by ring,Real.exp_neg]
    ring
  have hHeat : Real.sqrt (heatDensity 1 x) =
      (Real.sqrt (Real.sqrt (2*Real.pi)))⁻¹ * Real.exp (-x^2/4) := by
    rw [heatDensity,mul_one,mul_one,Real.sqrt_mul (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      Real.sqrt_inv,Real.sqrt_eq_rpow (Real.exp _),← Real.exp_mul]
    congr 2
    ring
  have hCross : (q ^ (-(1/6:ℝ)))*Real.sqrt q = q^(1/3:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hq]
    norm_num
  have hH : (q ^ (-(1/6:ℝ)))^2 = h := by
    change (q^(-(1/6:ℝ)))^2 = q^(-(1/3:ℝ))
    rw [← Real.rpow_mul_natCast hq.le]
    norm_num
  have hExp : -x^2/4 - q/2 + e - q*Real.log (1-h) = -(u^2*h/4) := by
    change -(2*Real.sqrt q+q^(-(1/6:ℝ))*u)^2/4 - q/2 +
      (((3/2:ℝ)*q+q*Real.log (1-h)+u*q^(1/3:ℝ))) - q*Real.log (1-h) = _
    rw [show (2*Real.sqrt q+q^(-(1/6:ℝ))*u)^2 =
        4*(Real.sqrt q)^2 + 4*u*(q^(-(1/6:ℝ))*Real.sqrt q) +
          u^2*(q^(-(1/6:ℝ)))^2 by ring,
      Real.sq_sqrt hq.le,hCross,hH]
    ring
  have hFour : (q^(1/12:ℝ))*h*Real.sqrt (Real.sqrt (2*q)) =
      Real.sqrt (Real.sqrt 2) := by
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ)), Real.sqrt_mul (Real.sqrt_nonneg 2)]
    have hp : Real.sqrt (Real.sqrt q) = q^(1/4:ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le]
      norm_num
    rw [hp]
    have hqh : q^(1/12:ℝ)*h*q^(1/4:ℝ) = 1 := by
      change q^(1/12:ℝ)*q^(-(1/3:ℝ))*q^(1/4:ℝ) = 1
      rw [← Real.rpow_add hq,← Real.rpow_add hq]
      norm_num
    calc
      _ = (q^(1/12:ℝ)*h*q^(1/4:ℝ))*Real.sqrt (Real.sqrt 2) := by ring
      _ = _ := by rw [hqh,one_mul]
  change q^(1/12:ℝ)*Real.sqrt (heatDensity 1 x)*Real.sqrt (n.factorial:ℝ)*h*Real.exp e/r^n = _
  rw [hRad,hSqFac,hHeat,Real.sqrt_div hPosS]
  have hDen : (Real.sqrt q)^n ≠ 0 := pow_ne_zero _ hS.ne'
  rw [Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ)), Real.sqrt_mul (Real.sqrt_nonneg 2)]
  let B := Real.sqrt (Real.sqrt 2)
  let C := Real.sqrt (Real.sqrt Real.pi)
  have hB : 0 < B := by unfold B; positivity
  have hC : 0 < C := Real.sqrt_pos.mpr hSπ
  have hF : q^(1/12:ℝ)*h*B*Real.sqrt (Real.sqrt q) = B := by
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ)),Real.sqrt_mul (Real.sqrt_nonneg 2)] at hFour
    simpa only [B,mul_assoc] using hFour
  have hAlign :
      q^(1/12:ℝ)*((B*C)⁻¹*Real.exp (-x^2/4)) *
        (Real.sqrt (Stirling.stirlingSeq n)* (B*Real.sqrt (Real.sqrt q)) *
          (Real.sqrt q)^n*Real.exp (-q/2))*h*Real.exp e /
          ((Real.sqrt q)^n*Real.exp (q*Real.log (1-h))) =
      (q^(1/12:ℝ)*h*B*Real.sqrt (Real.sqrt q))* (B*C)⁻¹ *
        Real.sqrt (Stirling.stirlingSeq n) *
          (Real.exp (-x^2/4)*Real.exp (-q/2)*Real.exp e/Real.exp (q*Real.log (1-h))) := by
    field_simp [hDen,Real.exp_ne_zero]
  change _ = Real.sqrt (Stirling.stirlingSeq n)/C*Real.exp (-(u^2*h/4))
  rw [show Real.sqrt (Real.sqrt (2*q)) = B*Real.sqrt (Real.sqrt q) by
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ)),Real.sqrt_mul (Real.sqrt_nonneg 2)] ]
  have hExp' : -x^2/4 + -q/2 + e - q*Real.log (1-h) = -(u^2*h/4) := by
    simpa only [sub_eq_add_neg,neg_div] using hExp
  rw [hAlign,hF,← Real.exp_add,← Real.exp_add,← Real.exp_sub,hExp']
  field_simp [hB.ne']


theorem hermiteEdgeNorm_eq_integral {n : ℕ} (hn : 0 < n) (hStep : hermiteEdgeStep n < 1) (u : ℝ) :
    hermiteEdgeNorm n u =
      Real.sqrt (Stirling.stirlingSeq n / Real.sqrt Real.pi) *
        Real.exp (-(u^2*hermiteEdgeStep n/4)) *
        (hermiteLocalIntegral (hermiteEdgeStep n) u).re/(2*Real.pi) := by
  let q := (n:ℝ)
  let h := hermiteEdgeStep n
  let r := Real.sqrt q*(1-h)
  let x := hermiteEdgeSpace n u
  let e := (3/2:ℝ)*q+q*Real.log (1-h)+u*q^(1/3:ℝ)
  let C := Real.sqrt (Stirling.stirlingSeq n/Real.sqrt Real.pi) * Real.exp (-(u^2*h/4))
  have hq : 0 < q := Nat.cast_pos.mpr hn
  have hr : 0 < r := mul_pos (Real.sqrt_pos.mpr hq) (sub_pos.mpr hStep)
  have hN : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hS : 0 < Real.sqrt (n.factorial:ℝ) := Real.sqrt_pos.mpr hN
  have hI := hermiteAngularIntegral_eq_local hn u
  change (∫ θ in (0:ℝ)..(2*Real.pi), Complex.exp (hermiteAngularExponent n x r θ)) =
      ((h*Real.exp e:ℝ):ℂ)*hermiteLocalIntegral h u at hI
  have hC := hermite_circle_coefficient n x hr
  change (∫ θ in (0:ℝ)..(2*Real.pi), Complex.exp (hermiteAngularExponent n x r θ)) = _ at hC
  have he := congrArg Complex.re (hI.symm.trans hC)
  have hRe : h*Real.exp e*(hermiteLocalIntegral h u).re =
      (2*Real.pi)*(realHermite n).eval x*r^n/(n.factorial:ℝ) := by
    apply Eq.trans _ (Eq.trans he _)
    · rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    · exact_mod_cast (rfl : (2*Real.pi)*(realHermite n).eval x*r^n/(n.factorial:ℝ) =
        (2*Real.pi)*(realHermite n).eval x*r^n/(n.factorial:ℝ))
  have hHerm : (realHermite n).eval x =
      h*Real.exp e*(hermiteLocalIntegral h u).re*(n.factorial:ℝ)/((2*Real.pi)*r^n) := by
    apply (eq_div_iff (mul_ne_zero (by positivity) (pow_ne_zero _ hr.ne'))).mpr
    have hh := (eq_div_iff hN.ne').mp hRe
    linarith only [hh]
  have hP := hermiteEdgePrefactor_eq hn hStep u
  change q^(1/12:ℝ)*Real.sqrt (heatDensity 1 x)*Real.sqrt (n.factorial:ℝ)*h*Real.exp e/r^n = C at hP
  change q^(1/12:ℝ)*(Real.sqrt (heatDensity 1 x)*((realHermite n).eval x/Real.sqrt (n.factorial:ℝ))) =
    C*(hermiteLocalIntegral h u).re/(2*Real.pi)
  rw [hHerm,← hP]
  have hSq := Real.sq_sqrt hN.le
  field_simp [Real.pi_ne_zero,hr.ne',hS.ne']
  rw [hSq]

private theorem airyVertical_integral_reflect (u : ℝ) :
    (∫ v : ℝ, airyVertical u 1 (-v)) = ∫ v : ℝ, airyVertical u 1 v := by
  have hN := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hEmb : MeasurableEmbedding (fun x : ℝ => -x) :=
    (Homeomorph.neg ℝ).toMeasurableEquiv.measurableEmbedding
  exact hN.integral_comp hEmb (airyVertical u 1)

theorem tendsto_hermiteEdgeNorm_moving_of_index {m : ℕ → ℕ} {u : ℕ → ℝ} {x : ℝ}
    (hm : Tendsto m atTop atTop) (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => hermiteEdgeNorm (m n) (u n)) atTop (𝓝 (ai x)) := by
  have hStep := tendsto_hermiteEdgeStep.comp hm
  have hZero : Tendsto (fun n => hermiteEdgeStep (m n)) atTop (𝓝 (0:ℝ)) :=
    hStep.mono_right nhdsWithin_le_nhds
  have hPref : Tendsto (fun n : ℕ => Real.sqrt (Stirling.stirlingSeq (m n) / Real.sqrt Real.pi)) atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto _).comp
      ((Stirling.tendsto_stirlingSeq_sqrt_pi.comp hm).div_const (Real.sqrt Real.pi))
    simpa only [Function.comp_def,div_self (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)),Real.sqrt_one] using h
  have hExp : Tendsto (fun n : ℕ => Real.exp (-((u n)^2*hermiteEdgeStep (m n)/4))) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto _).comp ((((hu.pow 2).mul hZero).div_const 4).neg)
    simpa only [Function.comp_def,mul_zero,zero_div,neg_zero,Real.exp_zero] using h
  have hInt := (Complex.continuous_re.tendsto _).comp (tendsto_hermiteLocalIntegral_moving hStep hu)
  rw [airyVertical_integral_reflect] at hInt
  have hT := ((hPref.mul hExp).mul hInt).div_const (2*Real.pi)
  simp only [one_mul,Function.comp_def] at hT
  change Tendsto _ atTop (𝓝 (ai x)) at hT
  refine hT.congr' ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 0),
    hZero.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n hn he
  exact (hermiteEdgeNorm_eq_integral hn he (u n)).symm

theorem tendsto_hermiteEdgeNorm_moving {u : ℕ → ℝ} {x : ℝ} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => hermiteEdgeNorm n (u n)) atTop (𝓝 (ai x)) :=
  tendsto_hermiteEdgeNorm_moving_of_index tendsto_id hu

theorem tendsto_hermiteEdgeNorm (u : ℝ) :
    Tendsto (fun n : ℕ => hermiteEdgeNorm n u) atTop (𝓝 (ai u)) :=
  tendsto_hermiteEdgeNorm_moving tendsto_const_nhds


/-- A uniform exponential envelope for Hermite functions from the
turning point through the right tail. Its coordinate range expands
to cover each fixed interval to the left of the turning point. -/
theorem exists_hermiteEdgeNorm_exp_bound :
    ∃ C > 0, ∀ (n : ℕ) (u : ℝ), 0 < n → hermiteEdgeStep n ≤ 1/2 →
      -1 ≤ u*hermiteEdgeStep n → |hermiteEdgeNorm n u| ≤ C*Real.exp (-u) := by
  let B (n : ℕ) := Real.sqrt (Stirling.stirlingSeq n/Real.sqrt Real.pi)
  have hB : Tendsto B atTop (𝓝 (1:ℝ)) := by
    have h := (Real.continuous_sqrt.tendsto _).comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.div_const (Real.sqrt Real.pi))
    simpa only [B,Function.comp_def,div_self (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)),
      Real.sqrt_one] using h
  obtain ⟨A,hA⟩ := (Metric.isBounded_range_of_tendsto B hB).exists_norm_le
  let M := ∫ v : ℝ, Real.exp (3-v^2/Real.pi^2)
  let C := (|A| *|M|+1)/(2*Real.pi)
  have hπ : 0 < 2*Real.pi := by positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro n u hn hStep hu
  rw [hermiteEdgeNorm_eq_integral hn (hStep.trans_lt (by norm_num))]
  change |B n * Real.exp (-(u^2*hermiteEdgeStep n/4)) *
    (hermiteLocalIntegral (hermiteEdgeStep n) u).re/(2*Real.pi)| ≤ C*Real.exp (-u)
  rw [abs_div,abs_of_pos hπ,abs_mul,abs_mul,Real.abs_exp]
  apply (div_le_iff₀ hπ).mpr
  have hLn : |B n| ≤ |A| := (by
    simpa only [Real.norm_eq_abs] using hA _ (mem_range_self n) : |B n| ≤ A).trans (le_abs_self _)
  have hRight := norm_hermiteLocalIntegral_le_exp (hermiteEdgeStep_pos hn) hStep hu
  have hL : |(hermiteLocalIntegral (hermiteEdgeStep n) u).re| ≤ |M| *Real.exp (-u) :=
    (Complex.abs_re_le_norm _).trans (hRight.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_nonneg _)))
  have hE : Real.exp (-(u^2*hermiteEdgeStep n/4)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by exact div_nonneg (mul_nonneg (sq_nonneg u) (hermiteEdgeStep_pos hn).le) (by norm_num)))
  rw [show C*Real.exp (-u)*(2*Real.pi) = (|A| *|M|+1)*Real.exp (-u) by
    dsimp only [C]; field_simp [hπ.ne'] ]
  calc
    _ ≤ (|A| *1)*(|M| *Real.exp (-u)) := by gcongr
    _ = (|A| *|M|)*Real.exp (-u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_nonneg _)

end

end AggarwalHuang

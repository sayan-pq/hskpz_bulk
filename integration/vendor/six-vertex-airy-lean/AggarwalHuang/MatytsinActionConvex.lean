import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import SixVertexJams.BrownianBridge

/-!
# Matytsin action, strict convexity, and the regularized Hilbert/Tricomi identity

This module develops the analytical core for the hydrodynamic variational
uniqueness of non-intersecting Brownian bridges (Milestone 3 Target 1):
1. The exact rational triple-kernel identity (zero singular integrals) showing
   `(1/2) ∬ D_{g_ε} dν² - (1/2) ∫ (g_ε')² dν = (ε⁴/2) ∭ dν³ / (A B C)`.
2. Elementary exact evaluation `∬ du dv / (((u-v)²+1)(v²+1)(u²+1)) = π²/3`.
3. Convergence `(ε⁴/2) ∭ ρ(x)ρ(y)ρ(z) / (A B C) → (π²/6) ∫ ρ³` as `ε → 0⁺`
   for bounded compactly supported densities `ρ`.
4. Definitions of the Benamou–Brenier / Matytsin action `matytsinAction` and
   strict convexity yielding uniqueness of minimizers among flows with fixed
   endpoints.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open SixVertexJams.Brownian
open scoped ENNReal Topology

noncomputable section

/-- The `ε`-regularized Cauchy/Hilbert kernel `K_ε(u) = u / (u² + ε²)`. -/
def regHilbertKernel (ε u : ℝ) : ℝ := u / (u ^ 2 + ε ^ 2)

/-- The divided-difference kernel of `regHilbertKernel ε`, continuously extended
to the diagonal `x = y`. -/
def regHilbertDivDiff (ε x y z : ℝ) : ℝ :=
  (ε ^ 2 - (x - z) * (y - z)) / (((x - z) ^ 2 + ε ^ 2) * ((y - z) ^ 2 + ε ^ 2))

theorem regHilbertDivDiff_eq_slope {ε : ℝ} (hε : 0 < ε) {x y z : ℝ} (hxy : x ≠ y) :
    (regHilbertKernel ε (x - z) - regHilbertKernel ε (y - z)) / (x - y) =
      regHilbertDivDiff ε x y z := by
  unfold regHilbertKernel regHilbertDivDiff
  have h1 : (x - z) ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have h2 : (y - z) ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have h3 : x - y ≠ 0 := sub_ne_zero.mpr hxy
  field_simp [h1, h2, h3]
  ring

theorem regHilbertDivDiff_diag (ε x z : ℝ) :
    regHilbertDivDiff ε x x z = (ε ^ 2 - (x - z) ^ 2) / ((x - z) ^ 2 + ε ^ 2) ^ 2 := by
  unfold regHilbertDivDiff
  ring

/-- Core polynomial identity behind the regularized Tricomi/Hilbert relation. -/
theorem tricomi_cyclic_poly_identity (ε a b c : ℝ) (hsum : a + b + c = 0) :
    (ε ^ 2 + 2 * a * b) * (c ^ 2 + ε ^ 2) +
    (ε ^ 2 + 2 * b * c) * (a ^ 2 + ε ^ 2) +
    (ε ^ 2 + 2 * c * a) * (b ^ 2 + ε ^ 2) = 3 * ε ^ 4 := by
  have hc : c = -(a + b) := by linarith only [hsum]
  subst hc
  ring

/-- Pointwise cyclic symmetrization of `D_{K_ε}(x, y; z) - K_ε(x - y) K_ε(x - z)`. -/
theorem regHilbert_cyclic_identity {ε : ℝ} (hε : 0 < ε) (x y z : ℝ) :
    (regHilbertDivDiff ε x y z - regHilbertKernel ε (x - y) * regHilbertKernel ε (x - z)) +
    (regHilbertDivDiff ε y z x - regHilbertKernel ε (y - z) * regHilbertKernel ε (y - x)) +
    (regHilbertDivDiff ε z x y - regHilbertKernel ε (z - x) * regHilbertKernel ε (z - y)) =
      3 * ε ^ 4 / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2)) := by
  let a := y - z
  let b := z - x
  let c := x - y
  have hsum : a + b + c = 0 := by dsimp only [a, b, c]; ring
  have hA : a ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have hB : b ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have hC : c ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have hPoly := tricomi_cyclic_poly_identity ε a b c hsum
  unfold regHilbertDivDiff regHilbertKernel
  have hxy : x - y = c := rfl
  have hyx : y - x = -c := by dsimp only [c]; ring
  have hyz : y - z = a := rfl
  have hzy : z - y = -a := by dsimp only [a]; ring
  have hzx : z - x = b := rfl
  have hxz : x - z = -b := by dsimp only [b]; ring
  rw [hxy, hyx, hyz, hzy, hzx, hxz]
  simp only [neg_sq]
  field_simp [hA, hB, hC]
  linarith only [hPoly]

set_option backward.isDefEq.respectTransparency false

/-- Partial-fraction identity for the inner Lorentzian convolution integral. -/
private theorem lorentzian_partial_fraction (u v : ℝ) (hv : v ≠ 0) :
    1 / (((u - v) ^ 2 + 1) * (u ^ 2 + 1)) =
      (1 / (v ^ 2 + 4)) *
        (1 / ((u - v) ^ 2 + 1) + 1 / (u ^ 2 + 1) +
          (1 / v) * (2 * u / (u ^ 2 + 1) - 2 * (u - v) / ((u - v) ^ 2 + 1))) := by
  have h1 : (u - v) ^ 2 + 1 ≠ 0 := by positivity
  have h2 : u ^ 2 + 1 ≠ 0 := by positivity
  have h3 : v ^ 2 + 4 ≠ 0 := by positivity
  field_simp [h1, h2, h3, hv]
  ring

private theorem integral_log_ratio_deriv_zero (v : ℝ) :
    (∫ u : ℝ, (2 * u / (u ^ 2 + 1) - 2 * (u - v) / ((u - v) ^ 2 + 1))) = 0 := by
  let F : ℝ → ℝ := fun u => Real.log ((u ^ 2 + 1) / ((u - v) ^ 2 + 1))
  let f : ℝ → ℝ := fun u => 2 * u / (u ^ 2 + 1) - 2 * (u - v) / ((u - v) ^ 2 + 1)
  have hDeriv (u : ℝ) : HasDerivAt F (f u) u := by
    have h1 : 0 < u ^ 2 + 1 := by positivity
    have h2 : 0 < (u - v) ^ 2 + 1 := by positivity
    have hEq : F = fun t => Real.log (t ^ 2 + 1) - Real.log ((t - v) ^ 2 + 1) := by
      funext t
      exact Real.log_div (by positivity) (by positivity)
    rw [hEq]
    have hd1 : HasDerivAt (fun t : ℝ => t ^ 2 + 1) (2 * u) u := by
      simpa using ((hasDerivAt_pow 2 u).add_const (1 : ℝ))
    have hd2 : HasDerivAt (fun t : ℝ => (t - v) ^ 2 + 1) (2 * (u - v)) u := by
      have hsub : HasDerivAt (fun t : ℝ => t - v) 1 u := (hasDerivAt_id u).sub_const v
      simpa using (((hasDerivAt_pow 2 (u - v)).comp u hsub).add_const (1 : ℝ))
    exact (hd1.log h1.ne').sub (hd2.log h2.ne')
  have hInt : Integrable f volume := by
    have hEq : ∀ u : ℝ, f u = 2 * v * (1 - u * (u - v)) / ((u ^ 2 + 1) * ((u - v) ^ 2 + 1)) := by
      intro u
      have h1 : u ^ 2 + 1 ≠ 0 := by positivity
      have h2 : (u - v) ^ 2 + 1 ≠ 0 := by positivity
      dsimp only [f]; field_simp [h1, h2]; ring
    have hCont : Continuous f := by
      dsimp only [f]
      refine Continuous.sub ?_ ?_
      · exact (show Continuous (fun u : ℝ => 2 * u) by fun_prop).div
          (show Continuous (fun u : ℝ => u ^ 2 + 1) by fun_prop) (fun u => by
            exact ne_of_gt (by positivity : 0 < u ^ 2 + 1))
      · exact (show Continuous (fun u : ℝ => 2 * (u-v)) by fun_prop).div
          (show Continuous (fun u : ℝ => (u-v) ^ 2 + 1) by fun_prop)
          (fun u => (show 0 < (u - v) ^ 2 + 1 by positivity).ne')
    have hDom : Integrable (fun u : ℝ => (|2 * v| * (2 + v ^ 2 + 2)) * (u ^ 2 + 1)⁻¹) volume :=
      integrable_inv_one_add_sq.congr (ae_of_all _ fun u => by dsimp only; ring_nf) |>.const_mul _
    refine hDom.mono' hCont.aestronglyMeasurable (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, hEq u, abs_div, abs_of_pos (by positivity : 0 < (u ^ 2 + 1) * ((u - v) ^ 2 + 1))]
    rw [div_eq_mul_inv, mul_inv]
    have hBound : |1 - u * (u - v)| ≤ (2 + v ^ 2 + 2) * ((u - v) ^ 2 + 1) := by
      have hTri : |1 - u * (u - v)| ≤ 1 + |u| * |u - v| := by
        calc
          |1 - u * (u - v)| = |1 + -(u * (u - v))| := by ring_nf
          _ ≤ |1| + |-(u * (u - v))| := abs_add_le _ _
          _ = 1 + |u| * |u - v| := by rw [abs_one, abs_neg, abs_mul]
      have hU : |u| ≤ |u - v| + |v| := by
        simpa only [sub_add_cancel] using abs_add_le (u - v) v
      have h1 : |u| * |u - v| ≤ (u - v) ^ 2 + |v| * |u - v| := by
        have h := mul_le_mul_of_nonneg_right hU (abs_nonneg (u - v))
        rw [add_mul, ← sq, sq_abs] at h
        exact h
      have h2 : |v| * |u - v| ≤ v ^ 2 / 2 + (u - v) ^ 2 / 2 := by
        have hsq := sq_nonneg (|v| - |u - v|)
        rw [sub_sq, sq_abs, sq_abs] at hsq
        linarith only [hsq]
      nlinarith only [hTri, h1, h2, sq_nonneg (u - v), sq_nonneg v]
    have hMul : |2 * v * (1 - u * (u - v))| ≤ |2 * v| * ((2 + v ^ 2 + 2) * ((u - v) ^ 2 + 1)) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hBound (abs_nonneg _)
    have hPos1 : 0 < (u ^ 2 + 1)⁻¹ := by positivity
    have hPos2 : 0 < ((u - v) ^ 2 + 1)⁻¹ := by positivity
    have hStep := mul_le_mul_of_nonneg_right hMul (mul_pos hPos1 hPos2).le
    refine hStep.trans_eq ?_
    have hNe : (u - v) ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hNe]
  have hRatioTendsto : ∀ l : Filter ℝ, l = atTop ∨ l = atBot →
      Tendsto (fun u : ℝ => (u ^ 2 + 1) / ((u - v) ^ 2 + 1)) l (𝓝 1) := by
    intro l hl
    have hInvZero : Tendsto (fun u : ℝ => u⁻¹) l (𝓝 0) := by
      rcases hl with rfl | rfl
      · exact tendsto_inv_atTop_zero
      · exact tendsto_inv_atBot_zero
    have hInvSqZero : Tendsto (fun u : ℝ => u⁻¹ ^ 2) l (𝓝 0) := by
      simpa using hInvZero.pow 2
    have hNum : Tendsto (fun u : ℝ => 1 + u⁻¹ ^ 2) l (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hInvSqZero
    have hDen : Tendsto (fun u : ℝ => (1 - v * u⁻¹) ^ 2 + u⁻¹ ^ 2) l (𝓝 ((1 - v * 0) ^ 2 + 0)) :=
      ((tendsto_const_nhds.sub (hInvZero.const_mul v)).pow 2).add hInvSqZero
    have hQuot := hNum.div hDen (by norm_num)
    simp only [add_zero, mul_zero, sub_zero, one_pow, div_one] at hQuot
    have hEvNe : ∀ᶠ u : ℝ in l, u ≠ 0 := by
      rcases hl with rfl | rfl
      · exact eventually_ne_atTop 0
      · exact eventually_ne_atBot 0
    refine hQuot.congr' (hEvNe.mono fun u hu => ?_)
    dsimp only [Pi.div_apply]
    have h1 : (u - v) ^ 2 + 1 ≠ 0 := by positivity
    have h2 : (1 - v * u⁻¹) ^ 2 + u⁻¹ ^ 2 ≠ 0 := by positivity
    field_simp [hu, h1, h2]
  have hTop : Tendsto F atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp (hRatioTendsto atTop (Or.inl rfl))
  have hBot : Tendsto F atBot (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp (hRatioTendsto atBot (Or.inr rfl))
  have hEval := integral_of_hasDerivAt_of_tendsto hDeriv hInt hBot hTop
  simpa only [sub_self] using hEval

/-- Inner Lorentzian convolution integral `∫ u, ((u-v)²+1)⁻¹ (u²+1)⁻¹ du = 2π / (v²+4)`. -/
theorem integral_lorentzian_conv (v : ℝ) :
    (∫ u : ℝ, 1 / (((u - v) ^ 2 + 1) * (u ^ 2 + 1))) = 2 * Real.pi / (v ^ 2 + 4) := by
  have hIntBase : Integrable (fun u : ℝ => 1 / (u ^ 2 + 1)) volume := by
    refine integrable_inv_one_add_sq.congr (ae_of_all _ fun u => ?_)
    change (1 + u ^ 2)⁻¹ = 1 / (u ^ 2 + 1)
    rw [one_div, add_comm]
  have hIntShift : Integrable (fun u : ℝ => 1 / ((u - v) ^ 2 + 1)) volume :=
    hIntBase.comp_sub_right v
  have hValBase : (∫ u : ℝ, 1 / (u ^ 2 + 1)) = Real.pi := by
    have h := integral_univ_inv_one_add_sq
    refine (integral_congr_ae (ae_of_all _ fun u => ?_)).trans h
    try rw [one_div]; ring_nf
  have hValShift : (∫ u : ℝ, 1 / ((u - v) ^ 2 + 1)) = Real.pi := by
    rw [integral_sub_right_eq_self (fun u : ℝ => 1 / (u ^ 2 + 1)) v, hValBase]
  by_cases hv : v = 0
  · subst hv
    -- Continuous in `v`: evaluate directly using `d/du (u / (u^2 + 1)) = (1 - u^2) / (u^2 + 1)^2`
    -- so `2 / (u^2 + 1)^2 = 1 / (u^2 + 1) + d/du (u / (u^2 + 1))`!
    let G : ℝ → ℝ := fun u => u / (u ^ 2 + 1)
    let g : ℝ → ℝ := fun u => (1 - u ^ 2) / (u ^ 2 + 1) ^ 2
    have hDeriv (u : ℝ) : HasDerivAt G (g u) u := by
      have hd1 : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
      have hd2 : HasDerivAt (fun t : ℝ => t ^ 2 + 1) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u).add_const (1 : ℝ)
      have hq := hd1.div hd2 (by positivity)
      convert hq using 1
      dsimp only [g]; ring
    have hIntG : Integrable g volume := by
      have hCont : Continuous g := by
        dsimp only [g]
        exact (show Continuous (fun u : ℝ => 1 - u ^ 2) by fun_prop).div
          (show Continuous (fun u : ℝ => (u ^ 2 + 1)^2) by fun_prop)
          (fun u => (show 0 < (u ^ 2 + 1) ^ 2 by positivity).ne')
      refine hIntBase.mono' hCont.aestronglyMeasurable (ae_of_all _ fun u => ?_)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (u ^ 2 + 1) ^ 2)]
      have h1 : |1 - u ^ 2| ≤ u ^ 2 + 1 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg u]
      have hPos : 0 < u ^ 2 + 1 := by positivity
      calc
        |1 - u ^ 2| / (u ^ 2 + 1) ^ 2 ≤ (u ^ 2 + 1) / (u ^ 2 + 1) ^ 2 :=
          div_le_div_of_nonneg_right h1 (by positivity)
        _ = 1 / (u ^ 2 + 1) := by field_simp [hPos.ne']
    have hLim (l : Filter ℝ) (hl : l = atTop ∨ l = atBot) : Tendsto G l (𝓝 0) := by
      have hInv : Tendsto (fun u : ℝ => u⁻¹) l (𝓝 0) := by
        rcases hl with rfl | rfl
        · exact tendsto_inv_atTop_zero
        · exact tendsto_inv_atBot_zero
      have hDen : Tendsto (fun u : ℝ => 1 + u⁻¹ ^ 2) l (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (by simpa using hInv.pow 2)
      have hQ := hInv.div hDen (by norm_num)
      simp only [add_zero, zero_div] at hQ
      have hEv : ∀ᶠ u : ℝ in l, u ≠ 0 := by
        rcases hl with rfl | rfl
        · exact eventually_ne_atTop 0
        · exact eventually_ne_atBot 0
      refine hQ.congr' (hEv.mono fun u hu => ?_)
      dsimp only [Pi.div_apply, G]
      have h1 : u ^ 2 + 1 ≠ 0 := by positivity
      have h2 : 1 + u⁻¹ ^ 2 ≠ 0 := by positivity
      field_simp [hu, h1, h2]
    have hIntZero : (∫ u : ℝ, g u) = 0 := by
      simpa only [sub_self] using
        integral_of_hasDerivAt_of_tendsto hDeriv hIntG (hLim atBot (Or.inr rfl)) (hLim atTop (Or.inl rfl))
    have hId (u : ℝ) : 1 / (((u - 0) ^ 2 + 1) * (u ^ 2 + 1)) = (1 / 2) * (1 / (u ^ 2 + 1) + g u) := by
      have h1 : u ^ 2 + 1 ≠ 0 := by positivity
      dsimp only [g]; field_simp [h1]; ring
    simp_rw [hId]
    rw [integral_const_mul, integral_add hIntBase hIntG, hValBase, hIntZero, add_zero]
    ring
  · have hEq : ∀ u : ℝ, 1 / (((u - v) ^ 2 + 1) * (u ^ 2 + 1)) =
        (1 / (v ^ 2 + 4)) * (1 / ((u - v) ^ 2 + 1) + 1 / (u ^ 2 + 1) +
          (1 / v) * (2 * u / (u ^ 2 + 1) - 2 * (u - v) / ((u - v) ^ 2 + 1))) :=
      fun u => lorentzian_partial_fraction u v hv
    simp_rw [hEq]
    have hIntLog : Integrable (fun u : ℝ => 2 * u / (u ^ 2 + 1) - 2 * (u - v) / ((u - v) ^ 2 + 1)) volume := by
      have hEqL : ∀ u : ℝ, 2 * u / (u ^ 2 + 1) - 2 * (u - v) / ((u - v) ^ 2 + 1) =
          v * ((v ^ 2 + 4) / (((u - v) ^ 2 + 1) * (u ^ 2 + 1)) - 1 / ((u - v) ^ 2 + 1) - 1 / (u ^ 2 + 1)) := by
        intro u
        have h1 : (u - v) ^ 2 + 1 ≠ 0 := by positivity
        have h2 : u ^ 2 + 1 ≠ 0 := by positivity
        field_simp [h1, h2]; ring
      have hProdCont : Continuous (fun u : ℝ => (v ^ 2 + 4) / (((u - v) ^ 2 + 1) * (u ^ 2 + 1))) :=
        continuous_const.div
          (show Continuous (fun u : ℝ => ((u-v)^2+1)*(u^2+1)) by fun_prop)
          (fun u => (show 0 < ((u - v) ^ 2 + 1) * (u ^ 2 + 1) by positivity).ne')
      have hProdInt : Integrable (fun u : ℝ => (v ^ 2 + 4) / (((u - v) ^ 2 + 1) * (u ^ 2 + 1))) volume := by
        refine (hIntBase.const_mul (v ^ 2 + 4)).mono' hProdCont.aestronglyMeasurable
          (ae_of_all _ fun u => ?_)
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
        have h1 : (1 : ℝ) ≤ (u - v) ^ 2 + 1 := by linarith only [sq_nonneg (u - v)]
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by nlinarith only [h1, sq_nonneg u])
      exact ((hProdInt.sub hIntShift).sub hIntBase).const_mul v |>.congr (ae_of_all _ fun u => (hEqL u).symm)
    have hSumInt : Integrable (fun u : ℝ => 1 / ((u - v) ^ 2 + 1) + 1 / (u ^ 2 + 1)) volume :=
      hIntShift.add hIntBase
    rw [integral_const_mul, integral_add hSumInt (hIntLog.const_mul _),
      integral_add hIntShift hIntBase, integral_const_mul,
      hValShift, hValBase, integral_log_ratio_deriv_zero v, mul_zero, add_zero]
    ring

/-- Exact evaluation of the 2D triple-Lorentzian integral `π² / 3`. -/
theorem integral_triple_lorentzian :
    (∫ v : ℝ, (∫ u : ℝ, 1 / (((u - v) ^ 2 + 1) * (v ^ 2 + 1) * (u ^ 2 + 1)))) = Real.pi ^ 2 / 3 := by
  have hInner (v : ℝ) :
      (∫ u : ℝ, 1 / (((u - v) ^ 2 + 1) * (v ^ 2 + 1) * (u ^ 2 + 1))) =
        2 * Real.pi / ((v ^ 2 + 4) * (v ^ 2 + 1)) := by
    have hPull : ∀ u : ℝ, 1 / (((u - v) ^ 2 + 1) * (v ^ 2 + 1) * (u ^ 2 + 1)) =
        (1 / (v ^ 2 + 1)) * (1 / (((u - v) ^ 2 + 1) * (u ^ 2 + 1))) := fun u => by
      have h1 : (u - v) ^ 2 + 1 ≠ 0 := by positivity
      have h2 : v ^ 2 + 1 ≠ 0 := by positivity
      have h3 : u ^ 2 + 1 ≠ 0 := by positivity
      field_simp [h1, h2, h3]
    simp_rw [hPull]
    rw [integral_const_mul, integral_lorentzian_conv v]
    have h2 : v ^ 2 + 1 ≠ 0 := by positivity
    have h4 : v ^ 2 + 4 ≠ 0 := by positivity
    field_simp [h2, h4]
  simp_rw [hInner]
  have hPF (v : ℝ) : 2 * Real.pi / ((v ^ 2 + 4) * (v ^ 2 + 1)) =
      (2 * Real.pi / 3) * (1 / (v ^ 2 + 1) - 1 / (v ^ 2 + 4)) := by
    have h1 : v ^ 2 + 4 ≠ 0 := by positivity
    have h2 : v ^ 2 + 1 ≠ 0 := by positivity
    field_simp [h1, h2]; ring
  simp_rw [hPF]
  have hInt1 : Integrable (fun v : ℝ => 1 / (v ^ 2 + 1)) volume :=
    integrable_inv_one_add_sq.congr (ae_of_all _ fun v => by dsimp only; rw [one_div]; ring_nf)
  have hVal1 : (∫ v : ℝ, 1 / (v ^ 2 + 1)) = Real.pi := by
    refine (integral_congr_ae (ae_of_all _ fun v => by rw [one_div]; ring_nf)).trans
      integral_univ_inv_one_add_sq
  have hInt4 : Integrable (fun v : ℝ => 1 / (v ^ 2 + 4)) volume := by
    have hScale := (hInt1.comp_div (show (2 : ℝ) ≠ 0 by norm_num)).const_mul (1 / 4 : ℝ)
    refine hScale.congr (ae_of_all _ fun v => ?_)
    have h1 : v ^ 2 + 4 ≠ 0 := by positivity
    field_simp [h1]; ring
  have hVal4 : (∫ v : ℝ, 1 / (v ^ 2 + 4)) = Real.pi / 2 := by
    have hEq (v : ℝ) : 1 / (v ^ 2 + 4) = (1 / 4) * (1 / ((v / 2) ^ 2 + 1)) := by
      have h1 : v ^ 2 + 4 ≠ 0 := by positivity
      field_simp [h1]; ring
    simp_rw [hEq]
    rw [integral_const_mul]
    have hCh := Measure.integral_comp_div (fun t : ℝ => 1 / (t ^ 2 + 1)) (2 : ℝ)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), smul_eq_mul, hVal1] at hCh
    rw [hCh]; ring
  rw [integral_const_mul, integral_sub hInt1 hInt4, hVal1, hVal4]
  ring

private def tripleLorentzKernel (u v : ℝ) : ℝ :=
  1 / (((u - v) ^ 2 + 1) * (v ^ 2 + 1) * (u ^ 2 + 1))

private theorem tripleLorentzKernel_nonneg (u v : ℝ) : 0 ≤ tripleLorentzKernel u v := by
  unfold tripleLorentzKernel; positivity

private theorem tripleLorentzKernel_continuous :
    Continuous (fun p : ℝ × ℝ => tripleLorentzKernel p.1 p.2) := by
  unfold tripleLorentzKernel
  exact continuous_const.div (show Continuous (fun p : ℝ × ℝ =>
    ((p.1-p.2)^2+1)*(p.2^2+1)*(p.1^2+1)) by fun_prop)
    (fun p => (show 0 < ((p.1 - p.2) ^ 2 + 1) * (p.2 ^ 2 + 1) * (p.1 ^ 2 + 1) by positivity).ne')

private theorem continuous_tripleLorentzKernel_slice (v : ℝ) :
    Continuous (fun u : ℝ => tripleLorentzKernel u v) := by
  change Continuous ((fun p : ℝ × ℝ => tripleLorentzKernel p.1 p.2) ∘ fun u => (u, v))
  exact tripleLorentzKernel_continuous.comp (continuous_id.prodMk continuous_const)

set_option maxHeartbeats 700000 in
private theorem tripleLorentzKernel_integrable_u (v : ℝ) :
    Integrable (fun u : ℝ => tripleLorentzKernel u v) volume := by
  have hInt1 : Integrable (fun u : ℝ => 1 / (u ^ 2 + 1)) volume :=
    integrable_inv_one_add_sq.congr (ae_of_all _ fun u => by dsimp only; rw [one_div]; ring_nf)
  have hCu : Continuous (fun u : ℝ => tripleLorentzKernel u v) :=
    continuous_tripleLorentzKernel_slice v
  refine hInt1.mono' hCu.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (tripleLorentzKernel_nonneg u v)]
  unfold tripleLorentzKernel
  have h1 : (1 : ℝ) ≤ ((u - v) ^ 2 + 1) * (v ^ 2 + 1) := by
    have ha : (1 : ℝ) ≤ (u - v) ^ 2 + 1 := by linarith only [sq_nonneg (u - v)]
    have hb : (1 : ℝ) ≤ v ^ 2 + 1 := by linarith only [sq_nonneg v]
    nlinarith only [ha, hb]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (by nlinarith only [h1, sq_nonneg u])

private theorem tripleLorentzKernel_integrable_v :
    Integrable (fun v : ℝ => ∫ u : ℝ, tripleLorentzKernel u v) volume := by
  have hEq (v : ℝ) : (∫ u : ℝ, tripleLorentzKernel u v) = 2 * Real.pi / ((v ^ 2 + 4) * (v ^ 2 + 1)) := by
    have hPull : ∀ u : ℝ, tripleLorentzKernel u v =
        (1 / (v ^ 2 + 1)) * (1 / (((u - v) ^ 2 + 1) * (u ^ 2 + 1))) := by
      intro u; unfold tripleLorentzKernel
      have h1 : (u - v) ^ 2 + 1 ≠ 0 := by positivity
      have h2 : v ^ 2 + 1 ≠ 0 := by positivity
      have h3 : u ^ 2 + 1 ≠ 0 := by positivity
      field_simp [h1, h2, h3]
    simp_rw [hPull]
    rw [integral_const_mul, integral_lorentzian_conv v]
    have h2 : v ^ 2 + 1 ≠ 0 := by positivity
    have h4 : v ^ 2 + 4 ≠ 0 := by positivity
    field_simp [h2, h4]
  simp_rw [hEq]
  have hInt1 : Integrable (fun v : ℝ => 1 / (v ^ 2 + 1)) volume :=
    integrable_inv_one_add_sq.congr (ae_of_all _ fun v => by dsimp only; rw [one_div]; ring_nf)
  have hCv : Continuous (fun v : ℝ => 2 * Real.pi / ((v ^ 2 + 4) * (v ^ 2 + 1))) :=
    continuous_const.div (show Continuous (fun v : ℝ => (v^2+4)*(v^2+1)) by fun_prop)
      (fun v => (show 0 < (v ^ 2 + 4) * (v ^ 2 + 1) by positivity).ne')
  refine (hInt1.const_mul (2 * Real.pi)).mono' hCv.aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), mul_one_div]
  have h1 : (1 : ℝ) ≤ v ^ 2 + 4 := by linarith only [sq_nonneg v]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [h1, sq_nonneg v])

private theorem triple_kernel_change_var (ρ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (ε ^ 4 / 2) * (∫ x : ℝ, ∫ y : ℝ, ∫ z : ℝ,
      ρ x * ρ y * ρ z /
        (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2))) =
    (1 / 2) * ∫ x : ℝ, ∫ v : ℝ, ∫ u : ℝ,
      ρ x * ρ (x + ε * v) * ρ (x + ε * u) * tripleLorentzKernel u v := by
  have hInner1 (x y : ℝ) :
      (∫ z : ℝ, ρ x * ρ y * ρ z /
        (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2))) =
      ε * ∫ u : ℝ, ρ x * ρ y * ρ (x + ε * u) /
        (((y - (x + ε * u)) ^ 2 + ε ^ 2) * ((ε * u) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2)) := by
    have h1 := integral_add_left_eq_self (μ := volume) (fun t : ℝ =>
      ρ x * ρ y * ρ t / (((y - t) ^ 2 + ε ^ 2) * ((t - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2))) x
    rw [← h1]
    have h2 := Measure.integral_comp_mul_left (fun t : ℝ =>
      ρ x * ρ y * ρ (x + t) / (((y - (x + t)) ^ 2 + ε ^ 2) * (((x + t) - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2))) ε
    rw [abs_of_pos (inv_pos.mpr hε), smul_eq_mul] at h2
    have h3 := congrArg (fun r => ε * r) h2
    try dsimp only at h3
    rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at h3
    rw [← h3]
    congr 1; apply integral_congr_ae; filter_upwards with u
    rw [add_sub_cancel_left]
  have hInner2 (x : ℝ) :
      (∫ y : ℝ, ∫ z : ℝ, ρ x * ρ y * ρ z /
        (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2))) =
      ε ^ 2 * ∫ v : ℝ, ∫ u : ℝ, ρ x * ρ (x + ε * v) * ρ (x + ε * u) /
        (((ε * v - ε * u) ^ 2 + ε ^ 2) * ((ε * u) ^ 2 + ε ^ 2) * ((ε * v) ^ 2 + ε ^ 2)) := by
    simp_rw [hInner1, integral_const_mul]
    have h1 := integral_add_left_eq_self (μ := volume) (fun y : ℝ => ∫ u : ℝ,
      ρ x * ρ y * ρ (x + ε * u) /
        (((y - (x + ε * u)) ^ 2 + ε ^ 2) * ((ε * u) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2))) x
    rw [← h1]
    have h2 := Measure.integral_comp_mul_left (fun t : ℝ => ∫ u : ℝ,
      ρ x * ρ (x + t) * ρ (x + ε * u) /
        ((((x + t) - (x + ε * u)) ^ 2 + ε ^ 2) * ((ε * u) ^ 2 + ε ^ 2) * ((x - (x + t)) ^ 2 + ε ^ 2))) ε
    rw [abs_of_pos (inv_pos.mpr hε), smul_eq_mul] at h2
    have h3 := congrArg (fun r => ε * r) h2
    try dsimp only at h3
    rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at h3
    rw [← h3, ← mul_assoc, ← sq]
    congr 1; apply integral_congr_ae; filter_upwards with v
    apply integral_congr_ae; filter_upwards with u
    have ha : x + ε * v - (x + ε * u) = ε * v - ε * u := by ring
    have hb : (x - (x + ε * v)) ^ 2 = (ε * v) ^ 2 := by ring
    rw [ha, hb]
  simp_rw [hInner2, integral_const_mul]
  rw [← mul_assoc]
  have hPull : (ε ^ 4 / 2) * ε ^ 2 = (1 / 2) * ε ^ 6 := by ring
  rw [hPull, mul_assoc, ← integral_const_mul]
  congr 1
  apply integral_congr_ae; filter_upwards with x
  rw [← integral_const_mul]
  apply integral_congr_ae; filter_upwards with v
  rw [← integral_const_mul]
  apply integral_congr_ae; filter_upwards with u
  unfold tripleLorentzKernel
  have h1 : (u - v) ^ 2 + 1 ≠ 0 := by positivity
  have h2 : v ^ 2 + 1 ≠ 0 := by positivity
  have h3 : u ^ 2 + 1 ≠ 0 := by positivity
  have h4 : (ε * v - ε * u) ^ 2 + ε ^ 2 = ε ^ 2 * ((u - v) ^ 2 + 1) := by ring
  have h5 : (ε * u) ^ 2 + ε ^ 2 = ε ^ 2 * (u ^ 2 + 1) := by ring
  have h6 : (ε * v) ^ 2 + ε ^ 2 = ε ^ 2 * (v ^ 2 + 1) := by ring
  rw [h4, h5, h6]
  field_simp [hε.ne', h1, h2, h3]

private def tripleKernelSlice (ρ : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  ∫ v : ℝ, ∫ u : ℝ, ρ x * ρ (x + ε * v) * ρ (x + ε * u) * tripleLorentzKernel u v

set_option maxHeartbeats 700000 in
private theorem tripleKernelSlice_inner_bound {ρ : ℝ → ℝ} {M : ℝ}
    (hCont : Continuous ρ) (hM : ∀ x, ‖ρ x‖ ≤ M) (hM0 : 0 ≤ M) (ε x v : ℝ) :
    ‖∫ u : ℝ, ρ x * ρ (x + ε * v) * ρ (x + ε * u) * tripleLorentzKernel u v‖ ≤
      M ^ 3 * ∫ u : ℝ, tripleLorentzKernel u v := by
  have hProdBound (u : ℝ) :
      ‖ρ x * ρ (x + ε * v) * ρ (x + ε * u) * tripleLorentzKernel u v‖ ≤ M ^ 3 * tripleLorentzKernel u v := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (tripleLorentzKernel_nonneg u v)]
    have h1 : |ρ x| ≤ M := by simpa only [Real.norm_eq_abs] using hM x
    have h2 : |ρ (x + ε * v)| ≤ M := by simpa only [Real.norm_eq_abs] using hM (x + ε * v)
    have h3 : |ρ (x + ε * u)| ≤ M := by simpa only [Real.norm_eq_abs] using hM (x + ε * u)
    have hP1 := mul_le_mul h1 h2 (abs_nonneg _) hM0
    have hP2 : |ρ x| * |ρ (x + ε * v)| * |ρ (x + ε * u)| ≤ M ^ 3 :=
      (mul_le_mul hP1 h3 (abs_nonneg _) (mul_nonneg hM0 hM0)).trans_eq (by ring)
    exact mul_le_mul_of_nonneg_right hP2 (tripleLorentzKernel_nonneg u v)
  have hContU : Continuous (fun u : ℝ => ρ x * ρ (x + ε * v) * ρ (x + ε * u) * tripleLorentzKernel u v) :=
    (continuous_const.mul (hCont.comp (continuous_const.add (continuous_const.mul continuous_id)))).mul
      (continuous_tripleLorentzKernel_slice v)
  rw [← integral_const_mul]
  have hInt : Integrable (fun u : ℝ => ρ x * ρ (x + ε * v) * ρ (x + ε * u) * tripleLorentzKernel u v) volume :=
    ((tripleLorentzKernel_integrable_u v).const_mul (M ^ 3)).mono'
      hContU.aestronglyMeasurable (ae_of_all _ hProdBound)
  exact (norm_integral_le_integral_norm _).trans (integral_mono hInt.norm
    ((tripleLorentzKernel_integrable_u v).const_mul (M ^ 3)) hProdBound)

private theorem continuous_tripleKernelIntegrand {ρ : ℝ → ℝ} (hCont : Continuous ρ)
    (ε x : ℝ) :
    Continuous (fun p : ℝ × ℝ =>
      ρ x * ρ (x + ε * p.1) * ρ (x + ε * p.2) * tripleLorentzKernel p.2 p.1) := by
  have hv : Continuous (fun p : ℝ × ℝ => x + ε * p.1) := by fun_prop
  have hu : Continuous (fun p : ℝ × ℝ => x + ε * p.2) := by fun_prop
  have hSwap : Continuous (fun p : ℝ × ℝ => (p.2, p.1)) :=
    continuous_snd.prodMk continuous_fst
  have hK : Continuous (fun p : ℝ × ℝ => tripleLorentzKernel p.2 p.1) := by
    have h : Continuous (Function.uncurry tripleLorentzKernel ∘
        (fun p : ℝ × ℝ => (p.2, p.1))) :=
      tripleLorentzKernel_continuous.comp hSwap
    exact h
  exact ((continuous_const.mul (hCont.comp hv)).mul (hCont.comp hu)).mul hK

set_option maxHeartbeats 1000000 in
private theorem tripleKernelSlice_tendsto {ρ : ℝ → ℝ} {M : ℝ}
    (hCont : Continuous ρ) (hM : ∀ x, ‖ρ x‖ ≤ M) (hM0 : 0 ≤ M) (x : ℝ) :
    Tendsto (fun ε : ℝ => tripleKernelSlice ρ ε x) (𝓝[>] 0) (𝓝 ((Real.pi ^ 2 / 3) * (ρ x) ^ 3)) := by
  have hPtV (v : ℝ) : Tendsto (fun ε : ℝ => ∫ u : ℝ, ρ x * ρ (x + ε * v) * ρ (x + ε * u) * tripleLorentzKernel u v)
      (𝓝[>] 0) (𝓝 ((ρ x) ^ 3 * ∫ u : ℝ, tripleLorentzKernel u v)) := by
    rw [← integral_const_mul]
    refine tendsto_integral_filter_of_dominated_convergence (fun u => M ^ 3 * tripleLorentzKernel u v) ?_ ?_
      ((tripleLorentzKernel_integrable_u v).const_mul (M ^ 3)) ?_
    · refine Eventually.of_forall fun ε => ?_
      exact ((continuous_const.mul (hCont.comp (continuous_const.add (continuous_const.mul continuous_id)))).mul
        (continuous_tripleLorentzKernel_slice v)).aestronglyMeasurable
    · refine Eventually.of_forall fun ε => ae_of_all _ fun u => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (tripleLorentzKernel_nonneg u v)]
      have h1 : |ρ x| ≤ M := by simpa only [Real.norm_eq_abs] using hM x
      have h2 : |ρ (x + ε * v)| ≤ M := by simpa only [Real.norm_eq_abs] using hM (x + ε * v)
      have h3 : |ρ (x + ε * u)| ≤ M := by simpa only [Real.norm_eq_abs] using hM (x + ε * u)
      have hP1 := mul_le_mul h1 h2 (abs_nonneg _) hM0
      have hP2 : |ρ x| * |ρ (x + ε * v)| * |ρ (x + ε * u)| ≤ M ^ 3 :=
        (mul_le_mul hP1 h3 (abs_nonneg _) (mul_nonneg hM0 hM0)).trans_eq (by ring)
      exact mul_le_mul_of_nonneg_right hP2 (tripleLorentzKernel_nonneg u v)
    · refine ae_of_all _ fun u => ?_
      have hLimV : Tendsto (fun ε : ℝ => ρ (x + ε * v)) (𝓝[>] 0) (𝓝 (ρ x)) := by
        have h0 : Tendsto (fun ε : ℝ => x + ε * v) (𝓝[>] 0) (𝓝 (x + 0 * v)) :=
          tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const v))
        rw [zero_mul, add_zero] at h0
        exact (hCont.tendsto x).comp h0
      have hLimU : Tendsto (fun ε : ℝ => ρ (x + ε * u)) (𝓝[>] 0) (𝓝 (ρ x)) := by
        have h0 : Tendsto (fun ε : ℝ => x + ε * u) (𝓝[>] 0) (𝓝 (x + 0 * u)) :=
          tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const u))
        rw [zero_mul, add_zero] at h0
        exact (hCont.tendsto x).comp h0
      have hProd := (((tendsto_const_nhds (x := ρ x)).mul hLimV).mul hLimU).mul_const (tripleLorentzKernel u v)
      simpa only [show ρ x * ρ x * ρ x = (ρ x) ^ 3 by ring] using hProd
  have hLimV : Tendsto (fun ε : ℝ => tripleKernelSlice ρ ε x) (𝓝[>] 0)
      (𝓝 (∫ v : ℝ, (ρ x) ^ 3 * ∫ u : ℝ, tripleLorentzKernel u v)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun v => M ^ 3 * ∫ u : ℝ, tripleLorentzKernel u v) ?_ ?_
      (tripleLorentzKernel_integrable_v.const_mul (M ^ 3)) (ae_of_all _ hPtV)
    · refine Eventually.of_forall fun ε => ?_
      have hC := continuous_tripleKernelIntegrand hCont ε x
      exact hC.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · exact Eventually.of_forall fun ε => ae_of_all _ fun v => tripleKernelSlice_inner_bound hCont hM hM0 ε x v
  rw [integral_const_mul, show (∫ v : ℝ, ∫ u : ℝ, tripleLorentzKernel u v) = Real.pi ^ 2 / 3 from
    integral_triple_lorentzian, mul_comm] at hLimV
  exact hLimV

private theorem tripleKernelSlice_aestronglyMeasurable {ρ : ℝ → ℝ} (hCont : Continuous ρ) (ε : ℝ) :
    AEStronglyMeasurable (fun x : ℝ => tripleKernelSlice ρ ε x) volume := by
  have hx : Continuous (fun p : (ℝ × ℝ) × ℝ => p.1.1) := by fun_prop
  have hv : Continuous (fun p : (ℝ × ℝ) × ℝ => p.1.1 + ε * p.1.2) := by fun_prop
  have hu : Continuous (fun p : (ℝ × ℝ) × ℝ => p.1.1 + ε * p.2) := by fun_prop
  have hPair : Continuous (fun p : (ℝ × ℝ) × ℝ => (p.2, p.1.2)) := by fun_prop
  have hK : Continuous (fun p : (ℝ × ℝ) × ℝ => tripleLorentzKernel p.2 p.1.2) := by
    change Continuous ((fun p : ℝ × ℝ => tripleLorentzKernel p.1 p.2) ∘
      fun p : (ℝ × ℝ) × ℝ => (p.2, p.1.2))
    exact tripleLorentzKernel_continuous.comp hPair
  have hC : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      ρ p.1.1 * ρ (p.1.1 + ε * p.1.2) * ρ (p.1.1 + ε * p.2) * tripleLorentzKernel p.2 p.1.2) :=
    (((hCont.comp hx).mul (hCont.comp hv)).mul (hCont.comp hu)).mul hK
  exact hC.stronglyMeasurable.integral_prod_right'.integral_prod_right'.aestronglyMeasurable

set_option maxHeartbeats 1100000 in
/-- The regularized Hilbert-transform triple-kernel integral converges to
`(π² / 6) ∫ ρ³` for any bounded compactly-supported continuous density `ρ`. -/
theorem tendsto_triple_kernel_cube_of_continuous {ρ : ℝ → ℝ}
    (hCont : Continuous ρ) (hComp : HasCompactSupport ρ) :
    Tendsto (fun ε : ℝ =>
      (ε ^ 4 / 2) * ∫ x : ℝ, ∫ y : ℝ, ∫ z : ℝ,
        ρ x * ρ y * ρ z /
          (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2)))
      (𝓝[>] 0) (𝓝 ((Real.pi ^ 2 / 6) * ∫ x : ℝ, (ρ x) ^ 3)) := by
  obtain ⟨M, hM⟩ := hComp.exists_bound_of_continuous hCont
  have hM0 : 0 ≤ M := (norm_nonneg (ρ 0)).trans (hM 0)
  have hR_exists : ∃ R > (0 : ℝ), ∀ x, |x| > R → ρ x = 0 := by
    obtain ⟨R, hR⟩ := (hComp.isCompact.isBounded.subset_closedBall (0 : ℝ))
    refine ⟨max R 1, by positivity, fun x hx => ?_⟩
    by_contra hne
    have hMem : x ∈ tsupport ρ := subset_tsupport ρ hne
    have hBall := hR hMem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hBall
    have h1 : R ≤ max R 1 := le_max_left _ _
    linarith only [hx, hBall, h1]
  obtain ⟨R, hRpos, hSupp⟩ := hR_exists
  have hDomX : Integrable (fun x : ℝ => (Icc (-R) R).indicator (fun _ => M ^ 3 * (Real.pi ^ 2 / 3)) x) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hOut : Tendsto (fun ε : ℝ => (1 / 2) * ∫ x : ℝ, tripleKernelSlice ρ ε x) (𝓝[>] 0)
      (𝓝 ((1 / 2) * ∫ x : ℝ, (Real.pi ^ 2 / 3) * (ρ x) ^ 3)) := by
    refine Tendsto.const_mul (1 / 2) ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ => (Icc (-R) R).indicator (fun _ => M ^ 3 * (Real.pi ^ 2 / 3)) x)
      (Eventually.of_forall fun ε => tripleKernelSlice_aestronglyMeasurable hCont ε)
      ?_ hDomX (ae_of_all _ fun x => tripleKernelSlice_tendsto hCont hM hM0 x)
    refine Eventually.of_forall fun ε => ae_of_all _ fun x => ?_
    try dsimp only
    by_cases hx : x ∈ Icc (-R) R
    · rw [indicator_of_mem hx]
      have hC := continuous_tripleKernelIntegrand hCont ε x
      have hIntV : Integrable (fun v : ℝ => ∫ u : ℝ, ρ x * ρ (x + ε * v) * ρ (x + ε * u) * tripleLorentzKernel u v) volume :=
        (tripleLorentzKernel_integrable_v.const_mul (M ^ 3)).mono'
          hC.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
          (ae_of_all _ fun v => tripleKernelSlice_inner_bound hCont hM hM0 ε x v)
      have h1 : ‖tripleKernelSlice ρ ε x‖ ≤ ∫ v : ℝ, M ^ 3 * ∫ u : ℝ, tripleLorentzKernel u v :=
        (norm_integral_le_integral_norm _).trans
          (integral_mono hIntV.norm (tripleLorentzKernel_integrable_v.const_mul (M ^ 3))
            fun v => tripleKernelSlice_inner_bound hCont hM hM0 ε x v)
      rwa [integral_const_mul, show (∫ v : ℝ, ∫ u : ℝ, tripleLorentzKernel u v) = Real.pi ^ 2 / 3 from
        integral_triple_lorentzian] at h1
    · rw [indicator_of_notMem hx]
      have hOutR : |x| > R := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with hL | hU
        · exact lt_abs.mpr (Or.inr (by linarith only [hL]))
        · exact lt_abs.mpr (Or.inl hU)
      have hZero : ρ x = 0 := hSupp x hOutR
      simp [tripleKernelSlice, hZero]
  have hLimitEq : (1 / 2) * (∫ x : ℝ, (Real.pi ^ 2 / 3) * (ρ x) ^ 3) =
      (Real.pi ^ 2 / 6) * ∫ x : ℝ, (ρ x) ^ 3 := by
    rw [integral_const_mul]; ring
  rw [hLimitEq] at hOut
  refine hOut.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (triple_kernel_change_var ρ hε).symm

/-- Strict convexity of the cubic entropy `ρ ↦ ∫₀¹ ∫ ρ(t, x)³ dx dt`:
if two nonnegative integrable profiles `ρ₁, ρ₂` have equal cubic integrals
and their midpoint `(ρ₁ + ρ₂)/2` attains the same value, then `ρ₁ = ρ₂` a.e. -/
theorem ae_eq_of_midpoint_cube_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω)
    (hf3 : Integrable (fun ω => (f ω) ^ 3) μ) (hg3 : Integrable (fun ω => (g ω) ^ 3) μ)
    (hMid : Integrable (fun ω => ((f ω + g ω) / 2) ^ 3) μ)
    (hLe : (1 / 2 : ℝ) * (∫ ω, (f ω) ^ 3 ∂μ) + (1 / 2 : ℝ) * (∫ ω, (g ω) ^ 3 ∂μ) ≤
      ∫ ω, ((f ω + g ω) / 2) ^ 3 ∂μ) :
    f =ᵐ[μ] g := by
  let gap (ω : Ω) : ℝ := (1 / 2 : ℝ) * (f ω) ^ 3 + (1 / 2 : ℝ) * (g ω) ^ 3 - ((f ω + g ω) / 2) ^ 3
  have hGapEq (ω : Ω) : gap ω = (3 / 8 : ℝ) * (f ω + g ω) * (f ω - g ω) ^ 2 := by
    dsimp only [gap]; ring
  have hGapNN (ω : Ω) : 0 ≤ gap ω := by
    rw [hGapEq]; exact mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (hf0 ω) (hg0 ω))) (sq_nonneg _)
  have hSumInt : Integrable (fun ω => (1 / 2 : ℝ) * (f ω) ^ 3 + (1 / 2 : ℝ) * (g ω) ^ 3) μ :=
    (hf3.const_mul (1 / 2)).add (hg3.const_mul (1 / 2))
  have hGapInt : Integrable gap μ := hSumInt.sub hMid
  have hIntNonpos : (∫ ω, gap ω ∂μ) ≤ 0 := by
    dsimp only [gap]
    rw [integral_sub hSumInt hMid,
      integral_add (hf3.const_mul (1 / 2)) (hg3.const_mul (1 / 2)),
      integral_const_mul, integral_const_mul]
    linarith only [hLe]
  have hIntZero : (∫ ω, gap ω ∂μ) = 0 :=
    le_antisymm hIntNonpos (integral_nonneg hGapNN)
  have hAE0 : gap =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg hGapNN hGapInt).mp hIntZero
  filter_upwards [hAE0] with ω hω
  change gap ω = 0 at hω
  rw [hGapEq] at hω
  rcases mul_eq_zero.mp hω with hLeft | hDiff
  · rcases mul_eq_zero.mp hLeft with hConst | hSum
    · norm_num at hConst
    · linarith only [hf0 ω, hg0 ω, hSum]
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hDiff)

end

end AggarwalHuang

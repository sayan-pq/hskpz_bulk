module

public import HalfSpaceKPZ.Polymer.ACQGammaContourBounds
public import HalfSpaceKPZ.Polymer.VerticalContourShift
import HalfSpaceKPZ.Polymer.ACQSquareMomentBounds
import HalfSpaceKPZ.Polymer.ComplexSineStripBound
import Mathlib.Analysis.Calculus.DSlope

/-! # The simple sine residue in a translated Mellin strip -/

public section

open Complex Filter MeasureTheory Set
open scoped Topology Interval

namespace HalfSpaceKPZ.Polymer

private theorem sinh_abs_im_le_norm_sin (z : ℂ) : Real.sinh |z.im| ≤ ‖Complex.sin z‖ := by
  unfold Complex.sin
  rw [norm_div,norm_mul,Complex.norm_I,mul_one,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num,
    Real.sinh_eq,div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)]
  by_cases h : 0 ≤ z.im
  · have hE := (le_abs_self
      (‖Complex.exp (-z*I)‖-‖Complex.exp (z*I)‖)).trans
      (abs_norm_sub_norm_le (Complex.exp (-z*I)) (Complex.exp (z*I)))
    simpa [Complex.norm_exp,Complex.mul_re,abs_of_nonneg h] using hE
  · have hE := (le_abs_self
      (‖Complex.exp (z*I)‖-‖Complex.exp (-z*I)‖)).trans
      (abs_norm_sub_norm_le (Complex.exp (z*I)) (Complex.exp (-z*I)))
    simpa [Complex.norm_exp,Complex.mul_re,abs_of_neg (lt_of_not_ge h),norm_sub_rev] using hE

/-- The inverse sine decays uniformly off a horizontal band around its
real axis, with no bound on the real part of its argument. -/
theorem exists_norm_inv_sin_pi_mul_le_of_im (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, a ≤ |z.im| →
      ‖(Complex.sin ((Real.pi:ℂ)*z))⁻¹‖ ≤ C*Real.exp (-Real.pi*|z.im|) := by
  let b := Real.sinh (Real.pi*a)
  have hb : 0 < b := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ha)
  refine ⟨2+b⁻¹,by positivity,fun z hz ↦ ?_⟩
  let w := (Real.pi:ℂ)*z
  have hi : |w.im| = Real.pi*|z.im| := by
    simp [w,Complex.mul_im,abs_mul,abs_of_pos Real.pi_pos]
  have hS := sinh_abs_im_le_norm_sin w
  have h₁ : b ≤ ‖Complex.sin w‖ :=
    (Real.sinh_le_sinh.mpr (by rw [hi]; gcongr)).trans hS
  have h₂ : Real.exp |w.im| ≤ 2*Real.sinh |w.im|+1 := by
    rw [Real.sinh_eq]
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg w.im))]
  have h₃ : 1 ≤ ‖Complex.sin w‖*b⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hb).mpr (by simpa using h₁)
  have h₄ : Real.exp |w.im| ≤ (2+b⁻¹)*‖Complex.sin w‖ := by
    nlinarith only [hS,h₂,h₃]
  rw [norm_inv,show -Real.pi*|z.im| = -(Real.pi*|z.im|) by ring]
  change ‖Complex.sin w‖⁻¹ ≤ (2+b⁻¹)*Real.exp (-(Real.pi*|z.im|))
  rw [← hi,Real.exp_neg,← div_eq_mul_inv,← one_div]
  exact (div_le_div_iff₀ (hb.trans_le h₁) (Real.exp_pos _)).mpr (by simpa using h₄)


private abbrev sineCellPoint (x y : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*I

private theorem sineCellPoint_re (x y : ℝ) : (sineCellPoint x y).re = x := by
  simp [sineCellPoint,Complex.add_re,Complex.mul_re]

private theorem sineCellPoint_im (x y : ℝ) : (sineCellPoint x y).im = y := by
  simp [sineCellPoint,Complex.add_im,Complex.mul_im]

/-- A shift in real part from a quarter to three quarters crosses exactly
the simple sine pole. The analytic amplitude is evaluated at the pole. -/
theorem verticalIntegral_sub_sineCell (A : ℂ → ℂ) {w : ℂ} (hw : w.re = 1/2)
    (hA : ∀ z, z.re ∈ Icc (1/4:ℝ) (3/4) → AnalyticAt ℂ A z)
    {C : ℝ}
    (hBound : ∀ z, z.re ∈ Icc (1/4:ℝ) (3/4) → ‖A z‖ ≤ C) :
    let F := fun z : ℂ ↦ (Real.pi:ℂ)/Complex.sin ((Real.pi:ℂ)*(z-w))*A z
    (∫ y : ℝ, F (((3/4:ℝ):ℂ)+(y:ℂ)*I)) - (∫ y : ℝ, F (((1/4:ℝ):ℂ)+(y:ℂ)*I)) =
      (2*(Real.pi:ℂ))*A w := by
  intro F
  let c : ℂ := ((1/2:ℝ):ℂ)
  let L (z : ℂ) := z+(w.im:ℂ)*I
  let S (z : ℂ) := Complex.sin ((Real.pi:ℂ)*(z-c))
  let B (z : ℂ) := A (L z)
  let D := dslope S c
  let Q (z : ℂ) := (Real.pi:ℂ)*B z/D z
  let f (z : ℂ) := (Real.pi:ℂ)/S z*B z
  let g := dslope Q c
  have hcRe : c.re = 1/2 := by simp [c]
  have hcIm : c.im = 0 := by simp [c]
  have hLc : L c = w := by
    apply Complex.ext
    · simp [L,Complex.add_re,Complex.mul_re,hcRe,hw]
    · simp [L,Complex.add_im,Complex.mul_im,hcIm]
  have hLRe (z : ℂ) : (L z).re = z.re := by simp [L,Complex.add_re,Complex.mul_re]
  have hB (z : ℂ) (hz : z.re ∈ Icc (1/4:ℝ) (3/4)) : AnalyticAt ℂ B z :=
    (hA (L z) (by rwa [hLRe])).comp (f := L) (by unfold L; fun_prop)
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hS₀ : S c = 0 := by simp [S]
  have hD₀ : D c = (Real.pi:ℂ) := by
    unfold D
    rw [dslope_same]
    apply HasDerivAt.deriv
    have h := (Complex.hasDerivAt_sin ((Real.pi:ℂ)*(c-c))).comp c
      (((hasDerivAt_id c).sub_const c).const_mul (Real.pi:ℂ))
    simpa [S,Function.comp_def] using h
  have hS (z : ℂ) (hz : z.re ∈ Icc (1/4:ℝ) (3/4)) (hn : z ≠ c) : S z ≠ 0 := by
    apply complex_sin_pi_mul_ne_zero_of_strip
    · rw [Complex.sub_re,hcRe]
      linarith [hz.1]
    · rw [Complex.sub_re,hcRe]
      linarith [hz.2]
    · exact sub_ne_zero.mpr hn
  have hD (z : ℂ) (hz : z.re ∈ Icc (1/4:ℝ) (3/4)) : D z ≠ 0 := by
    by_cases e : z = c
    · rwa [e,hD₀]
    · rw [show D z = dslope S c z from rfl,dslope_of_ne _ e,slope_fun_def_field,hS₀]
      simp only [sub_zero]
      exact div_ne_zero (hS z hz e) (sub_ne_zero.mpr e)
  have hQc : Q c = A w := by
    unfold Q B
    rw [hD₀,hLc,mul_comm, mul_div_cancel_right₀ _ hπ]
  have hG (z : ℂ) (hz : z ≠ c) : g z = f z-A w*(z-c)⁻¹ := by
    have hDz := dslope_of_ne S hz
    have he : D z = S z/(z-c) := by
      rw [show D z = dslope S c z from rfl,hDz,slope_fun_def_field,hS₀]
      simp only [sub_zero]
    unfold g
    rw [dslope_of_ne _ hz,slope_fun_def_field,hQc]
    change ((Real.pi:ℂ)*B z/D z-A w)/(z-c) =
      (Real.pi:ℂ)/S z*B z-A w*(z-c)⁻¹
    rw [he]
    simp only [div_eq_mul_inv,mul_inv,inv_inv,sub_mul]
    have hk := sub_ne_zero.mpr hz
    generalize (z-c) = k at *
    field_simp [hk]
  have hV (x y : ℝ) : (sineCellPoint x y - c).im = y := by
    rw [Complex.sub_im,sineCellPoint_im,hcIm,sub_zero]
  have hVRe (x y : ℝ) : (sineCellPoint x y - c).re = x-1/2 := by
    rw [Complex.sub_re,sineCellPoint_re,hcRe]
  have hf (x y : ℝ) (hx : x ∈ Icc (1/4:ℝ) (3/4)) (hn : sineCellPoint x y ≠ c) :
      ContinuousAt f (sineCellPoint x y) := by
    have hx' : (sineCellPoint x y).re ∈ Icc (1/4:ℝ) (3/4) := by rwa [sineCellPoint_re]
    unfold f
    exact (continuousAt_const.div (by unfold S; fun_prop) (hS _ hx' hn)).mul (hB _ hx').continuousAt
  have hBnd (x y : ℝ) (hx : x ∈ Icc (1/4:ℝ) (3/4)) (K : ℝ)
      (hSin : ‖(S (sineCellPoint x y))⁻¹‖ ≤ K) :
      ‖f (sineCellPoint x y)‖ ≤ Real.pi*K*C := by
    have hb := hBound (L (sineCellPoint x y)) (by rwa [hLRe,sineCellPoint_re])
    unfold f
    rw [norm_mul,norm_div,Complex.norm_of_nonneg Real.pi_pos.le,div_eq_mul_inv,← norm_inv]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hSin Real.pi_pos.le) hb (norm_nonneg _) (mul_nonneg Real.pi_pos.le ((norm_nonneg _).trans hSin))
  have ha {x : ℝ} (hx : x = 1/4 ∨ x = 3/4) :
      Integrable (fun y : ℝ ↦ f (sineCellPoint x y)) := by
    have hxr : x ∈ Icc (1/4:ℝ) (3/4) := by rcases hx with rfl | rfl <;> norm_num
    obtain ⟨K,hK,hKB⟩ : ∃ K : ℝ, 0 < K ∧ ∀ y : ℝ,
        ‖(S (sineCellPoint x y))⁻¹‖ ≤ K*Real.exp (-Real.pi*|y|) := by
      obtain ⟨K,hK,hKB⟩ := exists_norm_inv_sin_pi_mul_bound_Icc (a := -(1/4)) (b := -(1/4))
        (by norm_num) le_rfl (by norm_num)
      refine ⟨K,hK,fun y ↦ ?_⟩
      rcases hx with rfl | rfl
      · exact (hKB (sineCellPoint (1/4) y-c) (by rw [hVRe]; norm_num)).trans_eq (by rw [hV])
      · have hn := hKB (-(sineCellPoint (3/4) y-c)) (by rw [Complex.neg_re,hVRe]; norm_num)
        rw [mul_neg,Complex.sin_neg,inv_neg,norm_neg,Complex.neg_im,hV,abs_neg] at hn
        exact hn
    have hct : Continuous (fun y : ℝ ↦ f (sineCellPoint x y)) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      refine (hf x y hxr (fun e ↦ ?_)).comp' (f := sineCellPoint x) (by unfold sineCellPoint; fun_prop)
      have he := congrArg Complex.re e
      rw [sineCellPoint_re,hcRe] at he
      rcases hx with rfl | rfl <;> norm_num at he
    have hInt : Integrable (fun y : ℝ ↦ (Real.pi*K*C)*Real.exp (-Real.pi*|y|)) := by
      simpa only [pow_zero,one_mul] using
        (integrable_one_add_abs_pow_mul_exp_neg_abs 0 Real.pi_pos).const_mul (Real.pi*K*C)
    exact hInt.mono' hct.aestronglyMeasurable (ae_of_all _ fun y ↦
      (hBnd x y hxr _ (hKB y)).trans_eq (by ring))
  obtain ⟨K,hK,hKB⟩ := exists_norm_inv_sin_pi_mul_le_of_im 1 zero_lt_one
  have hTail {Y : ℕ → ℝ} (hY : Tendsto (fun n ↦ |Y n|) atTop atTop) :
      Tendsto (fun n ↦ ∫ x in (1/4:ℝ)..3/4, f (sineCellPoint x (Y n))) atTop (𝓝 0) := by
    have hE : Tendsto (fun n ↦ Real.exp (-Real.pi*|Y n|)) atTop (𝓝 0) := by
      have h := Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos Real.pi_pos).mpr hY))
      simpa only [Function.comp_def,neg_mul] using h
    have hT := ((hE.const_mul (Real.pi*K*C)).mul_const |(3/4:ℝ)-1/4|)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero,zero_mul] using hT)
    filter_upwards [hY.eventually_ge_atTop 1] with n hn
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le (by norm_num : (1/4:ℝ) ≤ 3/4)] at hx
    exact (hBnd x (Y n) ⟨hx.1.le,hx.2⟩ _ (hKB _ (by rwa [hV]))).trans_eq (by rw [hV]; ring)
  have hNat : Tendsto (fun n : ℕ ↦ |(n:ℝ)|) atTop atTop := by
    simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using (tendsto_natCast_atTop_atTop (R := ℝ))
  have hNeg : Tendsto (fun n : ℕ ↦ |-(n:ℝ)|) atTop atTop := by simpa only [abs_neg] using hNat
  have hReg : DifferentiableOn ℂ g {z : ℂ | (1/4:ℝ) ≤ z.re ∧ z.re ≤ 3/4} := by
    intro z hz
    have hAn : AnalyticAt ℂ S z := by unfold S; fun_prop
    have hQ : AnalyticAt ℂ Q z :=
      (analyticAt_const.mul (hB z hz)).div (hAn.dslope c) (hD z hz)
    exact (hQ.dslope c).differentiableAt.differentiableWithinAt
  have hHorizontal (t : ℝ) (ht : t ≠ 0) :
      IntervalIntegrable (fun x : ℝ ↦ f (sineCellPoint x t)) volume (1/4) (3/4) := by
    have hCo : ContinuousOn (fun u : ℝ ↦ f (sineCellPoint u t)) (Icc (1/4:ℝ) (3/4)) := by
      intro u hu
      exact ((hf u t hu fun e ↦ ht (by
        simpa only [sineCellPoint_im,hcIm] using congrArg Complex.im e)).comp'
        (f := fun x ↦ sineCellPoint x t) (by unfold sineCellPoint; fun_prop)).continuousWithinAt
    exact (by rwa [uIcc_of_le (by norm_num : (1/4:ℝ) ≤ 3/4)] :
      ContinuousOn (fun u : ℝ ↦ f (sineCellPoint u t)) [[(1/4:ℝ),3/4]]).intervalIntegrable
  have h := verticalIntegral_sub_eq_of_single_real_pole (f := f) (g := g) (c := 1/2)
    (by norm_num : (1/4:ℝ) < 1/2) (by norm_num : (1/2:ℝ) < 3/4) (A w)
    (by simpa only [c] using hG)
    hReg (ha (Or.inl rfl)) (ha (Or.inr rfl)) hHorizontal
    (by simpa only [sineCellPoint,Complex.ofReal_neg,Complex.ofReal_natCast] using hTail hNeg)
    (by simpa only [sineCellPoint,Complex.ofReal_natCast] using hTail hNat)
  have hShift (x : ℝ) : (∫ y : ℝ, f (sineCellPoint x y)) = ∫ y : ℝ, F (sineCellPoint x y) := by
    have he (y : ℝ) : f (sineCellPoint x y) = F (sineCellPoint x (y+w.im)) := by
      have e₁ : L (sineCellPoint x y) = sineCellPoint x (y+w.im) := by
        unfold L sineCellPoint
        push_cast
        ring
      have e₂ : sineCellPoint x (y+w.im)-w = sineCellPoint x y-c := by
        rw [← e₁]
        nth_rw 1 [← hLc]
        unfold L
        ring
      simp only [f,F,B,S,e₁,e₂]
    simp_rw [he]
    exact (measurePreserving_add_right volume w.im).integral_comp'
      (f := (Homeomorph.addRight w.im).toMeasurableEquiv) (fun y ↦ F (sineCellPoint x y))
  change (∫ y : ℝ, F (sineCellPoint (3/4) y)) - (∫ y : ℝ, F (sineCellPoint (1/4) y)) = _
  rw [← hShift,← hShift]
  simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using h

end HalfSpaceKPZ.Polymer

module

public import HalfSpaceKPZ.Polymer.ACQParallelMellinFredholm
public import HalfSpaceKPZ.Polymer.ACQCircleSaddleReduction
public import HalfSpaceKPZ.Polymer.ACQInitialContourSplit
import HalfSpaceKPZ.Polymer.ComplexSineStripBound
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Moving the right Mellin line at the square saddle -/

public section

open Filter Finset MeasureTheory Real Set
open scoped Topology ComplexConjugate

namespace HalfSpaceKPZ.Polymer

private def mellinVerticalPoint (x y : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*Complex.I

private theorem re_mellinVerticalPoint (x y : ℝ) : (mellinVerticalPoint x y).re = x := by
  simp [mellinVerticalPoint, Complex.add_re, Complex.mul_re]

private theorem im_mellinVerticalPoint (x y : ℝ) : (mellinVerticalPoint x y).im = y := by
  simp [mellinVerticalPoint, Complex.add_im, Complex.mul_im]

private theorem continuous_mellinVerticalPoint (x : ℝ) : Continuous (mellinVerticalPoint x) := by
  unfold mellinVerticalPoint
  fun_prop

private noncomputable def reciprocalQuadratic (y : ℝ) : ℝ := (1+y^2)⁻¹

private theorem reciprocalQuadratic_pos (y : ℝ) : 0 < reciprocalQuadratic y := by
  unfold reciprocalQuadratic
  positivity

private theorem integrable_reciprocalQuadratic : Integrable reciprocalQuadratic := by
  change Integrable (fun y : ℝ ↦ (1+y^2)⁻¹)
  simpa only [one_mul] using integrable_inv_one_add_mul_sq (b := 1) one_ne_zero

private theorem tendsto_reciprocalQuadratic_atTop :
    Tendsto reciprocalQuadratic atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)))

private theorem sineEnvelope_le_reciprocalQuadratic (y : ℝ) :
    exp (-π*|y|) ≤ reciprocalQuadratic y := by
  have h := Real.add_one_le_exp (π*|y|/2)
  have h₁ : 1+|y| ≤ 1+π*|y|/2 := by
    nlinarith only [mul_nonneg (show 0 ≤ π-2 by linarith [Real.pi_gt_three]) (abs_nonneg y)]
  have hupper : 1+|y| ≤ exp (π*|y|/2) := h₁.trans (by simpa only [add_comm] using h)
  have h₂ := pow_le_pow_left₀ (show 0 ≤ 1+|y| by positivity) hupper 2
  rw [← exp_natCast_mul] at h₂
  have h₃ : 1+y^2 ≤ exp (π*|y|) := by
    norm_num only [Nat.cast_ofNat] at h₂
    rw [show (2:ℝ)*(π*|y|/2) = π*|y| by ring] at h₂
    nlinarith [sq_abs y,abs_nonneg y]
  unfold reciprocalQuadratic
  rw [show -π*|y| = -(π*|y|) by ring, exp_neg]
  exact inv_anti₀ (by positivity) h₃

private theorem reciprocalQuadratic_prod_le (y t : ℝ) :
    reciprocalQuadratic y^2*reciprocalQuadratic (y-t) ≤
      2*reciprocalQuadratic y*reciprocalQuadratic t := by
  have h₁ : t^2 ≤ 2*y^2+2*(y-t)^2 := by nlinarith [sq_nonneg (2*y-t)]
  have h₂ : 1+t^2 ≤ 2*(1+y^2)*(1+(y-t)^2) := by
    nlinarith only [h₁, mul_nonneg (sq_nonneg y) (sq_nonneg (y-t))]
  have h₀ (z : ℝ) : 0 < 1+z^2 := by positivity
  unfold reciprocalQuadratic
  rw [inv_pow,← mul_inv,show 2*(1+y^2)⁻¹*(1+t^2)⁻¹ = 2/((1+y^2)*(1+t^2)) by
    rw [div_eq_mul_inv,mul_inv]; ring]
  rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ (1+y^2)*(2*(1+y^2)*(1+(y-t)^2)) :=
      mul_le_mul_of_nonneg_left h₂ (h₀ y).le
    _ = _ := by ring

/-- The positive Fredholm kernel on the left vertical line after swapping
the Cauchy and Mellin factors of the pure right contribution. -/
@[expose] noncomputable def homogeneousLeftMellinKernel
    (d : ℕ) (γ r x a : ℝ) (y y' : ℝ) : ℂ :=
  let F := logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
  let v (u : ℝ) := (x:ℂ)+(u:ℂ)*Complex.I
  let w (u : ℝ) := (a:ℂ)+(u:ℂ)*Complex.I
  (2*(π:ℂ))⁻¹^2 * ∫ t : ℝ,
    ((π:ℂ)/Complex.sin ((π:ℂ)*(v y-w t)))*(F (w t)/F (v y))/(w t-v y')

set_option maxHeartbeats 350000 in
private theorem homogeneousLeftMellinKernel_shift (d : ℕ) {γ r x a b : ℝ}
    (hx : 0 < x) (hxa : x < a) (hab : a ≤ b) (hb₁ : b < x+1) (hbγ : b < γ)
    {M : ℝ} (hM : 0 ≤ M)
    (hW : ∀ z : ℂ, z.re ∈ Icc a b →
      ‖logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r z‖ ≤ M)
    (y y' : ℝ) :
    homogeneousLeftMellinKernel d γ r x b y y' = homogeneousLeftMellinKernel d γ r x a y y' := by
  let F := logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
  let v := mellinVerticalPoint x
  let H (w : ℂ) := ((π:ℂ)/Complex.sin ((π:ℂ)*(v y-w)))*(F w/F (v y))/(w-v y')
  have hv (u : ℝ) : (v u).re = x := re_mellinVerticalPoint _ _
  have hS (w : ℂ) (hw : w.re ∈ Icc a b) : Complex.sin ((π:ℂ)*(v y-w)) ≠ 0 := by
    have hZ : (v y-w).re = x-w.re := by rw [Complex.sub_re,hv]
    refine complex_sin_pi_mul_ne_zero_of_strip (by rw [hZ]; linarith [hw.2])
      (by rw [hZ]; linarith [hw.1]) ?_
    intro he
    rw [he,Complex.zero_re] at hZ
    linarith [hw.1]
  have hGap (w : ℂ) (hw : w.re ∈ Icc a b) : a-x ≤ ‖w-v y'‖ := by
    refine (show a-x ≤ (w-v y').re by rw [Complex.sub_re,hv]; linarith [hw.1]).trans
      (Complex.re_le_norm _)
  have hZero (w : ℂ) (hw : w.re ∈ Icc a b) : w-v y' ≠ 0 := by
    apply norm_pos_iff.mp
    exact (sub_pos.mpr hxa).trans_le (hGap w hw)
  have hD : DifferentiableOn ℂ H {z | a ≤ z.re ∧ z.re ≤ b} := by
    intro w hw
    have hF := (homogeneousMellin_holomorphic_ne_zero_on_positive_strip γ r
      (z := w) (by linarith [hw.1]) (hw.2.trans_lt hbγ) :
      DifferentiableAt ℂ F w ∧ F w ≠ 0).1
    have hs : DifferentiableAt ℂ (fun z ↦ Complex.sin ((π:ℂ)*(v y-z))) w := by fun_prop
    have hd : DifferentiableAt ℂ (fun z ↦ z-v y') w := by fun_prop
    exact (((differentiableAt_const _).div hs (hS w hw)).mul
      (hF.div_const (F (v y)))).div hd (hZero w hw) |>.differentiableWithinAt
  obtain ⟨S,hS₀,hBound⟩ := exists_norm_inv_sin_pi_mul_bound_Icc
    (a := x-b) (b := x-a) (by linarith) (by linarith) (by linarith)
  let C := π*S*M*‖(F (v y))⁻¹‖*(a-x)⁻¹
  have hC : 0 ≤ C := by unfold C; positivity
  have hEst (z : ℂ) (hz : z.re ∈ Icc a b) : ‖H z‖ ≤ C*reciprocalQuadratic (y-z.im) := by
    have hSin := hBound (v y-z) (by rw [Complex.sub_re,hv]; constructor <;> linarith [hz.1,hz.2])
    rw [Complex.sub_im,im_mellinVerticalPoint] at hSin
    have hInv : ‖(z-v y')⁻¹‖ ≤ (a-x)⁻¹ := by rw [norm_inv]; exact inv_anti₀ (by linarith) (hGap z hz)
    have hWn : ‖F z‖ ≤ M := hW z hz
    have hExp := sineEnvelope_le_reciprocalQuadratic (y-z.im)
    unfold H C
    simp only [div_eq_mul_inv,norm_mul,Complex.norm_of_nonneg pi_pos.le]
    calc
      _ ≤ π*(S*reciprocalQuadratic (y-z.im))*(M*‖(F (v y))⁻¹‖)*(a-x)⁻¹ := by
        have hS' := hSin.trans (mul_le_mul_of_nonneg_left hExp hS₀.le)
        have hP : 0 ≤ π*(S*reciprocalQuadratic (y-z.im))*(M*‖(F (v y))⁻¹‖) :=
          mul_nonneg (mul_nonneg pi_pos.le (mul_nonneg hS₀.le (reciprocalQuadratic_pos _).le))
            (mul_nonneg hM (norm_nonneg _))
        apply mul_le_mul _ hInv (norm_nonneg _) hP
        exact mul_le_mul (mul_le_mul_of_nonneg_left hS' pi_pos.le)
          (mul_le_mul_of_nonneg_right hWn (norm_nonneg _)) (by positivity)
          (mul_nonneg pi_pos.le (mul_nonneg hS₀.le (reciprocalQuadratic_pos _).le))
      _ = _ := by ring
  have hLine (u t : ℝ) (hu : u ∈ Icc a b) : ‖H (mellinVerticalPoint u t)‖ ≤
      C*reciprocalQuadratic (y-t) := by
    simpa only [im_mellinVerticalPoint] using hEst (mellinVerticalPoint u t) (by simpa only [re_mellinVerticalPoint])
  have hInt (u : ℝ) (hu : u ∈ Icc a b) : Integrable (H ∘ mellinVerticalPoint u) := by
    have hCI : Integrable (fun t ↦ reciprocalQuadratic (y-t)) := by
      have hm := (measurePreserving_add_left volume y).comp (Measure.measurePreserving_neg volume)
      simpa only [Function.comp_def,sub_eq_add_neg] using hm.integrable_comp_of_integrable integrable_reciprocalQuadratic
    have hCont : Continuous (H ∘ mellinVerticalPoint u) :=
      hD.continuousOn.comp_continuous (continuous_mellinVerticalPoint u) (by
        intro t; simpa only [mem_ofPred_eq,re_mellinVerticalPoint] using And.intro hu.1 hu.2)
    exact (hCI.const_mul C).mono' hCont.aestronglyMeasurable (ae_of_all _ fun t ↦ hLine u t hu)
  have hNeg := tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hPos := tendsto_natCast_atTop_atTop (R := ℝ)
  have hHorizontal (s : ℕ → ℝ) (hs : Tendsto (fun n ↦ reciprocalQuadratic (y-s n)) atTop (𝓝 0)) :
      Tendsto (fun n : ℕ ↦ ∫ u in a..b, H (mellinVerticalPoint u (s n))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hT := (hs.const_mul C).mul_const |b-a|
    simp only [mul_zero,zero_mul] at hT
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hT
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [uIoc_of_le hab] at hu
    exact hLine u _ ⟨hu.1.le,hu.2⟩
  have hL : Tendsto (fun n : ℕ ↦ reciprocalQuadratic (y-(-(n:ℝ)))) atTop (𝓝 0) := by
    simpa only [sub_neg_eq_add,Function.comp_def] using
      tendsto_reciprocalQuadratic_atTop.comp (tendsto_atTop_add_const_left _ y hPos)
  have hR : Tendsto (fun n : ℕ ↦ reciprocalQuadratic (y-(n:ℝ))) atTop (𝓝 0) := by
    have hT := tendsto_atTop_add_const_left _ (-y) hPos
    simpa only [Function.comp_def,reciprocalQuadratic,neg_add_eq_sub,← neg_sub (y:ℝ),neg_sq] using
      tendsto_reciprocalQuadratic_atTop.comp hT
  change (2*(π:ℂ))⁻¹^2*(∫ t : ℝ, H (mellinVerticalPoint b t)) =
    (2*(π:ℂ))⁻¹^2*(∫ t : ℝ, H (mellinVerticalPoint a t))
  have hLimits (u : ℝ) (hu : u ∈ Icc a b) :
      Tendsto (fun n : ℕ ↦ symmetricVerticalIntegral H u n) atTop
        (𝓝 (∫ t : ℝ, H (mellinVerticalPoint u t))) :=
    intervalIntegral_tendsto_integral (hInt u hu) hNeg hPos
  have hEq := verticalIntegral_limits_eq_of_horizontal_decay (f := H) hab hD
    (hLimits a ⟨le_rfl,hab⟩) (hLimits b ⟨hab,le_rfl⟩)
    (by simpa only [mellinVerticalPoint,Complex.ofReal_neg,Complex.ofReal_natCast] using
      hHorizontal (fun n : ℕ ↦ -(n:ℝ)) hL)
    (by simpa only [mellinVerticalPoint,Complex.ofReal_natCast] using
      hHorizontal (fun n : ℕ ↦ (n:ℝ)) hR)
  exact congrArg (fun z : ℂ ↦ (2*(π:ℂ))⁻¹^2*z) hEq

set_option maxHeartbeats 650000 in
private theorem fredholmPlusTerm_homogeneousRightMellin_eq_left (d k : ℕ) {γ r x a : ℝ}
    (hx : 0 < x) (hxa : x < a) (ha₁ : a < x+1) (haγ : a < γ)
    {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hW : ∀ t : ℝ, ‖logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r (mellinVerticalPoint a t)‖ ≤ M)
    (hV : ∀ y : ℝ, ‖(logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r (mellinVerticalPoint x y))⁻¹‖
      ≤ L*(reciprocalQuadratic y)^2) :
    fredholmPlusTerm volume (homogeneousRightMellinKernel d γ r x (a-x)) k =
      fredholmPlusTerm volume (homogeneousLeftMellinKernel d γ r x a) k := by
  let F := logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
  let v := mellinVerticalPoint x
  let w := mellinVerticalPoint a
  let P := (2*(π:ℂ))⁻¹^2
  let A (y t : ℝ) := P*((π:ℂ)/Complex.sin ((π:ℂ)*(v y-w t)))*(F (w t)/F (v y))
  let B (t y : ℝ) := (w t-v y)⁻¹
  have hv (y : ℝ) : (v y).re = x := re_mellinVerticalPoint _ _
  have hw (t : ℝ) : (w t).re = a := re_mellinVerticalPoint _ _
  have hR (y t : ℝ) : (v y-w t).re = x-a := by rw [Complex.sub_re,hv,hw]
  have hS (y t : ℝ) : Complex.sin ((π:ℂ)*(v y-w t)) ≠ 0 := by
    refine complex_sin_pi_mul_ne_zero_of_strip (by rw [hR]; linarith) (by rw [hR]; linarith) ?_
    intro h
    have he := hR y t
    rw [h,Complex.zero_re] at he
    linarith
  have hGap (t y : ℝ) : a-x ≤ ‖w t-v y‖ := by
    have h := Complex.re_le_norm (w t-v y)
    rwa [Complex.sub_re,hw,hv] at h
  have hZero (t y : ℝ) : w t-v y ≠ 0 :=
    norm_pos_iff.mp ((sub_pos.mpr hxa).trans_le (hGap t y))
  have hD (b : ℝ) (hb : 0 < b) (hγ : b < γ) (t : ℝ) :
      DifferentiableAt ℂ F (mellinVerticalPoint b t) ∧ F (mellinVerticalPoint b t) ≠ 0 :=
    homogeneousMellin_holomorphic_ne_zero_on_positive_strip γ r
      (by simpa only [re_mellinVerticalPoint] using hb) (by simpa only [re_mellinVerticalPoint] using hγ)
  have hC (b : ℝ) (hb : 0 < b) (hγ : b < γ) : Continuous (F ∘ mellinVerticalPoint b) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hD b hb hγ t).1.continuousAt.comp (continuous_mellinVerticalPoint b).continuousAt
  have mA : Measurable (Function.uncurry A) := by
    have h₁ : Continuous (fun p : ℝ × ℝ ↦ (π:ℂ)/Complex.sin ((π:ℂ)*(v p.1-w p.2))) :=
      continuous_const.div (by unfold v w mellinVerticalPoint; fun_prop) (fun p ↦ hS p.1 p.2)
    have h₂ : Continuous (fun p : ℝ × ℝ ↦ F (w p.2)/F (v p.1)) :=
      ((hC a (hx.trans hxa) haγ).comp continuous_snd).div
        ((hC x hx (hxa.trans haγ)).comp continuous_fst) (fun p ↦ (hD x hx (hxa.trans haγ) p.1).2)
    exact ((h₁.const_mul P).mul h₂).measurable
  have mB : Measurable (Function.uncurry B) := by
    have h : Continuous (fun p : ℝ × ℝ ↦ w p.1-v p.2) := by unfold w v mellinVerticalPoint; fun_prop
    exact (h.inv₀ (fun p ↦ hZero p.1 p.2)).measurable
  obtain ⟨S,hS₀,hBound⟩ := exists_norm_inv_sin_pi_mul_bound_Icc
    (a := x-a) (b := x-a) (by linarith) le_rfl (by linarith)
  let C := ‖P‖*π*S*M*L
  have hC₀ : 0 ≤ C := by unfold C; positivity
  have hAB (y t : ℝ) : ‖A y t‖ ≤ (2*C*reciprocalQuadratic y)*reciprocalQuadratic t := by
    have hSin := hBound (v y-w t) (by rw [hR]; exact ⟨le_rfl,le_rfl⟩)
    rw [Complex.sub_im,im_mellinVerticalPoint,im_mellinVerticalPoint] at hSin
    have hSin' := hSin.trans (mul_le_mul_of_nonneg_left (sineEnvelope_le_reciprocalQuadratic (y-t)) hS₀.le)
    have hA : ‖A y t‖ ≤ C*(reciprocalQuadratic y)^2*reciprocalQuadratic (y-t) := by
      unfold A
      simp only [div_eq_mul_inv,norm_mul,Complex.norm_of_nonneg pi_pos.le]
      calc
        _ ≤ ‖P‖*(π*(S*reciprocalQuadratic (y-t)))*(M*(L*(reciprocalQuadratic y)^2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSin' pi_pos.le) (norm_nonneg _))
            (mul_le_mul (hW t) (hV y) (norm_nonneg _) hM) (by positivity)
            (mul_nonneg (norm_nonneg _) (mul_nonneg pi_pos.le (mul_nonneg hS₀.le (reciprocalQuadratic_pos _).le)))
        _ = _ := by unfold C; ring
    calc
      _ ≤ C*(reciprocalQuadratic y^2*reciprocalQuadratic (y-t)) := hA.trans_eq (by ring)
      _ ≤ C*(2*reciprocalQuadratic y*reciprocalQuadratic t) :=
        mul_le_mul_of_nonneg_left (reciprocalQuadratic_prod_le y t) hC₀
      _ = _ := by ring
  have hB (t y : ℝ) : ‖B t y‖ ≤ (a-x)⁻¹ := by
    unfold B
    rw [norm_inv]
    exact inv_anti₀ (sub_pos.mpr hxa) (hGap t y)
  have hFlip := fredholmPlusTerm_comp_eq_flip_of_integrable_envelopes
    (volume : Measure ℝ) (volume : Measure ℝ) A B mA mB
    (fun y ↦ 2*C*reciprocalQuadratic y) reciprocalQuadratic
    (integrable_reciprocalQuadratic.const_mul (2*C)) integrable_reciprocalQuadratic
    (fun y ↦ mul_nonneg (by positivity) (reciprocalQuadratic_pos _).le)
    (fun y ↦ (reciprocalQuadratic_pos y).le) (inv_nonneg.mpr (sub_nonneg.mpr hxa.le)) hAB hB k
  have hLeft (y y' : ℝ) :
      homogeneousLeftMellinKernel d γ r x a y y' = ∫ t : ℝ, A y t*B t y' := by
    unfold homogeneousLeftMellinKernel
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    unfold A B P
    simp only [F,v,w,div_eq_mul_inv,mellinVerticalPoint]
    ring
  have hRight (t t' : ℝ) :
      homogeneousRightMellinKernel d γ r x (a-x) t t' = ∫ y : ℝ, B t y*A y t' := by
    unfold homogeneousRightMellinKernel
    dsimp only
    rw [add_sub_cancel x, ← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    unfold A B P logGammaContourPair
    simp only [F,v,w,mellinVerticalPoint,div_eq_mul_inv,mul_inv]
    ring
  rw [show homogeneousRightMellinKernel d γ r x (a-x) = fun t t' ↦ ∫ y : ℝ, B t y*A y t'
        from funext fun t ↦ funext (hRight t),
      show homogeneousLeftMellinKernel d γ r x a = fun y y' ↦ ∫ t : ℝ, A y t*B t y'
        from funext fun y ↦ funext (hLeft y)]
  exact hFlip.symm

private theorem norm_homogeneousMellin_vertical (d : ℕ) (γ r x y : ℝ) :
    ‖logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r (mellinVerticalPoint x y)‖ =
      exp (log r*x)* (‖Complex.Gamma (mellinVerticalPoint (γ-x) y)‖/
        ‖Complex.Gamma (mellinVerticalPoint x y)‖)^d := by
  have h₁ : (γ:ℂ)-mellinVerticalPoint x y = conj (mellinVerticalPoint (γ-x) y) := by
    apply Complex.ext <;> simp [mellinVerticalPoint,Complex.add_re,Complex.add_im,Complex.sub_re,
      Complex.sub_im,Complex.mul_re,Complex.mul_im]
  unfold logGammaMellinFactor
  simp only [Complex.ofReal_zero,sub_zero,prod_const,card_univ,Fintype.card_fin,h₁,Complex.Gamma_conj,
    norm_mul,norm_pow,Complex.norm_conj,norm_inv,Complex.norm_exp,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,re_mellinVerticalPoint,zero_mul,sub_zero]
  rw [div_pow,div_eq_mul_inv]
  ring

private theorem exists_homogeneousMellin_bound_right (d : ℕ) (γ r : ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (haγ : γ ≤ 2*a) (hbγ : b < γ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, z.re ∈ Icc a b →
      ‖logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r z‖ ≤ M := by
  let H (x : ℝ) := exp (log r*x)*(Real.Gamma (γ-x)/Real.Gamma x)^d
  have hH : ContinuousOn H (Icc a b) := by
    have hGamma {x : ℝ} (hx : 0 < x) : ContinuousAt Real.Gamma x :=
      (Real.differentiableAt_Gamma (fun m ↦ ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) m]))).continuousAt
    have h₁ : ContinuousOn (fun x : ℝ ↦ Real.Gamma (γ-x)) (Icc a b) := by
      intro x hx
      exact (hGamma (sub_pos.mpr (hx.2.trans_lt hbγ))).comp
        (by fun_prop) |>.continuousWithinAt
    have h₂ : ContinuousOn Real.Gamma (Icc a b) :=
      fun x hx ↦ (hGamma (ha.trans_le hx.1)).continuousWithinAt
    exact (show Continuous (fun x : ℝ ↦ exp (log r*x)) by fun_prop).continuousOn.mul
      ((h₁.div h₂ (fun x hx ↦ (Real.Gamma_pos_of_pos (ha.trans_le hx.1)).ne')).pow d)
  obtain ⟨c,hc,hMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hH
  refine ⟨H c,by unfold H; positivity [Real.Gamma_pos_of_pos (ha.trans_le hc.1),
    Real.Gamma_pos_of_pos (sub_pos.mpr (hc.2.trans_lt hbγ))],?_⟩
  intro z hz
  have he : z = mellinVerticalPoint z.re z.im := by
    apply Complex.ext <;> simp [re_mellinVerticalPoint,im_mellinVerticalPoint]
  calc
    _ = exp (log r*z.re)*(‖Complex.Gamma (mellinVerticalPoint (γ-z.re) z.im)‖/
          ‖Complex.Gamma (mellinVerticalPoint z.re z.im)‖)^d := by
      conv_lhs => rw [he]
      exact norm_homogeneousMellin_vertical d γ r z.re z.im
    _ ≤ H z.re := by
      have hp : 0 < γ-z.re := sub_pos.mpr (hz.2.trans_lt hbγ)
      have hu : 0 < z.re := ha.trans_le hz.1
      have hd : 0 < ‖Complex.Gamma (mellinVerticalPoint z.re z.im)‖ := by
        apply norm_pos_iff.mpr
        apply Complex.Gamma_ne_zero_of_re_pos
        rwa [re_mellinVerticalPoint]
      have h := norm_Gamma_vertical_div_Gamma_le hp
        (show γ-z.re ≤ z.re by linarith [hz.1]) z.im
      have hCoeff := (div_le_div_iff₀ (Real.Gamma_pos_of_pos hp) (Real.Gamma_pos_of_pos hu)).mp h
      have hRatio : ‖Complex.Gamma (mellinVerticalPoint (γ-z.re) z.im)‖/
          ‖Complex.Gamma (mellinVerticalPoint z.re z.im)‖ ≤ Real.Gamma (γ-z.re)/Real.Gamma z.re := by
        apply (div_le_div_iff₀ hd (Real.Gamma_pos_of_pos hu)).mpr
        simpa only [mellinVerticalPoint,mul_comm] using hCoeff
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRatio _) (exp_pos _).le
    _ ≤ H c := hMax hz

private theorem exists_homogeneousMellin_inverse_bound_left (d : ℕ) (hd : 8 ≤ d)
    {x : ℝ} (hx : 0 < x) (r : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y : ℝ,
      ‖(logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ 2*x+1/2) r (mellinVerticalPoint x y))⁻¹‖
        ≤ L*reciprocalQuadratic y^2 := by
  let a := x+1/2
  let B := exp (-log r*x)*‖Complex.Gamma (x:ℂ)/Complex.Gamma (a:ℂ)‖^d
  let L := B*max 1 (a^2)^2
  have ha : 0 < a := by unfold a; positivity
  have hG : Complex.Gamma (x:ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hx)
  have hA : Complex.Gamma (a:ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using ha)
  have hE : (a:ℂ) = (x:ℂ)+1/2 := by norm_num [a]
  have hB₀ : 0 ≤ B := by unfold B; positivity
  refine ⟨L,by unfold L; positivity,?_⟩
  intro y
  let q := acqVerticalGammaRatio x y
  have hEq : ‖Complex.Gamma (mellinVerticalPoint x y)‖/‖Complex.Gamma (mellinVerticalPoint a y)‖ =
      ‖Complex.Gamma (x:ℂ)/Complex.Gamma (a:ℂ)‖*‖q‖ := by
    unfold q acqVerticalGammaRatio
    rw [show ((x:ℂ)+(y:ℂ)*Complex.I+1/2) = mellinVerticalPoint a y by
      unfold mellinVerticalPoint; rw [hE]; ring]
    simp only [norm_div,norm_mul]
    change _ = _*(‖Complex.Gamma (mellinVerticalPoint x y)‖ / _ *
      (‖Complex.Gamma ((x:ℂ)+1/2)‖ / ‖Complex.Gamma (x:ℂ)‖))
    rw [← hE]
    field_simp [norm_ne_zero_iff.mpr hG,norm_ne_zero_iff.mpr hA]
  have hNorm :
      ‖(logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ 2*x+1/2) r (mellinVerticalPoint x y))⁻¹‖ =
        B*‖q‖^d := by
    rw [norm_inv,norm_homogeneousMellin_vertical,
      show 2*x+1/2-x = a by unfold a; ring,mul_inv,← exp_neg,← inv_pow,inv_div,hEq,mul_pow]
    unfold B
    rw [show -(log r*x) = -log r*x by ring]
    ring
  have hRatio : ‖q‖^d ≤ ((1+y^2/a^2)⁻¹)^2 := by
    simpa only [Nat.cast_one, one_mul] using
      (norm_acqVerticalGammaRatio_pow_le hx y (m := d) (k := 1) (by simpa using hd))
  have hRescale : (1+y^2/a^2)⁻¹ ≤ max 1 (a^2)*reciprocalQuadratic y := by
    unfold reciprocalQuadratic
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (show 0 < 1+y^2 by positivity)).mpr
    have hAa : 0 < a^2 := by positivity
    have hL₁ : 1 ≤ max 1 (a^2) := le_max_left _ _
    have hL₂ : a^2 ≤ max 1 (a^2) := le_max_right _ _
    have hprod := mul_le_mul_of_nonneg_right hL₂ (sq_nonneg y)
    have hsum := add_le_add (mul_le_mul_of_nonneg_right hL₁ hAa.le) hprod
    have hfull : (1+y^2)*a^2 ≤ max 1 (a^2)*(a^2+y^2) := by nlinarith only [hsum]
    field_simp [hAa.ne'] at ⊢
    simpa only [mul_comm] using hfull
  rw [hNorm]
  calc
    _ ≤ B*((1+y^2/a^2)⁻¹)^2 := mul_le_mul_of_nonneg_left hRatio hB₀
    _ ≤ B*(max 1 (a^2)*reciprocalQuadratic y)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRescale 2) hB₀
    _ = _ := by unfold L; ring

/-- The pure right Mellin coefficients can be expressed with the right
line reflected across the center and the Fredholm variables on the left. -/
theorem fredholmPlusTerm_homogeneousRightMellin_eq_left_saddle (d k : ℕ) (hd : 8 ≤ d)
    {γ x : ℝ} (hx : 0 < x) (hγ : γ = 2*x+1/2) (r : ℝ) :
    fredholmPlusTerm volume (homogeneousRightMellinKernel d γ r x (1/4)) k =
      fredholmPlusTerm volume (homogeneousLeftMellinKernel d γ r x (x+1/2)) k := by
  let a := x+1/4
  let b := x+1/2
  have hxa : x < a := by unfold a; linarith
  have hab : a ≤ b := by unfold a b; linarith
  have hb₁ : b < x+1 := by unfold b; linarith
  have hbγ : b < γ := by unfold b; linarith
  obtain ⟨M,hM,hW⟩ := exists_homogeneousMellin_bound_right d γ r (hx.trans hxa) hab (by unfold a; linarith) hbγ
  obtain ⟨L,hL,hV⟩ := exists_homogeneousMellin_inverse_bound_left d hd hx r
  have hV' (y : ℝ) :
      ‖(logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r (mellinVerticalPoint x y))⁻¹‖ ≤
        L*(reciprocalQuadratic y)^2 := by rw [hγ]; exact hV y
  have hEq : homogeneousLeftMellinKernel d γ r x b = homogeneousLeftMellinKernel d γ r x a :=
    funext fun y ↦ funext (homogeneousLeftMellinKernel_shift d hx hxa hab hb₁ hbγ hM hW y)
  have he : a-x = 1/4 := by unfold a; ring
  rw [hEq,← he]
  exact fredholmPlusTerm_homogeneousRightMellin_eq_left d k hx hxa
    (hab.trans_lt hb₁) (hab.trans_lt hbγ) hM hL (fun t ↦ hW _ (by
      rw [re_mellinVerticalPoint]; exact ⟨le_rfl,hab⟩)) hV'

/-- Every straight saddle coefficient is the translated pure right piece
of the split initial homogeneous Fredholm kernel. -/
theorem squareVerticalMellinFredholmTerm_eq_initial_pureRight {N : ℕ} (hN : 0 < N)
    (κ s : ℝ) (hd : 8 ≤ ⌊2*κ^3*(N:ℝ)/2⌋.toNat+1) (k : ℕ) :
    let t := 2*κ^3
    let c := latticeTheta N
    let d := ⌊t*(N:ℝ)/2⌋.toNat+1
    let r := exp (t/24-κ*s)*(N:ℝ)^d
    fredholmPlusTerm volume (squareVerticalMellinKernel κ N s) k =
      fredholmPlusTerm volume (homogeneousRightMellinKernel d (2*c) r (1/4) (1/4)) k := by
  intro t c d r
  let x := c-1/4
  have hc : 1/2 ≤ c := by unfold c latticeTheta; linarith [sqrt_nonneg (N:ℝ)]
  have hx : 0 < x := by unfold x; linarith
  have hγ : 2*c = 2*x+1/2 := by unfold x; ring
  have hEqual : squareVerticalMellinKernel κ N s = homogeneousLeftMellinKernel d (2*c) r x (x+1/2) := by
    funext y y'
    have hv (u : ℝ) : (c:ℂ)+acqSquareLeftLine u = mellinVerticalPoint x u := by
      unfold mellinVerticalPoint acqSquareLeftLine x
      push_cast
      norm_num
      ring
    have hw (u : ℝ) : (c:ℂ)-acqSquareLeftLine u = mellinVerticalPoint (x+1/2) (-u) := by
      unfold mellinVerticalPoint acqSquareLeftLine x
      push_cast
      norm_num
      ring
    let F := logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ 2*c) r
    have h := squareVerticalMellinKernel_eq_raw hN κ s y y'
    change squareVerticalMellinKernel κ N s y y' = (2*(π:ℂ))⁻¹^2*
      ∫ u : ℝ, ((π:ℂ)/Complex.sin ((π:ℂ)*(((c:ℂ)+acqSquareLeftLine y)-((c:ℂ)-acqSquareLeftLine u))))*
        (F ((c:ℂ)-acqSquareLeftLine u)/F ((c:ℂ)+acqSquareLeftLine y))/
          (((c:ℂ)-acqSquareLeftLine u)-((c:ℂ)+acqSquareLeftLine y')) at h
    simp_rw [hv,hw] at h
    rw [h]
    let G (u : ℝ) : ℂ :=
      ((π:ℂ)/Complex.sin ((π:ℂ)*(mellinVerticalPoint x y-mellinVerticalPoint (x+1/2) u)))*
        (F (mellinVerticalPoint (x+1/2) u)/F (mellinVerticalPoint x y))/
          (mellinVerticalPoint (x+1/2) u-mellinVerticalPoint x y')
    change (2*(π:ℂ))⁻¹^2*(∫ u : ℝ, G (-u)) = (2*(π:ℂ))⁻¹^2*(∫ u : ℝ, G u)
    rw [(Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding G]
  rw [hEqual,← fredholmPlusTerm_homogeneousRightMellin_eq_left_saddle d k hd hx hγ]
  exact fredholmPlusTerm_homogeneousRightMellin_parallel_shift d k (by norm_num)
    (by unfold x; linarith) (by norm_num) (by norm_num) (by unfold x; linarith)
    (by
      have h : (8:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
      linarith) r

/-- The whole straight saddle Fredholm determinant is the pure right piece. -/
theorem squareVerticalMellinFredholm_eq_initial_pureRight {N : ℕ} (hN : 0 < N)
    (κ s : ℝ) (hd : 8 ≤ ⌊2*κ^3*(N:ℝ)/2⌋.toNat+1) :
    let t := 2*κ^3
    let c := latticeTheta N
    let d := ⌊t*(N:ℝ)/2⌋.toNat+1
    let r := exp (t/24-κ*s)*(N:ℝ)^d
    fredholmPlusDet volume (squareVerticalMellinKernel κ N s) =
      fredholmPlusDet volume (homogeneousRightMellinKernel d (2*c) r (1/4) (1/4)) :=
  congrArg tsum (funext fun k ↦ squareVerticalMellinFredholmTerm_eq_initial_pureRight hN κ s hd k)

/-- The exact remaining comparison involves the terms with at least one
left contour in the initial signed Fredholm kernel. -/
@[expose] def FullOriginSquareLeftMixedLimit : Prop :=
  ∀ (t : ℝ), 0 < t → ∀ s : ℝ,
    let κ := (t/2)^(1/3:ℝ)
    4 ≤ κ →
      Tendsto (fun N : ℕ ↦
        let n := ⌊t*(N:ℝ)/2⌋.toNat
        let c := latticeTheta N
        let r := exp (t/24-κ*s)*(N:ℝ)^(n+1)
        fredholmPlusDet volume (initialHomogeneousSplitKernel n (2*c) r) -
          fredholmPlusDet volume (homogeneousRightMellinKernel (n+1) (2*c) r (1/4) (1/4)))
        atTop (𝓝 0)

theorem fullOriginSquareCircleSaddleLimit_iff_leftMixed :
    FullOriginSquareCircleSaddleLimit ↔ FullOriginSquareLeftMixedLimit := by
  have hEq (t : ℝ) (ht : 0 < t) (s : ℝ) :
      let κ := (t/2)^(1/3:ℝ)
      ∀ᶠ N : ℕ in atTop,
        fullOriginSquareCircleDet t s N - fredholmPlusDet volume (squareVerticalMellinKernel κ N s) =
          let n := ⌊t*(N:ℝ)/2⌋.toNat
          let c := latticeTheta N
          let r := exp (t/24-κ*s)*(N:ℝ)^(n+1)
          fredholmPlusDet volume (initialHomogeneousSplitKernel n (2*c) r) -
            fredholmPlusDet volume (homogeneousRightMellinKernel (n+1) (2*c) r (1/4) (1/4)) := by
    intro κ
    have hT : 2*κ^3 = t := by
      unfold κ
      rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity : 0 ≤ t/2)]
      norm_num
      ring
    have hLarge : ∀ᶠ N : ℕ in atTop, 7 ≤ t*(N:ℝ)/2 :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ht).atTop_div_const two_pos |>.eventually_ge_atTop 7
    filter_upwards [hLarge,eventually_gt_atTop (0:ℕ)] with N hLargeN hN
    have hd : 8 ≤ ⌊2*κ^3*(N:ℝ)/2⌋.toNat+1 := by
      rw [hT]
      have hf : (7:ℤ) ≤ ⌊t*(N:ℝ)/2⌋ := Int.le_floor.mpr (by simpa using hLargeN)
      have hf' := Int.toNat_le_toNat hf
      omega
    have hγ : (3/2:ℝ) ≤ 2*latticeTheta N := by
      unfold latticeTheta
      have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
      linarith [Real.one_le_sqrt.mpr hN']
    have hS := squareVerticalMellinFredholm_eq_initial_pureRight hN κ s hd
    dsimp only at hS
    rw [hT] at hS
    rw [fullOriginSquareCircleDet,fredholmPlusDet_homogeneousCircle_eq_initialSplit _ hγ,hS]
  unfold FullOriginSquareCircleSaddleLimit
  constructor
  · intro h t ht s κ hκ
    exact (h t ht s hκ).congr' (hEq t ht s)
  · intro h t ht s κ hκ
    apply (h t ht s hκ).congr'
    filter_upwards [hEq t ht s] with N hN
    exact hN.symm

/-- The left and mixed contour limit is the remaining input to the actual
full-space SHE crossover law. -/
theorem fullSHEAiryCrossoverLaw_of_squareLeftMixedLimit
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (h : FullOriginSquareLeftMixedLimit) : FullSHEAiryCrossoverLaw F :=
  fullSHEAiryCrossoverLaw_of_squareCircleSaddleLimit_of_Barnes F
    (fullOriginSquareCircleSaddleLimit_iff_leftMixed.mpr h)

end HalfSpaceKPZ.Polymer

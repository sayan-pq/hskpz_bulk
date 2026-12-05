module

public import HalfSpaceKPZ.Polymer.ACQBackwardMellinRatio
public import HalfSpaceKPZ.Polymer.ACQInitialMixedEnvelope
import HalfSpaceKPZ.Polymer.ComplexSineStripBound
import Mathlib.Analysis.Convolution

/-! # Absolute envelopes for a translated negative Mellin contour -/

public section

open Filter MeasureTheory
open scoped Topology Convolution

namespace HalfSpaceKPZ.Polymer

/-- The (J)-th negative vertical line, with the initial line at (J=0). -/
@[expose] noncomputable def farLeftMellinPoint (J : ℕ) (y : ℝ) : ℂ :=
  initialVerticalPoint (-(J:ℝ)-1/4) y

/-- The negatively oriented vertical remainder kernel on `Re v = -J - 1/4`.
The row variable is `t` and the column variable is `t'`. -/
@[expose] noncomputable def farLeftMellinKernel (d : ℕ) (γ r : ℝ) (J : ℕ)
    (t t' : ℝ) : ℂ :=
  (-1:ℂ)*(2*(Real.pi:ℂ))⁻¹^2 * ∫ y : ℝ,
    logGammaContourPair (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
      (initialVerticalPoint (1/2) t') (initialVerticalPoint (1/2) t) (farLeftMellinPoint J y)

theorem farLeftMellinKernel_zero (d : ℕ) (γ r : ℝ) (t t' : ℝ) :
    farLeftMellinKernel d γ r 0 t t' = initialMellinBranchKernel d γ r false t t' := by
  simp [farLeftMellinKernel, farLeftMellinPoint,
    initialMellinBranchKernel, initialMellinBranchPosition]

private theorem re_vertical (x y : ℝ) : (initialVerticalPoint x y).re = x := by
  simp [initialVerticalPoint, Complex.add_re, Complex.mul_re]

private theorem im_vertical (x y : ℝ) : (initialVerticalPoint x y).im = y := by
  simp [initialVerticalPoint, Complex.add_im, Complex.mul_im]

private theorem continuous_vertical (x : ℝ) : Continuous (initialVerticalPoint x) := by
  unfold initialVerticalPoint
  fun_prop

private noncomputable def initialLeftMellinSine (d : ℕ) (γ r : ℝ) (y t' : ℝ) : ℂ :=
  let F := logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
  let v := initialVerticalPoint (-(1/4)) y
  let w := initialVerticalPoint (1/2) t'
  ((Real.pi:ℂ)/Complex.sin ((Real.pi:ℂ)*(v-w)))*(F w/F v)

private theorem initialMellinFactor_ne_zero (d : ℕ) {γ : ℝ} (hγ : 3/2 ≤ γ) (r : ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (-(1/4)) (1/2)) (hx₀ : x ≠ 0) (y : ℝ) :
    logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r (initialVerticalPoint x y) ≠ 0 := by
  apply logGammaMellinFactor_ne_zero_of_strip _ _ r _
  · intro _
    rw [re_vertical]
    linarith [hx.2]
  · intro _
    rw [re_vertical]
    norm_num
    linarith [hx.1]
  · intro _ he
    apply hx₀
    simpa [re_vertical] using congrArg Complex.re he

private theorem exists_initialLeftMellinSine_envelope (d : ℕ) (hd : 4 ≤ d)
    {γ : ℝ} (hγ : 3/2 ≤ γ) (r : ℝ) :
    ∃ (g E : ℝ → ℝ), Integrable g ∧ Integrable E ∧ (∀ y, 0 ≤ g y ∧ g y ≤ 1) ∧
      (∀ y, 0 ≤ E y) ∧ Continuous (Function.uncurry (initialLeftMellinSine d γ r)) ∧
      ∀ y t' : ℝ, ‖initialLeftMellinSine d γ r y t'‖ ≤ g y*E (t'-y) := by
  let F := logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
  let v := initialVerticalPoint (-(1/4))
  let w := initialVerticalPoint (1/2)
  let u := initialVerticalPoint (1/4)
  let C₀ := Real.exp (Real.log r/2)*((Real.Gamma (γ-1/4)/Real.Gamma (γ+1/4))*
    (Real.Gamma (3/4)/Real.Gamma (5/4)))^d
  have hδ : 1 ≤ (d:ℝ)*(1/4) := by
    have h : (4:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hγ' : (1/4:ℝ)+(1/4) < γ := by linarith
  obtain ⟨g,C,hg,hg₀,hC,hCE,_,_,hEnv⟩ := exists_homogeneousMellin_parallel_ratio_envelope d
    (a := 1/4) (b := 1/4) (δ := 1/4) (by norm_num) le_rfl (by norm_num) hγ' hδ r
  obtain ⟨S,hS,hSin⟩ := exists_norm_inv_sin_pi_mul_bound_Icc (a := -(3/4)) (b := -(1/4))
    (by norm_num) (by norm_num) (by norm_num)
  let E (t : ℝ) := (Real.pi*S*(1+|C₀|))*(C t*Real.exp (-Real.pi*|t|))
  have hF (x : ℝ) (hx : x ∈ Set.Icc (-(1/4)) (1/2)) : Continuous (F ∘ initialVerticalPoint x) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hD := differentiableAt_logGammaMellinFactor_of_strip (fun _ : Fin d ↦ (0:ℝ))
      (fun _ ↦ γ) r (initialVerticalPoint x y)
      (fun _ ↦ by rw [re_vertical]; linarith [hx.2])
      (fun _ ↦ by rw [re_vertical]; norm_num; linarith [hx.1])
    exact hD.continuousAt.comp_of_eq (continuous_vertical x).continuousAt rfl
  have hFn (y : ℝ) : F (v y) ≠ 0 :=
    initialMellinFactor_ne_zero d hγ r (by norm_num) (by norm_num) y
  have hUn (y : ℝ) : F (u y) ≠ 0 :=
    initialMellinFactor_ne_zero d hγ r (by norm_num) (by norm_num) y
  have hStrip (y t' : ℝ) : (v y-w t').re = -(3/4:ℝ) := by
    simp only [v,w,Complex.sub_re,re_vertical]
    norm_num
  have hSin₀ (y t' : ℝ) : Complex.sin ((Real.pi:ℂ)*(v y-w t')) ≠ 0 :=
    complex_sin_pi_mul_ne_zero_of_strip (by rw [hStrip]; norm_num) (by rw [hStrip]; norm_num)
      (fun he ↦ by have h := hStrip y t'; rw [he,Complex.zero_re] at h; norm_num at h)
  refine ⟨g,E,hg,hCE.const_mul _,hg₀,fun t' ↦ ?_,?_,?_⟩
  · have := hC t'
    unfold E
    positivity
  · have hvc : Continuous v := continuous_vertical _
    have hwc : Continuous w := continuous_vertical _
    have hFv : Continuous (fun q : ℝ × ℝ ↦ F (v q.1)) :=
      (hF _ (by norm_num)).comp continuous_fst
    have hFw : Continuous (fun q : ℝ × ℝ ↦ F (w q.2)) :=
      (hF _ (by norm_num)).comp continuous_snd
    have hA : Continuous (fun q : ℝ × ℝ ↦ (Real.pi:ℂ)/Complex.sin ((Real.pi:ℂ)*(v q.1-w q.2))) :=
      continuous_const.div (by fun_prop) (fun q ↦ hSin₀ q.1 q.2)
    exact hA.mul (hFw.div hFv fun q ↦ hFn q.1)
  · intro y t'
    have hS' := hSin (v y-w t') (by rw [hStrip]; norm_num)
    simp only [v,w,Complex.sub_im,im_vertical,abs_sub_comm y t'] at hS'
    have hW : w t' = u y+(((1/4:ℝ):ℂ)+((t'-y:ℝ):ℂ)*Complex.I) := by
      simp only [w,u,initialVerticalPoint,Complex.ofReal_sub]
      norm_num
      ring
    have hR : ‖F (w t')/F (u y)‖ ≤ C (t'-y)*g y := by
      rw [hW]
      exact hEnv _ ⟨le_rfl,le_rfl⟩ _ _
    have hR' : ‖F (w t')/F (v y)‖ ≤ (C (t'-y)*g y)*(1+|C₀|) := by
      rw [show F (w t')/F (v y) = (F (w t')/F (u y))*(F (u y)/F (v y)) by
        field_simp [hUn y],norm_mul]
      exact mul_le_mul hR ((norm_initialMellinFactor_right_over_left_le d hγ r y).trans
        (by change C₀ ≤ 1+|C₀|; linarith [le_abs_self C₀]))
        (norm_nonneg _) (mul_nonneg (hC _) (hg₀ _).1)
    change ‖((Real.pi:ℂ)/Complex.sin ((Real.pi:ℂ)*(v y-w t')))*(F (w t')/F (v y))‖ ≤ _
    rw [norm_mul,norm_div,Complex.norm_of_nonneg Real.pi_pos.le,div_eq_mul_inv,← norm_inv]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hS' Real.pi_pos.le) hR'
      (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold E
    ring

private theorem farLeftMellinPoint_eq_sub (J : ℕ) (y : ℝ) :
    farLeftMellinPoint J y = initialVerticalPoint (-(1/4)) y-(J:ℂ) := by
  simp only [farLeftMellinPoint,initialVerticalPoint,Complex.ofReal_sub,Complex.ofReal_neg,
    Complex.ofReal_natCast]
  ring

private theorem sin_sub_nat_mul_pi_complex (z : ℂ) (J : ℕ) :
    Complex.sin (z-(J:ℂ)*(Real.pi:ℂ)) = (-1:ℂ)^J*Complex.sin z := by
  have he : z-(J:ℂ)*(Real.pi:ℂ) = -((J:ℂ)*(Real.pi:ℂ))+z := by ring
  rw [he,Complex.sin_add,Complex.sin_neg,Complex.sin_nat_mul_pi,neg_zero,zero_mul,zero_add,
    Complex.cos_neg,← Complex.ofReal_natCast,← Complex.ofReal_mul,
    ← Complex.ofReal_cos,Real.cos_nat_mul_pi,Complex.ofReal_pow,Complex.ofReal_neg,
    Complex.ofReal_one]

private theorem farLeftMellinIntegrand_eq (d J : ℕ) {γ r : ℝ}
    (hγ : 3/2 ≤ γ) (hr : 0 < r) (y t t' : ℝ) :
    logGammaContourPair (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
      (initialVerticalPoint (1/2) t') (initialVerticalPoint (1/2) t) (farLeftMellinPoint J y) =
      ((-1:ℂ)^J * backwardMellinRatio d J γ r (initialVerticalPoint (-(1/4)) y)) *
        initialLeftMellinSine d γ r y t' / (initialVerticalPoint (1/2) t-farLeftMellinPoint J y) := by
  let F := logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
  let v := initialVerticalPoint (-(1/4)) y
  let vJ := farLeftMellinPoint J y
  let w := initialVerticalPoint (1/2) t'
  let w' := initialVerticalPoint (1/2) t
  let R := backwardMellinRatio d J γ r v
  let S := Complex.sin ((Real.pi:ℂ)*(v-w))
  have hv : v.re = -(1/4:ℝ) := re_vertical _ _
  have hF : F v = R*F vJ := by
    simpa only [vJ,farLeftMellinPoint_eq_sub] using
      homogeneousMellinFactor_eq_backwardRatio_mul d J hr
        (z := v) (by rw [hv]; norm_num) (by rw [hv]; linarith)
  have hFn : F v ≠ 0 := initialMellinFactor_ne_zero d hγ r (by norm_num) (by norm_num) y
  have hR : R ≠ 0 := (mul_ne_zero_iff.mp (hF ▸ hFn)).1
  have hSin : Complex.sin ((Real.pi:ℂ)*(vJ-w)) = (-1:ℂ)^J*S := by
    have he : (Real.pi:ℂ)*(vJ-w) = (Real.pi:ℂ)*(v-w)-(J:ℂ)*(Real.pi:ℂ) := by
      dsimp only [vJ,v]
      rw [farLeftMellinPoint_eq_sub]
      ring
    rw [he,sin_sub_nat_mul_pi_complex]
  have hInv : (((-1:ℂ)^J)⁻¹) = (-1:ℂ)^J := by
    simp only [← inv_pow,inv_neg,inv_one]
  change ((Real.pi:ℂ)/Complex.sin ((Real.pi:ℂ)*(vJ-w)))*F w/(F vJ*(w'-vJ)) =
    ((-1:ℂ)^J*R)*(((Real.pi:ℂ)/S)*(F w/F v))/(w'-vJ)
  have hDiv : (F vJ)⁻¹ = R * (F v)⁻¹ := by
    rw [hF,mul_inv,← mul_assoc,mul_inv_cancel₀ hR,one_mul]
  rw [hSin]
  simp only [div_eq_mul_inv,mul_inv,hInv]
  rw [hDiv]
  ring

private theorem farLeftMellinGap_norm_ge_one_quarter (J : ℕ) (t y : ℝ) :
    1/4 ≤ ‖initialVerticalPoint (1/2) t-farLeftMellinPoint J y‖ := by
  have h := Complex.re_le_norm (initialVerticalPoint (1/2) t-farLeftMellinPoint J y)
  rw [Complex.sub_re,farLeftMellinPoint,re_vertical,re_vertical] at h
  exact (by linarith [Nat.cast_nonneg (α := ℝ) J] : (1/4:ℝ) ≤ 1/2-(-(J:ℝ)-1/4)).trans h

/-- A column envelope for all negative remainders, with its factorial
decay in the number of crossed poles. -/
theorem exists_farLeftMellinKernel_scaled_envelope (d : ℕ) (hd : 4 ≤ d)
    {γ r : ℝ} (hγ : 3/2 ≤ γ) (hr : 0 < r) :
    ∃ D : ℝ → ℝ, Integrable D ∧ (∀ t', 0 ≤ D t') ∧
      ∀ J, Measurable (Function.uncurry (farLeftMellinKernel d γ r J)) ∧
        ∀ t t', ‖farLeftMellinKernel d γ r J t t'‖ ≤ (r^J/((J.factorial:ℝ)^(2*d)))*D t' := by
  obtain ⟨g,E,hg,hE,hg₀,hE₀,hS,hS₀⟩ := exists_initialLeftMellinSine_envelope d hd hγ r
  let P := (2*(Real.pi:ℂ))⁻¹^2
  let B (t' y : ℝ) := g y*E (t'-y)
  let D (t' : ℝ) := (4*‖P‖)*(∫ y, B t' y)
  let Q (J : ℕ) := r^J/((J.factorial:ℝ)^(2*d))
  let H (J : ℕ) (y t t' : ℝ) : ℂ :=
    logGammaContourPair (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
      (initialVerticalPoint (1/2) t') (initialVerticalPoint (1/2) t) (farLeftMellinPoint J y)
  have hB₀ (t' y : ℝ) : 0 ≤ B t' y := mul_nonneg (hg₀ y).1 (hE₀ _)
  have hB (t' : ℝ) : Integrable (B t') := by
    have hI : Integrable (fun y ↦ E (t'-y)) := by
      simpa only [Function.comp_def,sub_eq_add_neg] using
        ((measurePreserving_add_left volume t').comp
          (Measure.measurePreserving_neg volume)).integrable_comp_of_integrable hE
    exact hI.mono' (hg.aestronglyMeasurable.mul hI.aestronglyMeasurable) (ae_of_all _ fun y ↦ by
      change ‖B t' y‖ ≤ E (t'-y)
      rw [Real.norm_of_nonneg (hB₀ t' y)]
      exact mul_le_of_le_one_left (hE₀ _) (hg₀ y).2)
  have hQ (J : ℕ) : 0 ≤ Q J := by dsimp only [Q]; positivity
  have hRn (J : ℕ) (y : ℝ) :
      ‖backwardMellinRatio d J γ r (initialVerticalPoint (-(1/4)) y)‖ ≤ Q J :=
    norm_backwardMellinRatio_negative_le_factorial d J hγ hr (by rw [re_vertical])
  have hA (J : ℕ) (t y : ℝ) : ‖initialVerticalPoint (1/2) t-farLeftMellinPoint J y‖⁻¹ ≤ 4 := by
    simpa using inv_anti₀ (by norm_num : (0:ℝ) < 1/4) (farLeftMellinGap_norm_ge_one_quarter J t y)
  have hM (J : ℕ) : Continuous (fun p : ℝ × ℝ × ℝ ↦ H J p.1 p.2.1 p.2.2) := by
    have hV : Continuous (farLeftMellinPoint J) := continuous_vertical _
    have hW : Continuous (initialVerticalPoint (1/2)) := continuous_vertical _
    have hR : Continuous (fun y ↦ backwardMellinRatio d J γ r (initialVerticalPoint (-(1/4)) y)) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      have hA := analyticAt_backwardMellinRatio d J γ r (z := initialVerticalPoint (-(1/4)) y)
        (by rw [re_vertical]; norm_num) (by rw [re_vertical]; linarith)
      exact hA.continuousAt.comp_of_eq (continuous_vertical (-(1/4))).continuousAt rfl
    have hS' := hS.comp' (f := fun p : ℝ × ℝ × ℝ ↦ (p.1,p.2.2)) (by fun_prop)
    have hC : Continuous (fun p : ℝ × ℝ × ℝ ↦ initialVerticalPoint (1/2) p.2.1-
        farLeftMellinPoint J p.1) := (hW.comp continuous_snd.fst).sub (hV.comp continuous_fst)
    have hC₀ (p : ℝ × ℝ × ℝ) : initialVerticalPoint (1/2) p.2.1-farLeftMellinPoint J p.1 ≠ 0 :=
      norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/4).trans_le
        (farLeftMellinGap_norm_ge_one_quarter J p.2.1 p.1))
    dsimp only [H]
    simp_rw [farLeftMellinIntegrand_eq d J hγ hr]
    exact ((continuous_const.mul (hR.comp continuous_fst)).mul hS').div hC hC₀
  have hBound (J : ℕ) (y t t' : ℝ) : ‖H J y t t'‖ ≤ (4*Q J)*B t' y := by
    dsimp only [H]
    rw [farLeftMellinIntegrand_eq d J hγ hr,norm_div,norm_mul,norm_mul,
      norm_pow,norm_neg,norm_one,one_pow,one_mul]
    rw [div_eq_mul_inv]
    calc
      _ ≤ (Q J * B t' y)*4 := mul_le_mul
        (mul_le_mul (hRn J y) (hS₀ y t') (norm_nonneg _) (hQ J))
        (hA J t y) (inv_nonneg.mpr (norm_nonneg _)) (mul_nonneg (hQ J) (hB₀ _ _))
      _ = _ := by ring
  refine ⟨D,(hg.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hE).const_mul _,
    fun t' ↦ mul_nonneg (by positivity) (integral_nonneg (hB₀ t')),fun J ↦ ⟨?_,?_⟩⟩
  · have hm : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ H J p.2 p.1.1 p.1.2) :=
      ((hM J).comp' (f := fun p : (ℝ × ℝ) × ℝ ↦ (p.2,p.1.1,p.1.2)) (by fun_prop)).measurable
    exact hm.stronglyMeasurable.integral_prod_right'.measurable.const_mul _
  · intro t t'
    change ‖(-1:ℂ)*P*(∫ y, H J y t t')‖ ≤ Q J * D t'
    rw [norm_mul,norm_mul,norm_neg,norm_one,one_mul]
    calc
      _ ≤ ‖P‖*(∫ y, (4*Q J)*B t' y) :=
        mul_le_mul_of_nonneg_left
          (norm_integral_le_of_norm_le ((hB t').const_mul _) (ae_of_all _ fun y ↦ hBound J y t t'))
          (norm_nonneg _)
      _ = _ := by rw [integral_const_mul]; unfold D; ring

/-- A common nonnegative integrable column envelope for the negative
vertical remainders. -/
theorem exists_farLeftMellinKernel_envelope (d : ℕ) (hd : 4 ≤ d)
    {γ r : ℝ} (hγ : 3/2 ≤ γ) (hr : 0 < r) :
    ∃ D : ℝ → ℝ, Integrable D ∧ (∀ t', 0 ≤ D t') ∧
      ∀ J, Measurable (Function.uncurry (farLeftMellinKernel d γ r J)) ∧
        ∀ t t', ‖farLeftMellinKernel d γ r J t t'‖ ≤ D t' := by
  obtain ⟨D,hD,hD₀,hK⟩ := exists_farLeftMellinKernel_scaled_envelope d hd hγ hr
  let Q (J : ℕ) := r^J/((J.factorial:ℝ)^(2*d))
  have hQ (J : ℕ) : 0 ≤ Q J := by dsimp only [Q]; positivity
  have hQsum : Summable Q := summable_mellin_factorial_bound d (by omega) hr.le
  refine ⟨fun t' ↦ (∑' J, Q J)*D t',hD.const_mul _,fun t' ↦ mul_nonneg (tsum_nonneg hQ) (hD₀ t'),
    fun J ↦ ⟨(hK J).1,fun t t' ↦ ((hK J).2 t t').trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right (hQsum.le_tsum J fun j _ ↦ hQ j) (hD₀ _)

/-- The negative vertical kernel tends pointwise to zero as the contour
moves to the far left. -/
theorem tendsto_farLeftMellinKernel_zero (d : ℕ) (hd : 4 ≤ d)
    {γ r : ℝ} (hγ : 3/2 ≤ γ) (hr : 0 < r) (t t' : ℝ) :
    Tendsto (fun J : ℕ ↦ farLeftMellinKernel d γ r J t t') atTop (𝓝 0) := by
  obtain ⟨D,_,_,hK⟩ := exists_farLeftMellinKernel_scaled_envelope d hd hγ hr
  have hQ := summable_mellin_factorial_bound d (by omega) hr.le
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun J ↦ (hK J).2 t t')
    (by simpa only [zero_mul] using hQ.tendsto_atTop_zero.mul_const (D t'))

end HalfSpaceKPZ.Polymer

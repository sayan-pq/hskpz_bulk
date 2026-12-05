module

public import HalfSpaceKPZ.Polymer.ACQInitialMixedEnvelope

import HalfSpaceKPZ.Polymer.ComplexSineStripBound

/-! # Joint continuity of the initial Mellin kernels -/

public section

open Filter MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

private theorem initialVerticalPoint_real (a y : ℝ) : (initialVerticalPoint a y).re = a := by
  simp [initialVerticalPoint,Complex.add_re,Complex.mul_re]

/-- Each signed initial branch is jointly continuous in the two heights.
Centering the integration variable at the second height gives a single
integrable bound valid at every pair of heights. -/
theorem continuous_initialMellinBranchKernel (d : ℕ) (hd : 4 ≤ d) {γ : ℝ}
    (hγ : 3/2 ≤ γ) (r : ℝ) (e : Bool) :
    Continuous (Function.uncurry (initialMellinBranchKernel d γ r e)) := by
  let a := initialMellinBranchPosition e
  let F := logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
  let w := initialVerticalPoint (1/2)
  let v := initialVerticalPoint a
  let u := initialVerticalPoint (1/4)
  let V (z : (ℝ × ℝ) × ℝ) := v (z.1.2-z.2)
  let W (z : (ℝ × ℝ) × ℝ) := w z.1.2
  let Q (z : (ℝ × ℝ) × ℝ) := w z.1.1
  let H (z : (ℝ × ℝ) × ℝ) :=
    logGammaContourPair (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r (W z) (Q z) (V z)
  have ha : a ∈ Icc (-(1/4)) (1/4) := by
    cases e <;> norm_num [a,initialMellinBranchPosition]
  have ha₀ : a ≠ 0 := by cases e <;> norm_num [a,initialMellinBranchPosition]
  have hv (y : ℝ) : (v y).re = a := initialVerticalPoint_real _ _
  have hw (t : ℝ) : (w t).re = 1/2 := initialVerticalPoint_real _ _
  have hF (b : ℝ) (hb : b ∈ Icc (-(1/4)) (1/2)) :
      Continuous (F ∘ initialVerticalPoint b) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have h :=
      differentiableAt_logGammaMellinFactor_of_strip (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
        (initialVerticalPoint b y)
        (fun _ ↦ by rw [initialVerticalPoint_real]; linarith [hb.2])
        (fun _ ↦ by rw [initialVerticalPoint_real]; norm_num; linarith [hb.1])
    exact h.continuousAt.comp (show Continuous (initialVerticalPoint b) by
      unfold initialVerticalPoint; fun_prop).continuousAt
  have hFv (y : ℝ) : F (v y) ≠ 0 :=
    logGammaMellinFactor_ne_zero_of_strip _ _ r _
      (fun _ ↦ by rw [hv]; linarith [ha.2])
      (fun _ ↦ by rw [hv]; norm_num; linarith [ha.1])
      (fun _ he ↦ ha₀ (by
        have hh := congrArg Complex.re he
        simpa only [hv,Complex.ofReal_zero,Complex.zero_re] using hh))
  have hSep (y t : ℝ) : 1/4 ≤ ‖w t-v y‖ := by
    have h := Complex.abs_re_le_norm (w t-v y)
    rw [Complex.sub_re,hw,hv] at h
    linarith only [ha.2,(le_abs_self ((1/2:ℝ)-a)).trans h]
  have hDiff (z : (ℝ × ℝ) × ℝ) : (V z-W z).re ∈ Icc (-(3/4)) (-(1/4)) := by
    change (v (z.1.2-z.2)-w z.1.2).re ∈ _
    rw [Complex.sub_re,hv,hw]
    exact ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have hSin₀ (z : (ℝ × ℝ) × ℝ) : Complex.sin ((π:ℂ)*(V z-W z)) ≠ 0 := by
    refine complex_sin_pi_mul_ne_zero_of_strip
      (by linarith [(hDiff z).1]) (by linarith [(hDiff z).2]) ?_
    intro hc
    have h := (hDiff z).2
    rw [hc,Complex.zero_re] at h
    linarith
  have hH : Continuous H := by
    have cV : Continuous V := by unfold V v initialVerticalPoint; fun_prop
    have cW : Continuous W := by unfold W w initialVerticalPoint; fun_prop
    have cQ : Continuous Q := by unfold Q w initialVerticalPoint; fun_prop
    have cFV : Continuous (F ∘ V) :=
      (hF a ⟨ha.1,ha.2.trans (by norm_num)⟩).comp
        (continuous_fst.snd.sub continuous_snd)
    have cFW : Continuous (F ∘ W) := (hF (1/2) (by norm_num)).comp continuous_fst.snd
    change Continuous (fun z ↦ ((π:ℂ)/Complex.sin ((π:ℂ)*(V z-W z)))*F (W z) /
      (F (V z)*(Q z-V z)))
    exact ((continuous_const.div (Complex.continuous_sin.comp
      (continuous_const.mul (cV.sub cW))) hSin₀).mul cFW).div
      (cFV.mul (cQ.sub cV)) (fun z ↦ mul_ne_zero (hFv (z.1.2-z.2))
        (norm_ne_zero_iff.mp ((by norm_num : 0 < (1/4:ℝ)).trans_le (hSep _ _)).ne'))
  have hd' : 1 ≤ (d:ℝ)*(1/4) := by
    have h : (4:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨g,C,_,hg,hC,hCI,_,_,hRatio⟩ := exists_homogeneousMellin_parallel_ratio_envelope
    d (a := 1/4) (b := 1/4) (δ := 1/4) (by norm_num) le_rfl (by norm_num)
    (show (1/4:ℝ)+(1/4) < γ by linarith) hd' r
  let M := 1+|exp (log r/2)*((Real.Gamma (γ-1/4)/Real.Gamma (γ+1/4))*
    (Real.Gamma (3/4)/Real.Gamma (5/4)))^d|
  have hM : 0 ≤ M := by unfold M; positivity
  have hR (y : ℝ) : ‖F (u y)/F (v y)‖ ≤ M := by
    cases e
    · exact (norm_initialMellinFactor_right_over_left_le d hγ r y).trans (by
        unfold M
        linarith only [le_abs_self (exp (log r/2)*
          ((Real.Gamma (γ-1/4)/Real.Gamma (γ+1/4))*(Real.Gamma (3/4)/Real.Gamma (5/4)))^d)])
    · change ‖F (u y)/F (u y)‖ ≤ M
      have hU : F (u y) ≠ 0 := hFv y
      rw [div_self hU,norm_one]
      exact le_add_of_nonneg_right (abs_nonneg _)
  have hU (y : ℝ) : F (u y) ≠ 0 :=
    (homogeneousMellin_holomorphic_ne_zero_on_positive_strip (d := d) γ r
      (z := u y) (by rw [initialVerticalPoint_real]; norm_num)
      (by rw [initialVerticalPoint_real]; linarith)).2
  obtain ⟨S,hS,hSin⟩ := exists_norm_inv_sin_pi_mul_bound_Icc (a := -(3/4)) (b := -(1/4))
    (by norm_num) (by norm_num) (by norm_num)
  let E (s : ℝ) := (4*π*S*M)*(C s*exp (-π*|s|))
  have hEI : Integrable E := hCI.const_mul _
  have hHE (z : (ℝ × ℝ) × ℝ) : ‖H z‖ ≤ E z.2 := by
    let y := z.1.2-z.2
    have hWt : W z = ((1/4:ℝ):ℂ)+(y:ℂ)*Complex.I + (((1/4:ℝ):ℂ)+(z.2:ℂ)*Complex.I) := by
      unfold W w initialVerticalPoint y
      push_cast
      norm_num
      ring
    have hR₁ : ‖F (W z)/F (u y)‖ ≤ C z.2*g y := by
      rw [hWt]
      exact hRatio _ ⟨le_rfl,le_rfl⟩ y z.2
    have hR₂ : ‖F (W z)/F (V z)‖ ≤ C z.2*M := by
      change ‖F (W z)/F (v y)‖ ≤ _
      rw [show F (W z)/F (v y) = (F (W z)/F (u y))*(F (u y)/F (v y)) by
        field_simp [hU y],norm_mul]
      have hg' := mul_le_mul_of_nonneg_left (hg y).2 (hC z.2)
      rw [mul_one] at hg'
      exact mul_le_mul (hR₁.trans hg') (hR y) (norm_nonneg _) (hC _)
    have hIm : (V z-W z).im = -z.2 := by
      simp [V,W,v,w,initialVerticalPoint,Complex.sub_im,Complex.add_im,Complex.mul_im]
    have hS' := hSin (V z-W z) (hDiff z)
    rw [hIm,abs_neg,norm_inv] at hS'
    have hCau : ‖Q z-V z‖⁻¹ ≤ 4 := by
      simpa using inv_anti₀ (by norm_num : (0:ℝ) < 1/4) (hSep y z.1.1)
    change ‖((π:ℂ)/Complex.sin ((π:ℂ)*(V z-W z)))*F (W z) /
      (F (V z)*(Q z-V z))‖ ≤ _
    rw [show ((π:ℂ)/Complex.sin ((π:ℂ)*(V z-W z)))*F (W z) /
      (F (V z)*(Q z-V z)) =
      ((π:ℂ)/Complex.sin ((π:ℂ)*(V z-W z)))*(F (W z)/F (V z))*(Q z-V z)⁻¹ by
      simp only [div_eq_mul_inv,mul_inv]; ring,
      norm_mul,norm_mul,norm_div,norm_inv,Complex.norm_of_nonneg pi_pos.le]
    calc
      _ ≤ (π*(S*exp (-π*|z.2|)))*(C z.2*M)*4 := by
        rw [div_eq_mul_inv]
        have hzC := hC z.2
        gcongr
      _ = _ := by unfold E; ring
  have hCont : Continuous (fun p : ℝ × ℝ ↦ ∫ s, H (p,s)) := by
    refine continuous_of_dominated (bound := E) ?_ ?_ hEI ?_
    · intro p
      exact (hH.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro p
      exact ae_of_all _ fun s ↦ hHE (p,s)
    · exact ae_of_all _ fun s ↦ hH.comp (continuous_id.prodMk continuous_const)
  have hEq (p : ℝ × ℝ) :
      initialMellinBranchKernel d γ r e p.1 p.2 =
        (if e then 1 else -1)*(2*(π:ℂ))⁻¹^2*(∫ s, H (p,s)) := by
    change (if e then 1 else -1)*(2*(π:ℂ))⁻¹^2*(∫ y : ℝ,
      logGammaContourPair (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r (w p.2) (w p.1) (v y)) = _
    let T : ℝ ≃ᵐ ℝ :=
      { toFun := fun s ↦ p.2-s
        invFun := fun y ↦ p.2-y
        left_inv := by intro s; ring
        right_inv := by intro y; ring
        measurable_toFun := by
          change Measurable (fun s : ℝ ↦ p.2-s)
          fun_prop
        measurable_invFun := by
          change Measurable (fun y : ℝ ↦ p.2-y)
          fun_prop }
    have hT : MeasurePreserving T volume volume := by
      change MeasurePreserving (fun s : ℝ ↦ p.2-s) volume volume
      simpa only [Function.comp_def,sub_eq_add_neg] using
        (measurePreserving_add_left volume p.2).comp (Measure.measurePreserving_neg volume)
    rw [← hT.integral_comp' (fun y ↦
      logGammaContourPair (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r (w p.2) (w p.1) (v y))]
    rfl
  unfold Function.uncurry
  simp_rw [hEq]
  exact continuous_const.mul hCont

/-- The pure right kernel is the positive branch of the initial split. -/
theorem initialHomogeneousRightMellinKernel_eq_branch (d : ℕ) (γ r : ℝ) :
    homogeneousRightMellinKernel d γ r (1/4) (1/4) = initialMellinBranchKernel d γ r true := by
  funext t t'
  unfold initialMellinBranchKernel homogeneousRightMellinKernel initialMellinBranchPosition
    initialVerticalPoint
  have h : (1/4:ℝ)+1/4 = 1/2 := by norm_num
  simp only [ite_true,one_mul,h]

/-- The two signed branch kernels sum to the initial split kernel. -/
theorem initialHomogeneousSplitKernel_eq_branches (n : ℕ) (γ r : ℝ) :
    initialHomogeneousSplitKernel n γ r = fun t t' ↦
      initialMellinBranchKernel (n+1) γ r true t t' +
        initialMellinBranchKernel (n+1) γ r false t t' := by
  funext t t'
  unfold initialHomogeneousSplitKernel initialMellinBranchKernel initialMellinBranchPosition
    initialVerticalPoint
  simp only [ite_true,Bool.false_eq_true,ite_false,one_mul,neg_one_mul,mul_sub,Complex.ofReal_neg]
  ring

/-- Joint continuity of the pure right initial Mellin kernel. -/
theorem continuous_initialHomogeneousRightMellinKernel (d : ℕ) (hd : 4 ≤ d)
    {γ : ℝ} (hγ : 3/2 ≤ γ) (r : ℝ) :
    Continuous (Function.uncurry (homogeneousRightMellinKernel d γ r (1/4) (1/4))) := by
  rw [initialHomogeneousRightMellinKernel_eq_branch]
  exact continuous_initialMellinBranchKernel d hd hγ r true

/-- Joint continuity of the initial signed Mellin kernel. -/
theorem continuous_initialHomogeneousSplitKernel (n : ℕ) (hd : 4 ≤ n+1)
    {γ : ℝ} (hγ : 3/2 ≤ γ) (r : ℝ) :
    Continuous (Function.uncurry (initialHomogeneousSplitKernel n γ r)) := by
  rw [initialHomogeneousSplitKernel_eq_branches]
  exact (continuous_initialMellinBranchKernel (n+1) hd hγ r true).add
    (continuous_initialMellinBranchKernel (n+1) hd hγ r false)

/-- A common integrable column envelope bounds the initial signed kernel
and the pure right kernel. -/
theorem exists_initialHomogeneousSplitRightMellinKernel_envelope (n : ℕ) (hd : 4 ≤ n+1)
    {γ : ℝ} (hγ : 3/2 ≤ γ) (r : ℝ) :
    ∃ D : ℝ → ℝ, Integrable D ∧ (∀ y, 0 ≤ D y) ∧ ∀ y y',
      ‖initialHomogeneousSplitKernel n γ r y y'‖ ≤ D y' ∧
      ‖homogeneousRightMellinKernel (n+1) γ r (1/4) (1/4) y y'‖ ≤ D y' := by
  obtain ⟨D,hD,hD₀,hK⟩ := exists_initialMellinBranchKernel_envelope (n+1) hd hγ r
  refine ⟨fun y ↦ D y+D y,hD.add hD,fun y ↦ add_nonneg (hD₀ y) (hD₀ y),fun y y' ↦ ?_⟩
  rw [initialHomogeneousSplitKernel_eq_branches,initialHomogeneousRightMellinKernel_eq_branch]
  exact ⟨(norm_add_le _ _).trans (add_le_add ((hK true).2 y y') ((hK false).2 y y')),
    ((hK true).2 y y').trans (le_add_of_nonneg_right (hD₀ y'))⟩

end HalfSpaceKPZ.Polymer

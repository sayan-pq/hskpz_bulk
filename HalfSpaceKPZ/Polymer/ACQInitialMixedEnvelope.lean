module

public import HalfSpaceKPZ.Polymer.ACQParallelMellinEnvelope
public import HalfSpaceKPZ.Polymer.ACQInitialContourSplit
public import HalfSpaceKPZ.Polymer.ACQParallelMellinFredholm
public import HalfSpaceKPZ.Polymer.FredholmTwoBranch
import HalfSpaceKPZ.Polymer.ComplexSineStripBound
import Mathlib.Analysis.Convolution

/-! # Absolute envelopes for the two branches of the initial Mellin contour -/

public section

open Finset MeasureTheory Real
open scoped ComplexConjugate Convolution

namespace HalfSpaceKPZ.Polymer

@[expose] noncomputable def initialVerticalPoint (x y : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*Complex.I

private theorem re_initialVerticalPoint (x y : ℝ) : (initialVerticalPoint x y).re = x := by
  simp [initialVerticalPoint,Complex.add_re,Complex.mul_re]

private theorem initialVerticalPoint_ne_zero {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    initialVerticalPoint x y ≠ 0 := fun h ↦ hx (by simpa [re_initialVerticalPoint] using congrArg Complex.re h)

private theorem norm_initialVerticalPoint_neg (x y : ℝ) :
    ‖initialVerticalPoint (-x) y‖ = ‖initialVerticalPoint x y‖ := by
  rw [show initialVerticalPoint (-x) y = -conj (initialVerticalPoint x y) by
    simp only [initialVerticalPoint,Complex.ofReal_neg,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg]; ring,
    norm_neg,Complex.norm_conj]

private theorem norm_Gamma_initialVertical_ratio_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (y : ℝ) :
    ‖Complex.Gamma (initialVerticalPoint a y)‖/‖Complex.Gamma (initialVerticalPoint b y)‖ ≤
      Real.Gamma a/Real.Gamma b := by
  have hb := ha.trans_le hab
  have hN : 0 < ‖Complex.Gamma (initialVerticalPoint b y)‖ := norm_pos_iff.mpr
    (Complex.Gamma_ne_zero_of_re_pos (by rw [re_initialVerticalPoint]; exact hb))
  have h := (div_le_div_iff₀ (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb)).mp
    (norm_Gamma_vertical_div_Gamma_le ha hab y)
  apply (div_le_div_iff₀ hN (Real.Gamma_pos_of_pos hb)).mpr
  unfold initialVerticalPoint
  rw [mul_comm (Real.Gamma a)]
  exact h

private theorem norm_Gamma_negative_quarter_over_positive_le (y : ℝ) :
    ‖Complex.Gamma (initialVerticalPoint (-(1/4)) y)‖ /
        ‖Complex.Gamma (initialVerticalPoint (1/4) y)‖ ≤ Real.Gamma (3/4) / Real.Gamma (5/4) := by
  let v := initialVerticalPoint (-(1/4)) y
  let u := initialVerticalPoint (1/4) y
  have hv₀ : v ≠ 0 := initialVerticalPoint_ne_zero (by norm_num) y
  have hu₀ : u ≠ 0 := initialVerticalPoint_ne_zero (by norm_num) y
  have hEq : ‖Complex.Gamma v‖ / ‖Complex.Gamma u‖ =
      ‖Complex.Gamma (v+1)‖ / ‖Complex.Gamma (u+1)‖ := by
    rw [Complex.Gamma_add_one _ hv₀,Complex.Gamma_add_one _ hu₀,norm_mul,norm_mul,
      show ‖v‖ = ‖u‖ from norm_initialVerticalPoint_neg _ _]
    field_simp [norm_ne_zero_iff.mpr hu₀]
  rw [hEq,show v+1 = initialVerticalPoint (3/4) y by unfold v initialVerticalPoint; norm_num; ring,
    show u+1 = initialVerticalPoint (5/4) y by unfold u initialVerticalPoint; norm_num; ring]
  exact norm_Gamma_initialVertical_ratio_le (a := 3/4) (b := 5/4) (by norm_num) (by norm_num) y

/-- The Mellin factor on the positive initial branch is bounded by a
constant times the factor on the negative branch at the same height. -/
theorem norm_initialMellinFactor_right_over_left_le (d : ℕ) {γ : ℝ} (hγ : 3/2 ≤ γ) (r y : ℝ) :
    let F := logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
    ‖F (initialVerticalPoint (1/4) y)/F (initialVerticalPoint (-(1/4)) y)‖ ≤
      exp (log r/2)*((Real.Gamma (γ-1/4)/Real.Gamma (γ+1/4))*
        (Real.Gamma (3/4)/Real.Gamma (5/4)))^d := by
  intro F
  let u := initialVerticalPoint (1/4) y
  let v := initialVerticalPoint (-(1/4)) y
  let G (z : ℂ) := ‖Complex.Gamma z‖
  have hv₀ : v ≠ 0 := initialVerticalPoint_ne_zero (by norm_num) y
  have hγv : 0 < ((γ:ℂ)-v).re := by rw [Complex.sub_re,Complex.ofReal_re,re_initialVerticalPoint]; linarith
  have hv₁ : 0 < (v+1).re := by rw [Complex.add_re,Complex.one_re,re_initialVerticalPoint]; norm_num
  have hΓv : Complex.Gamma v ≠ 0 := by
    intro h
    apply Complex.Gamma_ne_zero_of_re_pos hv₁
    rw [Complex.Gamma_add_one v hv₀,h,mul_zero]
  have hΓu : Complex.Gamma u ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rw [re_initialVerticalPoint]; norm_num)
  have hA : G ((γ:ℂ)-u)/G ((γ:ℂ)-v) ≤ Real.Gamma (γ-1/4)/Real.Gamma (γ+1/4) := by
    have hC (x : ℝ) : (γ:ℂ)-initialVerticalPoint x y = initialVerticalPoint (γ-x) (-y) := by
      unfold initialVerticalPoint
      push_cast
      ring
    simp only [u,v,G,hC,sub_neg_eq_add]
    exact norm_Gamma_initialVertical_ratio_le (a := γ-1/4) (b := γ+1/4) (by linarith) (by linarith) (-y)
  have hB : G v/G u ≤ Real.Gamma (3/4)/Real.Gamma (5/4) := norm_Gamma_negative_quarter_over_positive_le y
  have hC₀ : 0 ≤ Real.Gamma (γ-1/4)/Real.Gamma (γ+1/4) :=
    div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos (by linarith)).le
  have he (x : ℝ) : ‖Complex.exp ((log r:ℂ)*initialVerticalPoint x y)‖ = exp (log r*x) := by
    rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,re_initialVerticalPoint,Complex.ofReal_im,zero_mul,sub_zero]
  have hF (x : ℝ) : ‖F (initialVerticalPoint x y)‖ =
      exp (log r*x)*(G ((γ:ℂ)-initialVerticalPoint x y))^d*(G (initialVerticalPoint x y))⁻¹^d := by
    unfold F logGammaMellinFactor
    simp only [prod_const,card_univ,Fintype.card_fin,Complex.ofReal_zero,sub_zero,norm_mul,norm_pow,
      norm_inv,he,G]
  have hExp : exp (log r*(1/4))/exp (log r*(-(1/4))) = exp (log r/2) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [norm_div,hF,hF]
  change (exp (log r*(1/4))*(G ((γ:ℂ)-u))^d*(G u)⁻¹^d) /
    (exp (log r*(-(1/4)))*(G ((γ:ℂ)-v))^d*(G v)⁻¹^d) ≤ _
  calc
    _ = exp (log r/2)*(G ((γ:ℂ)-u)/G ((γ:ℂ)-v)*(G v/G u))^d := by
      rw [← hExp,mul_pow,div_pow,div_pow,inv_pow,inv_pow]
      have hΓγv : G ((γ:ℂ)-v) ≠ 0 := norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hγv)
      field_simp [exp_ne_zero,norm_ne_zero_iff.mpr hΓu,norm_ne_zero_iff.mpr hΓv,hΓγv]
    _ ≤ _ := by gcongr

@[expose] noncomputable def initialMellinBranchPosition (e : Bool) : ℝ := if e then 1/4 else -(1/4)

/-- One signed term of the initial contour split, indexed by its branch. -/
@[expose] noncomputable def initialMellinBranchKernel (d : ℕ) (γ r : ℝ) (e : Bool) (t t' : ℝ) : ℂ :=
  (if e then 1 else -1)*(2*(π:ℂ))⁻¹^2*∫ y : ℝ,
    logGammaContourPair (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
      (initialVerticalPoint (1/2) t') (initialVerticalPoint (1/2) t)
      (initialVerticalPoint (initialMellinBranchPosition e) y)

/-- Both signed branches admit a common measurable, integrable column
envelope on the original contours. -/
theorem exists_initialMellinBranchKernel_envelope (d : ℕ) (hd : 4 ≤ d) {γ : ℝ} (hγ : 3/2 ≤ γ)
    (r : ℝ) : ∃ D : ℝ → ℝ, Integrable D ∧ (∀ t, 0 ≤ D t) ∧
      ∀ e : Bool, Measurable (Function.uncurry (initialMellinBranchKernel d γ r e)) ∧
        ∀ t t', ‖initialMellinBranchKernel d γ r e t t'‖ ≤ D t' := by
  let F := logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
  let u := initialVerticalPoint (1/4)
  let w := initialVerticalPoint (1/2)
  let v (e : Bool) := initialVerticalPoint (initialMellinBranchPosition e)
  let P := (2*(π:ℂ))⁻¹^2
  let U := exp (log r/2)*((Real.Gamma (γ-1/4)/Real.Gamma (γ+1/4))*
    (Real.Gamma (3/4)/Real.Gamma (5/4)))^d
  let H (e : Bool) (y t t' : ℝ) :=
    ((π:ℂ)/Complex.sin ((π:ℂ)*(v e y-w t')))*(F (w t')/F (v e y))/(w t-v e y)
  have hv (e : Bool) (y : ℝ) : (v e y).re = initialMellinBranchPosition e := re_initialVerticalPoint _ _
  have hw (t : ℝ) : (w t).re = 1/2 := re_initialVerticalPoint _ _
  have hPos (e : Bool) : initialMellinBranchPosition e ∈ Set.Icc (-(1/4)) (1/4) := by
    cases e <;> norm_num [initialMellinBranchPosition]
  have hF (x y : ℝ) (hx : x ∈ Set.Icc (-(1/4)) (1/2)) : ContinuousAt F (initialVerticalPoint x y) := by
    apply (differentiableAt_logGammaMellinFactor_of_strip _ _ r _ ?_ ?_).continuousAt
    · intro j
      rw [re_initialVerticalPoint]; linarith [hx.2]
    · intro j
      rw [re_initialVerticalPoint]; norm_num; linarith [hx.1]
  have hFn (x y : ℝ) (hx : x ∈ Set.Icc (-(1/4)) (1/2)) (hx₀ : x ≠ 0) : F (initialVerticalPoint x y) ≠ 0 := by
    apply logGammaMellinFactor_ne_zero_of_strip _ _ r _ ?_ ?_ ?_
    · intro j
      rw [re_initialVerticalPoint]; linarith [hx.2]
    · intro j
      rw [re_initialVerticalPoint]; norm_num; linarith [hx.1]
    · intro j
      simpa using initialVerticalPoint_ne_zero hx₀ y
  have hVn (e : Bool) (y : ℝ) : F (v e y) ≠ 0 := hFn _ _
    ⟨(hPos e).1,(hPos e).2.trans (by norm_num)⟩ (by cases e <;> norm_num [initialMellinBranchPosition])
  have hUn (y : ℝ) : F (u y) ≠ 0 := hVn true y
  have hRatio (e : Bool) (y : ℝ) : ‖F (u y)/F (v e y)‖ ≤ 1+|U| := by
    cases e
    · exact (norm_initialMellinFactor_right_over_left_le d hγ r y).trans (by dsimp only [U]; linarith [le_abs_self U])
    · change ‖F (u y)/F (u y)‖ ≤ _
      rw [div_self (hUn y),norm_one]
      linarith [abs_nonneg U]
  have hγ' : (1/4:ℝ)+(1/4) < γ := by linarith
  have hd' : (1:ℝ) ≤ (d:ℝ)*(1/4) := by
    have h : (4:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨g,C,hg,hg₀,hC,hCI,_,_,hEnv⟩ := exists_homogeneousMellin_parallel_ratio_envelope d
    (a := 1/4) (b := 1/4) (δ := 1/4) (by norm_num) le_rfl (by norm_num) hγ' hd' r
  obtain ⟨S,hS,hSin⟩ := exists_norm_inv_sin_pi_mul_bound_Icc (a := -(3/4)) (b := -(1/4))
    (by norm_num) (by norm_num) (by norm_num)
  let E (s : ℝ) := (4*π*S*(1+|U|))*(C s*exp (-π*|s|))
  have hE : Integrable E := hCI.const_mul _
  have hE₀ (s : ℝ) : 0 ≤ E s := by have := hC s; unfold E; positivity
  let D (t : ℝ) := ‖P‖*(∫ y, g y*E (t-y))
  have hD : Integrable D := (hg.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hE).const_mul _
  have hD₀ (t : ℝ) : 0 ≤ D t := mul_nonneg (norm_nonneg _) (integral_nonneg fun y ↦ mul_nonneg (hg₀ y).1 (hE₀ _))
  have hDiff (e : Bool) (y t : ℝ) : (v e y-w t).re ∈ Set.Icc (-(3/4)) (-(1/4)) := by
    rw [Complex.sub_re,hv,hw]
    exact ⟨by linarith [(hPos e).1],by linarith [(hPos e).2]⟩
  have hB (e : Bool) (y t : ℝ) : 1/4 ≤ ‖w t-v e y‖ := by
    have h := Complex.abs_re_le_norm (w t-v e y)
    rw [Complex.sub_re,hw,hv] at h
    exact (by linarith [(hPos e).2] : (1/4:ℝ) ≤ 1/2-initialMellinBranchPosition e).trans ((le_abs_self _).trans h)
  have hM (e : Bool) : Continuous (fun p : ℝ × ℝ × ℝ ↦ H e p.1 p.2.1 p.2.2) := by
    have hvC : Continuous (v e) := by unfold v initialVerticalPoint; fun_prop
    have hwC : Continuous w := by unfold w initialVerticalPoint; fun_prop
    have hFc (x : ℝ) (hx : x ∈ Set.Icc (-(1/4)) (1/2)) : Continuous (F ∘ initialVerticalPoint x) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      exact (hF x y hx).comp (by unfold initialVerticalPoint; fun_prop)
    have hFv : Continuous (fun p : ℝ × ℝ × ℝ ↦ F (v e p.1)) :=
      (hFc _ ⟨(hPos e).1,(hPos e).2.trans (by norm_num)⟩).comp continuous_fst
    have hFw : Continuous (fun p : ℝ × ℝ × ℝ ↦ F (w p.2.2)) :=
      (hFc _ (by norm_num)).comp continuous_snd.snd
    have hSin₀ (y t : ℝ) : Complex.sin ((π:ℂ)*(v e y-w t)) ≠ 0 :=
      complex_sin_pi_mul_ne_zero_of_strip (by linarith [(hDiff e y t).1]) (by linarith [(hDiff e y t).2])
        (fun he ↦ by have h := (hDiff e y t).2; rw [he,Complex.zero_re] at h; linarith)
    exact (((continuous_const.div ((Complex.continuous_sin).comp (continuous_const.mul
      ((hvC.comp continuous_fst).sub (hwC.comp continuous_snd.snd)))) (fun p ↦ hSin₀ p.1 p.2.2)).mul
      (hFw.div hFv (fun p ↦ hVn e p.1))).div ((hwC.comp continuous_snd.fst).sub (hvC.comp continuous_fst))
        (fun p ↦ norm_ne_zero_iff.mp ((by norm_num : 0 < (1/4:ℝ)).trans_le (hB e p.1 p.2.1)).ne'))
  have hHv (e : Bool) (y t t' : ℝ) : ‖H e y t t'‖ ≤ g y*E (t'-y) := by
    have hS' := hSin (v e y-w t') (hDiff e y t')
    have hi : (v e y-w t').im = y-t' := by
      simp [v,w,initialVerticalPoint,Complex.sub_im,Complex.add_im,Complex.mul_im]
    rw [hi,abs_sub_comm] at hS'
    have hW : w t' = ((1/4:ℝ):ℂ)+(y:ℂ)*Complex.I + (((1/4:ℝ):ℂ)+((t'-y:ℝ):ℂ)*Complex.I) := by
      unfold w initialVerticalPoint; push_cast; norm_num; ring
    have hR : ‖F (w t')/F (u y)‖ ≤ C (t'-y)*g y := by
      rw [hW]
      exact hEnv _ ⟨le_rfl,le_rfl⟩ _ _
    have hR' : ‖F (w t')/F (v e y)‖ ≤ (C (t'-y)*g y)*(1+|U|) := by
      rw [show F (w t')/F (v e y) = (F (w t')/F (u y))*(F (u y)/F (v e y)) by field_simp [hUn y],norm_mul]
      exact mul_le_mul hR (hRatio e y) (norm_nonneg _) (mul_nonneg (hC _) (hg₀ y).1)
    have hR₀ : 0 ≤ C (t'-y)*g y*(1+|U|) := by
      exact mul_nonneg (mul_nonneg (hC _) (hg₀ _).1) (by positivity)
    unfold H
    rw [norm_div,norm_mul,norm_div,Complex.norm_of_nonneg pi_pos.le]
    have hCau : ‖w t-v e y‖⁻¹ ≤ 4 := by
      simpa using inv_anti₀ (by norm_num : (0:ℝ) < 1/4) (hB e y t)
    have hSin' : ‖Complex.sin ((π:ℂ)*(v e y-w t'))‖⁻¹ ≤ S*exp (-π*|t'-y|) := by
      simpa only [norm_inv] using hS'
    calc
      _ = (π*‖Complex.sin ((π:ℂ)*(v e y-w t'))‖⁻¹)*‖F (w t')/F (v e y)‖*‖w t-v e y‖⁻¹ := by
        simp only [div_eq_mul_inv]
      _ ≤ (π*(S*exp (-π*|t'-y|)))*((C (t'-y)*g y)*(1+|U|))*4 :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hSin' pi_pos.le) hR' (norm_nonneg _) (by positivity))
          hCau (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
      _ = _ := by unfold E; ring
  have hH (e : Bool) (t t' : ℝ) : Integrable (fun y ↦ H e y t t') := by
    have hI : Integrable (fun y ↦ E (t'-y)) := by
      simpa only [Function.comp_def,sub_eq_add_neg] using
        ((measurePreserving_add_left volume t').comp (Measure.measurePreserving_neg volume)).integrable_comp_of_integrable hE
    refine hI.mono' ((hM e).comp' (f := fun y ↦ (y,t,t')) (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ (hHv e y t t').trans ?_)
    exact mul_le_of_le_one_left (hE₀ _) (hg₀ y).2
  have hK (e : Bool) (t t' : ℝ) : initialMellinBranchKernel d γ r e t t' =
      (if e then 1 else -1)*P*(∫ y, H e y t t') := by
    change (if e then 1 else -1)*P*(∫ y, logGammaContourPair (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
      (w t') (w t) (v e y)) = _
    congr 1
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      unfold H logGammaContourPair; simp only [F,v,w,div_eq_mul_inv,mul_inv]; ring)
  refine ⟨D,hD,hD₀,fun e ↦ ⟨?_,?_⟩⟩
  · have hm : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ H e p.2 p.1.1 p.1.2) :=
      ((hM e).comp' (f := fun p : (ℝ × ℝ) × ℝ ↦ (p.2,p.1.1,p.1.2)) (by fun_prop)).measurable
    unfold Function.uncurry
    simp_rw [hK]
    exact hm.stronglyMeasurable.integral_prod_right'.measurable.const_mul _
  · intro t t'
    rw [hK,norm_mul,norm_mul,show ‖(if e then (1:ℂ) else -1)‖ = 1 by cases e <;> simp,one_mul]
    refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le ?_ (ae_of_all _ fun y ↦ hHv e y t t'))
      (norm_nonneg _)
    have hI : Integrable (fun y ↦ E (t'-y)) := by
      simpa only [Function.comp_def,sub_eq_add_neg] using
        ((measurePreserving_add_left volume t').comp (Measure.measurePreserving_neg volume)).integrable_comp_of_integrable hE
    exact hI.mono' (hg.aestronglyMeasurable.mul hI.aestronglyMeasurable) (ae_of_all _ fun y ↦ by
      change ‖g y*E (t'-y)‖ ≤ E (t'-y)
      rw [Real.norm_of_nonneg (mul_nonneg (hg₀ y).1 (hE₀ _))]
      exact mul_le_of_le_one_left (hE₀ _) (hg₀ y).2)

set_option maxHeartbeats 600000 in
/-- The initial coefficient minus the pure-right coefficient is exactly
the sum over assignments with at least one negative-line column. -/
theorem fredholmPlusTerm_initialSplit_sub_right_eq_mixed (n k : ℕ) (hd : 4 ≤ n+1)
    {γ : ℝ} (hγ : 3/2 ≤ γ) (r : ℝ) :
    fredholmPlusTerm volume (initialHomogeneousSplitKernel n γ r) k -
      fredholmPlusTerm volume (homogeneousRightMellinKernel (n+1) γ r (1/4) (1/4)) k =
      ∑ e : Fin k → Bool with e ≠ (fun _ ↦ true), (k.factorial:ℂ)⁻¹ *
        ∫ y : Fin k → ℝ,
          (Matrix.of fun i j ↦ initialMellinBranchKernel (n+1) γ r (e j) (y i) (y j)).det := by
  let K := initialMellinBranchKernel (n+1) γ r
  let μ : Measure (Fin k → ℝ) := Measure.pi fun _ ↦ volume
  obtain ⟨D,hD,hD₀,hK⟩ := exists_initialMellinBranchKernel_envelope (n+1) hd hγ r
  have hI (e : Fin k → Bool) : Integrable (fun y : Fin k → ℝ ↦
      (Matrix.of fun i j ↦ K (e j) (y i) (y j)).det) μ := by
    have hij (i j : Fin k) : Measurable (fun y : Fin k → ℝ ↦ K (e j) (y i) (y j)) := by
      change Measurable (Function.uncurry (K (e j)) ∘ fun y : Fin k → ℝ ↦ (y i,y j))
      exact (hK (e j)).1.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    have m : Measurable (fun y : Fin k → ℝ ↦ (Matrix.of fun i j ↦ K (e j) (y i) (y j)).det) := by
      have mDet : Measurable (fun A : Matrix (Fin k) (Fin k) ℂ ↦ A.det) :=
        (Continuous.matrix_det continuous_id).measurable
      exact mDet.comp (Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ hij i j)
    refine ((Integrable.fintype_prod (fun _ : Fin k ↦ hD)).const_mul (k.factorial:ℝ)).mono'
      m.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    exact norm_det_le_factorial_mul_prod _ (fun j ↦ D (y j)) (fun i j ↦ (hK (e j)).2 (y i) (y j))
  have hS : initialHomogeneousSplitKernel n γ r = fun t t' ↦ K true t t'+K false t t' := by
    funext t t'
    unfold K initialMellinBranchKernel initialHomogeneousSplitKernel initialMellinBranchPosition initialVerticalPoint
    simp only [ite_true,Bool.false_eq_true,ite_false,one_mul,neg_one_mul,mul_sub,Complex.ofReal_neg]
    ring
  have hR : homogeneousRightMellinKernel (n+1) γ r (1/4) (1/4) = K true := by
    funext t t'
    unfold K initialMellinBranchKernel homogeneousRightMellinKernel initialMellinBranchPosition initialVerticalPoint
    have h : (1/4:ℝ)+1/4 = 1/2 := by norm_num
    simp only [ite_true,one_mul,h]
  rw [hS,hR,fredholmPlusTerm_two_branches_sub_first volume K k hI,← filter_ne',volume_pi]

end HalfSpaceKPZ.Polymer

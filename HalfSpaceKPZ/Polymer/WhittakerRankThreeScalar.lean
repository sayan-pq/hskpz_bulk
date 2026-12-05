module

public import HalfSpaceKPZ.Polymer.WhittakerRankThreeAngular
public import HalfSpaceKPZ.Polymer.WhittakerHalfSquareComplex
public import HalfSpaceKPZ.Polymer.WhittakerRightBoundaryWidthTwo
import HalfSpaceKPZ.Polymer.WhittakerBoundaryDomination
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Scalar ratio coordinates at the rank-three mixed boundary -/

noncomputable section

public section

open Filter MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

/-- The scalar ladder after two adjacent contractions at unit terminal rate.
The variables `x`, `y`, and `z` are logarithms of reciprocal coordinates. -/
@[expose] def whittakerRankThreeLadder (A B C a : ℂ) (h y z x : ℝ) : ℂ :=
  let p := C+a
  Complex.exp (p*(h:ℂ)+A*(x:ℂ)+(B+a)*(y:ℂ)+C*(z:ℂ)
    -B*(log (exp x+exp y):ℂ)-p*(log (exp y+exp z):ℂ)-(B+p)*(log (1+exp h):ℂ)
    -(((1+exp h)*(exp x+exp y)+exp z:ℝ):ℂ))

private def rankThreeRatioRate (h t s : ℝ) : ℝ := (1+exp h)*(1+exp s)+exp t

private def rankThreeRatioWeight (A B C a : ℂ) (h t s : ℝ) : ℂ :=
  let p := C+a
  Complex.exp (p*(h:ℂ)+A*(s:ℂ)+C*(t:ℂ)-B*(log (1+exp s):ℂ)
    -p*(log (1+exp t):ℂ)-(B+p)*(log (1+exp h):ℂ))

private theorem rankThreeLadder_ratio (A B C a : ℂ) (h y t s : ℝ) :
    whittakerRankThreeLadder A B C a h y (t+y) (s+y) =
      rankThreeRatioWeight A B C a h t s *
        complexScaledLogInverseGammaWeight A (rankThreeRatioRate h t s) (-y) := by
  have hX (u : ℝ) : exp (u+y)+exp y = exp y*(1+exp u) := by rw [exp_add]; ring
  have hLog (u : ℝ) : log (exp (u+y)+exp y) = y+log (1+exp u) := by
    rw [hX,log_mul (exp_ne_zero _) (by positivity : 1+exp u ≠ 0),log_exp]
  have hRate : (1+exp h)*(exp (s+y)+exp y)+exp (t+y) = rankThreeRatioRate h t s*exp y := by
    rw [hX,exp_add,rankThreeRatioRate]
    ring
  have hLog' : log (exp y+exp (t+y)) = y+log (1+exp t) := by
    rw [add_comm]
    exact hLog t
  simp only [whittakerRankThreeLadder,rankThreeRatioWeight,complexScaledLogInverseGammaWeight,
    ← Complex.exp_add,hRate,hLog s,hLog',neg_neg]
  congr 1
  push_cast
  ring

private theorem measurePreserving_rankThreeRatioShift :
    MeasurePreserving (fun q : ℝ × (ℝ × ℝ) ↦ (q.1,(q.2.1+q.1,q.2.2+q.1))) volume volume := by
  refine (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun (y : ℝ) (q : ℝ × ℝ) ↦ (q.1+y,q.2+y))
    (by unfold Function.uncurry; fun_prop) (ae_of_all _ fun y ↦ ?_)
  have h := measurePreserving_add_right (volume : Measure ℝ) y
  exact (h.prod h).map_eq

private theorem integral_rankThreeLadder_ratio {A B C a : ℂ} (hA : 0 < A.re)
    (hI : Integrable (fun q : ℝ × (ℝ × (ℝ × ℝ)) ↦
      whittakerRankThreeLadder A B C a q.1 q.2.1 q.2.2.1 q.2.2.2)) :
    (∫ h : ℝ, ∫ y : ℝ, ∫ z : ℝ, ∫ x : ℝ, whittakerRankThreeLadder A B C a h y z x) =
      Complex.Gamma A * ∫ h : ℝ, ∫ t : ℝ, ∫ s : ℝ,
        rankThreeRatioWeight A B C a h t s *
          Complex.exp (-A*(log (rankThreeRatioRate h t s):ℂ)) := by
  let L := whittakerRankThreeLadder A B C a
  let G (h y : ℝ) (q : ℝ × ℝ) := L h y (q.1+y) (q.2+y)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hI.prod_right_ae] with h hh
  have hG : Integrable (fun q : ℝ × (ℝ × ℝ) ↦ G h q.1 q.2) :=
    measurePreserving_rankThreeRatioShift.integrable_comp_of_integrable hh
  have hShift (y : ℝ) : (∫ z : ℝ, ∫ x : ℝ, L h y z x) = ∫ t : ℝ, ∫ s : ℝ, G h y (t,s) := by
    rw [← integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun z ↦ ∫ x : ℝ, L h y z x) y]
    apply integral_congr_ae
    exact ae_of_all _ fun t ↦ (integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun x ↦ L h y (t+y) x) y).symm
  change (∫ y : ℝ, ∫ z : ℝ, ∫ x : ℝ, L h y z x) = _
  simp_rw [hShift]
  have hCollapse : ∀ᵐ y : ℝ, (∫ t : ℝ, ∫ s : ℝ, G h y (t,s)) = ∫ q : ℝ × ℝ, G h y q := by
    filter_upwards [hG.prod_right_ae] with y hy
    exact (integral_prod _ hy).symm
  have hFubini : Integrable (fun q : ℝ × ℝ ↦ ∫ y : ℝ, G h y q) ((volume : Measure ℝ).prod volume) :=
    hG.swap.integral_prod_left
  rw [integral_congr_ae hCollapse,integral_integral_swap (f := G h) hG]
  change (∫ q : ℝ × ℝ, (∫ y : ℝ, G h y q) ∂(volume : Measure ℝ).prod volume) = _
  rw [integral_prod _ hFubini]
  have hGamma (t s : ℝ) : (∫ y : ℝ, G h y (t,s)) =
      Complex.Gamma A * (rankThreeRatioWeight A B C a h t s *
        Complex.exp (-A*(log (rankThreeRatioRate h t s):ℂ))) := by
    change (∫ y : ℝ, whittakerRankThreeLadder A B C a h y (t+y) (s+y)) = _
    simp_rw [rankThreeLadder_ratio,integral_const_mul]
    rw [(Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (Homeomorph.neg ℝ).toMeasurableEquiv.measurableEmbedding
        (complexScaledLogInverseGammaWeight A (rankThreeRatioRate h t s)),
      integral_complexScaledLogInverseGammaWeight hA (show 0 < rankThreeRatioRate h t s by
        unfold rankThreeRatioRate; positivity)]
    ring
  simp_rw [hGamma,integral_const_mul]

private theorem one_sub_sigmoid_eq (s : ℝ) : 1-sigmoid s = (1+exp s)⁻¹ := by
  rw [← sigmoid_neg,sigmoid_def,neg_neg,add_comm]

private theorem sigmoid_eq_exp_div (s : ℝ) : sigmoid s = exp s/(1+exp s) := by
  have h := one_sub_sigmoid_eq s
  field_simp [show 1+exp s ≠ 0 by positivity] at h ⊢
  linarith

private theorem sigmoid_log_coordinates (s : ℝ) :
    log (sigmoid s) = s-log (1+exp s) ∧ log (1-sigmoid s) = -log (1+exp s) := by
  constructor
  · rw [sigmoid_eq_exp_div,log_div (exp_ne_zero _) (show 1+exp s ≠ 0 by positivity),log_exp]
  · rw [one_sub_sigmoid_eq,log_inv]

private def rankThreeLogBeta (u v : ℂ) (s : ℝ) : ℂ :=
  Complex.exp (u*(s:ℂ)-(u+v)*(log (1+exp s):ℂ))

private theorem whittakerBetaDensity_sigmoid (u v : ℂ) (s : ℝ) :
    (sigmoid s*(1-sigmoid s):ℝ) • whittakerBetaDensity u v (sigmoid s) =
      rankThreeLogBeta u v s := by
  have h₁ : Complex.exp (log (sigmoid s):ℂ) = (sigmoid s:ℂ) := by
    rw [← Complex.ofReal_exp,exp_log (sigmoid_pos _)]
  have h₂ : Complex.exp (log (1-sigmoid s):ℂ) = ((1-sigmoid s:ℝ):ℂ) := by
    rw [← Complex.ofReal_exp,exp_log (sub_pos.mpr (sigmoid_lt_one _))]
  rw [Complex.real_smul,Complex.ofReal_mul,← h₁,← h₂,whittakerBetaDensity,← Complex.exp_add,← Complex.exp_add,
    (sigmoid_log_coordinates s).1,(sigmoid_log_coordinates s).2,rankThreeLogBeta]
  congr 1
  push_cast
  ring

private theorem integrable_rankThreeLogBeta {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    Integrable (rankThreeLogBeta u v) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := (univ : Set ℝ))
    MeasurableSet.univ (fun s _ ↦ (hasDerivAt_sigmoid s).hasDerivWithinAt) sigmoid_injective.injOn
    (whittakerBetaDensity u v)
  rw [Set.image_univ,range_sigmoid,integrableOn_univ] at h
  simp_rw [abs_of_pos (mul_pos (sigmoid_pos _) (sub_pos.mpr (sigmoid_lt_one _))),
    whittakerBetaDensity_sigmoid] at h
  exact h.mp (integrableOn_whittakerBetaDensity hu hv)

private theorem integral_norm_rankThreeScale {A : ℂ} (hA : 0 < A.re) {c : ℝ} (hc : 0 < c) :
    (∫ y : ℝ, ‖complexScaledLogInverseGammaWeight A c (-y)‖) =
      ‖Complex.Gamma (A.re:ℂ)‖*exp (-A.re*log c) := by
  rw [(Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).toMeasurableEquiv.measurableEmbedding
    (fun y ↦ ‖complexScaledLogInverseGammaWeight A c y‖)]
  have hReal (y : ℝ) : (‖complexScaledLogInverseGammaWeight A c y‖:ℂ) =
      complexScaledLogInverseGammaWeight (A.re:ℂ) c y := by
    rw [complexScaledLogInverseGammaWeight,Complex.norm_exp,Complex.ofReal_exp,complexScaledLogInverseGammaWeight]
    simp only [Complex.sub_re,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_mul]
  have hNorm (y : ℝ) : ‖complexScaledLogInverseGammaWeight A c y‖ =
      ‖complexScaledLogInverseGammaWeight (A.re:ℂ) c y‖ := by
    rw [← hReal,Complex.norm_of_nonneg (norm_nonneg _)]
  simp_rw [hNorm]
  rw [integral_norm_eq_norm_integral_of_real_nonneg _ (fun y ↦ by rw [← hNorm,hReal]),
    integral_complexScaledLogInverseGammaWeight (show 0 < (A.re:ℂ).re from hA) hc,
    norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,
    mul_zero,sub_zero,mul_comm]
  simp only [Complex.ofReal_re]

private theorem rankThreeRatioWeight_norm_le {A : ℂ} (hA : 0 < A.re) (B C a : ℂ)
    (h t s : ℝ) :
    ‖rankThreeRatioWeight A B C a h t s‖*exp (-A.re*log (rankThreeRatioRate h t s)) ≤
      ‖rankThreeLogBeta (C+a) (A+B) h‖*(‖rankThreeLogBeta C a t‖*‖rankThreeLogBeta A B s‖) := by
  have hLog : log (1+exp h)+log (1+exp s) ≤ log (rankThreeRatioRate h t s) := by
    rw [← log_mul (show 1+exp h ≠ 0 by positivity) (show 1+exp s ≠ 0 by positivity)]
    exact log_le_log (by positivity) (by unfold rankThreeRatioRate; linarith [exp_pos t])
  simp only [rankThreeRatioWeight,rankThreeLogBeta,Complex.norm_exp,← exp_add,exp_le_exp,
    Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  linarith [mul_le_mul_of_nonneg_left hLog hA.le]

/-- Positive real parts give absolute integrability in all four logarithmic
coordinates of the rank-three ladder. -/
theorem integrable_whittakerRankThreeLadder {A B C a : ℂ} (hA : 0 < A.re) (hB : 0 < B.re)
    (hC : 0 < C.re) (ha : 0 < a.re) :
    Integrable (fun q : ℝ × (ℝ × (ℝ × ℝ)) ↦
      whittakerRankThreeLadder A B C a q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let L := whittakerRankThreeLadder A B C a
  let G (h y : ℝ) (q : ℝ × ℝ) := L h y (q.1+y) (q.2+y)
  let γ := ‖Complex.Gamma (A.re:ℂ)‖
  let H (h : ℝ) := ‖rankThreeLogBeta (C+a) (A+B) h‖
  let P (q : ℝ × ℝ) := ‖rankThreeLogBeta C a q.1‖*‖rankThreeLogBeta A B q.2‖
  have hH : Integrable H := (integrable_rankThreeLogBeta
    (show 0 < (C+a).re by simpa only [Complex.add_re] using add_pos hC ha)
    (show 0 < (A+B).re by simpa only [Complex.add_re] using add_pos hA hB)).norm
  have hP : Integrable P := (integrable_rankThreeLogBeta hC ha).norm.mul_prod
    (integrable_rankThreeLogBeta hA hB).norm
  have mPair (h : ℝ) : Measurable (fun q : ℝ × (ℝ × ℝ) ↦ G h q.1 q.2) := by
    unfold G L whittakerRankThreeLadder
    fun_prop
  have hFiber (h : ℝ) (q : ℝ × ℝ) : Integrable (fun y ↦ G h y q) := by
    change Integrable (fun y ↦ L h y (q.1+y) (q.2+y))
    simp_rw [L,rankThreeLadder_ratio]
    exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable
      (integrable_complexScaledLogInverseGammaWeight hA (show 0 < rankThreeRatioRate h q.1 q.2 by
        unfold rankThreeRatioRate; positivity))).const_mul _
  have hBound (h : ℝ) (q : ℝ × ℝ) : (∫ y : ℝ, ‖G h y q‖) ≤ γ*H h*P q := by
    change (∫ y : ℝ, ‖L h y (q.1+y) (q.2+y)‖) ≤ _
    have hc : 0 < rankThreeRatioRate h q.1 q.2 := by unfold rankThreeRatioRate; positivity
    simp_rw [L,rankThreeLadder_ratio,norm_mul,integral_const_mul,integral_norm_rankThreeScale hA hc]
    rw [show ‖rankThreeRatioWeight A B C a h q.1 q.2‖ *
      (‖Complex.Gamma (A.re:ℂ)‖ * exp (-A.re * log (rankThreeRatioRate h q.1 q.2))) =
      γ*(‖rankThreeRatioWeight A B C a h q.1 q.2‖ * exp (-A.re * log (rankThreeRatioRate h q.1 q.2))) by
        unfold γ; ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left (rankThreeRatioWeight_norm_le hA B C a h q.1 q.2) (norm_nonneg _)
  have hPair (h : ℝ) : Integrable (fun q : ℝ × (ℝ × ℝ) ↦ G h q.1 q.2) := by
    apply integrable_swap_iff.mp
    have m : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ ↦ G h q.2 q.1)
        ((volume : Measure (ℝ × ℝ)).prod volume) := ((mPair h).comp measurable_swap).aestronglyMeasurable
    refine (integrable_prod_iff m).mpr ⟨ae_of_all _ (hFiber h),?_⟩
    refine (hP.const_mul (γ*H h)).mono' m.norm.integral_prod_right' (ae_of_all _ fun q ↦ ?_)
    simpa only [Real.norm_of_nonneg (integral_nonneg fun y : ℝ ↦ norm_nonneg (G h y q))] using hBound h q
  have hPairNorm (h : ℝ) : (∫ q : ℝ × (ℝ × ℝ), ‖G h q.1 q.2‖) ≤
      γ*H h*(∫ q : ℝ × ℝ, P q) := by
    change (∫ q : ℝ × (ℝ × ℝ), ‖G h q.1 q.2‖ ∂(volume : Measure ℝ).prod volume) ≤ _
    rw [integral_prod_symm _ (hPair h).norm,← integral_const_mul]
    exact integral_mono (hPair h).norm.integral_prod_right (hP.const_mul _) (hBound h)
  have mL : Measurable (fun q : ℝ × (ℝ × (ℝ × ℝ)) ↦ L q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    unfold L whittakerRankThreeLadder
    fun_prop
  have mG : Measurable (fun q : ℝ × (ℝ × (ℝ × ℝ)) ↦ G q.1 q.2.1 q.2.2) := by
    unfold G L whittakerRankThreeLadder
    fun_prop
  have hMP := (MeasurePreserving.id (volume : Measure ℝ)).prod measurePreserving_rankThreeRatioShift
  refine (hMP.integrable_comp mL.aestronglyMeasurable).mp ?_
  refine (integrable_prod_iff mG.aestronglyMeasurable).mpr ⟨ae_of_all _ hPair,?_⟩
  refine ((hH.const_mul γ).mul_const (∫ q : ℝ × ℝ, P q)).mono'
    mG.aestronglyMeasurable.norm.integral_prod_right' (ae_of_all _ fun h ↦ ?_)
  simpa only [Real.norm_of_nonneg (integral_nonneg fun q : ℝ × (ℝ × ℝ) ↦ norm_nonneg (G h q.1 q.2))]
    using hPairNorm h

private theorem integral_sigmoid (F : ℝ → ℂ) :
    (∫ u in Ioo (0:ℝ) 1, F u) = ∫ s : ℝ, (sigmoid s*(1-sigmoid s):ℝ) • F (sigmoid s) := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := (univ : Set ℝ))
    MeasurableSet.univ (fun s _ ↦ (hasDerivAt_sigmoid s).hasDerivWithinAt) sigmoid_injective.injOn F
  simpa only [Set.image_univ,range_sigmoid,Measure.restrict_univ,
    abs_of_pos (mul_pos (sigmoid_pos _) (sub_pos.mpr (sigmoid_lt_one _)))] using h

private theorem rankThreeRatioRate_factor (h t s : ℝ) :
    rankThreeRatioRate h t s = (1+exp s)*(1+exp h)*(1+exp t) *
      (1-sigmoid t+sigmoid t*(1-sigmoid s)*(1-sigmoid h)) := by
  rw [rankThreeRatioRate,one_sub_sigmoid_eq t,one_sub_sigmoid_eq s,one_sub_sigmoid_eq h,sigmoid_eq_exp_div]
  field_simp [show 1+exp h ≠ 0 by positivity,show 1+exp t ≠ 0 by positivity,show 1+exp s ≠ 0 by positivity]

private theorem rankThreeRatioWeight_angular (A B C a : ℂ) (h t s : ℝ) :
    rankThreeRatioWeight A B C a h t s * Complex.exp (-A*(log (rankThreeRatioRate h t s):ℂ)) =
      ((sigmoid h*(1-sigmoid h):ℝ) • whittakerBetaDensity (C+a) (A+B) (sigmoid h)) *
      ((sigmoid t*(1-sigmoid t):ℝ) • whittakerBetaDensity C (A+a) (sigmoid t)) *
      ((sigmoid s*(1-sigmoid s):ℝ) • whittakerBetaDensity A B (sigmoid s)) *
      Complex.exp (-A*(log (1-sigmoid t+sigmoid t*(1-sigmoid s)*(1-sigmoid h)):ℂ)) := by
  have hPos : 0 < 1-sigmoid t+sigmoid t*(1-sigmoid s)*(1-sigmoid h) := by
    exact add_pos (sub_pos.mpr (sigmoid_lt_one t)) (mul_pos
      (mul_pos (sigmoid_pos t) (sub_pos.mpr (sigmoid_lt_one s))) (sub_pos.mpr (sigmoid_lt_one h)))
  rw [rankThreeRatioRate_factor,log_mul (by positivity) hPos.ne',
    log_mul (by positivity : (1+exp s)*(1+exp h) ≠ 0) (by positivity),
    log_mul (show 1+exp s ≠ 0 by positivity) (show 1+exp h ≠ 0 by positivity)]
  simp only [whittakerBetaDensity_sigmoid,rankThreeLogBeta,rankThreeRatioWeight,← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Ratios to the middle scalar coordinate, followed by three logistic
changes of variables, reduce the scalar logarithmic ladder to Euler weights. -/
theorem integral_whittakerRankThreeLadder_eq_angular {A B C a : ℂ} (hA : 0 < A.re)
    (hI : Integrable (fun q : ℝ × (ℝ × (ℝ × ℝ)) ↦
      whittakerRankThreeLadder A B C a q.1 q.2.1 q.2.2.1 q.2.2.2)) :
    (∫ h : ℝ, ∫ y : ℝ, ∫ z : ℝ, ∫ x : ℝ, whittakerRankThreeLadder A B C a h y z x) =
      Complex.Gamma A * ∫ v in Ioo (0:ℝ) 1, ∫ w in Ioo (0:ℝ) 1, ∫ u in Ioo (0:ℝ) 1,
        whittakerBetaDensity (C+a) (A+B) v * whittakerBetaDensity C (A+a) w *
          whittakerBetaDensity A B u * Complex.exp (-A*(log (1-w+w*(1-u)*(1-v)):ℂ)) := by
  rw [integral_rankThreeLadder_ratio hA hI]
  simp_rw [rankThreeRatioWeight_angular]
  congr 1
  rw [integral_sigmoid]
  apply integral_congr_ae
  refine ae_of_all _ fun h ↦ ?_
  dsimp only
  rw [integral_sigmoid]
  simp only [← integral_smul]
  apply integral_congr_ae
  refine ae_of_all _ fun t ↦ ?_
  dsimp only
  rw [integral_sigmoid]
  apply integral_congr_ae
  exact ae_of_all _ fun s ↦ by simp only [Complex.real_smul]; ring

private theorem integrable_rankThreeAngularKernel {A B C a : ℂ} (hA : 0 < A.re) (hB : 0 < B.re)
    (hC : 0 < C.re) (ha : 0 < a.re) :
    let μ := (volume : Measure ℝ).restrict (Ioo (0:ℝ) 1)
    Integrable (fun q : ℝ × (ℝ × ℝ) ↦ whittakerBetaDensity (C+a) (A+B) q.1 *
      whittakerBetaDensity C (A+a) q.2.1 * whittakerBetaDensity A B q.2.2 *
      Complex.exp (-A*(log (1-q.2.1+q.2.1*(1-q.2.2)*(1-q.1)):ℂ))) (μ.prod (μ.prod μ)) := by
  intro μ
  let I := Ioo (0:ℝ) 1
  let F (v w u : ℝ) := whittakerBetaDensity (C+a) (A+B) v *
    whittakerBetaDensity C (A+a) w * whittakerBetaDensity A B u *
      Complex.exp (-A*(log (1-w+w*(1-u)*(1-v)):ℂ))
  let J (v w u : ℝ) := ‖whittakerBetaDensity (C+a) (A+B) v‖ *
    (‖whittakerBetaDensity C a w‖ * ‖whittakerBetaDensity A B u‖)
  have mF : Measurable (fun q : ℝ × (ℝ × ℝ) ↦ F q.1 q.2.1 q.2.2) := by
    unfold F whittakerBetaDensity
    fun_prop
  have hJ : Integrable (fun q : ℝ × (ℝ × ℝ) ↦ J q.1 q.2.1 q.2.2) (μ.prod (μ.prod μ)) :=
    (integrableOn_whittakerBetaDensity
      (show 0 < (C+a).re by simpa only [Complex.add_re] using add_pos hC ha)
      (show 0 < (A+B).re by simpa only [Complex.add_re] using add_pos hA hB)).norm.mul_prod
      ((integrableOn_whittakerBetaDensity hC ha).norm.mul_prod (integrableOn_whittakerBetaDensity hA hB).norm)
  refine hJ.mono' mF.aestronglyMeasurable ?_
  have hSet : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.1 ∈ I ∧ q.2.1 ∈ I ∧ q.2.2 ∈ I} :=
    (measurableSet_Ioo.preimage measurable_fst).inter
      ((measurableSet_Ioo.preimage measurable_snd.fst).inter (measurableSet_Ioo.preimage measurable_snd.snd))
  have hAE : ∀ᵐ q : ℝ × (ℝ × ℝ) ∂μ.prod (μ.prod μ), q.1 ∈ I ∧ q.2.1 ∈ I ∧ q.2.2 ∈ I := by
    apply (Measure.ae_prod_iff_ae_ae hSet).2
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hPairSet : MeasurableSet {q : ℝ × ℝ | v ∈ I ∧ q.1 ∈ I ∧ q.2 ∈ I} :=
      (MeasurableSet.const (v ∈ I)).inter ((measurableSet_Ioo.preimage measurable_fst).inter
        (measurableSet_Ioo.preimage measurable_snd))
    apply (Measure.ae_prod_iff_ae_ae hPairSet).2
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact ⟨hv,hw,hu⟩
  filter_upwards [hAE] with q hq
  obtain ⟨hv,hw,hu⟩ := hq
  have hLog : log (1-q.2.1) ≤ log (1-q.2.1+q.2.1*(1-q.2.2)*(1-q.1)) :=
    log_le_log (sub_pos.mpr hw.2) (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg hw.1.le (sub_nonneg.mpr hu.2.le)) (sub_nonneg.mpr hv.2.le)))
  simp only [J,whittakerBetaDensity,norm_mul,Complex.norm_exp,← exp_add,exp_le_exp,
    Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.neg_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  linarith [mul_le_mul_of_nonneg_left hLog hA.le]

/-- The scalar logarithmic ladder evaluates to three Euler beta factors and
the Gamma integral over the total scale. -/
theorem integral_whittakerRankThreeLadder {A B C a : ℂ} (hA : 0 < A.re) (hB : 0 < B.re)
    (hC : 0 < C.re) (ha : 0 < a.re) :
    (∫ h : ℝ, ∫ y : ℝ, ∫ z : ℝ, ∫ x : ℝ, whittakerRankThreeLadder A B C a h y z x) =
      Complex.Gamma A * (Complex.betaIntegral A (C+a)*Complex.betaIntegral (A+a) B*
        Complex.betaIntegral C (a+B)) := by
  rw [integral_whittakerRankThreeLadder_eq_angular hA (integrable_whittakerRankThreeLadder hA hB hC ha)]
  have hAng := integral_whittakerRankThreeAngular_complements B A (C+a) C (A+a) A hB hA
    (by rw [Complex.add_re]; exact add_pos hC ha) hC
    (by rw [Complex.add_re]; exact add_pos hA ha) (by ring)
    (by rw [show A+a+B-A = a+B by ring,Complex.add_re]; exact add_pos ha hB)
    (by simpa only [add_comm B A] using integrable_rankThreeAngularKernel hA hB hC ha)
  rw [add_comm B A] at hAng
  rw [hAng,show A+a+B-A = a+B by ring]

/-- The scalar evaluation and the Gamma factors emitted by the terminal
contractions give exactly the mixed beta recurrence at width three. -/
theorem integral_whittakerRankThreeLadder_normalized (ell : Fin 3 → ℂ)
    (hell : ∀ i, 0 < (ell i).re) {b : ℝ} (hb : 0 < b) :
    let A := ell 0
    let B := ell 1
    let C := ell 2
    let a := 2*(b:ℂ)
    Complex.Gamma (B+a)*Complex.Gamma C*Complex.Gamma (A+a)*Complex.Gamma B*Complex.Gamma (C+a)*
      (∫ h : ℝ, ∫ y : ℝ, ∫ z : ℝ, ∫ x : ℝ, whittakerRankThreeLadder A B C a h y z x) =
      Complex.Gamma (C+a)^2*(∏ i : Fin 2, Complex.betaIntegral (ell i.castSucc+a) C)*
        whittakerRightTrapezoidTransform (fun i : Fin 2 ↦ ell i.castSucc) (b:ℂ) 1 := by
  intro A B C a
  have hA : 0 < A.re := hell 0
  have hB : 0 < B.re := hell 1
  have hC : 0 < C.re := hell 2
  have ha : 0 < a.re := by
    change 0 < (2*(b:ℂ)).re
    rw [show 2*(b:ℂ) = ((2*b:ℝ):ℂ) by push_cast; ring,Complex.ofReal_re]
    positivity
  have hAa : 0 < (A+a).re := by rw [Complex.add_re]; exact add_pos hA ha
  have hBa : 0 < (B+a).re := by rw [Complex.add_re]; exact add_pos hB ha
  have hCa : 0 < (C+a).re := by rw [Complex.add_re]; exact add_pos hC ha
  have haB : 0 < (a+B).re := by rw [Complex.add_re]; exact add_pos ha hB
  rw [integral_whittakerRankThreeLadder hA hB hC ha,
    whittakerRightTrapezoidTransform_widthTwo _ hb (by norm_num) (fun i ↦ hell i.castSucc),
    Fin.prod_univ_two]
  simp only [log_one,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul]
  change Complex.Gamma (B+a)*Complex.Gamma C*Complex.Gamma (A+a)*Complex.Gamma B*Complex.Gamma (C+a)*
      (Complex.Gamma A * (Complex.betaIntegral A (C+a)*Complex.betaIntegral (A+a) B*
        Complex.betaIntegral C (a+B))) =
    Complex.Gamma (C+a)^2*(Complex.betaIntegral (A+a) C*Complex.betaIntegral (B+a) C)*
      (Complex.Gamma A^2*Complex.Gamma B^2*Complex.Gamma (A+a)*Complex.Gamma (B+a)/Complex.Gamma (A+B+a))
  rw [Complex.betaIntegral_eq_Gamma_mul_div A (C+a) hA hCa,
    Complex.betaIntegral_eq_Gamma_mul_div (A+a) B hAa hB,
    Complex.betaIntegral_eq_Gamma_mul_div C (a+B) hC haB,
    Complex.betaIntegral_eq_Gamma_mul_div (A+a) C hAa hC,
    Complex.betaIntegral_eq_Gamma_mul_div (B+a) C hBa hC,
    show A+(C+a) = A+a+C by ring,show A+a+B = A+B+a by ring,
    show C+(a+B) = B+a+C by ring,add_comm a B]
  ring

end HalfSpaceKPZ.Polymer

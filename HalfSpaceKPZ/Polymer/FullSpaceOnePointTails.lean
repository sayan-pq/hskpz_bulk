module

public import HalfSpaceKPZ.Polymer.AiryCrossoverTails
public import HalfSpaceKPZ.Polymer.FullSpaceAiryLimit
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Uniform one-point tails from the finite-time full-space Laplace law -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem measureReal_abs_gt_le_two_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ℝ) :
    μ.real {x | h < |x|} ≤ cdf μ (-h) + (1-cdf μ h) := by
  have hsub : {x : ℝ | h < |x|} ⊆ Iic (-h) ∪ Ioi h := by
    intro x hx
    have hh : h < |x| := hx
    rcases le_total 0 x with hx₀ | hx₀
    · exact Or.inr (by rwa [abs_of_nonneg hx₀] at hh)
    · exact Or.inl (by rw [abs_of_nonpos hx₀] at hh; show x ≤ -h; linarith)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq ?_)
  rw [cdf_eq_real,cdf_eq_real,← compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ]

private theorem cdf_left_le_exp_of_crossover (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {κ h : ℝ} (hκ : 4 ≤ κ)
    (hLaw : ∀ s, gumbelSmoothedCDF μ κ s = gramFredholmDet (volume.restrict (Ioi s)) (airyCrossoverKernel κ)) :
    cdf μ (-h) ≤ exp (1+airyKernel 0 0/2)*exp (-(airyKernel 0 0/2)*h) := by
  let a := airyKernel 0 0/2
  have ha : 0 < a := div_pos airyKernel_zero_pos two_pos
  have hκ₀ : 0 ≤ κ := by linarith
  have hW : exp (-1) ≤ exp (-exp (-κ*(1:ℝ))) := exp_le_exp.mpr
    (neg_le_neg (exp_le_one_iff.mpr (by linarith)))
  by_cases hh : 1 ≤ h
  · have hCDF := cdf_upper_of_gumbel μ (δ := 1) (s := -h) hκ₀
    have hP := (le_div_iff₀ (exp_pos _)).mp hCDF
    have hL := hP.trans (hLaw (-h+1) ▸ airyCrossoverFredholm_le_exp_left hκ (by linarith : -h+1 ≤ 0))
    have hSmall : cdf μ (-h)*exp (-1) ≤ exp ((-h+1)*a) :=
      (mul_le_mul_of_nonneg_left hW (cdf_nonneg _ _)).trans hL
    refine ((le_div_iff₀ (exp_pos _)).mpr hSmall).trans_eq ?_
    rw [← exp_sub,← exp_add]
    congr 1
    dsimp [a]
    ring
  · refine (cdf_le_one μ _).trans ?_
    rw [← exp_add]
    exact one_le_exp_iff.mpr (by change 0 ≤ 1+a+ -a*h; nlinarith [mul_nonneg ha.le (sub_nonneg.mpr (le_of_not_ge hh))])

private theorem exists_cdf_right_le_exp_of_crossover :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (κ h : ℝ), 4 ≤ κ → 0 ≤ h →
      (∀ s, gumbelSmoothedCDF μ κ s = gramFredholmDet (volume.restrict (Ioi s)) (airyCrossoverKernel κ)) →
      1-cdf μ h ≤ C*exp (-h) := by
  let A := airyCrossoverTraceConstant
  have hA : 0 ≤ A := airyCrossoverTraceConstant_nonneg
  have hF : Tendsto (fun s : ℝ ↦ A*exp (-2*(s-1))/2) atTop (𝓝 0) := by
    have hS : Tendsto (fun s : ℝ ↦ s-1) atTop atTop := tendsto_atTop_add_const_right _ (-1) tendsto_id
    have h := ((tendsto_exp_atBot.comp (hS.const_mul_atTop_of_neg (by norm_num : (-2:ℝ)<0))).const_mul A).div_const 2
    change Tendsto (fun s : ℝ ↦ A*exp (-2*(s-1))/2) atTop (𝓝 (A*0/2)) at h
    simpa only [mul_zero,zero_div] using h
  obtain ⟨H,hH⟩ := eventually_atTop.mp (hF.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num))
  refine ⟨2*A*exp 2+exp H,add_pos_of_nonneg_of_pos (by positivity) (exp_pos _),?_⟩
  intro μ _ κ h hκ h₀ hLaw
  by_cases hh : H ≤ h
  · let M := A*exp (-2*(h-1))/2
    have hM : 0 ≤ M := by unfold M; positivity
    have hM' : M < 1/2 := hH h hh
    have hD : 1/2 ≤ 1-exp (-exp (κ*1)) := by
      have hv : exp (-exp (κ*1)) ≤ exp (-1) := exp_le_exp.mpr (neg_le_neg (one_le_exp_iff.mpr (by linarith)))
      have hε : exp (-1) ≤ (1:ℝ)/2 := by
        rw [exp_neg,one_div]
        exact inv_anti₀ (by norm_num) exp_one_gt_two.le
      linarith [hv.trans hε]
    have hP := one_sub_cdf_upper_of_gumbel μ (δ := 1) (s := h) (by linarith : 0 ≤ κ)
    have hProd := (le_div_iff₀ (by linarith : 0 < 1-exp (-exp (κ*1)))).mp hP
    have hCf := (mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr (cdf_le_one μ h))).trans hProd
    have hFred := norm_airyCrossoverFredholm_sub_one_le hκ (s := h-1) (by change M < 1; linarith)
    have hDiff : 1-gumbelSmoothedCDF μ κ (h-1) ≤ M/(1-M) := by
      rw [hLaw]
      have hNeg := (neg_le_abs (gramFredholmDet (volume.restrict (Ioi (h-1))) (airyCrossoverKernel κ)-1)).trans hFred
      rw [neg_sub] at hNeg
      exact hNeg
    have hRatio : M/(1-M) ≤ 2*M := by
      apply (div_le_iff₀ (by linarith)).mpr
      nlinarith [mul_nonneg hM (show 0 ≤ 1-2*M by linarith)]
    have hTot : 1-cdf μ h ≤ 4*M := by linarith [hCf.trans (hDiff.trans hRatio)]
    refine hTot.trans ?_
    have hE : exp (-2*(h-1)) ≤ exp 2*exp (-h) := by
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith)
    dsimp [M]
    nlinarith [mul_le_mul_of_nonneg_left hE (show 0 ≤ 2*A by positivity),mul_nonneg (exp_nonneg H) (exp_nonneg (-h))]
  · calc
      _ ≤ 1 := sub_le_self _ (cdf_nonneg _ _)
      _ ≤ exp H*exp (-h) := by rw [← exp_add,← exp_zero]; exact exp_le_exp.mpr (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (exp_nonneg _)

/-- The actual full-space height, centered by `t/24` and divided by
`t^(1/3)`, has uniformly exponential two-sided tails whenever the exact
finite-time crossover law is available. -/
theorem exists_fullSHE_origin_height_exp_tails_of_crossoverLaw
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (hLaw : FullSHEAiryCrossoverLaw F) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (t : ℝ) (ht : 0 < t), 4 ≤ (t/2)^(1/3:ℝ) →
      ∀ h : ℝ, 0 ≤ h → whiteNoiseLaw {ω | h < |(log (F.kernel
        ⟨((0,0),(0,t)),mem_univ _,mem_univ _,ht⟩ ω)+t/24)/t^(1/3:ℝ)|} ≤ ENNReal.ofReal (C*exp (-c*h)) := by
  obtain ⟨C,hC,hRight⟩ := exists_cdf_right_le_exp_of_crossover
  let a := airyKernel 0 0/2
  let c := min a 1
  have ha : 0 < a := div_pos airyKernel_zero_pos two_pos
  refine ⟨exp (1+a)+C,c,add_pos (exp_pos _) hC,lt_min ha one_pos,?_⟩
  intro t ht hκ h h₀
  let κ := (t/2)^(1/3:ℝ)
  let X := fullSHEOriginAiryScale F t ht
  let μ := whiteNoiseLaw.map X
  have mX := measurable_fullSHEOriginAiryScale F mF t ht
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff mX.aemeasurable).mpr inferInstance
  have hM (s : ℝ) : gumbelSmoothedCDF μ κ s = gramFredholmDet (volume.restrict (Ioi s)) (airyCrossoverKernel κ) :=
    gumbelSmoothedCDF_fullSHEOriginAiryScale_eq F mF hLaw t ht s hκ
  have hL := cdf_left_le_exp_of_crossover μ (h := h) hκ hM
  have hR := hRight μ κ h hκ h₀ hM
  have hTail : μ.real {x | h < |x|} ≤ (exp (1+a)+C)*exp (-c*h) := by
    refine (measureReal_abs_gt_le_two_cdf μ h).trans ((add_le_add hL hR).trans ?_)
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) h₀)) (exp_nonneg _))
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_right a 1)) h₀])) hC.le)
  have hMap : whiteNoiseLaw {ω | h < |X ω|} ≤ ENNReal.ofReal ((exp (1+a)+C)*exp (-c*h)) := by
    rw [← show μ {x | h < |x|} = whiteNoiseLaw {ω | h < |X ω|} from
      Measure.map_apply mX (measurableSet_lt measurable_const continuous_abs.measurable),
      ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hTail
  apply (measure_mono ?_).trans hMap
  intro ω hω
  let Y := (log (F.kernel ⟨((0,0),(0,t)),mem_univ _,mem_univ _,ht⟩ ω)+t/24)/t^(1/3:ℝ)
  have he : X ω = Y*(2:ℝ)^(1/3:ℝ) := by
    unfold X Y fullSHEOriginAiryScale
    rw [div_rpow ht.le (by norm_num : (0:ℝ) ≤ 2),div_div_eq_mul_div]
    ring
  have h2 : 1 ≤ (2:ℝ)^(1/3:ℝ) := one_le_rpow (by norm_num) (by norm_num)
  change h < |X ω|
  rw [he,abs_mul,abs_of_nonneg (zero_le_one.trans h2)]
  exact (show h < |Y| from hω).trans_le (le_mul_of_one_le_right (abs_nonneg _) h2)

end HalfSpaceKPZ.Polymer

module

public import HalfSpaceKPZ.Polymer.AiryKernelFredholm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! # The Airy diagonal and its trace at the lower end of the real line -/

public section

open Filter MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

private theorem integrable_airySixthMoment : Integrable (fun v : ℝ ↦ v^6*exp (-v^2)) := by
  simpa only [rpow_natCast, (show Even (6:ℕ) by decide).pow_abs, neg_mul,one_mul] using
    integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := (6:ℕ)) (by norm_num)

private theorem integral_airySixthMoment : (∫ v : ℝ, v^6*exp (-v^2)) = 15*sqrt π/8 := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := 6) two_pos (by norm_num)
  have hΓ : Gamma (7/2) = 15*sqrt π/8 := by
    rw [show (7/2:ℝ) = 5/2+1 by norm_num,Gamma_add_one (by norm_num : (5/2:ℝ) ≠ 0),
        show (5/2:ℝ) = 3/2+1 by norm_num,Gamma_add_one (by norm_num : (3/2:ℝ) ≠ 0),
        show (3/2:ℝ) = 1/2+1 by norm_num,Gamma_add_one (by norm_num : (1/2:ℝ) ≠ 0),Gamma_one_half_eq]
    ring
  have hHalf : (∫ v in Ioi (0:ℝ), v^6*exp (-v^2)) = (1/2)*(15*sqrt π/8) := by
    rw [← hΓ]
    norm_num only at h ⊢
    simpa only [show (2:ℝ) = ↑(2:ℕ) by norm_num,show (6:ℝ) = ↑(6:ℕ) by norm_num,rpow_natCast] using h
  have he (v : ℝ) : |v|^6*exp (-|v|^2) = v^6*exp (-v^2) := by
    rw [sq_abs,(show Even (6:ℕ) by decide).pow_abs]
  have hp := integral_comp_abs (f := fun v : ℝ ↦ v^6*exp (-v^2))
  simp_rw [he,hHalf] at hp
  linarith

/-- A positive value on the positive axis, obtained directly from the Gaussian
contour and the quadratic lower bound for cosine. -/
theorem airyAi_one_pos : 0 < airyAi 1 := by
  let f (v : ℝ) := exp (-v^2)
  have hf : Integrable f := by
    simpa only [f,neg_mul,one_mul] using integrable_exp_neg_mul_sq one_pos
  have hF : (∫ v, f v) = sqrt π := by
    simpa only [f,neg_mul,one_mul,div_one] using integral_gaussian 1
  have hi : Integrable (airyIntegrand 1) := by
    refine hf.mono' ?_ (Eventually.of_forall fun v ↦ ?_)
    · have hc : Continuous (airyIntegrand 1) := by unfold airyIntegrand; fun_prop
      exact hc.measurable.aestronglyMeasurable
    · unfold airyIntegrand f
      rw [norm_mul,Real.norm_of_nonneg (exp_nonneg _),Real.norm_eq_abs]
      exact mul_le_of_le_one_right (exp_nonneg _) (abs_cos_le_one _)
  have hle (v : ℝ) : f v - (v^6*exp (-v^2))/18 ≤ airyIntegrand 1 v := by
    have h := mul_le_mul_of_nonneg_right (one_sub_sq_div_two_le_cos (x := -v^3/3)) (exp_nonneg (-v^2))
    unfold airyIntegrand f
    rw [sub_self,zero_mul,zero_sub]
    rw [mul_comm _ (cos _), show -(v^3/3) = -v^3/3 by ring]
    exact (show f v - (v^6*exp (-v^2))/18 = (1-(-v^3/3)^2/2)*exp (-v^2) by unfold f; ring).trans_le h
  have h := integral_mono (hf.sub (integrable_airySixthMoment.div_const 18)) hi hle
  change (∫ v, f v - v^6*exp (-v^2)/18) ≤ _ at h
  rw [integral_sub hf (integrable_airySixthMoment.div_const _),integral_div,hF,integral_airySixthMoment] at h
  have hs := sqrt_pos.mpr pi_pos
  unfold airyAi
  exact mul_pos (by positivity) (by linarith)

private theorem airyKernel_self_eq (x : ℝ) :
    airyKernel x x = ∫ z in Ioi x, airyAi z ^ 2 := by
  have he : MeasurableEmbedding (fun u : ℝ ↦ u+x) := (Homeomorph.addRight x).isClosedEmbedding.measurableEmbedding
  have h := (measurePreserving_add_right volume x).setIntegral_preimage_emb he
    (fun z ↦ airyAi z ^ 2) (Ioi x)
  have hPre : (fun u : ℝ ↦ u+x) ⁻¹' Ioi x = Ioi 0 := by
    ext u
    simp
  simpa [hPre,airyKernel,pow_two,add_comm] using h

private theorem integrableOn_airyAi_sq (s : ℝ) : IntegrableOn (fun z ↦ airyAi z ^ 2) (Ioi s) := by
  refine ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) s).const_mul (airyBoundConstant^2)).mono'
    (continuous_airyAi.pow 2).measurable.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_airyAi_le z) 2
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs,sq_abs,mul_pow,← exp_natCast_mul] at *
  simpa only [Nat.cast_ofNat,mul_neg,neg_mul] using h

/-- The diagonal of the Airy kernel is integrable on each upper half-line. -/
theorem integrableOn_airyKernel_diagonal (s : ℝ) : IntegrableOn (fun x ↦ airyKernel x x) (Ioi s) := by
  refine (((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) s).const_mul (airyBoundConstant^2)).div_const 2).mono'
    (measurable_airyKernel.comp (measurable_id.prodMk measurable_id)).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro x
  rw [airyKernel_self_eq,Real.norm_of_nonneg (integral_nonneg fun z ↦ sq_nonneg (airyAi z))]
  have h (z : ℝ) : airyAi z ^ 2 ≤ airyBoundConstant^2*exp (-2*z) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_airyAi_le z) 2
    rw [Real.norm_eq_abs,sq_abs,mul_pow,← exp_natCast_mul] at h
    simpa only [Nat.cast_ofNat,mul_neg,neg_mul] using h
  refine (integral_mono (integrableOn_airyAi_sq x)
    ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) x).const_mul _) h).trans_eq ?_
  rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0)]
  ring

/-- As the cutoff tends to negative infinity, the integrated diagonal of the
Airy kernel diverges. Every nonpositive diagonal location sees the same strictly
positive part of the squared Airy function. -/
theorem airyKernel_zero_pos : 0 < airyKernel 0 0 := by
  rw [airyKernel_self_eq]
  apply (integral_pos_iff_support_of_nonneg (fun x ↦ sq_nonneg (airyAi x)) (integrableOn_airyAi_sq 0)).mpr
  have hopen : IsOpen (Function.support (fun x ↦ airyAi x ^ 2)) := (continuous_airyAi.pow 2).isOpen_support
  rw [Measure.restrict_apply hopen.measurableSet]
  exact (hopen.inter isOpen_Ioi).measure_pos volume ⟨1, pow_ne_zero 2 airyAi_one_pos.ne', one_pos⟩

theorem airyKernel_zero_le_diagonal {x : ℝ} (hx : x ≤ 0) : airyKernel 0 0 ≤ airyKernel x x := by
  rw [airyKernel_self_eq,airyKernel_self_eq]
  exact setIntegral_mono_set (integrableOn_airyAi_sq x) (Eventually.of_forall fun z ↦ sq_nonneg (airyAi z))
    (Eventually.of_forall fun _ hz ↦ Ioi_subset_Ioi hx hz)

theorem tendsto_integral_airyKernel_diagonal_atBot :
    Tendsto (fun s : ℝ ↦ ∫ x in Ioi s, airyKernel x x) atBot atTop := by
  let C := airyKernel 0 0
  have hC : 0 < C := airyKernel_zero_pos
  have hK (x : ℝ) : 0 ≤ airyKernel x x := by
    rw [airyKernel_self_eq]
    exact integral_nonneg fun z ↦ sq_nonneg (airyAi z)
  apply tendsto_atTop_mono' _ ?_ ((tendsto_neg_atBot_atTop : Tendsto (fun s : ℝ ↦ -s) atBot atTop).const_mul_atTop hC)
  filter_upwards [eventually_le_atBot (0:ℝ)] with s hs
  calc
    C * -s = ∫ x in Ioc s (0:ℝ), C := by rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hs,zero_sub,mul_comm]
    _ ≤ ∫ x in Ioc s 0, airyKernel x x := by
      refine setIntegral_mono_on (integrableOn_const (measure_Ioc_lt_top.ne))
        ((integrableOn_airyKernel_diagonal s).mono_set Ioc_subset_Ioi_self) measurableSet_Ioc (fun _ hx ↦ airyKernel_zero_le_diagonal hx.2)
    _ ≤ ∫ x in Ioi s, airyKernel x x := setIntegral_mono_set (integrableOn_airyKernel_diagonal s)
      (Eventually.of_forall hK) (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioi_self hx)

end HalfSpaceKPZ.Polymer

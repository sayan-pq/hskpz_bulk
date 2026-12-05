module

public import HalfSpaceKPZ.Polymer.AiryCrossoverContraction
public import HalfSpaceKPZ.Polymer.AiryKernelTrace
public import HalfSpaceKPZ.Polymer.FredholmFiniteCompression
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Uniform trace bounds for the finite-temperature Airy determinant -/

public section

open Filter MeasureTheory Real Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace HalfSpaceKPZ.Polymer

private theorem airyCrossoverDiagonal_half_airy {κ : ℝ} (hκ : 4 ≤ κ) (x : ℝ) :
    airyKernel x x / 2 ≤ airyCrossoverKernel κ x x := by
  have hκ₀ : 0 ≤ κ := (by norm_num : (0:ℝ) ≤ 4).trans hκ
  have hW (r : ℝ) (hr : 0 ≤ r) : 1/2 ≤ airyCrossoverWeight κ r := by
    have hle : exp (-κ*r) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ₀) hr)
    unfold airyCrossoverWeight
    have hb : 0 < 1+exp (-κ*r) := by positivity
    rw [← one_div,div_le_div_iff₀ (by norm_num : (0:ℝ)<2) hb]
    linarith
  let f (r : ℝ) := airyAi (x+r)*airyAi (x+r)
  have hf : IntegrableOn f (Ioi 0) := by
    have h : Integrable (fun r ↦ ‖airyFeature x r‖^2) (volume.restrict (Ioi (0:ℝ))) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
    refine h.congr ?_
    filter_upwards [coeFn_airyFeature x] with r hr
    rw [hr,Real.norm_eq_abs,sq_abs,pow_two]
  unfold airyKernel airyCrossoverKernel
  calc
    _ = ∫ r in Ioi (0:ℝ), (1/2:ℝ) * f r := by rw [integral_const_mul]; ring
    _ ≤ ∫ r in Ioi (0:ℝ), airyCrossoverWeight κ r*airyAi (x+r)*airyAi (x+r) := by
      apply setIntegral_mono_on (hf.const_mul _) (integrable_airyCrossoverIntegrand hκ x x).integrableOn
        measurableSet_Ioi
      intro r hr
      exact (mul_le_mul_of_nonneg_right (hW r hr.le) (by unfold f; rw [← pow_two]; positivity)).trans_eq (by unfold f; ring)
    _ ≤ _ := setIntegral_le_integral (integrable_airyCrossoverIntegrand hκ x x)
      (Eventually.of_forall fun r ↦ by
        change 0 ≤ airyCrossoverWeight κ r*airyAi (x+r)*airyAi (x+r)
        rw [mul_assoc,← pow_two]
        exact mul_nonneg (airyCrossoverWeight_nonneg _ _) (sq_nonneg _))

private theorem integrableOn_airyCrossoverFeature_norm_sq {κ : ℝ} (hκ : 4 ≤ κ) (s : ℝ) :
    IntegrableOn (fun x ↦ ‖airyCrossoverFeature κ x‖^2) (Ioi s) := by
  refine ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) s).const_mul airyCrossoverTraceConstant).mono'
    ((continuous_airyCrossoverFeature hκ).norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_airyCrossoverFeature_sq_le hκ x

/-- The crossover determinant is nonnegative and bounded above by an
exponential containing its actual diagonal trace. -/
theorem airyCrossoverFredholm_le_exp_neg_trace {κ : ℝ} (hκ : 4 ≤ κ) (s : ℝ) :
    0 ≤ gramFredholmDet (volume.restrict (Ioi s)) (airyCrossoverKernel κ) ∧
      gramFredholmDet (volume.restrict (Ioi s)) (airyCrossoverKernel κ) ≤
        exp (-(∫ x in Ioi s, airyCrossoverKernel κ x x)) := by
  let ρ := volume.restrict (Ioi s)
  let : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let : MeasurableSpace (Lp ℝ 2 (volume : Measure ℝ)) := borel _
  let : BorelSpace (Lp ℝ 2 (volume : Measure ℝ)) := ⟨rfl⟩
  have h := gramFredholmDet_bounds_of_contraction (le_refl ρ) (airyCrossoverFeature κ)
    (continuous_airyCrossoverFeature hκ).measurable (integrableOn_airyCrossoverFeature_norm_sq hκ s)
    (integral_sq_airyCrossoverFeature_le_norm_sq hκ s)
  have he (x : ℝ) : ‖airyCrossoverFeature κ x‖^2 = airyCrossoverKernel κ x x := by
    rw [airyCrossoverKernel_eq_inner hκ,real_inner_self_eq_norm_sq]
  rw [show (fun x y ↦ ⟪airyCrossoverFeature κ x,airyCrossoverFeature κ y⟫_ℝ) = airyCrossoverKernel κ from
    funext fun x ↦ funext fun y ↦ (airyCrossoverKernel_eq_inner hκ x y).symm] at h
  simp_rw [he] at h
  exact ⟨h.1,h.2.2⟩

/-- A lower estimate for the crossover trace uniform in inverse temperature. -/
theorem airyCrossoverFredholm_le_exp_left {κ s : ℝ} (hκ : 4 ≤ κ) (hs : s ≤ 0) :
    gramFredholmDet (volume.restrict (Ioi s)) (airyCrossoverKernel κ) ≤ exp (s*(airyKernel 0 0/2)) := by
  apply (airyCrossoverFredholm_le_exp_neg_trace hκ s).2.trans
  apply exp_le_exp.mpr
  have hD (x : ℝ) : 0 ≤ airyCrossoverKernel κ x x := by
    rw [airyCrossoverKernel_eq_inner hκ,real_inner_self_eq_norm_sq]
    positivity
  have hi : IntegrableOn (fun x ↦ airyCrossoverKernel κ x x) (Ioi s) := by
    simp_rw [airyCrossoverKernel_eq_inner hκ,real_inner_self_eq_norm_sq]
    exact integrableOn_airyCrossoverFeature_norm_sq hκ s
  have hBound : -s*(airyKernel 0 0/2) ≤ ∫ x in Ioi s, airyCrossoverKernel κ x x := by
    calc
      _ = ∫ _x in Ioc s (0:ℝ), airyKernel 0 0/2 := by
        rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hs,zero_sub]
      _ ≤ ∫ x in Ioc s 0, airyCrossoverKernel κ x x := by
        apply setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne) (hi.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
        exact fun x hx ↦ (div_le_div_of_nonneg_right (airyKernel_zero_le_diagonal hx.2) (by norm_num)).trans
          (airyCrossoverDiagonal_half_airy hκ x)
      _ ≤ _ := setIntegral_mono_set hi (Eventually.of_forall hD)
        (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioi_self hx)
  linarith

/-- The small-trace estimate at the right end is uniform in crossover
steepness. -/
theorem norm_airyCrossoverFredholm_sub_one_le {κ s : ℝ} (hκ : 4 ≤ κ)
    (hs : airyCrossoverTraceConstant*exp (-2*s)/2 < 1) :
    ‖gramFredholmDet (volume.restrict (Ioi s)) (airyCrossoverKernel κ)-1‖ ≤
      (airyCrossoverTraceConstant*exp (-2*s)/2)/(1-airyCrossoverTraceConstant*exp (-2*s)/2) := by
  have he : airyCrossoverKernel κ = fun x y ↦ ⟪airyCrossoverFeature κ x,airyCrossoverFeature κ y⟫_ℝ :=
    funext fun x ↦ funext (airyCrossoverKernel_eq_inner hκ x)
  have hm := measurable_airyCrossoverKernel κ
  rw [he] at hm ⊢
  have hi := (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) s).const_mul airyCrossoverTraceConstant
  have hInt : (∫ x in Ioi s, airyCrossoverTraceConstant*exp (-2*x)) = airyCrossoverTraceConstant*exp (-2*s)/2 := by
    rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-2:ℝ)<0)]
    ring
  have hsmall : (∫ x in Ioi s, airyCrossoverTraceConstant*exp (-2*x)) < 1 := by rw [hInt]; exact hs
  have h := norm_gramFredholmDet_sub_one_le_of_gram (volume.restrict (Ioi s))
    (airyCrossoverFeature κ) hm hi (norm_airyCrossoverFeature_sq_le hκ) hsmall
  rw [hInt] at h
  exact h

end HalfSpaceKPZ.Polymer

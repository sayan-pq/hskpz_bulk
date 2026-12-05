module

public import HalfSpaceKPZ.Polymer.OrderedOccupationEnvelope

/-! # Combining the two half-window exponential occupation bounds -/

noncomputable section

public section

open MeasureTheory Set Real
open scoped Interval

namespace HalfSpaceKPZ.Polymer

/-- The overlap exponential on the full window is controlled by the mean
of the two reflected half-window exponentials at doubled weight. -/
theorem integral_exp_occupation_le_of_half_windows {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t)
    (A : X × ℝ → ℝ) (hA : Measurable A) {M : ℝ} (hM : ∀ x v, 0 ≤ A (x,v) ∧ A (x,v) ≤ M)
    {C₁ C₂ : ℝ}
    (h₁ : (∫ x, exp (∫ v in Ioo 0 (t/2), 2*A (x,v)) ∂μ) ≤ C₁)
    (h₂ : (∫ x, exp (∫ v in Ioo 0 (t/2), 2*A (x,t-v)) ∂μ) ≤ C₂) :
    (∫ x, exp (∫ v in Ioo 0 t, A (x,v)) ∂μ) ≤ (C₁+C₂)/2 := by
  let U (x : X) := ∫ v in Ioo 0 (t/2), A (x,v)
  let V (x : X) := ∫ v in Ioo 0 (t/2), A (x,t-v)
  let ν : Measure ℝ := volume.restrict (Ioo 0 (t/2))
  have hHalf : 0 ≤ t/2 := (half_pos ht).le
  have hMid : t/2 ≤ t := (half_lt_self ht).le
  have hν : IsFiniteMeasure ν := by
    constructor
    rw [Measure.restrict_apply_univ,volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hI (x : X) (l r : ℝ) : IntervalIntegrable (fun v ↦ A (x,v)) volume l r := by
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ι l r)) := by
      constructor
      rw [Measure.restrict_apply_univ,Set.uIoc,volume_Ioc]
      exact ENNReal.ofReal_lt_top
    exact intervalIntegrable_iff.mpr ((integrable_const M).mono'
      (hA.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun v ↦ by rw [Real.norm_of_nonneg (hM x v).1]; exact (hM x v).2))
  have hSplit (x : X) : (∫ v in Ioo 0 t, A (x,v)) = U x+V x := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := t/2) (fun v ↦ A (x,v)) t
    rw [show t-t/2 = t/2 by ring,sub_zero] at h
    simp only [intervalIntegral.integral_of_le hHalf,intervalIntegral.integral_of_le hMid,
      integral_Ioc_eq_integral_Ioo] at h
    rw [show V x = _ from h]
    simpa only [U,intervalIntegral.integral_of_le hHalf,intervalIntegral.integral_of_le hMid,
      intervalIntegral.integral_of_le ht.le,integral_Ioc_eq_integral_Ioo] using
      (intervalIntegral.integral_add_adjacent_intervals (hI x 0 (t/2)) (hI x (t/2) t)).symm
  have hR : Measurable (fun p : X × ℝ ↦ A (p.1,t-p.2)) :=
    hA.comp (measurable_fst.prodMk (measurable_const.sub measurable_snd))
  have hmU : Measurable U := (hA.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hmV : Measurable V := (hR.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hBound (F : X × ℝ → ℝ) (mF : Measurable F) (hF : ∀ x v, 0 ≤ F (x,v) ∧ F (x,v) ≤ M) (x : X) :
      (∫ v, F (x,v) ∂ν) ≤ ν.real univ*M := by
    let f (v : ℝ) := F (x,v)
    have hfi : Integrable f ν := (integrable_const M).mono'
      (mF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun v ↦ by rw [Real.norm_of_nonneg (hF x v).1]; exact (hF x v).2)
    exact (integral_mono hfi (integrable_const M) (fun v ↦ (hF x v).2)).trans_eq (integral_const M)
  have hExp (G : X → ℝ) (mG : Measurable G) (hG : ∀ x,G x ≤ ν.real univ*M) :
      Integrable (fun x ↦ exp (2*G x)) μ := by
    apply (integrable_const (exp (2*(ν.real univ*M)))).mono'
      (Real.continuous_exp.measurable.comp (mG.const_mul 2)).aestronglyMeasurable
    exact ae_of_all _ fun x ↦ by
      change ‖exp (2*G x)‖ ≤ exp (2*(ν.real univ*M))
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hG x) (by norm_num))
  have hIU := hExp U hmU (hBound A hA hM)
  have hIV := hExp V hmV (hBound _ hR (fun x v ↦ hM x (t-v)))
  have hDom (x : X) : exp (U x+V x) ≤ (exp (2*U x)+exp (2*V x))/2 := by
    rw [exp_add,show (2:ℝ)*U x = U x+U x by ring,show (2:ℝ)*V x = V x+V x by ring,exp_add,exp_add]
    nlinarith [sq_nonneg (exp (U x)-exp (V x))]
  simp_rw [integral_const_mul] at h₁ h₂
  simp_rw [hSplit]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ (exp_pos _).le)
    ((hIU.add hIV).div_const 2) (ae_of_all _ hDom)).trans ?_
  rw [integral_div]
  change (∫ x, exp (2*U x)+exp (2*V x) ∂μ)/2 ≤ _
  rw [integral_add hIU hIV]
  exact div_le_div_of_nonneg_right (add_le_add h₁ h₂) (by norm_num)

end HalfSpaceKPZ.Polymer

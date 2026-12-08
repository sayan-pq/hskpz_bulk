import AggarwalHuang.GaussianShiftedPoleIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The logarithmic integral of a complex double pole on an annulus
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

def annularComplexDoublePole (δ R : ℝ) (c z : ℂ) : ℝ :=
  if δ < ‖z-c‖ ∧ ‖z-c‖ < R then (‖z-c‖^2)⁻¹ else 0

theorem integral_annularComplexDoublePole_zero {δ R : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R) :
    (∫ z : ℂ,annularComplexDoublePole δ R 0 z)=2*Real.pi*Real.log (R/δ) := by
  rw [←Complex.integral_comp_polarCoord_symm]
  have hPolar :
      (∫ p in polarCoord.target,p.1 • annularComplexDoublePole δ R 0 (Complex.polarCoord.symm p))=
      ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ((Ioo δ R).indicator (fun r : ℝ => r⁻¹) p.1)*(1:ℝ) := by
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    have hr : 0 < p.1 := hp.1
    simp only [annularComplexDoublePole,sub_zero,Complex.norm_polarCoord_symm,abs_of_pos hr,smul_eq_mul,mul_one]
    by_cases hpr : δ < p.1 ∧ p.1 < R
    · rw [if_pos hpr,indicator_of_mem (show p.1 ∈ Ioo δ R from hpr)]
      field_simp
    · rw [if_neg hpr,indicator_of_notMem (show p.1 ∉ Ioo δ R from hpr),mul_zero]
  rw [hPolar,Measure.volume_eq_prod ℝ ℝ,
    setIntegral_prod_mul ((Ioo δ R).indicator (fun r : ℝ => r⁻¹)) (fun _ : ℝ => (1:ℝ))]
  have hRadial : (∫ r in Ioi (0:ℝ),(Ioo δ R).indicator (fun r : ℝ => r⁻¹) r)=Real.log (R/δ) := by
    rw [integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo]
    have hInter : Ioo δ R ∩ Ioi (0:ℝ)=Ioo δ R := by
      apply inter_eq_left.mpr
      exact fun r hr => hδ.trans hr.1
    rw [hInter,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hδR,
      integral_inv_of_pos hδ (hδ.trans_le hδR)]
  rw [hRadial]
  simp only [integral_const,MeasurableSet.univ,measureReal_restrict_apply,univ_inter,smul_eq_mul,mul_one]
  rw [Real.volume_real_Ioo_of_le (by linarith only [Real.pi_nonneg])]
  ring

theorem integral_annularComplexDoublePole {δ R : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R) (c : ℂ) :
    (∫ z : ℂ,annularComplexDoublePole δ R c z)=2*Real.pi*Real.log (R/δ) := by
  have hEq (z : ℂ) : annularComplexDoublePole δ R c z=annularComplexDoublePole δ R 0 (z-c) := by
    simp only [annularComplexDoublePole,sub_zero]
  simp_rw [hEq]
  rw [integral_sub_right_eq_self,integral_annularComplexDoublePole_zero hδ hδR]

theorem integrable_annularComplexDoublePole {δ R : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R) (c : ℂ) :
    Integrable (annularComplexDoublePole δ R c) volume := by
  rcases hδR.eq_or_lt with he|hStrict
  · subst R
    have hEq : annularComplexDoublePole δ δ c=fun _ => 0 := by
      funext z
      unfold annularComplexDoublePole
      exact if_neg (by intro h; exact (not_lt_of_ge h.1.le) h.2)
    rw [hEq]
    exact integrable_zero ℂ ℝ volume
  · by_contra hNot
    have h := integral_annularComplexDoublePole hδ hδR c
    rw [integral_undef hNot] at h
    have hLog : 0 < Real.log (R/δ) := Real.log_pos ((one_lt_div hδ).mpr hStrict)
    have hPos : 0 < 2*Real.pi*Real.log (R/δ) := by positivity
    linarith only [h,hPos]

theorem integrableOn_and_norm_integral_le_annular_doublePole
    {δ R C : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R) (hC : 0 ≤ C) (c : ℂ)
    {S : Set ℂ} (hS : MeasurableSet S)
    (hSub : S ⊆ {z : ℂ | δ < ‖z-c‖ ∧ ‖z-c‖ < R})
    (f : ℂ → ℂ) (hf : Measurable f)
    (hBound : ∀ z ∈ S,‖f z‖ ≤ C/(‖z-c‖^2)) :
    IntegrableOn f S ∧ ‖∫ z in S,f z‖ ≤ 2*Real.pi*C*Real.log (R/δ) := by
  have hPoleNonneg (z : ℂ) : 0 ≤ annularComplexDoublePole δ R c z := by
    unfold annularComplexDoublePole
    split_ifs <;> positivity
  have hI := (integrable_annularComplexDoublePole hδ hδR c).const_mul C
  have hPoint (z : ℂ) : ‖S.indicator f z‖ ≤ C*annularComplexDoublePole δ R c z := by
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz,annularComplexDoublePole,
        if_pos (show δ < ‖z-c‖ ∧ ‖z-c‖ < R from hSub hz)]
      simpa only [div_eq_mul_inv] using hBound z hz
    · rw [indicator_of_notMem hz,norm_zero]
      exact mul_nonneg hC (hPoleNonneg z)
  have hIf : Integrable (S.indicator f) volume := hI.mono'
    (hf.indicator hS).aestronglyMeasurable (ae_of_all _ hPoint)
  refine ⟨(integrable_indicator_iff hS).mp hIf,?_⟩
  rw [←integral_indicator hS]
  have h := (norm_integral_le_integral_norm (S.indicator f)).trans
    (integral_mono_ae hIf.norm hI (ae_of_all _ hPoint))
  rw [integral_const_mul,integral_annularComplexDoublePole hδ hδR c] at h
  exact h.trans_eq (by ring)

end
end AggarwalHuang

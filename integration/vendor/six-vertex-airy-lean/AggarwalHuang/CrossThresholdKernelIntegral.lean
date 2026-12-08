import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The logarithmic integral across a counting threshold
-/

namespace AggarwalHuang

open Set MeasureTheory Real
open scoped Interval

noncomputable section

theorem integral_regularized_inverse_sq {ε a D : ℝ}
    (hε : 0<ε) (ha : 0≤a) (hD : 0≤D) :
    (∫ b in (0:ℝ)..D, (ε+a+b)⁻¹^2) = (ε+a)⁻¹-(ε+a+D)⁻¹ := by
  have hPos (b : ℝ) (hb : b∈Icc 0 D) : 0<ε+a+b := by linarith only [hε,ha,hb.1]
  have hC : ContinuousOn (fun b : ℝ => (ε+a+b)⁻¹^2) (Icc 0 D) :=
    (continuousOn_const.add continuousOn_id).inv₀ (fun b hb => (hPos b hb).ne') |>.pow 2
  have hI : IntervalIntegrable (fun b : ℝ => (ε+a+b)⁻¹^2) volume 0 D :=
    hC.intervalIntegrable_of_Icc hD
  have hDeriv (b : ℝ) (hb : b∈uIcc 0 D) :
      HasDerivAt (fun b : ℝ => -(ε+a+b)⁻¹) ((ε+a+b)⁻¹^2) b := by
    have hb' : b∈Icc 0 D := by simpa only [uIcc_of_le hD] using hb
    change HasDerivAt (-(fun x : ℝ => (ε+a+x)⁻¹)) ((ε+a+b)⁻¹^2) b
    simpa only [one_div, inv_pow, id_eq, neg_div, neg_neg] using!
      (((hasDerivAt_id b).const_add (ε+a)).inv (hPos b hb').ne').neg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hI
  simpa only [add_zero,neg_sub_neg] using h

theorem integral_regularized_inverse_sq_le_inv {ε a D : ℝ}
    (hε : 0<ε) (ha : 0≤a) (hD : 0≤D) :
    (∫ b in (0:ℝ)..D, (ε+a+b)⁻¹^2) ≤ (ε+a)⁻¹ := by
  rw [integral_regularized_inverse_sq hε ha hD]
  exact sub_le_self _ (inv_nonneg.mpr (by linarith))

theorem integral_regularized_inverse_eq_log {ε D : ℝ} (hε : 0<ε) (hD : 0≤D) :
    (∫ a in (0:ℝ)..D, (ε+a)⁻¹) = Real.log (1+D/ε) := by
  have hShift := intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) ε (a:=0) (b:=D)
  rw [hShift]
  simp only [add_zero]
  rw [integral_inv_of_pos hε (by linarith only [hε,hD])]
  congr 1
  field_simp [hε.ne']

/-- The inverse-square singularity on the two sides of a threshold has
only logarithmic mass after a positive microscopic regularization. -/
theorem integrable_regularized_crossThresholdKernel_and_integral_le {ε D : ℝ}
    (hε : 0<ε) (hD : 0≤D) :
    let Q : Set (ℝ×ℝ) := Ioc 0 D ×ˢ Ioc 0 D
    let B (p : ℝ×ℝ) := (ε+p.1+p.2)⁻¹^2
    IntegrableOn B Q ((volume : Measure ℝ).prod volume) ∧
      (∫ p in Q, B p ∂((volume : Measure ℝ).prod volume))≤Real.log (1+D/ε) := by
  intro Q B
  have hC : ContinuousOn B (Icc 0 D ×ˢ Icc 0 D) := by
    apply ContinuousOn.pow
    apply ContinuousOn.inv₀
    · exact (continuousOn_const.add continuous_fst.continuousOn).add continuous_snd.continuousOn
    · intro p hp
      change ε + p.1 + p.2 ≠ 0
      exact ne_of_gt (by linarith only [hε,hp.1.1,hp.2.1])
  have hI : IntegrableOn B Q ((volume : Measure ℝ).prod volume) :=
    (hC.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  refine ⟨hI,?_⟩
  rw [setIntegral_prod _ hI]
  have hInner (a : ℝ) (ha : a∈Ioc 0 D) :
      (∫ b in Ioc (0:ℝ) D, B (a,b)) = (ε+a)⁻¹-(ε+a+D)⁻¹ := by
    rw [← intervalIntegral.integral_of_le hD]
    exact integral_regularized_inverse_sq hε ha.1.le hD
  have hCI : ContinuousOn (fun a : ℝ => (ε+a)⁻¹) (Icc 0 D) :=
    (continuousOn_const.add continuousOn_id).inv₀ (fun a ha => by
      change ε+a≠0
      linarith only [hε,ha.1])
  have hCJ : ContinuousOn (fun a : ℝ => (ε+a)⁻¹-(ε+a+D)⁻¹) (Icc 0 D) :=
    hCI.sub (((continuousOn_const.add continuousOn_id).add continuousOn_const).inv₀
      (fun a ha => by
        change ε+a+D≠0
        linarith only [hε,ha.1,hD]))
  calc
    (∫ a in Ioc (0:ℝ) D, ∫ b in Ioc (0:ℝ) D, B (a,b)) =
        ∫ a in Ioc (0:ℝ) D, ((ε+a)⁻¹-(ε+a+D)⁻¹) :=
      setIntegral_congr_fun measurableSet_Ioc hInner
    _ ≤ ∫ a in Ioc (0:ℝ) D, (ε+a)⁻¹ := by
      apply setIntegral_mono_on (hCJ.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (hCI.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
      intro a ha
      exact sub_le_self _ (inv_nonneg.mpr (by linarith only [hε,ha.1,hD]))
    _ = Real.log (1+D/ε) := by
      rw [← intervalIntegral.integral_of_le hD]
      exact integral_regularized_inverse_eq_log hε hD

/-- A complex kernel product bounded by the regularized inverse-square
model has a logarithmically bounded integral across the threshold. -/
theorem norm_integral_crossThresholdKernel_le {ε D C : ℝ}
    (hε : 0<ε) (hD : 0≤D) (hC : 0≤C) (f : ℝ×ℝ → ℂ)
    (hf : AEStronglyMeasurable f
      (((volume : Measure ℝ).prod volume).restrict (Ioc 0 D ×ˢ Ioc 0 D)))
    (hBound : ∀ᵐ p ∂(((volume : Measure ℝ).prod volume).restrict (Ioc 0 D ×ˢ Ioc 0 D)),
      ‖f p‖≤C*((ε+p.1+p.2)⁻¹^2)) :
    IntegrableOn f (Ioc 0 D ×ˢ Ioc 0 D) ((volume : Measure ℝ).prod volume) ∧
      ‖∫ p in Ioc 0 D ×ˢ Ioc 0 D, f p ∂((volume : Measure ℝ).prod volume)‖≤C*Real.log (1+D/ε) := by
  obtain ⟨hBI,hB⟩ := integrable_regularized_crossThresholdKernel_and_integral_le hε hD
  dsimp only at hBI hB
  have hFI : IntegrableOn f (Ioc 0 D ×ˢ Ioc 0 D) ((volume : Measure ℝ).prod volume) :=
    (hBI.const_mul C).mono' hf hBound
  refine ⟨hFI,(norm_integral_le_of_norm_le (hBI.const_mul C) hBound).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hB hC

end
end AggarwalHuang

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.Basic

/-!
# Bounds on strict subintervals pass to the closed endpoints

Actual interval integrability supplies continuity of the primitive. No
bound on the endpoint values of the integrand is required.
-/
namespace AggarwalHuang
open Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem intervalIntegral_test_le_of_strict_subinterval_bounds
    {f : ℝ → E} {a b C : ℝ} (hab : a < b) (hf : IntervalIntegrable f volume a b)
    (G : E → ℝ) (hG : Continuous G)
    (hBound : ∀ l r,a < l → l ≤ r → r < b → G (∫ q in l..r,f q) ≤ C) :
    G (∫ q in a..b,f q) ≤ C := by
  have hOpen (r : ℝ) (hr : r ∈ Ioo a b) : G (∫ q in a..r,f q) ≤ C := by
    have hPrimitive := intervalIntegral.continuousOn_primitive_interval' hf
      (show r ∈ uIcc a b by rw [uIcc_of_le hab.le];exact ⟨hr.1.le,hr.2.le⟩)
    rw [uIcc_of_le hab.le] at hPrimitive
    have hCont : ContinuousOn (fun l => G (∫ q in l..r,f q)) (Icc a b) := by
      simpa only [Function.comp_def, Pi.neg_apply, ←intervalIntegral.integral_symm] using hG.comp_continuousOn hPrimitive.neg
    have hFilter : 𝓝[>] a ≤ 𝓝[Icc a b] a := by
      rw [nhdsWithin]
      exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self))
    have hT := (hCont a ⟨le_rfl,hab.le⟩).mono_left hFilter
    apply le_of_tendsto hT
    filter_upwards [Ioo_mem_nhdsGT hr.1] with l hl
    exact hBound l r hl.1 hl.2.le hr.2
  have hPrimitive := intervalIntegral.continuousOn_primitive_interval' hf
    (show a ∈ uIcc a b by rw [uIcc_of_le hab.le];exact ⟨le_rfl,hab.le⟩)
  rw [uIcc_of_le hab.le] at hPrimitive
  have hCont := hG.comp_continuousOn hPrimitive
  have hFilter : 𝓝[<] b ≤ 𝓝[Icc a b] b := by
    rw [nhdsWithin]
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset (Ioo_mem_nhdsLT hab) Ioo_subset_Icc_self))
  have hT := (hCont b ⟨hab.le,le_rfl⟩).mono_left hFilter
  apply le_of_tendsto hT
  filter_upwards [Ioo_mem_nhdsLT hab] with r hr
  exact hOpen r hr

theorem norm_integral_le_of_strict_subinterval_bounds
    {f : ℝ → E} {a b C : ℝ} (hab : a < b) (hf : IntervalIntegrable f volume a b)
    (hBound : ∀ l r,a < l → l ≤ r → r < b → ‖∫ q in l..r,f q‖ ≤ C) :
    ‖∫ q in a..b,f q‖ ≤ C :=
  intervalIntegral_test_le_of_strict_subinterval_bounds hab hf norm continuous_norm hBound
end General

theorem abs_integral_le_of_strict_subinterval_bounds
    {f : ℝ → ℝ} {a b C : ℝ} (hab : a < b) (hf : IntervalIntegrable f volume a b)
    (hBound : ∀ l r,a < l → l ≤ r → r < b → |∫ q in l..r,f q| ≤ C) :
    |∫ q in a..b,f q| ≤ C :=
  intervalIntegral_test_le_of_strict_subinterval_bounds hab hf abs continuous_abs hBound

theorem abs_re_integral_le_of_strict_subinterval_bounds
    {f : ℝ → ℂ} {a b C : ℝ} (hab : a < b) (hf : IntervalIntegrable f volume a b)
    (hBound : ∀ l r,a < l → l ≤ r → r < b → |(∫ q in l..r,f q).re| ≤ C) :
    |(∫ q in a..b,f q).re| ≤ C :=
  intervalIntegral_test_le_of_strict_subinterval_bounds hab hf (fun z : ℂ => |z.re|)
    (continuous_abs.comp Complex.continuous_re) hBound

end
end AggarwalHuang

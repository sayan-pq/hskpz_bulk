import AggarwalHuang.DysonArcProductIntegrability
import AggarwalHuang.DysonTiltedEnclosingContour

/-! # Genuine finite native double-pole products, including real contour endpoints -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

theorem DysonContourArc.integrable_exponential_doublePole_product_of_avoiding
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (η : DysonContourArc c d) (δ : ℝ)
    (hAvoid : ∀ r ∈ Icc a b,∀ s ∈ Icc c d,γ.path r ≠ η.path s) :
    IntegrableOn (fun p : ℝ × ℝ => γ.velocity p.1*η.velocity p.2*
      (Complex.exp (-(δ:ℂ)*(γ.path p.1-η.path p.2))/(γ.path p.1-η.path p.2)^2))
      (Icc a b ×ˢ Icc c d) ((volume : Measure ℝ).prod volume) := by
  let K (p : ℂ × ℂ) := Complex.exp (-(δ:ℂ)*(p.1-p.2))/(p.1-p.2)^2
  have hK : Measurable K := by unfold K;fun_prop
  have hγ : ContinuousOn (fun p : ℝ × ℝ => γ.path p.1) (Icc a b ×ˢ Icc c d) :=
    γ.continuousOn_path.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hη : ContinuousOn (fun p : ℝ × ℝ => η.path p.2) (Icc a b ×ˢ Icc c d) :=
    η.continuousOn_path.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have hKC : ContinuousOn (fun p : ℝ × ℝ => K (γ.path p.1,η.path p.2)) (Icc a b ×ˢ Icc c d) := by
    apply (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (hγ.sub hη))).div
      ((hγ.sub hη).pow 2)
    intro p hp
    exact pow_ne_zero _ (sub_ne_zero.mpr (hAvoid p.1 hp.1 p.2 hp.2))
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hKC
  have hI := (γ.integrable_product_of_bounded_kernel hab hcd η K hK (M := max M 0)
    (le_max_right _ _) (fun r hr s hs => (hM (r,s) ⟨hr,hs⟩).trans (le_max_left _ _))).1
  exact (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mp hI

theorem DysonContourArc.integrable_doublePole_product_of_avoiding
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (η : DysonContourArc c d)
    (hAvoid : ∀ r ∈ Icc a b,∀ s ∈ Icc c d,γ.path r ≠ η.path s) :
    IntegrableOn (fun p : ℝ × ℝ => γ.velocity p.1*η.velocity p.2*
      (1/(γ.path p.1-η.path p.2)^2))
      (Icc a b ×ˢ Icc c d) ((volume : Measure ℝ).prod volume) := by
  simpa only [Complex.ofReal_zero,neg_zero,zero_mul,Complex.exp_zero] using
    γ.integrable_exponential_doublePole_product_of_avoiding hab hcd η 0 hAvoid

theorem DysonContourArc.integrable_reflected_exponential_doublePole_product_of_avoiding
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (η : DysonContourArc c d) (δ : ℝ)
    (hAvoid : ∀ r ∈ Icc a b,∀ s ∈ Icc c d,γ.path r ≠ conj (η.path s)) :
    IntegrableOn (fun p : ℝ × ℝ => γ.velocity p.1*conj (η.velocity p.2)*
      (Complex.exp (-(δ:ℂ)*(γ.path p.1-conj (η.path p.2)))/(γ.path p.1-conj (η.path p.2))^2))
      (Icc a b ×ˢ Icc c d) ((volume : Measure ℝ).prod volume) :=
  γ.integrable_exponential_doublePole_product_of_avoiding hab hcd η.conjugate δ hAvoid

theorem DysonContourArc.integrable_reflected_doublePole_product_of_avoiding
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (η : DysonContourArc c d)
    (hAvoid : ∀ r ∈ Icc a b,∀ s ∈ Icc c d,γ.path r ≠ conj (η.path s)) :
    IntegrableOn (fun p : ℝ × ℝ => γ.velocity p.1*conj (η.velocity p.2)*
      (1/(γ.path p.1-conj (η.path p.2))^2))
      (Icc a b ×ˢ Icc c d) ((volume : Measure ℝ).prod volume) :=
  γ.integrable_doublePole_product_of_avoiding hab hcd η.conjugate hAvoid

theorem DysonContourArc.double_exponential_doublePole_integral_eq_product
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (η : DysonContourArc c d) (δ : ℝ)
    (hAvoid : ∀ r ∈ Icc a b,∀ s ∈ Icc c d,γ.path r ≠ η.path s) :
    η.integral (fun z => γ.integral (fun w => Complex.exp (-(δ:ℂ)*(w-z))/(w-z)^2))=
      ∫ p in Icc a b ×ˢ Icc c d,γ.velocity p.1*η.velocity p.2*
        (Complex.exp (-(δ:ℂ)*(γ.path p.1-η.path p.2))/(γ.path p.1-η.path p.2)^2)
        ∂((volume : Measure ℝ).prod volume) := by
  have hJ : MeasurableSet (Icc a b ×ˢ Icc c d) := measurableSet_Icc.prod measurableSet_Icc
  have hI := γ.integrable_exponential_doublePole_product_of_avoiding hab hcd η δ hAvoid
  have h := γ.integral_integral_eq_rectangle hab hcd η
    (fun p : ℂ × ℂ => Complex.exp (-(δ:ℂ)*(p.1-p.2))/(p.1-p.2)^2)
    ((integrable_indicator_iff hJ).mpr hI)
  rwa [integral_indicator hJ] at h

theorem DysonContourArc.double_doublePole_integral_eq_product
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (η : DysonContourArc c d)
    (hAvoid : ∀ r ∈ Icc a b,∀ s ∈ Icc c d,γ.path r ≠ η.path s) :
    η.integral (fun z => γ.integral (fun w => 1/(w-z)^2))=
      ∫ p in Icc a b ×ˢ Icc c d,γ.velocity p.1*η.velocity p.2*
        (1/(γ.path p.1-η.path p.2)^2) ∂((volume : Measure ℝ).prod volume) := by
  simpa only [Complex.ofReal_zero,neg_zero,zero_mul,Complex.exp_zero] using
    γ.double_exponential_doublePole_integral_eq_product hab hcd η 0 hAvoid

theorem DysonContourArc.reflected_double_exponential_doublePole_integral_eq_product
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (η : DysonContourArc c d) (δ : ℝ)
    (hAvoid : ∀ r ∈ Icc a b,∀ s ∈ Icc c d,γ.path r ≠ conj (η.path s)) :
    η.conjugate.integral (fun z => γ.integral (fun w => Complex.exp (-(δ:ℂ)*(w-z))/(w-z)^2))=
      ∫ p in Icc a b ×ˢ Icc c d,γ.velocity p.1*conj (η.velocity p.2)*
        (Complex.exp (-(δ:ℂ)*(γ.path p.1-conj (η.path p.2)))/(γ.path p.1-conj (η.path p.2))^2)
        ∂((volume : Measure ℝ).prod volume) :=
  γ.double_exponential_doublePole_integral_eq_product hab hcd η.conjugate δ hAvoid

theorem DysonContourArc.reflected_double_doublePole_integral_eq_product
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (η : DysonContourArc c d)
    (hAvoid : ∀ r ∈ Icc a b,∀ s ∈ Icc c d,γ.path r ≠ conj (η.path s)) :
    η.conjugate.integral (fun z => γ.integral (fun w => 1/(w-z)^2))=
      ∫ p in Icc a b ×ˢ Icc c d,γ.velocity p.1*conj (η.velocity p.2)*
        (1/(γ.path p.1-conj (η.path p.2))^2) ∂((volume : Measure ℝ).prod volume) :=
  γ.double_doublePole_integral_eq_product hab hcd η.conjugate hAvoid

end
end AggarwalHuang

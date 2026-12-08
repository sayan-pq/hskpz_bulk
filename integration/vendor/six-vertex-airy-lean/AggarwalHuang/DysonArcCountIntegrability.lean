import AggarwalHuang.DysonArcProductIntegrability
import AggarwalHuang.DysonCircularPhaseResidue

/-!
# Genuine finite-product integrability of the Gaussian count kernel

Compact native arcs, source avoidance and mutual pole avoidance suffice.
No kernel bound or product-integrability conclusion is assumed.
-/

namespace AggarwalHuang

open Complex Set MeasureTheory

noncomputable section

theorem DysonContourArc.integrable_dysonCount_product_of_avoiding
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (δ : DysonContourArc a b) (γ : DysonContourArc c d)
    {n : ℕ} (x : Fin n → ℝ) (t E : ℝ)
    (hNodes : ∀ r ∈ Icc c d,∀ i,γ.path r ≠ (x i:ℂ))
    (hAvoid : ∀ q ∈ Icc a b,∀ r ∈ Icc c d,δ.path q ≠ γ.path r) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    Integrable (((Icc a b) ×ˢ (Icc c d)).indicator (fun p : ℝ × ℝ =>
      δ.velocity p.1*γ.velocity p.2*((F (γ.path p.2))⁻¹*deriv F (δ.path p.1)/
        (δ.path p.1-γ.path p.2)))) ((volume : Measure ℝ).prod volume) := by
  intro F
  let K (p : ℂ × ℂ) := (F p.2)⁻¹*deriv F p.1/(p.1-p.2)
  have hF : Continuous F := (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous
  have hDF : Continuous (deriv F) := continuous_gaussianInverseHeatIntegrand_deriv _ _ _
  have hK : Measurable K := ((hF.measurable.comp measurable_snd).inv.mul
    (hDF.measurable.comp measurable_fst)).div (measurable_fst.sub measurable_snd)
  have hW : ContinuousOn (fun p : ℝ × ℝ => δ.path p.1) ((Icc a b) ×ˢ Icc c d) :=
    δ.continuousOn_path.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hZ : ContinuousOn (fun p : ℝ × ℝ => γ.path p.2) ((Icc a b) ×ˢ Icc c d) :=
    γ.continuousOn_path.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have hKC : ContinuousOn (fun p : ℝ × ℝ => K (δ.path p.1,γ.path p.2))
      ((Icc a b) ×ˢ Icc c d) := by
    apply (((hF.comp_continuousOn hZ).inv₀ ?_).mul (hDF.comp_continuousOn hW)).div
      (hW.sub hZ) ?_
    · intro p hp
      exact gaussianInverseHeatIntegrand_ne_zero_of_not_start x t E (γ.path p.2) (hNodes p.2 hp.2)
    · intro p hp
      exact sub_ne_zero.mpr (hAvoid p.1 hp.1 p.2 hp.2)
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hKC
  exact (δ.integrable_product_of_bounded_kernel hab hcd γ K hK (M := max M 0)
    (le_max_right _ _) (fun q hq r hr => (hM (q,r) ⟨hq,hr⟩).trans (le_max_left _ _))).1

end
end AggarwalHuang

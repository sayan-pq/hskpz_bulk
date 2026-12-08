import AggarwalHuang.DysonCappedCombinedCovarianceData
import AggarwalHuang.DysonNormalizedResidueExpansion
import AggarwalHuang.DysonNormalizedResidueKernelArms
import AggarwalHuang.DysonDeformedArcKernel

/-! # Exact original-residue normalization on the actual capped enclosing contours -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

private theorem enclosing_path_nodes {m : ℕ} (x : Fin (m+1) → ℝ) {l r : ℝ}
    (Γ : DysonEnclosingContour l r) (hInside : ∀ i,x i ∈ Ioo l r) (e : Bool)
    (q : ℝ) (hq : q ∈ Icc l r) (i : Fin (m+1)) :
    (if e then Γ.lower else Γ.upper).path q ≠ (x i:ℂ) := by
  cases e
  · exact fun he => realNode_not_mem_arc (hInside i) Γ.upper_start Γ.upper_end
      (fun u hu => (Γ.upper_im_pos u hu).ne') ⟨q,hq,he⟩
  · exact fun he => realNode_not_mem_arc (hInside i) Γ.lower_start Γ.lower_end
      (fun u hu => (Γ.lower_im_neg u hu).ne) ⟨q,hq,he⟩

theorem DysonCappedCombinedCovarianceData.original_residue_integral_eq_normalized {m : ℕ}
    {x : Fin (m+1) → ℝ} {GA GB : VerticalGraph} {t a b cR cL T : ℝ}
    {S_b S_a : ℝ → ℂ} {hDb : Differentiable ℝ S_b} {hDCb : Continuous (deriv S_b)}
    {hDa : Differentiable ℝ S_a} {hDCa : Continuous (deriv S_a)}
    (C : DysonCappedCombinedCovarianceData x GA GB t a b cR cL T S_b S_a hDb hDCb hDa hDCa) :
    C.first.integral (fun z => C.second.integral (dysonCovarianceResidueOuterKernel x GA GB t a b cR cL z))=
      ((2*Real.pi*I:ℂ)^2*(t:ℂ)^2)*C.first.integral (fun z => C.second.integral
        (dysonNormalizedFullResidueKernel x GA GB t a b cR cL z)) := by
  let K := dysonNormalizedFullResidueKernel x GA GB t a b cR cL
  let c : ℂ := (2*Real.pi*I:ℂ)^2*(t:ℂ)^2
  have hFirst : (S_b (-T)).re ≤ (S_b T).re :=
    (C.first_splits.1.trans (C.first_splits.2.1.trans C.first_splits.2.2)).le
  have hSecond : (S_a (-T)).re ≤ (S_a T).re :=
    (C.second_splits.1.trans (C.second_splits.2.1.trans C.second_splits.2.2)).le
  have hInner (z : ℂ) (hz : ∀ i,z ≠ (x i:ℂ)) :
      C.second.integral (dysonCovarianceResidueOuterKernel x GA GB t a b cR cL z)=
        C.second.integral (fun w => c*K z w) := by
    apply C.second.integral_congr hSecond
    · rintro w ⟨q,hq,rfl⟩
      exact dysonCovarianceResidueOuterKernel_eq_normalizedFull x GA GB t a b cR cL _ _ hz
        (enclosing_path_nodes x C.second C.second_nodes true q hq)
    · rintro w ⟨q,hq,rfl⟩
      exact dysonCovarianceResidueOuterKernel_eq_normalizedFull x GA GB t a b cR cL _ _ hz
        (enclosing_path_nodes x C.second C.second_nodes false q hq)
  calc
    _=C.first.integral (fun z => C.second.integral (fun w => c*K z w)) := by
      apply C.first.integral_congr hFirst
      · rintro z ⟨q,hq,rfl⟩
        exact hInner _ (enclosing_path_nodes x C.first C.first_nodes true q hq)
      · rintro z ⟨q,hq,rfl⟩
        exact hInner _ (enclosing_path_nodes x C.first C.first_nodes false q hq)
    _=_ := by simp_rw [C.second.integral_const_mul];exact C.first.integral_const_mul c _

theorem DysonCappedCombinedCovarianceData.original_residue_products_integrable_of_normalized {m : ℕ}
    {x : Fin (m+1) → ℝ} {GA GB : VerticalGraph} {t a b cR cL T : ℝ}
    {S_b S_a : ℝ → ℂ} {hDb : Differentiable ℝ S_b} {hDCb : Continuous (deriv S_b)}
    {hDa : Differentiable ℝ S_a} {hDCa : Continuous (deriv S_a)}
    (C : DysonCappedCombinedCovarianceData x GA GB t a b cR cL T S_b S_a hDb hDCb hDa hDCa)
    (hI : ∀ e f : Bool,Integrable
      (dysonNativeProductKernel (if e then C.first.upper.conjugate else C.first.upper)
        (if f then C.second.upper.conjugate else C.second.upper)
        (dysonNormalizedFullResidueKernel x GA GB t a b cR cL))
      ((volume.restrict (Ioc (S_b (-T)).re (S_b T).re)).prod
        (volume.restrict (Ioc (S_a (-T)).re (S_a T).re)))) :
    ∀ e f : Bool,Integrable
      (dysonNativeProductKernel (if e then C.first.upper.conjugate else C.first.upper)
        (if f then C.second.upper.conjugate else C.second.upper)
        (dysonCovarianceResidueOuterKernel x GA GB t a b cR cL))
      ((volume.restrict (Ioc (S_b (-T)).re (S_b T).re)).prod
        (volume.restrict (Ioc (S_a (-T)).re (S_a T).re))) := by
  intro e f
  apply ((hI e f).const_mul ((2*Real.pi*I:ℂ)^2*(t:ℂ)^2)).congr
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
  have hNodes₁ : ∀ i,(if e then C.first.upper.conjugate else C.first.upper).path p.1 ≠ (x i:ℂ) := by
    rw [←C.first_reflection]
    exact enclosing_path_nodes x C.first C.first_nodes e p.1 ⟨hp.1.1.le,hp.1.2⟩
  have hNodes₂ : ∀ i,(if f then C.second.upper.conjugate else C.second.upper).path p.2 ≠ (x i:ℂ) := by
    rw [←C.second_reflection]
    exact enclosing_path_nodes x C.second C.second_nodes f p.2 ⟨hp.2.1.le,hp.2.2⟩
  unfold dysonNativeProductKernel
  rw [dysonCovarianceResidueOuterKernel_eq_normalizedFull x GA GB t a b cR cL _ _ hNodes₁ hNodes₂]
  ring

end
end AggarwalHuang

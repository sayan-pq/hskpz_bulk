import AggarwalHuang.DysonCovarianceCombinedCrossIntegral
import AggarwalHuang.DysonRadialCoreCovarianceAvoidance
import AggarwalHuang.DysonGraphProductPhysicalPieces

/-! # Exact combined mixed covariance on the actual finite radial cores

The undeformed Gaussian product supplies its own integrability.  The genuine
source graph and residue products therefore control the combined mixed term;
no separate integrability assertion for GR or RG is used.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2200000

theorem DysonContourArc.exists_common_strict_real_window
    {a b A B cL cR : ℝ} (U : DysonContourArc a b) (V : DysonContourArc A B)
    (hU : ∀ r ∈ Icc a b,cL < (U.path r).re ∧ (U.path r).re < cR)
    (hV : ∀ r ∈ Icc A B,cL < (V.path r).re ∧ (V.path r).re < cR) :
    ∃ L R : ℝ,cL < L ∧ R < cR ∧
      (∀ r ∈ Icc a b,(U.path r).re ∈ Icc L R) ∧
      (∀ r ∈ Icc A B,(V.path r).re ∈ Icc L R) := by
  let K := U.path '' Icc a b ∪ V.path '' Icc A B
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn U.continuousOn_path).union
    (isCompact_Icc.image_of_continuousOn V.continuousOn_path)
  have hLo : ∀ z ∈ K,cL < z.re := by
    rintro z (⟨r,hr,rfl⟩|⟨r,hr,rfl⟩)
    · exact (hU r hr).1
    · exact (hV r hr).1
  have hHi : ∀ z ∈ K,z.re < cR := by
    rintro z (⟨r,hr,rfl⟩|⟨r,hr,rfl⟩)
    · exact (hU r hr).2
    · exact (hV r hr).2
  obtain ⟨L,hL,hLK⟩ := hK.exists_forall_le' Complex.continuous_re.continuousOn hLo
  obtain ⟨R,hR,hKR⟩ := hK.exists_forall_le' Complex.continuous_re.neg.continuousOn
    (fun z hz => neg_lt_neg (hHi z hz))
  refine ⟨L,-R,hL,by linarith only [hR],?_,?_⟩
  · intro r hr
    exact ⟨hLK _ (Or.inl ⟨r,hr,rfl⟩),by have h : R ≤ -(U.path r).re := hKR _ (Or.inl ⟨r,hr,rfl⟩); linarith only [h]⟩
  · intro r hr
    exact ⟨hLK _ (Or.inr ⟨r,hr,rfl⟩),by have h : R ≤ -(V.path r).re := hKR _ (Or.inr ⟨r,hr,rfl⟩); linarith only [h]⟩

theorem dysonCovarianceGraphGraphOuterKernel_eq_time_sq_graph_product {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) (t a b : ℝ) (z w : ℂ) :
    dysonCovarianceGraphGraphOuterKernel x GA GB t a b z w=
      (t:ℂ)^2*dysonGraphTwoPoleOuterKernel x t a b GA GB z w := by
  unfold dysonCovarianceGraphGraphOuterKernel dysonGraphTwoPoleOuterKernel gaussianTwoPoleGraphIntegral
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem dyson_radial_combined_core_integrable_and_decomposition {m : ℕ}
    (x : Fin (m+1) → ℝ) {t ua va ub vb l₁ r₁ l₂ r₂ cL cR : ℝ}
    (ht : 0 < t) (hva : 0 < va) (hvb : 0 < vb)
    (hMassa : dysonHeightMass x ua va=t⁻¹) (hMassb : dysonHeightMass x ub vb=t⁻¹)
    (DA : DysonDescentGraphPhaseData x t ua va ht hva hMassa)
    (DB : DysonDescentGraphPhaseData x t ub vb ht hvb hMassb)
    (hObs : dysonGraphEdge t x ua va ≠ dysonGraphEdge t x ub vb)
    (S_b S_a : ℝ → ℂ)
    (hDb : Differentiable ℝ S_b) (hDCb : Continuous (deriv S_b))
    (hDa : Differentiable ℝ S_a) (hDCa : Continuous (deriv S_a))
    (hZb : S_b 0=stieltjesSpectralPoint ub vb) (hZa : S_a 0=stieltjesSpectralPoint ua va)
    (hUb : ∀ r,0 < (S_b r).im) (hUa : ∀ r,0 < (S_a r).im)
    (hPb : ∀ r,finiteDysonPhase t (dysonGraphEdge t x ub vb) x (S_b r)=
      finiteDysonPhase t (dysonGraphEdge t x ub vb) x (stieltjesSpectralPoint ub vb)+
        ((‖dysonSaddleHessian x ub vb‖*r^2/2:ℝ):ℂ))
    (hPa : ∀ r,finiteDysonPhase t (dysonGraphEdge t x ua va) x (S_a r)=
      finiteDysonPhase t (dysonGraphEdge t x ua va) x (stieltjesSpectralPoint ua va)+
        ((‖dysonSaddleHessian x ua va‖*r^2/2:ℝ):ℂ))
    (hEnds₁ : l₁ ≤ r₁) (hEnds₂ : l₂ ≤ r₂)
    (hLines₁ : ∀ r ∈ Icc l₁ r₁,cL < (S_b r).re ∧ (S_b r).re < cR)
    (hLines₂ : ∀ r ∈ Icc l₂ r₂,cL < (S_a r).re ∧ (S_a r).re < cR)
    (e f : Bool) :
    let U := if e then (c1DysonContourArc S_b hDb hDCb l₁ r₁).conjugate else c1DysonContourArc S_b hDb hDCb l₁ r₁
    let V := if f then (c1DysonContourArc S_a hDa hDCa l₂ r₂).conjugate else c1DysonContourArc S_a hDa hDCa l₂ r₂
    let a := dysonGraphEdge t x ua va
    let b := dysonGraphEdge t x ub vb
    ∀ (_hGG : IntegrableOn (dysonNativeProductKernel U V (dysonGraphTwoPoleOuterKernel x t a b DA.graph DB.graph))
        (uIcc l₁ r₁ ×ˢ uIcc l₂ r₂) (volume.prod volume))
      (_hRR : IntegrableOn (dysonNativeProductKernel U V (dysonCovarianceResidueOuterKernel x DA.graph DB.graph t a b cR cL))
        (uIcc l₁ r₁ ×ˢ uIcc l₂ r₂) (volume.prod volume)),
    IntegrableOn (dysonNativeProductKernel U V (dysonCovarianceCombinedCrossOuterKernel x DA.graph DB.graph t a b cR cL))
        (uIcc l₁ r₁ ×ˢ uIcc l₂ r₂) (volume.prod volume) ∧
      U.integral (fun z => V.integral (dysonCovarianceTwoPoleOuterKernel x t a b cR cL z))=
        U.integral (fun z => V.integral (dysonCovarianceGraphGraphOuterKernel x DA.graph DB.graph t a b z))+
        U.integral (fun z => V.integral (dysonCovarianceCombinedCrossOuterKernel x DA.graph DB.graph t a b cR cL z))+
        U.integral (fun z => V.integral (dysonCovarianceResidueOuterKernel x DA.graph DB.graph t a b cR cL z)) := by
  intro U V a b hGG hRR
  have hReU (r) : (U.path r).re=(S_b r).re := by cases e <;> rfl
  have hReV (r) : (V.path r).re=(S_a r).re := by cases f <;> rfl
  obtain ⟨L,R,hL,hR,hUR,hVR⟩ := U.exists_common_strict_real_window V
    (by simpa only [hReU] using hLines₁) (by simpa only [hReV] using hLines₂)
  have hNodesU (r) (_hr : r ∈ Icc l₁ r₁) (i) : U.path r ≠ (x i:ℂ) := by
    have hIm : (U.path r).im ≠ 0 := by
      cases e
      · exact (hUb r).ne'
      · change -(S_b r).im ≠ 0
        exact neg_ne_zero.mpr (hUb r).ne'
    exact fun he => hIm (by simp only [he,Complex.ofReal_im])
  have hNodesV (r) (_hr : r ∈ Icc l₂ r₂) (i) : V.path r ≠ (x i:ℂ) := by
    have hIm : (V.path r).im ≠ 0 := by
      cases f
      · exact (hUa r).ne'
      · change -(S_a r).im ≠ 0
        exact neg_ne_zero.mpr (hUa r).ne'
    exact fun he => hIm (by simp only [he,Complex.ofReal_im])
  have hRestr {K : ℝ×ℝ → ℂ} (hK : IntegrableOn K (uIcc l₁ r₁ ×ˢ uIcc l₂ r₂) (volume.prod volume)) :
      Integrable K ((volume.restrict (Ioc l₁ r₁)).prod (volume.restrict (Ioc l₂ r₂))) := by
    rw [uIcc_of_le hEnds₁,uIcc_of_le hEnds₂] at hK
    simpa only [IntegrableOn,Measure.prod_restrict] using
      hK.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hGG' : Integrable (dysonNativeProductKernel U V (dysonCovarianceGraphGraphOuterKernel x DA.graph DB.graph t a b))
      ((volume.restrict (Ioc l₁ r₁)).prod (volume.restrict (Ioc l₂ r₂))) := by
    apply ((hRestr hGG).const_mul ((t:ℂ)^2)).congr
    filter_upwards [] with p
    unfold dysonNativeProductKernel
    rw [dysonCovarianceGraphGraphOuterKernel_eq_time_sq_graph_product]
    ring
  obtain ⟨hCross,hEq⟩ := U.covarianceTwoPole_combined_cross_decomposition hEnds₁ hEnds₂ V x ht a b hR hL
    hUR hVR hNodesU hNodesV DA.graph DB.graph DA.bounded_re DA.velocity_measurable DA.velocity_bound
    DB.bounded_re DB.velocity_measurable DB.velocity_bound
    (dyson_radial_core_ae_avoids_two_graphs x ht hva hvb hMassa hMassb DA DB hObs S_b S_a
      hDb hDCb hDa hDCa hZb hZa hUb hUa hPb hPa e f) hGG' (hRestr hRR)
  have hCross' : IntegrableOn (dysonNativeProductKernel U V (dysonCovarianceCombinedCrossOuterKernel x DA.graph DB.graph t a b cR cL))
      (uIcc l₁ r₁ ×ˢ uIcc l₂ r₂) (volume.prod volume) := by
    rw [uIcc_of_le hEnds₁,uIcc_of_le hEnds₂,IntegrableOn,←Measure.prod_restrict,
      ←restrict_Ioc_eq_restrict_Icc,←restrict_Ioc_eq_restrict_Icc]
    exact hCross
  exact ⟨hCross',hEq⟩

end
end AggarwalHuang

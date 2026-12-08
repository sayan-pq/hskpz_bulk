import AggarwalHuang.GluedReflectedVerticalGraph
import AggarwalHuang.DysonLowHeightSourceEndpoint
import AggarwalHuang.DysonHighHeightSaddleEndpoint
import AggarwalHuang.DysonLowDescentHeightArc
import AggarwalHuang.ClosedIntervalEndpointExtension
import AggarwalHuang.ContinuousHalfLineBound
import AggarwalHuang.ReflectedGraphBounds
import AggarwalHuang.HeightPhaseImage

/-!
# The actual native descent graph from its two constructed phase sheets

The lower source endpoint, common saddle tangent and genuine upper
infinite sheet supply every hypothesis of the native graph constructor.
The output keeps exact canonical path and velocity formulas for later
count-integral transfers.
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate

noncomputable section

theorem exists_dyson_descent_verticalGraph_of_phase_sheets {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (WH WL : C(Ioi (0:ℝ),ℂ))
    (hHU : ∀ q,0 < (WH q).im)
    (hHP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (WH q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hHE : Tendsto WH (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hHHeight : Tendsto (fun q => (WH q).im) atTop atTop)
    (hLU : ∀ q,0 < (WL q).im)
    (hLP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (WL q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hLE : Tendsto WL (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u v)))
    (hLJ : ∀ q,t⁻¹ < dysonHeightMass x (WL q).re (WL q).im)
    (hLHeight : Tendsto (fun q => (WL q).im) atTop (𝓝 0))
    (i : Fin (m+1)) (hNode : Tendsto WL atTop (𝓝 (x i:ℂ))) (ν τ : ℂ)
    (hSourceVelocity : Tendsto (fun q : Ioi (0:ℝ) =>
      let V := -(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (WL q))⁻¹
      V/(V.im:ℂ)) atTop (𝓝 ν))
    (hHVelocity : Tendsto (fun q : Ioi (0:ℝ) =>
      let V := -(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (WH q))⁻¹
      V/(V.im:ℂ)) (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 τ))
    (hLVelocity : Tendsto (fun q : Ioi (0:ℝ) =>
      let V := -(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (WL q))⁻¹
      V/(V.im:ℂ)) (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 τ)) :
    let DH := dyson_high_descent_height_data x ht hv hMass WH hHU hHP hHE hHHeight
    let DL := dyson_low_descent_height_data x ht hv hMass WL hLU hLP hLE hLJ
    let s := stieltjesSpectralPoint u v
    let VH (q : ℝ) := -(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (positiveCurveExtension WH s q))⁻¹
    let VL (q : ℝ) := -(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (positiveCurveExtension WL s q))⁻¹
    let LP := lowerHeightSourceExtension WL DL.1 DL.2.1 hLHeight s (x i:ℂ)
    let HP := positiveHeightCurvePath WH DH.1 DH.2.1 hHHeight s
    let LR := lowerHeightCurveVelocity WL DL.1 DL.2.1 hLHeight VL
    let HR := positiveHeightCurveVelocity WH DH.1 DH.2.1 hHHeight VH
    let LV := closedIntervalEndpointExtension LR 0 v ν τ
    let HV := halfLineEndpointExtension HR v τ
    ∃ γ : VerticalGraph,
      γ.path=reflectedUpperHeightPath (positiveHeightGluedPath LP HP v) ∧
      γ.velocity=reflectedUpperHeightVelocity (positiveHeightGluedVelocity LV HV v) ∧
      γ.path 0=(x i:ℂ) ∧ γ.path v=s ∧
      (∀ y,γ.path (-y)=conj (γ.path y)) ∧
      (∀ y,0 < y →
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).im=
          (finiteDysonPhase t (dysonGraphEdge t x u v) x s).im ∧
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).re ≤
          (finiteDysonPhase t (dysonGraphEdge t x u v) x s).re) ∧
      ∃ B M : ℝ,0 < B ∧ 0 < M ∧
        (∀ y,|(γ.path y).re| ≤ B) ∧ AEStronglyMeasurable γ.velocity volume ∧
        ∀ y,‖γ.velocity y‖ ≤ M := by
  intro DH DL s VH VL LP HP LR HR LV HV
  obtain ⟨hHPv,hHPC,hHPI,hHPD,hHRC,hHRτ,hHPτ⟩ :=
    dyson_highHeight_saddle_endpoint x ht hv hMass WH hHU hHP hHE hHHeight DH.1 DH.2.1 τ hHVelocity
  have hLPC : ContinuousOn LP (Icc 0 v) := continuousOn_lowerHeightSourceExtension WL DL.1 DL.2.1 hLHeight
    s (x i:ℂ) hv hNode hLE
  have hLPv : LP v=s := lowerHeightSourceExtension_saddle WL DL.1 DL.2.1 hLHeight s (x i:ℂ) hv
  have hLI : ∀ y ∈ Icc (0:ℝ) v,(LP y).im=y := fun y hy =>
    lowerHeightSourceExtension_im WL DL.1 DL.2.1 hLHeight s (x i:ℂ) hv (by simp)
      (stieltjesSpectralPoint_im u v) hy
  have hLRC : ContinuousOn LR (Ioo 0 v) := continuousOn_lowerHeightCurveVelocity WL DL.1 DL.2.1 hLHeight VL
    DL.2.2.1 DL.2.2.2.2
  have hSourceReal : Tendsto (fun q : Ioi (0:ℝ) => VL q.val/((VL q.val).im:ℂ)) atTop (𝓝 ν) := by
    simpa only [VL,positiveCurveExtension_of_pos WL s (show 0 < _ from Subtype.property _)] using hSourceVelocity
  have hLRν : Tendsto LR (𝓝[>] 0) (𝓝 ν) :=
    tendsto_lowerHeightSourceVelocity_zero WL DL.1 DL.2.1 hLHeight VL ν hSourceReal
  have hLowReal : Tendsto (fun q : ℝ => VL q/((VL q).im:ℂ)) (𝓝[>] 0) (𝓝 τ) := by
    apply tendsto_positive_real_of_subtype_zero
    simpa only [VL,positiveCurveExtension_of_pos WL s (show 0 < _ from Subtype.property _)] using hLVelocity
  have hLRτ : Tendsto LR (𝓝[<] v) (𝓝 τ) :=
    tendsto_lowerHeightCurveVelocity_saddle WL DL.1 DL.2.1 hLHeight VL τ hLowReal
  have hLVC : Continuous LV := continuous_closedIntervalEndpointExtension LR hv ν τ hLRC hLRν hLRτ
  have hHVC : Continuous HV := continuous_halfLineEndpointExtension HR v τ hHRC hHRτ
  have hLV0 : LV 0=ν := closedIntervalEndpointExtension_left LR 0 v ν τ
  have hLVv : LV v=τ := closedIntervalEndpointExtension_right LR 0 v ν τ hv
  have hHVv : HV v=τ := halfLineEndpointExtension_of_le HR v τ le_rfl
  have hLPD (y : ℝ) (hy : y ∈ Ioo (0:ℝ) v) : HasDerivAt LP (LV y) y := by
    rw [show LV y=LR y from closedIntervalEndpointExtension_of_mem LR 0 v ν τ hy]
    exact hasDerivAt_lowerHeightSourceExtension WL DL.1 DL.2.1 hLHeight s (x i:ℂ) VL
      DL.2.2.2.1 DL.2.2.2.2 hy
  have hHPD' (y : ℝ) (hy : y ∈ Ioi v) : HasDerivAt HP (HV y) y := by
    rw [show HV y=HR y from halfLineEndpointExtension_of_gt HR v τ hy]
    exact hHPD y hy
  have hLP0 : HasDerivWithinAt LP (LV 0) (Ioi 0) 0 := by
    rw [hLV0]
    exact dyson_lowHeight_sourceEndpoint_right_derivative x ht hv hMass WL hLU hLP hLJ DL.1 DL.2.1
      hLHeight i hNode ν hSourceVelocity
  have hLPτ : HasDerivWithinAt LP (LV v) (Iio v) v := by
    rw [hLVv]
    apply hasDerivWithinAt_left_of_continuous_derivative_limit LP LR v τ (Ioo 0 v) (Ioo_mem_nhdsLT hv)
    · exact (hLPC v ⟨hv.le,le_rfl⟩).mono Ioo_subset_Icc_self
    · intro y hy
      exact hasDerivAt_lowerHeightSourceExtension WL DL.1 DL.2.1 hLHeight s (x i:ℂ) VL
        DL.2.2.2.1 DL.2.2.2.2 hy
    · exact hLRτ
  have hHPτ' : HasDerivWithinAt HP (HV v) (Ioi v) v := by rw [hHVv];exact hHPτ
  let γ := gluedReflectedVerticalGraph LP HP LV HV hv hLPC hHPC (hLPv.trans hHPv.symm)
    (hLVv.trans hHVv.symm) hLI hHPI hLPD hHPD' hLP0 hLPτ hHPτ' hLVC.continuousOn hHVC.continuousOn
  have hγPath : γ.path=reflectedUpperHeightPath (positiveHeightGluedPath LP HP v) := rfl
  have hγVel : γ.velocity=reflectedUpperHeightVelocity (positiveHeightGluedVelocity LV HV v) := rfl
  have hPZero : positiveHeightGluedPath LP HP v 0=(x i:ℂ) := by
    rw [positiveHeightGluedPath,if_pos hv.le]
    exact lowerHeightSourceExtension_zero WL DL.1 DL.2.1 hLHeight s (x i:ℂ)
  refine ⟨γ,hγPath,hγVel,?_,?_,?_,?_,?_⟩
  · rw [hγPath,reflectedUpperHeightPath_nonneg _ le_rfl,hPZero]
  · rw [hγPath,reflectedUpperHeightPath_nonneg _ hv.le,positiveHeightGluedPath,if_pos le_rfl,hLPv]
  · intro y
    rw [hγPath]
    exact reflectedUpperHeightPath_neg_eq_conj _ (by rw [hPZero];simp) y
  · intro y hy
    rw [hγPath,reflectedUpperHeightPath_nonneg _ hy.le]
    exact canonicalHeightGluedPath_phase_im_re _ s (x i:ℂ) hv WL WH DL.1 DL.2.1 hLHeight
      DH.1 DH.2.1 hHHeight hLP hHP hy
  · have hLowCompact : IsCompact (LP '' Icc 0 v) := isCompact_Icc.image_of_continuousOn hLPC
    obtain ⟨BL,hBL⟩ := hLowCompact.isBounded.exists_norm_le
    have hHighRe := dyson_highHeight_path_re_tendsto_observation x ht WH hHP DH.1 DH.2.1 hHHeight
    obtain ⟨BH,hBHPos,hBH⟩ := exists_pos_norm_bound_on_halfLine (fun y => (HP y).re) v
      (dysonGraphEdge t x u v) (Complex.continuous_re.comp_continuousOn hHPC) hHighRe
    let B := max 1 (max BL BH)
    have hBPos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hLowRe (y : ℝ) (hy : y ∈ Icc (0:ℝ) v) : |(LP y).re| ≤ B :=
      (Complex.abs_re_le_norm _).trans ((hBL (LP y) (mem_image_of_mem _ hy)).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
    have hHighReBound (y : ℝ) (hy : y ∈ Ici v) : |(HP y).re| ≤ B := by
      have h := hBH y hy
      rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_right _ _).trans (le_max_right _ _))
    have hLowVelCompact : IsCompact (LV '' Icc 0 v) := isCompact_Icc.image_of_continuousOn hLVC.continuousOn
    obtain ⟨ML,hML⟩ := hLowVelCompact.isBounded.exists_norm_le
    have hHighVel : Tendsto HR atTop (𝓝 I) := dyson_highHeight_velocity_tendsto_I x ht WH hHP DH.1 DH.2.1 hHHeight
    have hHighClosedVel : Tendsto HV atTop (𝓝 I) := by
      apply hHighVel.congr'
      filter_upwards [eventually_gt_atTop v] with y hy
      exact (halfLineEndpointExtension_of_gt HR v τ hy).symm
    obtain ⟨MH,hMHPos,hMH⟩ := exists_pos_norm_bound_on_halfLine HV v I hHVC.continuousOn hHighClosedVel
    let M := max 1 (max ML MH)
    have hMPos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hLowVel (y : ℝ) (hy : y ∈ Icc (0:ℝ) v) : ‖LV y‖ ≤ M :=
      (hML (LV y) (mem_image_of_mem _ hy)).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hHighVelBound (y : ℝ) (hy : y ∈ Ici v) : ‖HV y‖ ≤ M :=
      (hMH y hy).trans ((le_max_right _ _).trans (le_max_right _ _))
    refine ⟨B,M,hBPos,hMPos,?_,?_,?_⟩
    · intro y
      rw [hγPath]
      exact abs_re_reflected_positiveHeightGluedPath_le hLowRe hHighReBound y
    · rw [hγVel]
      exact (measurable_reflectedUpperHeightVelocity _
        (continuous_positiveHeightGluedVelocity hv hLVC.continuousOn hHVC.continuousOn
          (hLVv.trans hHVv.symm)).measurable).aestronglyMeasurable
    · intro y
      rw [hγVel]
      exact norm_reflected_positiveHeightGluedVelocity_le hv hLowVel hHighVelBound y

end
end AggarwalHuang

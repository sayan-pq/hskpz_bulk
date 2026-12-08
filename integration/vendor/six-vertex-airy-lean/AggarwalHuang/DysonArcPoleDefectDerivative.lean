import AggarwalHuang.DysonGraphSideLogDefectZero
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue

/-! # Actual differentiation of a finite native pole integral and its log defect -/
namespace AggarwalHuang
open Complex Set Filter Metric MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 400000

theorem DysonContourArc.hasDerivAt_integral_simplePole {a b : ℝ} (hab : a ≤ b)
    (U : DysonContourArc a b) {v : ℂ} (hNo : v ∉ U.path '' Icc a b) :
    HasDerivAt (fun z => U.integral (fun u => (u-z)⁻¹))
      (U.integral (fun u => ((u-v)^2)⁻¹)) v := by
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let K := U.path '' Icc a b
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn U.continuousOn_path
  have hKN : K.Nonempty := ⟨U.path a,mem_image_of_mem _ (left_mem_Icc.mpr hab)⟩
  obtain ⟨w₀,hw₀,hMin⟩ := hK.exists_isMinOn hKN
    ((continuous_id.sub continuous_const).norm.continuousOn : ContinuousOn (fun u : ℂ => ‖u-v‖) K)
  let δ := ‖w₀-v‖/2
  have hδ : 0 < δ := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => hNo (he ▸ hw₀)))) (by norm_num)
  have hDen (z : ℂ) (hz : z ∈ ball v δ) (q : ℝ) (hq : q ∈ Icc a b) : δ ≤ ‖U.path q-z‖ := by
    have hNear : ‖z-v‖ < δ := by simpa only [mem_ball,dist_eq_norm] using hz
    have hFar : ‖w₀-v‖ ≤ ‖U.path q-v‖ := hMin (mem_image_of_mem _ hq)
    have hTri : ‖U.path q-v‖ ≤ ‖U.path q-z‖+‖z-v‖ := by
      calc
        _ = ‖(U.path q-z)+(z-v)‖ := by congr 1;ring
        _ ≤ _ := norm_add_le _ _
    dsimp only [δ] at *
    linarith only [hNear,hFar,hTri]
  have hVI : Integrable U.velocity μ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab enorm_ne_top).mp U.intervalIntegrable_velocity
  have hPM : AEStronglyMeasurable U.path μ := U.continuousOn_path.aestronglyMeasurable measurableSet_Icc
  have hMeas (z : ℂ) : AEStronglyMeasurable (fun q => U.velocity q/(U.path q-z)) μ :=
    (hVI.aestronglyMeasurable.aemeasurable.div (hPM.aemeasurable.sub_const z)).aestronglyMeasurable
  have hDerivMeas : AEStronglyMeasurable (fun q => U.velocity q/(U.path q-v)^2) μ :=
    (hVI.aestronglyMeasurable.aemeasurable.div ((hPM.aemeasurable.sub_const v).pow_const 2)).aestronglyMeasurable
  have hBall : v ∈ ball v δ := mem_ball_self hδ
  have hInt : Integrable (fun q => U.velocity q/(U.path q-v)) μ := by
    apply (hVI.norm.div_const δ).mono' (hMeas v)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hδ (hDen v hBall q hq)
  have hDiff (q : ℝ) (hq : q ∈ Icc a b) (z : ℂ) (hz : z ∈ ball v δ) :
      HasDerivAt (fun ζ : ℂ => U.velocity q/(U.path q-ζ)) (U.velocity q/(U.path q-z)^2) z := by
    have hNZ : U.path q-z ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hDen z hz q hq))
    simpa only [Pi.div_def,Pi.sub_def,id_eq,zero_mul,mul_neg_one,zero_sub,neg_neg] using
      (hasDerivAt_const z (U.velocity q)).div
        ((hasDerivAt_const z (U.path q)).sub (hasDerivAt_id z)) hNZ
  have hBound : ∀ᵐ q ∂μ,∀ z ∈ ball v δ,‖U.velocity q/(U.path q-z)^2‖ ≤ ‖U.velocity q‖/(δ^2) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
    intro z hz
    rw [norm_div,norm_pow]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hδ)
      (pow_le_pow_left₀ hδ.le (hDen z hz q hq) 2)
  have hD : HasDerivAt (fun z : ℂ => ∫ q,U.velocity q/(U.path q-z) ∂μ)
      (∫ q,U.velocity q/(U.path q-v)^2 ∂μ) v :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ)
      (F:=fun (z : ℂ) (q : ℝ) => U.velocity q/(U.path q-z))
      (F':=fun (z : ℂ) (q : ℝ) => U.velocity q/(U.path q-z)^2)
      (x₀:=v) (bound:=fun q : ℝ => ‖U.velocity q‖/(δ^2)) (Metric.ball_mem_nhds v hδ)
    (Eventually.of_forall hMeas) hInt hDerivMeas hBound (hVI.norm.div_const (δ^2))
    ((ae_restrict_mem measurableSet_Icc).mono (fun q hq => hDiff q hq))).2
  have hNative (z : ℂ) : U.integral (fun u => (u-z)⁻¹)=∫ q,U.velocity q/(U.path q-z) ∂μ := by
    unfold DysonContourArc.integral
    rw [intervalIntegral.integral_of_le hab,←integral_Icc_eq_integral_Ioc]
    rfl
  have hSquare : U.integral (fun u => ((u-v)^2)⁻¹)=∫ q,U.velocity q/(U.path q-v)^2 ∂μ := by
    unfold DysonContourArc.integral
    rw [intervalIntegral.integral_of_le hab,←integral_Icc_eq_integral_Ioc]
    rfl
  have hFun : (fun z : ℂ => U.integral (fun u => (u-z)⁻¹))=
      (fun z => ∫ q,U.velocity q/(U.path q-z) ∂μ) := funext hNative
  rw [hFun,hSquare]
  exact hD

theorem hasDerivAt_nativeSimplePoleLogDefect_zero {a b : ℝ} (hab : a ≤ b)
    (U : DysonContourArc a b) {v : ℂ} (hNo : v ∉ U.path '' Icc a b)
    (hEnd : v-U.path b ∈ Complex.slitPlane) (hStart : v-U.path a ∈ Complex.slitPlane) :
    HasDerivAt (nativeSimplePoleLogDefect U) 0 v := by
  have hI := U.hasDerivAt_integral_simplePole hab hNo
  have hPoleInt : U.integral (fun u => ((u-v)^2)⁻¹)=(v-U.path b)⁻¹-(v-U.path a)⁻¹ := by
    have hNoq (q : ℝ) (hq : q ∈ Icc a b) : U.path q-v ≠ 0 :=
      sub_ne_zero.mpr (fun he => hNo ⟨q,hq,he⟩)
    have h := U.integral_eq_sub_of_primitive hab (F:=fun u => -(u-v)⁻¹)
      (f:=fun u => ((u-v)^2)⁻¹) ?_ ?_
    · convert h using 1
      rw [show U.path b-v=-(v-U.path b) by ring,
        show U.path a-v=-(v-U.path a) by ring,inv_neg,inv_neg,neg_neg,neg_neg]
    · rintro u ⟨q,hq,rfl⟩
      simpa only [Pi.neg_def,Pi.inv_def,neg_div,neg_neg,one_div,id_eq] using
        (((hasDerivAt_id (U.path q)).sub_const v).inv (hNoq q hq)).neg
    · exact ((continuousOn_id.sub continuousOn_const).pow 2).inv₀ (by
        rintro u ⟨q,hq,rfl⟩
        exact pow_ne_zero 2 (hNoq q hq))
  have hLB := (Complex.hasDerivAt_log hEnd).comp v ((hasDerivAt_id v).sub_const (U.path b))
  have hLA := (Complex.hasDerivAt_log hStart).comp v ((hasDerivAt_id v).sub_const (U.path a))
  have h := hI.sub (hLB.sub hLA)
  unfold nativeSimplePoleLogDefect
  simpa only [Function.comp_def,Pi.sub_def,id_eq,one_mul,mul_one,hPoleInt,sub_self] using h

theorem nativeSimplePoleLogDefect_eq_along_curve {a b l r : ℝ} (hab : a ≤ b)
    (U : DysonContourArc a b) (P : ℝ → ℂ) (hP : DifferentiableOn ℝ P (Ioo l r))
    (hNo : ∀ q ∈ Ioo l r,P q ∉ U.path '' Icc a b)
    (hEnd : ∀ q ∈ Ioo l r,P q-U.path b ∈ Complex.slitPlane)
    (hStart : ∀ q ∈ Ioo l r,P q-U.path a ∈ Complex.slitPlane)
    {p q : ℝ} (hp : p ∈ Ioo l r) (hq : q ∈ Ioo l r) :
    nativeSimplePoleLogDefect U (P p)=nativeSimplePoleLogDefect U (P q) := by
  have hD (s : ℝ) (hs : s ∈ Ioo l r) : HasDerivAt (fun s => nativeSimplePoleLogDefect U (P s)) 0 s := by
    have hPD := ((hP s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt
    simpa only [Function.comp_def,smul_zero] using
      (hasDerivAt_nativeSimplePoleLogDefect_zero hab U (hNo s hs) (hEnd s hs) (hStart s hs)).scomp s hPD
  exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo l r).isPreconnected
    (fun s hs => (hD s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hD s hs).deriv) hp hq

end
end AggarwalHuang

import AggarwalHuang.DysonSourceCovarianceMixedCoreUncapping
import AggarwalHuang.DysonCovarianceScalarNormalization
import AggarwalHuang.DysonCappedCombinedGraphSourceBound
import AggarwalHuang.DysonCappedCombinedResidueNormBound

/-! # The actual general-source covariance has only one remaining rate input

Every graph-product and residue-product rate and every contour and cap identity
is proved internally. The sole explicit analytic premise is a bound for the
original, covariance-scaled four-sheet radial mixed core defined below.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson
open scoped Topology
noncomputable section
set_option maxHeartbeats 6500000

def dysonScaledMixedRadialCore {n : ℕ} (x : Fin n → ℝ) (GA GB : VerticalGraph)
    (t a b cR cL T : ℝ) (S_b S_a : ℝ → ℂ)
    (hDb : Differentiable ℝ S_b) (hDCb : Continuous (deriv S_b))
    (hDa : Differentiable ℝ S_a) (hDCa : Continuous (deriv S_a)) : ℂ :=
  dysonCovarianceOuterPrefactor t*nativeFourReflectedDoubleIntegral
    (c1DysonContourArc S_b hDb hDCb (-T) T) (c1DysonContourArc S_a hDa hDCa (-T) T)
    (dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL)

theorem exists_dyson_source_covariance_bound_from_mixed_core {m : ℕ}
    (x : Fin (m+1) → ℝ) (hx : StrictMono x) {t u v ua va ub vb A P : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hva : 0 < va) (hvb : 0 < vb)
    (hMassa : dysonHeightMass x ua va=t⁻¹) (hMassb : dysonHeightMass x ub vb=t⁻¹)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hTime : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hab : dysonGraphEdge t x ub vb ≤ dysonGraphEdge t x ua va)
    (ha : |dysonGraphEdge t x ua va-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hb : |dysonGraphEdge t x ub vb-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hShift : |dysonGraphEdge t x ua va-dysonGraphEdge t x ub vb|=(10000*P^10)⁻¹)
    (hA : 0 ≤ A) (hAP : A ≤ P)
    (haCap : |dysonGraphEdge t x ua va| ≤ P) (hbCap : |dysonGraphEdge t x ub vb| ≤ P)
    (hSource : ∀ i,|x i| ≤ A) :
    ∃ DA : DysonDescentGraphPhaseData x t ua va ht hva hMassa,
    ∃ DB : DysonDescentGraphPhaseData x t ub vb ht hvb hMassb,
    ∀ (S_a S_b : ℝ → ℂ) (hDa : Differentiable ℝ S_a) (hDCa : Continuous (deriv S_a))
      (hDb : Differentiable ℝ S_b) (hDCb : Continuous (deriv S_b))
      (_hZa : S_a 0=stieltjesSpectralPoint ua va) (_hZb : S_b 0=stieltjesSpectralPoint ub vb)
      (_hUa : ∀ r,0 < (S_a r).im) (_hUb : ∀ r,0 < (S_b r).im)
      (_hPa : ∀ r,finiteDysonPhase t (dysonGraphEdge t x ua va) x (S_a r)=
        finiteDysonPhase t (dysonGraphEdge t x ua va) x (stieltjesSpectralPoint ua va)+
          ((‖dysonSaddleHessian x ua va‖*r^2/2:ℝ):ℂ))
      (_hPb : ∀ r,finiteDysonPhase t (dysonGraphEdge t x ub vb) x (S_b r)=
        finiteDysonPhase t (dysonGraphEdge t x ub vb) x (stieltjesSpectralPoint ub vb)+
          ((‖dysonSaddleHessian x ub vb‖*r^2/2:ℝ):ℂ))
      (_hLefta : Tendsto (fun r => (S_a r).re) atBot atBot)
      (_hRighta : Tendsto (fun r => (S_a r).re) atTop atTop)
      (_hLeftb : Tendsto (fun r => (S_b r).re) atBot atBot)
      (_hRightb : Tendsto (fun r => (S_b r).re) atTop atTop)
      (_hCuta : ∀ r,(DA.graph.path (S_a r).im).re < (S_a r).re ↔ 0 < r)
      (_hCutb : ∀ r,(DB.graph.path (S_b r).im).re < (S_b r).re ↔ 0 < r),
    ∃ cL cR : ℝ → ℝ,
      (∀ᶠ T in atTop,∀ r ∈ Icc (-T) T,cL T < (S_b r).re ∧ (S_b r).re < cR T ∧
        cL T < (S_a r).re ∧ (S_a r).re < cR T) ∧
      ∀ B : ℝ,
      (∀ᶠ T in atTop,‖dysonScaledMixedRadialCore x DA.graph DB.graph t
        (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) (cR T) (cL T) T S_b S_a hDb hDCb hDa hDCa‖ ≤ B) →
      |covariance (fun y => (gueCountAbove (dysonGraphEdge t x ua va) y:ℝ))
        (fun y => (gueCountAbove (dysonGraphEdge t x ub vb) y:ℝ)) (dysonMotionMeasure t ⟨x,hx.monotone⟩)| ≤
        (10:ℝ)^41*(Real.log P)^8+B := by
  obtain ⟨DA,DB,hGraph,hUncap⟩ := exists_dyson_source_covariance_mixed_core_uncapping x hx ht hv hMass k hHalf
    hva hvb hMassa hMassb hP hN hTime hInv hab ha hb hShift hA hAP haCap hbCap hSource
  refine ⟨DA,DB,?_⟩
  intro S_a S_b hDa hDCa hDb hDCb hZa hZb hUa hUb hPa hPb hLefta hRighta hLeftb hRightb hCuta hCutb
  obtain ⟨cL,cR,hLines,hCaps,hError⟩ := hUncap S_a S_b hDa hDCa hDb hDCb hZa hZb hUa hUb hPa hPb
    hLefta hRighta hLeftb hRightb hCuta hCutb
  have hP0 : 0 < P := by linarith only [hP]
  have hDistinct : dysonGraphEdge t x ua va ≠ dysonGraphEdge t x ub vb := by
    intro he
    rw [he,sub_self,abs_zero] at hShift
    exact (inv_pos.mpr (mul_pos (by norm_num) (pow_pos hP0 10))).ne' hShift.symm
  have hBands := dyson_halfPhase_window_saddle_bands_and_distance x ht hv hMass k hHalf
    hvb hva hMassb hMassa rfl rfl (by linarith only [hP]) hN hInv hab hb ha
  have hRR := eventually_dyson_capped_combined_covariance_residue_norm_bound x ht hva hvb hMassa hMassb
    k k hBands.2.1 hBands.1 hP hN hTime hInv hA hAP hSource haCap hbCap hShift
    S_a S_b hDa hDb hUa hUb hZb hPa hPb DA.graph DB.graph DA.bounded_re DB.bounded_re DA.phase DB.phase
    hRighta hLefta hZa DA.at_saddle DB.at_saddle hCuta hCutb
    (by simpa only [norm_sub_rev,abs_sub_comm] using hBands.2.2)
    hDCa hab hDCb hRightb hLeftb
    (fun y => by simpa only [Complex.conj_re] using congrArg Complex.re (DA.reflection y))
    (fun y => by simpa only [Complex.conj_re] using congrArg Complex.re (DB.reflection y))
  have hGG := eventually_dyson_capped_combined_covariance_graph_bound_of_uniform_radial_data x ht hva hvb hMassa hMassb
    DA DB hGraph hDistinct hSource S_b S_a hDb hDCb hDa hDCa hZb hZa hUb hUa hPb hPa
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP,Real.exp_one_lt_d9])
  have hL4 : 1 ≤ (Real.log P)^4 := one_le_pow₀ hLog
  have hL8 : 1 ≤ (Real.log P)^8 := one_le_pow₀ hLog
  have hPower : (Real.log P)^4 ≤ (Real.log P)^8 := by
    have h := mul_nonneg (sub_nonneg.mpr hL4) (pow_nonneg (show 0 ≤ Real.log P by linarith only [hLog]) 4)
    nlinarith only [h]
  have hBudget : 4*((1024*(10:ℝ)^36)*(Real.log P)^8+1)+1000000000000000000*(Real.log P)^4 ≤
      (10:ℝ)^41*(Real.log P)^8 := by nlinarith only [hL8,hPower]
  refine ⟨cL,cR,hLines,?_⟩
  intro B hMixed
  apply le_of_forall_pos_le_add
  intro ε hε
  have hEventually : ∀ᶠ T : ℝ in atTop,
      |covariance (fun y => (gueCountAbove (dysonGraphEdge t x ua va) y:ℝ))
        (fun y => (gueCountAbove (dysonGraphEdge t x ub vb) y:ℝ)) (dysonMotionMeasure t ⟨x,hx.monotone⟩)| ≤
        ((10:ℝ)^41*(Real.log P)^8+B)+ε := by
    filter_upwards [hCaps,hError ε hε,hGG,hRR,hMixed] with T hC hE hG hR hM
    obtain ⟨C⟩ := hC
    have hGraphBound := C.scaled_graph_product_integral_bound ht (hG (cL T) (cR T) C).2.2
    have hResidueBound := C.scaled_residue_integral_bound ht (hR (cL T) (cR T) C).2.2.1
    let Cov := (covariance (fun y => (gueCountAbove (dysonGraphEdge t x ua va) y:ℝ))
      (fun y => (gueCountAbove (dysonGraphEdge t x ub vb) y:ℝ)) (dysonMotionMeasure t ⟨x,hx.monotone⟩):ℝ)
    let G := dysonCovarianceOuterPrefactor t*C.first.integral (fun z => C.second.integral
      (dysonCovarianceGraphGraphOuterKernel x DA.graph DB.graph t (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) z))
    let R := dysonCovarianceOuterPrefactor t*C.first.integral (fun z => C.second.integral
      (dysonCovarianceResidueOuterKernel x DA.graph DB.graph t (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) (cR T) (cL T) z))
    let M := dysonScaledMixedRadialCore x DA.graph DB.graph t (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb)
      (cR T) (cL T) T S_b S_a hDb hDCb hDa hDCa
    have hDecomp : (Cov:ℂ)=((C.uncappingError hx+G)+R)+M := by
      dsimp only [Cov,G,R,M,dysonScaledMixedRadialCore,DysonCappedCombinedCovarianceData.uncappingError,
        dysonCovarianceOuterPrefactor]
      ring
    have hNorm : |Cov| ≤ ‖C.uncappingError hx‖+‖G‖+‖R‖+‖M‖ := by
      calc
        |Cov| = ‖(Cov:ℂ)‖ := (by simp only [Complex.norm_real,Real.norm_eq_abs])
        _ = ‖((C.uncappingError hx+G)+R)+M‖ := congrArg norm hDecomp
        _ ≤ (‖C.uncappingError hx+G‖+‖R‖)+‖M‖ := (norm_add_le _ _).trans
          (add_le_add_left (norm_add_le _ _) _)
        _ ≤ (‖C.uncappingError hx‖+‖G‖+‖R‖)+‖M‖ := add_le_add_left
          (add_le_add_left (norm_add_le _ _) _) _
    have hN := hE C
    change ‖G‖ ≤ _ at hGraphBound
    change ‖R‖ ≤ _ at hResidueBound
    change ‖M‖ ≤ B at hM
    change |Cov| ≤ _
    linarith only [hNorm,hN,hGraphBound,hResidueBound,hM,hBudget]
  exact hEventually.exists.choose_spec

end
end AggarwalHuang

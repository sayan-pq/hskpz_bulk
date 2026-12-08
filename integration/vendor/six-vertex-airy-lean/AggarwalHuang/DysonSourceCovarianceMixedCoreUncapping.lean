import AggarwalHuang.DysonSourceCappedCombinedNineIntegral
import AggarwalHuang.DysonCappedCovarianceThreeTerms
import AggarwalHuang.DysonActualRadialGraphPhysicalIntegrability
import AggarwalHuang.DysonCappedPhysicalKernelTransfer
import AggarwalHuang.DysonFourReflectedCrossBoundaryLimit

/-! # The actual source covariance uncaps to its genuine mixed radial core

This theorem retains the graph and residue terms on the SAME actual enclosing
contours. The original mixed boundary tends to zero uniformly over every
constructed contour carrying the physical paths. There is no integrability,
contour-transfer, covariance-rate or boundary-limit premise.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson
open scoped Topology
noncomputable section
set_option maxHeartbeats 7000000

def DysonCappedCombinedCovarianceData.uncappingError {m : ℕ}
    {x : Fin (m+1) → ℝ} {GA GB : VerticalGraph} {t a b cR cL T : ℝ}
    {S_b S_a : ℝ → ℂ} {hDb : Differentiable ℝ S_b} {hDCb : Continuous (deriv S_b)}
    {hDa : Differentiable ℝ S_a} {hDCa : Continuous (deriv S_a)}
    (C : DysonCappedCombinedCovarianceData x GA GB t a b cR cL T S_b S_a hDb hDCb hDa hDCa)
    (hx : StrictMono x) : ℂ :=
  (covariance (fun y => (gueCountAbove a y:ℝ)) (fun y => (gueCountAbove b y:ℝ))
    (dysonMotionMeasure t ⟨x,hx.monotone⟩):ℂ)-
    ((((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)^2)*
      (C.first.integral (fun z => C.second.integral (dysonCovarianceGraphGraphOuterKernel x GA GB t a b z))+
        C.first.integral (fun z => C.second.integral (dysonCovarianceResidueOuterKernel x GA GB t a b cR cL z))+
        nativeFourReflectedDoubleIntegral (c1DysonContourArc S_b hDb hDCb (-T) T)
          (c1DysonContourArc S_a hDa hDCa (-T) T) (dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL))

theorem exists_dyson_source_covariance_mixed_core_uncapping {m : ℕ}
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
    dysonUniformRadialGraphProductData x DA.graph DB.graph t ua va ub vb P ∧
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
      (∀ᶠ T in atTop,Nonempty (DysonCappedCombinedCovarianceData x DA.graph DB.graph t
        (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) (cR T) (cL T) T S_b S_a hDb hDCb hDa hDCa)) ∧
      ∀ ε : ℝ,0 < ε → ∀ᶠ T in atTop,∀ C : DysonCappedCombinedCovarianceData x DA.graph DB.graph t
        (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) (cR T) (cL T) T S_b S_a hDb hDCb hDa hDCa,
        ‖C.uncappingError hx‖ < ε := by
  obtain ⟨DA,DB,hGraph,hData⟩ := exists_dyson_capped_combined_covariance_nine_data_with_graph_products x ht hv hMass k hHalf
    hva hvb hMassa hMassb hP hN hTime hInv hab ha hb hShift hA hAP haCap hbCap hSource
  refine ⟨DA,DB,hGraph,?_⟩
  intro S_a S_b hDa hDCa hDb hDCb hZa hZb hUa hUb hPa hPb hLefta hRighta hLeftb hRightb hCuta hCutb
  obtain ⟨cL,cR,hLines,hCaps⟩ := hData S_a S_b hDa hDCa hDb hDCb hZa hZb hUa hUb hPa hPb
    hLefta hRighta hLeftb hRightb hCuta hCutb
  have hDistinct : dysonGraphEdge t x ua va ≠ dysonGraphEdge t x ub vb := by
    have hP0 : 0 < P := by linarith only [hP]
    intro he
    rw [he,sub_self,abs_zero] at hShift
    exact (inv_pos.mpr (mul_pos (by norm_num) (pow_pos hP0 10))).ne' hShift.symm
  have hPhys (e f : Bool) := eventually_dyson_actual_radial_graph_physical_products_integrable x ht hva hvb hMassa hMassb
    DA DB hDistinct hSource S_b S_a hDb hDCb hDa hDCa hUb hUa hPb hPa e f
      (hGraph S_a S_b hDa hDb hUa hUb hZa hZb hPa hPb e f).1
  have hAllPhys := Filter.eventually_all.mpr fun e : Bool => Filter.eventually_all.mpr fun f : Bool => hPhys e f
  let K := fun T => dysonCovarianceCombinedCrossOuterKernel x DA.graph DB.graph t
    (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) (cR T) (cL T)
  let N := fun (e f : Bool) T => ∑ i : Fin 3×Fin 3,dysonPhysicalContourProductTerm S_b S_a hDb hDCb hDa hDCa
    (-T) T (-T) T (S_b (-T)) (S_b T) (S_a (-T)) (S_a T) e f (K T) i.1 i.2
  let Error := fun T => N false false T-N false true T-N true false T+N true true T-
    nativeFourReflectedDoubleIntegral (c1DysonContourArc S_b hDb hDCb (-T) T)
      (c1DysonContourArc S_a hDa hDCa (-T) T) (K T)
  have hError : Tendsto Error atTop (𝓝 0) :=
    (dyson_source_four_reflected_cross_boundary_tendsto_zero x ht hv hMass k hHalf
      hva hvb hMassa hMassb hP hN hTime hInv hab ha hb hShift hA hAP haCap hbCap hSource DA DB
      S_b hDb hDCb hZb hUb hPb hLeftb hRightb S_a hDa hDCa hZa hUa hPa hLefta hRighta cR cL hLines).1
  let pref := ((((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)^2)
  have hLimit : Tendsto (fun T => pref*Error T) atTop (𝓝 0) := by simpa only [mul_zero] using hError.const_mul pref
  refine ⟨cL,cR,hLines,hCaps,?_⟩
  intro ε hε
  have hSmall : ∀ᶠ T in atTop,‖pref*Error T‖ < ε := by
    simpa only [dist_zero_right] using (Metric.tendsto_nhds.1 hLimit ε hε)
  let B := max DA.realBound DB.realBound
  have hLa := (hLefta.comp tendsto_neg_atTop_atBot).eventually_lt_atBot (-B-1)
  have hLb := (hLeftb.comp tendsto_neg_atTop_atBot).eventually_lt_atBot (-B-1)
  filter_upwards [hSmall,hAllPhys,hLa,hLb,hRighta.eventually_gt_atTop (B+1),hRightb.eventually_gt_atTop (B+1),
    eventually_gt_atTop (0:ℝ)] with T hSmallT hPhysical hAL hBL hAR hBR hT C
  dsimp only [Function.comp_apply] at hAL hBL
  have hAvoid := C.ae_avoids_two_graphs DA DB hDistinct hT hZb hZa hUb hUa hPb hPa hBL hBR hAL hAR
  have hGG (e f : Bool) : Integrable (dysonNativeProductKernel
      (if e then C.first.upper.conjugate else C.first.upper) (if f then C.second.upper.conjugate else C.second.upper)
      (dysonCovarianceGraphGraphOuterKernel x DA.graph DB.graph t (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb)))
      ((volume.restrict (Ioc (S_b (-T)).re (S_b T).re)).prod (volume.restrict (Ioc (S_a (-T)).re (S_a T).re))) := by
    have hI := (C.physical_product_integrable_integral_nine hT hUb hUa
      (dysonGraphTwoPoleOuterKernel x t (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) DA.graph DB.graph)
      e f (hPhysical e f)).1
    apply (hI.const_mul ((t:ℂ)^2)).congr
    filter_upwards [] with p
    unfold dysonNativeProductKernel
    rw [dysonCovarianceGraphGraphOuterKernel_eq_time_sq_graph_product]
    ring
  have hFinite := C.covariance_eq_graph_residue_physical_four_nine hx hab ht DA.bounded_re DA.velocity_measurable DA.velocity_bound
    DB.bounded_re DB.velocity_measurable DB.velocity_bound hAvoid hGG
  have hEq : C.uncappingError hx=pref*Error T := by
    unfold DysonCappedCombinedCovarianceData.uncappingError
    rw [hFinite]
    dsimp only [pref,Error,N,K]
    ring
  rw [hEq]
  exact hSmallT

end
end AggarwalHuang

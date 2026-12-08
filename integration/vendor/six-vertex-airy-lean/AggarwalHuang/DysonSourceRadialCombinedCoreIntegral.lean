import AggarwalHuang.DysonRadialCombinedCoreIntegral
import AggarwalHuang.DysonSourceFullRadialResidueProductIntegrability
import AggarwalHuang.DysonFullRadialGraphProductBound
import AggarwalHuang.DysonHalfPhaseWindowSaddleData

/-! # Source data genuinely supply the finite combined covariance core

Both actual graph products and residue products are constructed internally. The
remaining inputs describe the true steep ascents and their orientation only.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 4200000

def dysonRadialCombinedCoreData {m : ℕ} (x : Fin (m+1) → ℝ)
    (GA GB : VerticalGraph) (t a b cR cL T : ℝ)
    (S_b S_a : ℝ → ℂ) (hDb : Differentiable ℝ S_b) (hDCb : Continuous (deriv S_b))
    (hDa : Differentiable ℝ S_a) (hDCa : Continuous (deriv S_a)) : Prop :=
  ∀ e f : Bool,
    let U := if e then (c1DysonContourArc S_b hDb hDCb (-T) T).conjugate else c1DysonContourArc S_b hDb hDCb (-T) T
    let V := if f then (c1DysonContourArc S_a hDa hDCa (-T) T).conjugate else c1DysonContourArc S_a hDa hDCa (-T) T
    IntegrableOn (dysonNativeProductKernel U V (dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL))
      (Icc (-T) T ×ˢ Icc (-T) T) (volume.prod volume) ∧
      U.integral (fun z => V.integral (dysonCovarianceTwoPoleOuterKernel x t a b cR cL z))=
        U.integral (fun z => V.integral (dysonCovarianceGraphGraphOuterKernel x GA GB t a b z))+
        U.integral (fun z => V.integral (dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z))+
        U.integral (fun z => V.integral (dysonCovarianceResidueOuterKernel x GA GB t a b cR cL z))

theorem exists_dyson_graphs_with_source_radial_combined_core {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v ua va ub vb A P : ℝ}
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
    let ra := dysonResidueRadialCutoff x ua va P
    let rb := dysonResidueRadialCutoff x ub vb P
    ∀ᶠ T in atTop,∃ Ca : DysonRealCappedFarArcPair S_a DB.graph DA.graph ra T,
      ∃ Cb : DysonRealCappedFarArcPair S_b DA.graph DB.graph rb T,∃ cL cR,
      DysonCommonCappedResidueWindow x S_a S_b DA.graph DB.graph ra rb T P cL cR Ca Cb ∧
      ra < T ∧ rb < T ∧
      (∀ r ∈ Icc (-T) T,cL < (S_b r).re ∧ (S_b r).re < cR ∧ cL < (S_a r).re ∧ (S_a r).re < cR) ∧
      dysonRadialCombinedCoreData x DA.graph DB.graph t (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb)
        cR cL T S_b S_a hDb hDCb hDa hDCa := by
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  have hDistinct : dysonGraphEdge t x ua va ≠ dysonGraphEdge t x ub vb := by
    intro he
    rw [he,sub_self,abs_zero] at hShift
    exact (inv_pos.mpr (mul_pos (by norm_num) (pow_pos hP0 10))).ne' hShift.symm
  have hBands := dyson_halfPhase_window_saddle_bands_and_distance x ht hv hMass k hHalf
    hvb hva hMassb hMassa rfl rfl hP1 hN hInv hab hb ha
  obtain ⟨DB,DA,hGG⟩ := exists_dyson_graphs_with_full_radial_product_log_eight_bound x ht hv hMass k hHalf
    hvb hva hMassb hMassa rfl rfl hP hN hTime hInv hA hAP hSource hbCap haCap hab hb ha
      (by simpa only [abs_sub_comm] using hShift)
  refine ⟨DA,DB,?_⟩
  intro S_a S_b hDa hDCa hDb hDCb hZa hZb hUa hUb hPa hPb hLefta hRighta hLeftb hRightb hCuta hCutb ra rb
  have hR := eventually_exists_dyson_source_full_radial_residue_products_integrable x ht hva hvb hMassa hMassb
    k k hBands.2.1 hBands.1 hP hN hTime hInv hA hAP hSource haCap hbCap hShift
    S_a S_b hDa hDb hUa hUb hZb hPa hPb DA.graph DB.graph DA.bounded_re DB.bounded_re DA.phase DB.phase
    hRighta hLefta hZa DA.at_saddle DB.at_saddle hCuta hCutb
    (by simpa only [norm_sub_rev,abs_sub_comm] using hBands.2.2)
    hDCa hab hDCb hRightb hLeftb
    (fun y => by simpa only [Complex.conj_re] using congrArg Complex.re (DA.reflection y))
    (fun y => by simpa only [Complex.conj_re] using congrArg Complex.re (DB.reflection y))
  filter_upwards [hR,eventually_gt_atTop (0:ℝ)] with T hRT hT
  obtain ⟨Ca,Cb,cL,cR,W,hra,hrb,hLines,hRR⟩ := hRT
  have hTT : -T ≤ T := by linarith only [hT]
  refine ⟨Ca,Cb,cL,cR,W,hra,hrb,?_,?_⟩
  · intro r hr
    exact ⟨(hLines r hr).2.1,(hLines r hr).2.2,(hLines r hr).1.1,(hLines r hr).1.2⟩
  · intro e f
    have hG := (hGG S_a S_b hDa hDb hUa hUb hZa hZb hPa hPb f e).1
    have hPhys := dyson_physical_reflected_radial_product_integrable x t
      (dysonGraphEdge t x ub vb) (dysonGraphEdge t x ua va) (-T) T (-T) T DB.graph DA.graph
      S_a S_b hDa hDCa hDb hDCb f e hG
    have hOrig := dyson_physical_graph_product_integrable_swap x t
      (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) DA.graph DB.graph
      (if e then (c1DysonContourArc S_b hDb hDCb (-T) T).conjugate else c1DysonContourArc S_b hDb hDCb (-T) T)
      (if f then (c1DysonContourArc S_a hDa hDCa (-T) T).conjugate else c1DysonContourArc S_a hDa hDCa (-T) T) hPhys
    have hRR' := (hRR e f).2
    rw [←uIcc_of_le hTT] at hRR'
    have hCore := dyson_radial_combined_core_integrable_and_decomposition x ht hva hvb hMassa hMassb DA DB hDistinct
      S_b S_a hDb hDCb hDa hDCa hZb hZa hUb hUa hPb hPa hTT hTT
      (fun r hr => (hLines r hr).2) (fun r hr => (hLines r hr).1) e f hOrig hRR'
    simpa only [dysonRadialCombinedCoreData,uIcc_of_le hTT] using hCore

def dysonUniformRadialGraphProductData {m : ℕ} (x : Fin (m+1) → ℝ)
    (GA GB : VerticalGraph) (t ua va ub vb P : ℝ) : Prop :=
  ∀ (S_a S_b : ℝ → ℂ) (_hDa : Differentiable ℝ S_a) (_hDb : Differentiable ℝ S_b)
    (_hUa : ∀ r,0 < (S_a r).im) (_hUb : ∀ r,0 < (S_b r).im)
    (_hZa : S_a 0=stieltjesSpectralPoint ua va) (_hZb : S_b 0=stieltjesSpectralPoint ub vb)
    (_hPa : ∀ r,finiteDysonPhase t (dysonGraphEdge t x ua va) x (S_a r)=
      finiteDysonPhase t (dysonGraphEdge t x ua va) x (stieltjesSpectralPoint ua va)+
        ((‖dysonSaddleHessian x ua va‖*r^2/2:ℝ):ℂ))
    (_hPb : ∀ r,finiteDysonPhase t (dysonGraphEdge t x ub vb) x (S_b r)=
      finiteDysonPhase t (dysonGraphEdge t x ub vb) x (stieltjesSpectralPoint ub vb)+
        ((‖dysonSaddleHessian x ub vb‖*r^2/2:ℝ):ℂ)) (e f : Bool),
  let K := dysonPositiveRadialProductKernel S_b S_a e f (dysonGraphTwoPoleOuterKernel x t
    (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) GA GB)
  Integrable K (volume.prod volume) ∧
    (∫ p,‖K p‖ ∂volume.prod volume) ≤ (1024*(10:ℝ)^36)*(Real.log P)^8

theorem exists_dyson_graphs_with_source_radial_combined_core_and_graph_products {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v ua va ub vb A P : ℝ}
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
    let ra := dysonResidueRadialCutoff x ua va P
    let rb := dysonResidueRadialCutoff x ub vb P
    ∀ᶠ T in atTop,∃ Ca : DysonRealCappedFarArcPair S_a DB.graph DA.graph ra T,
      ∃ Cb : DysonRealCappedFarArcPair S_b DA.graph DB.graph rb T,∃ cL cR,
      DysonCommonCappedResidueWindow x S_a S_b DA.graph DB.graph ra rb T P cL cR Ca Cb ∧
      ra < T ∧ rb < T ∧
      (∀ r ∈ Icc (-T) T,cL < (S_b r).re ∧ (S_b r).re < cR ∧ cL < (S_a r).re ∧ (S_a r).re < cR) ∧
      dysonRadialCombinedCoreData x DA.graph DB.graph t (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb)
        cR cL T S_b S_a hDb hDCb hDa hDCa := by
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  have hDistinct : dysonGraphEdge t x ua va ≠ dysonGraphEdge t x ub vb := by
    intro he
    rw [he,sub_self,abs_zero] at hShift
    exact (inv_pos.mpr (mul_pos (by norm_num) (pow_pos hP0 10))).ne' hShift.symm
  have hBands := dyson_halfPhase_window_saddle_bands_and_distance x ht hv hMass k hHalf
    hvb hva hMassb hMassa rfl rfl hP1 hN hInv hab hb ha
  obtain ⟨DB,DA,hGG⟩ := exists_dyson_graphs_with_full_radial_product_log_eight_bound x ht hv hMass k hHalf
    hvb hva hMassb hMassa rfl rfl hP hN hTime hInv hA hAP hSource hbCap haCap hab hb ha
      (by simpa only [abs_sub_comm] using hShift)
  refine ⟨DA,DB,?_,?_⟩
  · intro S_a S_b hDa hDb hUa hUb hZa hZb hPa hPb e f
    have hG := hGG S_a S_b hDa hDb hUa hUb hZa hZb hPa hPb f e
    refine ⟨hG.1.swap.congr (Filter.Eventually.of_forall fun p => ?_),?_⟩
    · exact (dysonRadialGraphProduct_swap_observations x t (dysonGraphEdge t x ua va)
        (dysonGraphEdge t x ub vb) DA.graph DB.graph S_b S_a e f p).symm
    · rw [integral_norm_dysonRadialGraphProduct_swap_observations]
      exact hG.2.1
  intro S_a S_b hDa hDCa hDb hDCb hZa hZb hUa hUb hPa hPb hLefta hRighta hLeftb hRightb hCuta hCutb ra rb
  have hR := eventually_exists_dyson_source_full_radial_residue_products_integrable x ht hva hvb hMassa hMassb
    k k hBands.2.1 hBands.1 hP hN hTime hInv hA hAP hSource haCap hbCap hShift
    S_a S_b hDa hDb hUa hUb hZb hPa hPb DA.graph DB.graph DA.bounded_re DB.bounded_re DA.phase DB.phase
    hRighta hLefta hZa DA.at_saddle DB.at_saddle hCuta hCutb
    (by simpa only [norm_sub_rev,abs_sub_comm] using hBands.2.2)
    hDCa hab hDCb hRightb hLeftb
    (fun y => by simpa only [Complex.conj_re] using congrArg Complex.re (DA.reflection y))
    (fun y => by simpa only [Complex.conj_re] using congrArg Complex.re (DB.reflection y))
  filter_upwards [hR,eventually_gt_atTop (0:ℝ)] with T hRT hT
  obtain ⟨Ca,Cb,cL,cR,W,hra,hrb,hLines,hRR⟩ := hRT
  have hTT : -T ≤ T := by linarith only [hT]
  refine ⟨Ca,Cb,cL,cR,W,hra,hrb,?_,?_⟩
  · intro r hr
    exact ⟨(hLines r hr).2.1,(hLines r hr).2.2,(hLines r hr).1.1,(hLines r hr).1.2⟩
  · intro e f
    have hG := (hGG S_a S_b hDa hDb hUa hUb hZa hZb hPa hPb f e).1
    have hPhys := dyson_physical_reflected_radial_product_integrable x t
      (dysonGraphEdge t x ub vb) (dysonGraphEdge t x ua va) (-T) T (-T) T DB.graph DA.graph
      S_a S_b hDa hDCa hDb hDCb f e hG
    have hOrig := dyson_physical_graph_product_integrable_swap x t
      (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) DA.graph DB.graph
      (if e then (c1DysonContourArc S_b hDb hDCb (-T) T).conjugate else c1DysonContourArc S_b hDb hDCb (-T) T)
      (if f then (c1DysonContourArc S_a hDa hDCa (-T) T).conjugate else c1DysonContourArc S_a hDa hDCa (-T) T) hPhys
    have hRR' := (hRR e f).2
    rw [←uIcc_of_le hTT] at hRR'
    have hCore := dyson_radial_combined_core_integrable_and_decomposition x ht hva hvb hMassa hMassb DA DB hDistinct
      S_b S_a hDb hDCb hDa hDCa hZb hZa hUb hUa hPb hPa hTT hTT
      (fun r hr => (hLines r hr).2) (fun r hr => (hLines r hr).1) e f hOrig hRR'
    simpa only [dysonRadialCombinedCoreData,uIcc_of_le hTT] using hCore

end
end AggarwalHuang

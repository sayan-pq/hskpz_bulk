import AggarwalHuang.DysonSourceRadialCombinedCoreIntegral
import AggarwalHuang.DysonCappedCombinedCovarianceData
import AggarwalHuang.DysonCombinedCrossPhysicalBoundaryIntegrability
import AggarwalHuang.DysonPhysicalCappedEnclosing
import AggarwalHuang.DysonRadialAscentEventualBound

/-! # Source-only actual finite capped mixed covariance and physical nine-piece identity

All joint integrability claims, including the shared-saddle core, are proved from
actual source data. The same selected exterior lines occur in every physical
piece and in its genuine enclosing-contour integral.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 6000000

theorem exists_dyson_capped_combined_covariance_nine_data_with_graph_products {m : ℕ}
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
    ∃ cL cR : ℝ → ℝ,
      (∀ᶠ T in atTop,∀ r ∈ Icc (-T) T,cL T < (S_b r).re ∧ (S_b r).re < cR T ∧
        cL T < (S_a r).re ∧ (S_a r).re < cR T) ∧
      ∀ᶠ T in atTop,Nonempty (DysonCappedCombinedCovarianceData x DA.graph DB.graph t
        (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) (cR T) (cL T) T
        S_b S_a hDb hDCb hDa hDCa) := by
  classical
  obtain ⟨DA,DB,hGraph,hSourceCore⟩ := exists_dyson_graphs_with_source_radial_combined_core_and_graph_products x ht hv hMass k hHalf
    hva hvb hMassa hMassb hP hN hTime hInv hab ha hb hShift hA hAP haCap hbCap hSource
  refine ⟨DA,DB,hGraph,?_⟩
  intro S_a S_b hDa hDCa hDb hDCb hZa hZb hUa hUb hPa hPb hLefta hRighta hLeftb hRightb hCuta hCutb
  let Good := fun (T : ℝ) (p : ℝ×ℝ) =>
    (∀ r ∈ Icc (-T) T,p.1 < (S_b r).re ∧ (S_b r).re < p.2 ∧ p.1 < (S_a r).re ∧ (S_a r).re < p.2) ∧
    dysonRadialCombinedCoreData x DA.graph DB.graph t (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb)
      p.2 p.1 T S_b S_a hDb hDCb hDa hDCa ∧ p.1 < -3*P ∧ 3*P < p.2
  have hExists : ∀ᶠ T in atTop,∃ p : ℝ×ℝ,Good T p := by
    filter_upwards [hSourceCore S_a S_b hDa hDCa hDb hDCb hZa hZb hUa hUb hPa hPb
      hLefta hRighta hLeftb hRightb hCuta hCutb] with T hT
    obtain ⟨_,_,cL,cR,W,_,_,hLines,hCore⟩ := hT
    exact ⟨(cL,cR),hLines,hCore,W.left,W.right⟩
  let lines := fun T => if h : ∃ p : ℝ×ℝ,Good T p then Classical.choose h else (0,0)
  have hChosen : ∀ᶠ T in atTop,Good T (lines T) := hExists.mono fun T h => by
    dsimp only [lines]
    rw [dif_pos h]
    exact Classical.choose_spec h
  let cL := fun T => (lines T).1
  let cR := fun T => (lines T).2
  have hLines : ∀ᶠ T in atTop,∀ r ∈ Icc (-T) T,cL T < (S_b r).re ∧ (S_b r).re < cR T ∧
      cL T < (S_a r).re ∧ (S_a r).re < cR T := hChosen.mono fun _ h => h.1
  have hBoundary (e f : Bool) := dyson_source_combined_cross_physical_boundary_integrable x ht hv hMass k hHalf
    hva hvb hMassa hMassb hP hN hTime hInv hab ha hb hShift hA hAP haCap hbCap hSource DA DB
    S_b hDb hDCb hZb hUb hPb hLeftb hRightb S_a hDa hDCa hZa hUa hPa hLefta hRighta cR cL e f hLines
  have hAllBoundary := Filter.eventually_all.mpr fun e : Bool => Filter.eventually_all.mpr fun f : Bool => hBoundary e f
  have hXP (i) : |x i| ≤ P := (hSource i).trans hAP
  have hBounda := eventually_dyson_radial_ascent_core_bounded_right x ht
    (norm_nonneg (dysonSaddleHessian x ua va)) hXP haCap
    (finiteDysonPhase t (dysonGraphEdge t x ua va) x (stieltjesSpectralPoint ua va)) S_a hDa hUa hPa hRighta hLefta
  have hBoundb := eventually_dyson_radial_ascent_core_bounded_right x ht
    (norm_nonneg (dysonSaddleHessian x ub vb)) hXP hbCap
    (finiteDysonPhase t (dysonGraphEdge t x ub vb) x (stieltjesSpectralPoint ub vb)) S_b hDb hUb hPb hRightb hLeftb
  have hLa := (hLefta.comp tendsto_neg_atTop_atBot).eventually_le_atBot (-A-1)
  have hLb := (hLeftb.comp tendsto_neg_atTop_atBot).eventually_le_atBot (-A-1)
  refine ⟨cL,cR,hLines,?_⟩
  filter_upwards [hChosen,hAllBoundary,hBounda,hBoundb,hLa,hLb,
    hRighta.eventually_ge_atTop (A+1),hRightb.eventually_ge_atTop (A+1),eventually_gt_atTop (0:ℝ)]
    with T hGood hBI hBa hBb hAL hBL hAR hBR hT
  dsimp only [Function.comp_apply] at hAL hBL
  have hTT : -T < T := by linarith only [hT]
  have hEnda : (S_a (-T)).re < (S_a T).re := by linarith only [hAL,hAR,hA]
  have hEndb : (S_b (-T)).re < (S_b T).re := by linarith only [hBL,hBR,hA]
  obtain ⟨Γ,hΓ,c,d,hAc,hcd,hdB,hU⟩ := exists_dyson_enclosing_with_physical_piece_paths
    S_b hDb hDCb hUb hTT.le hEndb hBb
  obtain ⟨Δ,hΔ,C,D,hAC,hCD,hDB,hV⟩ := exists_dyson_enclosing_with_physical_piece_paths
    S_a hDa hDCa hUa hTT.le hEnda hBa
  let F := dysonCovarianceCombinedCrossOuterKernel x DA.graph DB.graph t
    (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) (cR T) (cL T)
  let Pphys := dysonCappedPhysicalPieces S_b hDb hDCb (-T) T (S_b (-T)) (S_b T)
  let Qphys := dysonCappedPhysicalPieces S_a hDa hDCa (-T) T (S_a (-T)) (S_a T)
  have hAllI (e f : Bool) (i j : Fin 3) :
      IntegrableOn (dysonNativeProductKernel (if e then (Pphys i).2.2.conjugate else (Pphys i).2.2)
        (if f then (Qphys j).2.2.conjugate else (Qphys j).2.2) F)
        (uIcc (Pphys i).1 (Pphys i).2.1 ×ˢ uIcc (Qphys j).1 (Qphys j).2.1) (volume.prod volume) := by
    by_cases hij : (i,j)=(1,1)
    · have hi : i=1 := congrArg Prod.fst hij
      have hj : j=1 := congrArg Prod.snd hij
      subst i
      subst j
      change IntegrableOn _ (uIcc (-T) T ×ˢ uIcc (-T) T) _
      simpa only [uIcc_of_le hTT.le] using! (hGood.2.1 e f).1
    · exact hBI e f (i,j) hij
  have hUe (e : Bool) : ∀ i,EqOn (fun q => (if e then (Pphys i).2.2.conjugate else (Pphys i).2.2).path
      (affineIntervalParameter (Pphys i).1 (Pphys i).2.1
        (threePieceIntervalLower (S_b (-T)).re c d i) (threePieceIntervalUpper c d (S_b T).re i) q))
      (if e then Γ.upper.conjugate else Γ.upper).path
      (Icc (threePieceIntervalLower (S_b (-T)).re c d i) (threePieceIntervalUpper c d (S_b T).re i)) := by
    cases e
    · exact hU
    · intro i q hq
      exact congrArg conj (hU i hq)
  have hVf (f : Bool) : ∀ i,EqOn (fun q => (if f then (Qphys i).2.2.conjugate else (Qphys i).2.2).path
      (affineIntervalParameter (Qphys i).1 (Qphys i).2.1
        (threePieceIntervalLower (S_a (-T)).re C D i) (threePieceIntervalUpper C D (S_a T).re i) q))
      (if f then Δ.upper.conjugate else Δ.upper).path
      (Icc (threePieceIntervalLower (S_a (-T)).re C D i) (threePieceIntervalUpper C D (S_a T).re i)) := by
    cases f
    · exact hV
    · intro i q hq
      exact congrArg conj (hV i hq)
  have hNine (e f : Bool) := dyson_capped_native_integral_eq_nine_physical_pieces
    (if e then Γ.upper.conjugate else Γ.upper) (if f then Δ.upper.conjugate else Δ.upper)
    hAc hcd hdB hAC hCD hDB S_b S_a hDb hDCb hDa hDCa hTT hTT
    (S_b (-T)) (S_b T) (S_a (-T)) (S_a T) (hUb _) (hUb _) (hUa _) (hUa _) e f (hUe e) (hVf f) F (hAllI e f)
  have hNodesa (i) : x i ∈ Ioo (S_a (-T)).re (S_a T).re := by
    have h := abs_le.mp (hSource i)
    exact ⟨by linarith only [hAL,h.1],by linarith only [hAR,h.2]⟩
  have hNodesb (i) : x i ∈ Ioo (S_b (-T)).re (S_b T).re := by
    have h := abs_le.mp (hSource i)
    exact ⟨by linarith only [hBL,h.1],by linarith only [hBR,h.2]⟩
  have hRealΓ := Γ.upper.path_property_of_three_physical_pieces hAc hcd hdB Pphys hU
    (fun z => cL T < z.re ∧ z.re < cR T)
    (dysonCappedPhysicalPieces_real_window S_b hDb hDCb hT.le (fun r hr => ⟨(hGood.1 r hr).1,(hGood.1 r hr).2.1⟩))
  have hRealΔ := Δ.upper.path_property_of_three_physical_pieces hAC hCD hDB Qphys hV
    (fun z => cL T < z.re ∧ z.re < cR T)
    (dysonCappedPhysicalPieces_real_window S_a hDa hDCa hT.le (fun r hr => (hGood.1 r hr).2.2))
  exact ⟨{
    first := Γ
    second := Δ
    first_reflection := hΓ
    second_reflection := hΔ
    first_nodes := hNodesb
    second_nodes := hNodesa
    first_real_window := hRealΓ
    second_real_window := hRealΔ
    circle_radius := 2*P
    circle_radius_pos := by linarith only [hP]
    source_in_circle := fun i => (hSource i).trans_lt (by linarith only [hAP,hP])
    right_exterior_circle := by have h := hGood.2.2.2;change 2*P < (lines T).2;linarith only [h,hP]
    left_exterior_circle := by have h := hGood.2.2.1;change (lines T).1 < -(2*P);linarith only [h,hP]
    first_core_lower := c
    first_core_upper := d
    second_core_lower := C
    second_core_upper := D
    first_splits := ⟨hAc,hcd,hdB⟩
    second_splits := ⟨hAC,hCD,hDB⟩
    first_physical_paths := hU
    second_physical_paths := hV
    piece_integrable := hAllI
    product_integrable := fun e f => (hNine e f).1
    integral_nine := fun e f => (hNine e f).2
  }⟩


theorem exists_dyson_capped_combined_covariance_nine_data {m : ℕ}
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
    ∃ cL cR : ℝ → ℝ,
      (∀ᶠ T in atTop,∀ r ∈ Icc (-T) T,cL T < (S_b r).re ∧ (S_b r).re < cR T ∧
        cL T < (S_a r).re ∧ (S_a r).re < cR T) ∧
      ∀ᶠ T in atTop,Nonempty (DysonCappedCombinedCovarianceData x DA.graph DB.graph t
        (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) (cR T) (cL T) T
        S_b S_a hDb hDCb hDa hDCa) := by
  obtain ⟨DA,DB,_,hData⟩ := exists_dyson_capped_combined_covariance_nine_data_with_graph_products x ht hv hMass k hHalf
    hva hvb hMassa hMassb hP hN hTime hInv hab ha hb hShift hA hAP haCap hbCap hSource
  exact ⟨DA,DB,hData⟩

end
end AggarwalHuang

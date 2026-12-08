import AggarwalHuang.DysonCappedCombinedCovarianceData
import AggarwalHuang.DysonTwoCappedAscentAvoidance
import AggarwalHuang.DysonBandDescentGraphPhaseData

/-! # The actual capped nine-piece covariance paths have genuine graph and diagonal avoidance -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

theorem DysonCappedCombinedCovarianceData.ae_avoids_two_graphs {m : ℕ}
    {x : Fin (m+1) → ℝ} {t ua va ub vb cR cL T : ℝ}
    {ht : 0 < t} {hva : 0 < va} {hvb : 0 < vb}
    {hMassa : dysonHeightMass x ua va=t⁻¹} {hMassb : dysonHeightMass x ub vb=t⁻¹}
    (DA : DysonDescentGraphPhaseData x t ua va ht hva hMassa)
    (DB : DysonDescentGraphPhaseData x t ub vb ht hvb hMassb)
    (hObs : dysonGraphEdge t x ua va ≠ dysonGraphEdge t x ub vb)
    {S_b S_a : ℝ → ℂ} {hDb : Differentiable ℝ S_b} {hDCb : Continuous (deriv S_b)}
    {hDa : Differentiable ℝ S_a} {hDCa : Continuous (deriv S_a)}
    (C : DysonCappedCombinedCovarianceData x DA.graph DB.graph t
      (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) cR cL T S_b S_a hDb hDCb hDa hDCa)
    (hT : 0 < T)
    (hZb : S_b 0=stieltjesSpectralPoint ub vb) (hZa : S_a 0=stieltjesSpectralPoint ua va)
    (hUb : ∀ r,0 < (S_b r).im) (hUa : ∀ r,0 < (S_a r).im)
    (hPb : ∀ r,finiteDysonPhase t (dysonGraphEdge t x ub vb) x (S_b r)=
      finiteDysonPhase t (dysonGraphEdge t x ub vb) x (stieltjesSpectralPoint ub vb)+
        ((‖dysonSaddleHessian x ub vb‖*r^2/2:ℝ):ℂ))
    (hPa : ∀ r,finiteDysonPhase t (dysonGraphEdge t x ua va) x (S_a r)=
      finiteDysonPhase t (dysonGraphEdge t x ua va) x (stieltjesSpectralPoint ua va)+
        ((‖dysonSaddleHessian x ua va‖*r^2/2:ℝ):ℂ))
    (hLeftb : (S_b (-T)).re < -max DA.realBound DB.realBound-1)
    (hRightb : max DA.realBound DB.realBound+1 < (S_b T).re)
    (hLefta : (S_a (-T)).re < -max DA.realBound DB.realBound-1)
    (hRighta : max DA.realBound DB.realBound+1 < (S_a T).re) :
    ∀ e f : Bool,(if e then C.first.upper.conjugate else C.first.upper).AEAvoidsTwoGraphs
      (if f then C.second.upper.conjugate else C.second.upper) DA.graph DB.graph := by
  let Γ := C.first
  let Δ := C.second
  let c := C.first_core_lower
  let d := C.first_core_upper
  let c' := C.second_core_lower
  let d' := C.second_core_upper
  have hL (q) (hq : q ∈ Icc (S_b (-T)).re c) : Γ.upper.path q=
      verticalLinePoint (S_b (-T)).re (affineIntervalParameter 0 (S_b (-T)).im (S_b (-T)).re c q) :=
    (C.first_physical_paths 0 hq).symm
  have hM (q) (hq : q ∈ Icc c d) : Γ.upper.path q=S_b (affineIntervalParameter (-T) T c d q) :=
    (C.first_physical_paths 1 hq).symm
  have hR (q) (hq : q ∈ Icc d (S_b T).re) : Γ.upper.path q=
      verticalLinePoint (S_b T).re (affineIntervalParameter (S_b T).im 0 d (S_b T).re q) :=
    (C.first_physical_paths 2 hq).symm
  have hL' (q) (hq : q ∈ Icc (S_a (-T)).re c') : Δ.upper.path q=
      verticalLinePoint (S_a (-T)).re (affineIntervalParameter 0 (S_a (-T)).im (S_a (-T)).re c' q) :=
    (C.second_physical_paths 0 hq).symm
  have hM' (q) (hq : q ∈ Icc c' d') : Δ.upper.path q=S_a (affineIntervalParameter (-T) T c' d' q) :=
    (C.second_physical_paths 1 hq).symm
  have hR' (q) (hq : q ∈ Icc d' (S_a T).re) : Δ.upper.path q=
      verticalLinePoint (S_a T).re (affineIntervalParameter (S_a T).im 0 d' (S_a T).re q) :=
    (C.second_physical_paths 2 hq).symm
  have hKa : ‖dysonSaddleHessian x ua va‖/2 ≠ 0 := div_ne_zero
    (norm_ne_zero_iff.mpr ((dysonSaddleHessian_re_pos x ua hva).ne' ∘ congrArg Complex.re)) (by norm_num)
  have hKb : ‖dysonSaddleHessian x ub vb‖/2 ≠ 0 := div_ne_zero
    (norm_ne_zero_iff.mpr ((dysonSaddleHessian_re_pos x ub hvb).ne' ∘ congrArg Complex.re)) (by norm_num)
  have hSelfb := dyson_capped_ascent_crossings_ae x hvb DB.graph DB.bounded_re DB.at_saddle
    (fun y hy => (DB.phase y hy).2) DB.reflection S_b hZb hUb hPb (by linarith only [hT]) hT C.first_splits.2.1
    (by linarith only [hLeftb,le_max_right DA.realBound DB.realBound])
    (by linarith only [hRightb,le_max_right DA.realBound DB.realBound]) Γ C.first_reflection hL hM hR
  have hSelfa := dyson_capped_ascent_crossings_ae x hva DA.graph DA.bounded_re DA.at_saddle
    (fun y hy => (DA.phase y hy).2) DA.reflection S_a hZa hUa hPa (by linarith only [hT]) hT C.second_splits.2.1
    (by linarith only [hLefta,le_max_left DA.realBound DB.realBound])
    (by linarith only [hRighta,le_max_left DA.realBound DB.realBound]) Δ C.second_reflection hL' hM' hR'
  have hMixedb := dyson_mixed_capped_ascent_crossings_ae x ht hObs hKb DA.graph DA.bounded_re
    (fun y hy => (DA.phase y hy).1) DA.reflection S_b hUb _
    (fun r => by simpa only [div_mul_eq_mul_div] using hPb r) (by linarith only [hT]) C.first_splits.2.1
    (by linarith only [hLeftb,le_max_left DA.realBound DB.realBound])
    (by linarith only [hRightb,le_max_left DA.realBound DB.realBound]) Γ C.first_reflection hL hM hR
  have hMixeda := dyson_mixed_capped_ascent_crossings_ae x ht hObs.symm hKa DB.graph DB.bounded_re
    (fun y hy => (DB.phase y hy).1) DB.reflection S_a hUa _
    (fun r => by simpa only [div_mul_eq_mul_div] using hPa r) (by linarith only [hT]) C.second_splits.2.1
    (by linarith only [hLefta,le_max_right DA.realBound DB.realBound])
    (by linarith only [hRighta,le_max_right DA.realBound DB.realBound]) Δ C.second_reflection hL' hM' hR'
  have hFib := countable_fibers_capped_quadratic_phase_arc C.second_splits.1 C.second_splits.2.1 C.second_splits.2.2
    (by linarith only [hT] : -T < T) S_a (finiteDysonPhase t (dysonGraphEdge t x ua va) x) _ hKa
    (fun r => by simpa only [div_mul_eq_mul_div] using hPa r) (hUa _) (hUa _) Δ.upper hL' hM' hR'
  intro e f
  let U := if e then Γ.upper.conjugate else Γ.upper
  let V := if f then Δ.upper.conjugate else Δ.upper
  have hUA : ∀ᵐ q ∂volume.restrict (Ioc (S_b (-T)).re (S_b T).re),
      (DA.graph.path (U.path q).im).re ≠ (U.path q).re := by
    cases e
    · exact hMixedb.1
    · simpa only [U,Γ,if_true,C.first_reflection] using hMixedb.2
  have hUB : ∀ᵐ q ∂volume.restrict (Ioc (S_b (-T)).re (S_b T).re),
      (DB.graph.path (U.path q).im).re ≠ (U.path q).re := by
    cases e
    · exact hSelfb.1
    · simpa only [U,Γ,if_true,C.first_reflection] using hSelfb.2
  have hVA : ∀ᵐ q ∂volume.restrict (Ioc (S_a (-T)).re (S_a T).re),
      (DA.graph.path (V.path q).im).re ≠ (V.path q).re := by
    cases f
    · exact hSelfa.1
    · simpa only [V,Δ,if_true,C.second_reflection] using hSelfa.2
  have hVB : ∀ᵐ q ∂volume.restrict (Ioc (S_a (-T)).re (S_a T).re),
      (DB.graph.path (V.path q).im).re ≠ (V.path q).re := by
    cases f
    · exact hMixeda.1
    · simpa only [V,Δ,if_true,C.second_reflection] using hMixeda.2
  have hFibV : ∀ z : ℂ,{q : ℝ | q ∈ Icc (S_a (-T)).re (S_a T).re ∧ V.path q=z}.Countable := by
    cases f
    · exact hFib
    · exact Δ.upper.countable_fibers_conjugate hFib
  exact DysonContourArc.AEAvoidsTwoGraphs.of_ae U V DA.graph DB.graph
    (U.ae_pair_ne_of_countable_fibers V hFibV) hUA hVA hUB hVB

end
end AggarwalHuang

import AggarwalHuang.DysonRadialCoreGraphAvoidance
import AggarwalHuang.DysonCappedRadialFibers

/-! # Actual finite radial core arcs satisfy native covariance avoidance -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

theorem dyson_radial_core_ae_avoids_two_graphs {m : ℕ}
    (x : Fin (m+1) → ℝ) {t ua va ub vb l₁ r₁ l₂ r₂ : ℝ}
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
        ((‖dysonSaddleHessian x ua va‖*r^2/2:ℝ):ℂ)) (e f : Bool) :
    let U := if e then (c1DysonContourArc S_b hDb hDCb l₁ r₁).conjugate else c1DysonContourArc S_b hDb hDCb l₁ r₁
    let V := if f then (c1DysonContourArc S_a hDa hDCa l₂ r₂).conjugate else c1DysonContourArc S_a hDa hDCa l₂ r₂
    U.AEAvoidsTwoGraphs V DA.graph DB.graph := by
  intro U V
  have hPU (r : ℝ) : U.path r=dysonConjugateIf e (S_b r) := by cases e <;> rfl
  have hPV (r : ℝ) : V.path r=dysonConjugateIf f (S_a r) := by cases f <;> rfl
  have hUA : ∀ᵐ r ∂volume.restrict (Ioc l₁ r₁),(DA.graph.path (U.path r).im).re ≠ (U.path r).re := by
    simpa only [hPU] using ae_restrict_of_ae (DA.ae_radial_mixed_graph_avoidance hvb hObs S_b hUb hPb e)
  have hVA : ∀ᵐ r ∂volume.restrict (Ioc l₂ r₂),(DA.graph.path (V.path r).im).re ≠ (V.path r).re := by
    simpa only [hPV] using ae_restrict_of_ae (DA.ae_radial_self_graph_avoidance S_a hZa hUa hPa f)
  have hUB : ∀ᵐ r ∂volume.restrict (Ioc l₁ r₁),(DB.graph.path (U.path r).im).re ≠ (U.path r).re := by
    simpa only [hPU] using ae_restrict_of_ae (DB.ae_radial_self_graph_avoidance S_b hZb hUb hPb e)
  have hVB : ∀ᵐ r ∂volume.restrict (Ioc l₂ r₂),(DB.graph.path (V.path r).im).re ≠ (V.path r).re := by
    simpa only [hPV] using ae_restrict_of_ae (DB.ae_radial_mixed_graph_avoidance hva hObs.symm S_a hUa hPa f)
  have hκ : ‖dysonSaddleHessian x ua va‖/2 ≠ 0 := ne_of_gt (div_pos
    ((dysonSaddleHessian_re_pos x ua hva).trans_le (Complex.re_le_norm _)) (by norm_num))
  have hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x ua va) x (S_a r)=
      finiteDysonPhase t (dysonGraphEdge t x ua va) x (stieltjesSpectralPoint ua va)+
        (((‖dysonSaddleHessian x ua va‖/2)*r^2:ℝ):ℂ) := by
    intro r
    simpa only [div_mul_eq_mul_div] using hPa r
  have hFib (z : ℂ) : {r : ℝ | r ∈ Icc l₂ r₂ ∧ (c1DysonContourArc S_a hDa hDCa l₂ r₂).path r=z}.Countable :=
    (finite_fibers_of_quadratic_complex_phase S_a (finiteDysonPhase t (dysonGraphEdge t x ua va) x)
      (finiteDysonPhase t (dysonGraphEdge t x ua va) x (stieltjesSpectralPoint ua va)) hκ hPhase z).countable.mono
        (fun _ hr => hr.2)
  have hFibV : ∀ z : ℂ,{r : ℝ | r ∈ Icc l₂ r₂ ∧ V.path r=z}.Countable := by
    cases f
    · exact hFib
    · exact (c1DysonContourArc S_a hDa hDCa l₂ r₂).countable_fibers_conjugate hFib
  exact DysonContourArc.AEAvoidsTwoGraphs.of_ae U V DA.graph DB.graph
    (U.ae_pair_ne_of_countable_fibers V hFibV) hUA hVA hUB hVB

end
end AggarwalHuang

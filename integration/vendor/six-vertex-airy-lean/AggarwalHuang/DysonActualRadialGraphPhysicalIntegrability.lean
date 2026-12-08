import AggarwalHuang.DysonSourceRadialCombinedCoreIntegral
import AggarwalHuang.DysonRadialRemoteEndpointParameter

/-! # Genuine graph-product integrability on physical caps at actual radial endpoints -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem eventually_dyson_actual_radial_graph_physical_products_integrable {m : ℕ}
    (x : Fin (m+1) → ℝ) {t ua va ub vb A : ℝ}
    (ht : 0 < t) (hva : 0 < va) (hvb : 0 < vb)
    (hMassa : dysonHeightMass x ua va=t⁻¹) (hMassb : dysonHeightMass x ub vb=t⁻¹)
    (DA : DysonDescentGraphPhaseData x t ua va ht hva hMassa)
    (DB : DysonDescentGraphPhaseData x t ub vb ht hvb hMassb)
    (hObs : dysonGraphEdge t x ua va ≠ dysonGraphEdge t x ub vb)
    (hSource : ∀ i,|x i| ≤ A)
    (S_b S_a : ℝ → ℂ) (hDb : Differentiable ℝ S_b) (hDCb : Continuous (deriv S_b))
    (hDa : Differentiable ℝ S_a) (hDCa : Continuous (deriv S_a))
    (hUb : ∀ r,0 < (S_b r).im) (hUa : ∀ r,0 < (S_a r).im)
    (hPb : ∀ r,finiteDysonPhase t (dysonGraphEdge t x ub vb) x (S_b r)=
      finiteDysonPhase t (dysonGraphEdge t x ub vb) x (stieltjesSpectralPoint ub vb)+
        ((‖dysonSaddleHessian x ub vb‖*r^2/2:ℝ):ℂ))
    (hPa : ∀ r,finiteDysonPhase t (dysonGraphEdge t x ua va) x (S_a r)=
      finiteDysonPhase t (dysonGraphEdge t x ua va) x (stieltjesSpectralPoint ua va)+
        ((‖dysonSaddleHessian x ua va‖*r^2/2:ℝ):ℂ)) (e f : Bool)
    (hFull : Integrable (dysonPositiveRadialProductKernel S_b S_a e f
      (dysonGraphTwoPoleOuterKernel x t (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) DA.graph DB.graph))
      (volume.prod volume)) :
    ∀ᶠ T in atTop,
      let P := dysonCappedPhysicalPieces S_b hDb hDCb (-T) T (S_b (-T)) (S_b T)
      let Q := dysonCappedPhysicalPieces S_a hDa hDCa (-T) T (S_a (-T)) (S_a T)
      ∀ i j : Fin 3,IntegrableOn (dysonNativeProductKernel (if e then (P i).2.2.conjugate else (P i).2.2)
        (if f then (Q j).2.2.conjugate else (Q j).2.2)
        (dysonGraphTwoPoleOuterKernel x t (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) DA.graph DB.graph))
        (uIcc (P i).1 (P i).2.1 ×ˢ uIcc (Q j).1 (Q j).2.1) (volume.prod volume) := by
  classical
  choose Zb qb hZbU hZbP hqb hEndb using fun i : Fin 2 =>
    dyson_radial_remote_endpoint_ascent_reparametrization x hvb S_b hDb.continuous hUb hPb (i=0)
  choose Za qa hZaU hZaP hqa hEnda using fun i : Fin 2 =>
    dyson_radial_remote_endpoint_ascent_reparametrization x hva S_a hDa.continuous hUa hPa (i=0)
  have hNine := eventually_canonical_dyson_nine_physical_products_integrable x ht hva hvb hMassa hMassb
    DA DB hObs A hSource Zb Za hZbU hZaU hZbP hZaP S_b S_a hDb hDCb hDa hDCa hUb hUa hPb hPa e f hFull
  let qMap := fun T (i : Fin 2×Fin 2) => if i.1=0 then qb i.2 T else qa i.2 T
  have hMap : Tendsto qMap atTop (Filter.pi (fun _ : Fin 2×Fin 2 => (atTop : Filter (Ioi (0:ℝ))))) := by
    apply Filter.tendsto_pi.mpr
    rintro ⟨i,j⟩
    fin_cases i
    · exact hqb j
    · exact hqa j
  filter_upwards [hMap.eventually hNine,hEndb 0,hEndb 1,hEnda 0,hEnda 1] with T hN hB0 hB1 hA0 hA1
  have hB0' : Zb 0 (qb 0 T)=S_b (-T) := by simpa using hB0
  have hB1' : Zb 1 (qb 1 T)=S_b T := by simpa using hB1
  have hA0' : Za 0 (qa 0 T)=S_a (-T) := by simpa using hA0
  have hA1' : Za 1 (qa 1 T)=S_a T := by simpa using hA1
  have hN' := hN (-T) T (-T) T
  let PP := dysonCappedPhysicalPieces S_b hDb hDCb (-T) T (Zb 0 (qb 0 T)) (Zb 1 (qb 1 T))
  let QQ := dysonCappedPhysicalPieces S_a hDa hDCa (-T) T (Za 0 (qa 0 T)) (Za 1 (qa 1 T))
  change ∀ i j : Fin 3,IntegrableOn (dysonNativeProductKernel
    (if e then (PP i).2.2.conjugate else (PP i).2.2)
    (if f then (QQ j).2.2.conjugate else (QQ j).2.2)
    (dysonGraphTwoPoleOuterKernel x t (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) DA.graph DB.graph))
    (uIcc (PP i).1 (PP i).2.1 ×ˢ uIcc (QQ j).1 (QQ j).2.1) (volume.prod volume) at hN'
  have hPP : PP=dysonCappedPhysicalPieces S_b hDb hDCb (-T) T (S_b (-T)) (S_b T) := by
    dsimp only [PP]
    rw [hB0',hB1']
  have hQQ : QQ=dysonCappedPhysicalPieces S_a hDa hDCa (-T) T (S_a (-T)) (S_a T) := by
    dsimp only [QQ]
    rw [hA0',hA1']
  let I := fun (R W : Fin 3 → (Σ a : ℝ,Σ b : ℝ,DysonContourArc a b)) =>
    ∀ i j : Fin 3,IntegrableOn (dysonNativeProductKernel
      (if e then (R i).2.2.conjugate else (R i).2.2) (if f then (W j).2.2.conjugate else (W j).2.2)
      (dysonGraphTwoPoleOuterKernel x t (dysonGraphEdge t x ua va) (dysonGraphEdge t x ub vb) DA.graph DB.graph))
      (uIcc (R i).1 (R i).2.1 ×ˢ uIcc (W j).1 (W j).2.1) (volume.prod volume)
  exact (congrArg₂ I hPP hQQ).mp hN' 

end
end AggarwalHuang

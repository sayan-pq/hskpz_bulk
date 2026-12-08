import AggarwalHuang.DysonHybridOppositeCountEndpointIdentity
import AggarwalHuang.DysonHybridOppositeArmCountJumpBound
import AggarwalHuang.DysonCommonCappedResidueWindow

/-! # The common source window supplies the hybrid capped endpoint identity -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2200000

theorem dyson_hybrid_capped_opposite_count_eq_endpoint_logs_add_jump
    {m : ℕ} {x : Fin (m+1) → ℝ} {t ua va ub vb ra rb T P cL cR : ℝ}
    {ht : 0 < t} {hva : 0 < va} {hvb : 0 < vb}
    {hMassa : dysonHeightMass x ua va=t⁻¹} {hMassb : dysonHeightMass x ub vb=t⁻¹}
    (DA : DysonDescentGraphPhaseData x t ua va ht hva hMassa)
    (DB : DysonDescentGraphPhaseData x t ub vb ht hvb hMassb)
    {Sa Sb : ℝ → ℂ}
    (Ca : DysonRealCappedFarArcPair Sa DB.graph DA.graph ra T)
    (Cb : DysonRealCappedFarArcPair Sb DA.graph DB.graph rb T)
    (W : DysonCommonCappedResidueWindow x Sa Sb DA.graph DB.graph ra rb T P cL cR Ca Cb) :
    let Ea := dysonGraphEdge t x ua va
    let Eb := dysonGraphEdge t x ub vb
    let Q := fun z => I*dysonVerticalCountKernel x t Ea cR z-I*dysonVerticalCountKernel x t Eb cR z
    let H := fun z => dysonGraphCountIntegrand x t Ea DA.graph z-dysonGraphCountIntegrand x t Eb DB.graph z
    nativeReflectedDividedDifferencePair Cb.leftArc Ca.rightArc Q=
      nativeOppositeEndpointLogPair Cb.leftArc Ca.rightArc H+
        ((2*Real.pi*I:ℂ)*(((Eb-Ea)/t:ℝ):ℂ))*reflectedCauchyCorner (Sa ra) (Sb (-rb)) := by
  intro Ea Eb Q H
  have hab : -T-1 ≤ -rb := by linarith only [Cb.order]
  have hcd : ra ≤ T+1 := by linarith only [Ca.order]
  have hUpperL : ∀ z ∈ Cb.leftArc.path '' Icc (-T-1) (-rb),0 ≤ z.im := by
    rintro z ⟨q,hq,rfl⟩
    exact (Cb.left_data q hq).1
  have hUpperR : ∀ z ∈ Ca.rightArc.path '' Icc ra (T+1),0 ≤ z.im := by
    rintro z ⟨q,hq,rfl⟩
    exact (Ca.right_data q hq).1
  have hLeft : ∀ z ∈ Cb.leftArc.path '' Icc (-T-1) (-rb),(∀ i,z ≠ (x i:ℂ)) ∧ z.re<cR ∧
      z.re < (DA.graph.path z.im).re ∧ z.re < (DB.graph.path z.im).re := by
    rintro z ⟨q,hq,rfl⟩
    have hN := W.nodes₂ true q hq
    have hF := W.far₂ true q hq
    exact ⟨hN,hF.2,(Cb.left_data q hq).2⟩
  have hRight : ∀ z ∈ Ca.rightArc.path '' Icc ra (T+1),(∀ i,z ≠ (x i:ℂ)) ∧ z.re<cR ∧
      (DA.graph.path z.im).re < z.re ∧ (DB.graph.path z.im).re < z.re := by
    rintro z ⟨q,hq,rfl⟩
    have hN := W.nodes₁ false q hq
    have hF := W.far₁ false q hq
    exact ⟨hN,hF.2,(Ca.right_data q hq).2.2,(Ca.right_data q hq).2.1⟩
  have hId := dyson_hybrid_capped_opposite_count_difference_eq_endpoint_logs_add_jump DA DB hab hcd
    Cb.leftArc Ca.rightArc hUpperL hUpperR hLeft hRight
    (by rw [Cb.left_start];exact Complex.ofReal_im _)
    (by rw [Ca.right_end];exact Complex.ofReal_im _)
  simpa only [Ca.right_start,Cb.left_end] using hId

end
end AggarwalHuang

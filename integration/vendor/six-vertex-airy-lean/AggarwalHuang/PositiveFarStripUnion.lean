import AggarwalHuang.QuadraticPhasePairTransfer

/-! # Joining the tiny and far pieces of a positive phase strip -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem integrableOn_positive_far_strip_integral_norm_le_of_split
    {Q B₁ B₂ : ℝ} (hQ : 0 ≤ Q) (F : ℝ×ℝ → ℂ)
    (hTiny : IntegrableOn F (Ioo 0 Q ×ˢ Ioi Q) (volume.prod volume))
    (hFar : IntegrableOn F (Ioi Q ×ˢ Ioi Q) (volume.prod volume))
    (hBTiny : (∫ p in Ioo 0 Q ×ˢ Ioi Q,‖F p‖ ∂volume.prod volume) ≤ B₁)
    (hBFar : (∫ p in Ioi Q ×ˢ Ioi Q,‖F p‖ ∂volume.prod volume) ≤ B₂) :
    IntegrableOn F (Ioi 0 ×ˢ Ioi Q) (volume.prod volume) ∧
      (∫ p in Ioi 0 ×ˢ Ioi Q,‖F p‖ ∂volume.prod volume) ≤ B₁+B₂ := by
  let A := Ioc 0 Q ×ˢ Ioi Q
  let B := Ioi Q ×ˢ Ioi Q
  have hAE : (Ioo 0 Q ×ˢ Ioi Q)=ᵐ[(volume : Measure ℝ).prod volume] A :=
    Measure.set_prod_ae_eq Ioo_ae_eq_Ioc (by rfl)
  have hA : IntegrableOn F A (volume.prod volume) := hTiny.congr_set_ae hAE.symm
  have hBA : (∫ p in A,‖F p‖ ∂volume.prod volume) ≤ B₁ :=
    (setIntegral_congr_set hAE).symm.trans_le hBTiny
  have hDisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro p hpA hpB
    exact (not_lt_of_ge hpA.1.2) hpB.1
  have hUnion : A ∪ B=Ioi 0 ×ˢ Ioi Q := by
    dsimp only [A,B]
    rw [←Set.union_prod,Ioc_union_Ioi_eq_Ioi hQ]
  have hI : IntegrableOn F (Ioi 0 ×ˢ Ioi Q) (volume.prod volume) := by
    rw [←hUnion]
    exact hA.union hFar
  refine ⟨hI,?_⟩
  rw [←hUnion,setIntegral_union hDisj (measurableSet_Ioi.prod measurableSet_Ioi) hA.norm hFar.norm]
  exact add_le_add hBA hBFar

end
end AggarwalHuang

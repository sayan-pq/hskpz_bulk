import AggarwalHuang.QuadraticPhasePairTransfer

/-! # Joining the tiny and far pieces of a positive phase strip -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem integrableOn_positive_interval_integral_norm_le_of_split
    {Q B₁ B₂ : ℝ} (hQ : 0 ≤ Q) (F : ℝ → ℂ)
    (hTiny : IntegrableOn F (Ioo 0 Q) volume)
    (hFar : IntegrableOn F (Ioi Q) volume)
    (hBTiny : (∫ p in Ioo 0 Q,‖F p‖ ∂volume) ≤ B₁)
    (hBFar : (∫ p in Ioi Q,‖F p‖ ∂volume) ≤ B₂) :
    IntegrableOn F (Ioi 0) volume ∧
      (∫ p in Ioi 0,‖F p‖ ∂volume) ≤ B₁+B₂ := by
  let A := Ioc 0 Q
  let B := Ioi Q
  have hAE : (Ioo 0 Q)=ᵐ[volume] A :=
    Ioo_ae_eq_Ioc
  have hA : IntegrableOn F A volume := hTiny.congr_set_ae hAE.symm
  have hBA : (∫ p in A,‖F p‖ ∂volume) ≤ B₁ :=
    (setIntegral_congr_set hAE).symm.trans_le hBTiny
  have hDisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro p hpA hpB
    exact (not_lt_of_ge hpA.2) hpB
  have hUnion : A ∪ B=Ioi 0 := by
    dsimp only [A,B]
    exact Ioc_union_Ioi_eq_Ioi hQ
  have hI : IntegrableOn F (Ioi 0) volume := by
    rw [←hUnion]
    exact hA.union hFar
  refine ⟨hI,?_⟩
  rw [←hUnion,setIntegral_union hDisj measurableSet_Ioi hA.norm hFar.norm]
  exact add_le_add hBA hBFar

end
end AggarwalHuang

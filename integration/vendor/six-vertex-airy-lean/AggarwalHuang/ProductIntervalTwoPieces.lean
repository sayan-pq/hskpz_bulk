import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Joint integrals split at one interval endpoint -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section

theorem integrableOn_prod_Icc_two_pieces_norm_integral
    {a b c d e : ℝ} (hcd : c ≤ d) (hde : d ≤ e) (K : ℝ × ℝ → ℂ)
    (hL : IntegrableOn K (Icc a b ×ˢ Icc c d) (volume.prod volume))
    (hR : IntegrableOn K (Icc a b ×ˢ Icc d e) (volume.prod volume)) :
    IntegrableOn K (Icc a b ×ˢ Icc c e) (volume.prod volume) ∧
      (∫ p in Icc a b ×ˢ Icc c e,‖K p‖ ∂volume.prod volume)=
        (∫ p in Icc a b ×ˢ Icc c d,‖K p‖ ∂volume.prod volume)+
        (∫ p in Icc a b ×ˢ Icc d e,‖K p‖ ∂volume.prod volume) := by
  have hUnion : (Icc a b ×ˢ Icc c d) ∪ (Icc a b ×ˢ Icc d e)=Icc a b ×ˢ Icc c e := by
    rw [←prod_union,Icc_union_Icc_eq_Icc hcd hde]
  have hInter : (Icc a b ×ˢ Icc c d) ∩ (Icc a b ×ˢ Icc d e)=Icc a b ×ˢ ({d}:Set ℝ) := by
    ext p
    simp only [mem_inter_iff,mem_prod,mem_Icc,mem_singleton_iff]
    constructor
    · rintro ⟨⟨hp,_,hpd⟩,⟨_,hdp,_⟩⟩
      exact ⟨hp,le_antisymm hpd hdp⟩
    · rintro ⟨hp,rfl⟩
      exact ⟨⟨hp,hcd,le_rfl⟩,⟨hp,le_rfl,hde⟩⟩
  have hDisjoint : AEDisjoint (volume.prod volume) (Icc a b ×ˢ Icc c d) (Icc a b ×ˢ Icc d e) := by
    simp only [AEDisjoint,hInter,Measure.prod_prod,Real.volume_singleton,mul_zero]
  refine ⟨?_,?_⟩
  · rw [←hUnion]
    exact hL.union hR
  · rw [←hUnion]
    exact setIntegral_union₀ hDisjoint (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet hL.norm hR.norm

end
end AggarwalHuang

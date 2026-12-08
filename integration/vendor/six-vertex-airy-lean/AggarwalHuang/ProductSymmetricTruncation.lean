import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Exhaustion of one factor by symmetric intervals -/

namespace AggarwalHuang
open Set Filter MeasureTheory
open scoped Topology

noncomputable section

theorem tendsto_integral_integral_symmetric_truncation {α V : Type*}
    [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {K : α × ℝ → V} (hK : Integrable K (μ.prod volume)) :
    Tendsto (fun R : ℝ => ∫ r,∫ y in Ioc (-R) R,K (r,y) ∂volume ∂μ)
      atTop (𝓝 (∫ r,∫ y,K (r,y) ∂volume ∂μ)) := by
  let S (R : ℝ) : Set (α × ℝ) := univ ×ˢ Ioc (-R) R
  have hMono : Monotone S := by
    intro a b hab p hp
    exact ⟨hp.1,lt_of_le_of_lt (neg_le_neg hab) hp.2.1,hp.2.2.trans hab⟩
  have hUnion : (⋃ R : ℝ,S R)=univ := by
    ext p
    simp only [mem_iUnion,mem_univ,iff_true]
    refine ⟨|p.2|+1,trivial,?_,?_⟩
    · linarith [neg_abs_le p.2]
    · linarith [le_abs_self p.2]
  have hLimit := tendsto_setIntegral_of_monotone
    (fun R => MeasurableSet.univ.prod measurableSet_Ioc) hMono
    (show IntegrableOn K (⋃ R,S R) (μ.prod volume) by rw [hUnion];exact hK.integrableOn)
  rw [hUnion,setIntegral_univ,integral_prod K hK] at hLimit
  have hEq (R : ℝ) : (∫ p in S R,K p ∂μ.prod volume)=
      ∫ r,∫ y in Ioc (-R) R,K (r,y) ∂volume ∂μ := by
    rw [show S R=univ ×ˢ Ioc (-R) R from rfl,
      setIntegral_prod K hK.integrableOn,setIntegral_univ]
  exact hLimit.congr' (Eventually.of_forall hEq)

end
end AggarwalHuang

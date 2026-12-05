module

public import HalfSpaceKPZ.Probability.ResamplingLawLimit
public import Mathlib.Probability.ConditionalProbability

/-! # Recording and conditioning on an exterior mark in a resampling law -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Set

namespace HalfSpaceKPZ

variable {Ω E Y M : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  [MeasurableSpace Y] [MeasurableSpace M]

/-- A measurable mark of the exterior can be included in the exterior
without changing the conditional resampling of the interior. -/
theorem map_with_exterior_mark_eq_compProd {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Ω → E} (mA : Measurable A) {I : Ω → Y} (mI : Measurable I)
    {K : Kernel E Y} [IsMarkovKernel K]
    (h : μ.map (fun x ↦ (A x,I x)) = (μ.map A).compProd K)
    (F : E → M) (mF : Measurable F) :
    μ.map (fun x ↦ ((A x,F (A x)),I x)) =
      (μ.map (fun x ↦ (A x,F (A x)))).compProd (K.comap Prod.fst measurable_fst) := by
  let J (e : E) := (e,F e)
  have mJ : Measurable J := measurable_id.prodMk mF
  let P (e : E × Y) := (J e.1,e.2)
  have mP : Measurable P := (mJ.comp measurable_fst).prodMk measurable_snd
  have hMap : (fun x ↦ ((A x,F (A x)),I x)) = P ∘ fun x ↦ (A x,I x) := rfl
  change μ.map (fun x ↦ ((A x,F (A x)),I x)) = (μ.map (J ∘ A)).compProd (K.comap Prod.fst measurable_fst)
  rw [hMap, ← Measure.map_map mP (mA.prodMk mI), h, ← Measure.map_map mJ mA]
  ext S mS
  rw [Measure.map_apply mP mS, Measure.compProd_apply (mP mS), Measure.compProd_apply mS,
    lintegral_map (Kernel.measurable_kernel_prodMk_left mS) mJ]
  rfl

/-- Conditioning on any measurable event of a recorded exterior mark
preserves the interior resampling law after forgetting the mark. -/
theorem map_cond_mark_eq_compProd {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Ω → E} (mA : Measurable A) {I : Ω → Y} (mI : Measurable I)
    {F : Ω → M} (mF : Measurable F) {K : Kernel E Y} [IsMarkovKernel K]
    (h : μ.map (fun x ↦ ((A x,F x),I x)) =
      (μ.map (fun x ↦ (A x,F x))).compProd (K.comap Prod.fst measurable_fst))
    {S : Set M} (mS : MeasurableSet S) :
    (μ[|F ⁻¹' S]).map (fun x ↦ (A x,I x)) =
      ((μ[|F ⁻¹' S]).map A).compProd K := by
  let U := F ⁻¹' S
  change ((μ U)⁻¹ • μ.restrict U).map (fun x ↦ (A x,I x)) =
    (((μ U)⁻¹ • μ.restrict U).map A).compProd K
  rw [Measure.map_smul _ (mA.prodMk mI).aemeasurable, Measure.map_smul _ mA.aemeasurable,
    Measure.compProd_smul_left]
  congr 1
  apply Measure.ext_prod
  intro V W mV mW
  have hEvent : ((fun x ↦ (A x,I x)) ⁻¹' (V ×ˢ W)) ∩ U =
      (fun x ↦ ((A x,F x),I x)) ⁻¹' ((V ×ˢ S) ×ˢ W) := by
    ext x
    change (A x ∈ V ∧ I x ∈ W) ∧ F x ∈ S ↔ (A x ∈ V ∧ F x ∈ S) ∧ I x ∈ W
    exact ⟨fun ⟨⟨a,b⟩,c⟩ ↦ ⟨⟨a,c⟩,b⟩,fun ⟨⟨a,c⟩,b⟩ ↦ ⟨⟨a,b⟩,c⟩⟩
  have hSet : (fun x ↦ (A x,F x)) ⁻¹' (V ×ˢ S) = A ⁻¹' V ∩ U := by
    ext x
    rfl
  have hG : Measurable (fun e ↦ K e W) := K.measurable_coe mW
  rw [Measure.map_apply (mA.prodMk mI) (mV.prod mW), Measure.restrict_apply ((mA.prodMk mI) (mV.prod mW)),
    hEvent, ← Measure.map_apply ((mA.prodMk mF).prodMk mI) ((mV.prod mS).prod mW), h,
    Measure.compProd_apply_prod (mV.prod mS) mW, Measure.compProd_apply_prod mV mW]
  change (∫⁻ p in V ×ˢ S, ((fun e ↦ K e W) ∘ Prod.fst) p ∂μ.map (fun x ↦ (A x,F x))) = _
  rw [setLIntegral_map (mV.prod mS) (hG.comp measurable_fst) (mA.prodMk mF), hSet,
    setLIntegral_map mV hG mA, Measure.restrict_restrict (mA mV)]
  rfl

end HalfSpaceKPZ

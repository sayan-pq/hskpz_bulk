import AHPortCompat
import AggarwalHuang.KernelRandomization
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.MeasureTheory.Integral.Average

/-!
# Path-measurable witnesses from an auxiliary source coupling

Disintegrate the source conditionally on the observed path and realize
this kernel with a uniform seed. Fubini and the first moment method
choose one fixed seed whose bad-event probability is at most the
original coupling probability. The selected source is measurable from
the path alone, with no loss in the probability estimate.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

theorem exists_measurable_source_selection_with_bad_event_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    (Q : Measure (Y × X)) [IsProbabilityMeasure Q] (P : Measure X) [IsProbabilityMeasure P]
    (hMarginal : Q.snd=P) {G : Set (Y × X)} (hG : MeasurableSet G) :
    ∃ A : X → Y,Measurable A ∧ P {x | (A x,x) ∉ G} ≤ Q Gᶜ := by
  let ζ := Q.map Prod.swap
  haveI : IsProbabilityMeasure ζ := Measure.isProbabilityMeasure_map measurable_swap.aemeasurable
  have hζ : ζ.fst=P := by
    change (Q.map Prod.swap).map Prod.fst=P
    rw [Measure.map_map measurable_fst measurable_swap]
    exact hMarginal
  let κ := ζ.condKernel
  let I (p : X × QuantileSeed) : X × Y := (p.1,kernelUniformRealizer κ p)
  have hI : Measurable I := measurable_fst.prodMk (measurable_kernelUniformRealizer κ)
  have hJoint : (P.prod quantileUniform).map I=ζ := by
    rw [kernelUniformRealizer_joint_map,← hζ]
    exact Measure.IsCondKernel.disintegrate
  let J (p : X × QuantileSeed) : Y × X := (kernelUniformRealizer κ p,p.1)
  have hJ : Measurable J := (measurable_kernelUniformRealizer κ).prodMk measurable_fst
  have hJLaw : (P.prod quantileUniform).map J=Q := by
    change (P.prod quantileUniform).map (Prod.swap ∘ I)=Q
    rw [← Measure.map_map measurable_swap hI,hJoint]
    change (Q.map Prod.swap).map Prod.swap=Q
    rw [Measure.map_map measurable_swap measurable_swap]
    have hId : (Prod.swap : X × Y → Y × X) ∘ Prod.swap = id :=
      funext Prod.swap_swap
    rw [hId, Measure.map_id]
  let H := J ⁻¹' Gᶜ
  have hH : MeasurableSet H := hJ hG.compl
  have hEvent : (P.prod quantileUniform) H=Q Gᶜ := by
    have h := congrArg (fun μ : Measure (Y × X) => μ Gᶜ) hJLaw
    change ((P.prod quantileUniform).map J) Gᶜ=Q Gᶜ at h
    rwa [Measure.map_apply hJ hG.compl] at h
  let f (u : QuantileSeed) := P ((fun x => (x,u)) ⁻¹' H)
  have hf : Measurable f := measurable_measure_prodMk_right hH
  have hAverage : (∫⁻ u,f u ∂quantileUniform)=Q Gᶜ := by
    rw [← Measure.prod_apply_symm hH]
    exact hEvent
  obtain ⟨u,hu⟩ := exists_le_lintegral (μ:=quantileUniform) hf.aemeasurable
  refine ⟨fun x => kernelUniformRealizer κ (x,u),measurable_kernelUniformRealizer_right κ u,?_⟩
  change f u ≤ Q Gᶜ
  exact hu.trans_eq hAverage

theorem exists_measurable_source_good_event
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    (Q : Measure (Y × X)) [IsProbabilityMeasure Q] (P : Measure X) [IsProbabilityMeasure P]
    (hMarginal : Q.snd=P) {G : Set (Y × X)} (hG : MeasurableSet G) :
    ∃ (A : X → Y) (H : Set X),Measurable A ∧ MeasurableSet H ∧
      (∀ x ∈ H,(A x,x) ∈ G) ∧ P Hᶜ ≤ Q Gᶜ := by
  obtain ⟨A,hA,hBad⟩ := exists_measurable_source_selection_with_bad_event_le Q P hMarginal hG
  refine ⟨A,(fun x => (A x,x)) ⁻¹' G,hA,(hA.prodMk measurable_id) hG,?_,?_⟩
  · exact fun _ hx => hx
  · exact hBad

end
end AggarwalHuang

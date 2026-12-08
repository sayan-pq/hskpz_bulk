import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Composing couplings along a common marginal

The comparisons in Sections 5 and 19 combine couplings with a shared
intermediate law. Disintegration puts both comparisons on the same
probability space.
-/

namespace AggarwalHuang

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

section
variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]

/-- Glue two joint laws with common intermediate marginal by sampling the
last coordinate conditionally on the intermediate coordinate. -/
theorem exists_glued_coupling {ξ : Measure (α × β)} {ζ : Measure (β × γ)}
    [IsFiniteMeasure ξ] [IsFiniteMeasure ζ] (hMiddle : ξ.snd = ζ.fst) :
    ∃ η : Measure ((α × β) × γ), η.fst = ξ ∧
      η.map (fun p => (p.1.2, p.2)) = ζ := by
  let κ : Kernel (α × β) γ := Kernel.comap ζ.condKernel Prod.snd measurable_snd
  let η := ξ ⊗ₘ κ
  have hFst : η.fst = ξ := Measure.fst_compProd ξ κ
  refine ⟨η, hFst, ?_⟩
  have hMap : Measurable (fun p : (α × β) × γ => (p.1.2, p.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  ext s hs
  rw [Measure.map_apply hMap hs]
  change (ξ ⊗ₘ κ) ((fun p : (α × β) × γ => (p.1.2, p.2)) ⁻¹' s) = ζ s
  have hCon : ζ.fst ⊗ₘ ζ.condKernel = ζ :=
    Measure.IsCondKernel.disintegrate
  conv_rhs => rw [← hCon]
  rw [Measure.compProd_apply (hMap hs), Measure.compProd_apply hs,
    ← hMiddle, Measure.snd,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_snd]
  refine lintegral_congr fun ab => ?_
  rw [show κ ab = ζ.condKernel ab.2 by exact Kernel.comap_apply _ _ _]
  rfl

/-- If the two couplings carry respective almost-sure comparisons,
compose those comparisons to obtain a coupling of the outside marginals. -/
theorem exists_composed_coupling {ξ : Measure (α × β)} {ζ : Measure (β × γ)}
    [IsFiniteMeasure ξ] [IsFiniteMeasure ζ] (hMiddle : ξ.snd = ζ.fst)
    {R : α → β → Prop} {S : β → γ → Prop} {T : α → γ → Prop}
    (hR : ∀ᵐ p ∂ξ, R p.1 p.2) (hS : ∀ᵐ p ∂ζ, S p.1 p.2)
    (hT : MeasurableSet {p : α × γ | T p.1 p.2})
    (hCompose : ∀ a b c, R a b → S b c → T a c) :
    ∃ τ : Measure (α × γ), τ.fst = ξ.fst ∧ τ.snd = ζ.snd ∧
      ∀ᵐ p ∂τ, T p.1 p.2 := by
  obtain ⟨η, hAB, hBC⟩ := exists_glued_coupling hMiddle
  let leftRight (p : (α × β) × γ) : α × γ := (p.1.1, p.2)
  let middleRight (p : (α × β) × γ) : β × γ := (p.1.2, p.2)
  have hLR : Measurable leftRight :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hMR : Measurable middleRight :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  refine ⟨η.map leftRight, ?_, ?_, ?_⟩
  · change (η.map leftRight).map Prod.fst = ξ.map Prod.fst
    rw [Measure.map_map measurable_fst hLR, ← hAB, Measure.fst,
      Measure.map_map measurable_fst measurable_fst]
    rfl
  · change (η.map leftRight).map Prod.snd = ζ.map Prod.snd
    rw [Measure.map_map measurable_snd hLR, ← hBC,
      Measure.map_map measurable_snd hMR]
    rfl
  · apply (ae_map_iff hLR.aemeasurable hT).mpr
    have hRa : ∀ᵐ p ∂η, R p.1.1 p.1.2 :=
      ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable (by
        change ∀ᵐ y ∂η.fst, R y.1 y.2
        rw [hAB]
        exact hR)
    have hSa : ∀ᵐ p ∂η, S p.1.2 p.2 := ae_of_ae_map hMR.aemeasurable (by
      change ∀ᵐ y ∂η.map (fun p => (p.1.2, p.2)), S y.1 y.2
      rw [hBC]
      exact hS)
    filter_upwards [hRa, hSa] with p hp hq
    exact hCompose p.1.1 p.1.2 p.2 hp hq

end

/-- Project a composition product when the conditional marginal is the
kernel of the projected input. -/
theorem map_compProd_of_kernel_marginal
    {X Y U V : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure X} [IsFiniteMeasure μ] {κ : Kernel X Y} [IsMarkovKernel κ]
    {η : Kernel U V} [IsMarkovKernel η]
    {f : X → U} {g : Y → V} (hf : Measurable f) (hg : Measurable g)
    (hκ : ∀ᵐ x ∂μ, (κ x).map g = η (f x)) :
    (μ ⊗ₘ κ).map (Prod.map f g) = (μ.map f) ⊗ₘ η := by
  have hMap : Measurable (Prod.map f g) := hf.prodMap hg
  letI : IsFiniteMeasure (μ.map f) := Measure.isFiniteMeasure_map μ f
  ext s hs
  rw [Measure.map_apply hMap hs, Measure.compProd_apply (hMap hs),
    Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  apply lintegral_congr_ae
  filter_upwards [hκ] with x hx
  rw [← hx, Measure.map_apply hg (measurable_prodMk_left hs)]
  rfl

end AggarwalHuang

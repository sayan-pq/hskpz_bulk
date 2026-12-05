module

public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # Joining the two adjacent laws across a common tower separator -/

public section

open MeasureTheory MeasurableSpace ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

/-- The left and right pair laws determine the joined law when each law
is a product of the conditional left and right kernels at its separator. -/
theorem towerSeparatorJoin_eq_of_pairLaws {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [CountablyGenerated Y] [CountablyGenerated Z]
    (ρ σ : Measure (X × (Y × Z))) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (κ₁ κ₂ : Kernel X Y) (η₁ η₂ : Kernel X Z)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] [IsMarkovKernel η₁] [IsMarkovKernel η₂]
    (hρ : ρ = ρ.fst.compProd (κ₁.prod η₁)) (hσ : σ = σ.fst.compProd (κ₂.prod η₂))
    (hLeft : ρ.map (Prod.map id Prod.fst) = σ.map (Prod.map id Prod.fst))
    (hRight : ρ.map (Prod.map id Prod.snd) = σ.map (Prod.map id Prod.snd)) : ρ = σ := by
  have hbase : ρ.fst = σ.fst := by
    have he := congrArg (Measure.map Prod.fst) hLeft
    rw [Measure.map_map measurable_fst (measurable_id.prodMap measurable_fst),
      Measure.map_map measurable_fst (measurable_id.prodMap measurable_fst)] at he
    exact he
  have projectLeft (μ : Measure X) [IsFiniteMeasure μ] (κ : Kernel X Y) (η : Kernel X Z)
      [IsMarkovKernel κ] [IsMarkovKernel η] :
      (μ.compProd (κ.prod η)).map (Prod.map id Prod.fst) = μ.compProd κ := by
    rw [← Measure.compProd_map measurable_fst, ← Kernel.fst_eq]
    exact congrArg (Measure.compProd μ) (Kernel.fst_prod κ η)
  have projectRight (μ : Measure X) [IsFiniteMeasure μ] (κ : Kernel X Y) (η : Kernel X Z)
      [IsMarkovKernel κ] [IsMarkovKernel η] :
      (μ.compProd (κ.prod η)).map (Prod.map id Prod.snd) = μ.compProd η := by
    rw [← Measure.compProd_map measurable_snd, ← Kernel.snd_eq]
    exact congrArg (Measure.compProd μ) (Kernel.snd_prod κ η)
  have hκ : κ₁ =ᵐ[ρ.fst] κ₂ := by
    apply Kernel.compProd_eq_iff.mp
    calc
      ρ.fst.compProd κ₁ = (ρ.fst.compProd (κ₁.prod η₁)).map (Prod.map id Prod.fst) :=
        (projectLeft ρ.fst κ₁ η₁).symm
      _ = ρ.map (Prod.map id Prod.fst) := congrArg _ hρ.symm
      _ = σ.map (Prod.map id Prod.fst) := hLeft
      _ = (σ.fst.compProd (κ₂.prod η₂)).map (Prod.map id Prod.fst) := congrArg _ hσ
      _ = σ.fst.compProd κ₂ := projectLeft σ.fst κ₂ η₂
      _ = _ := by rw [hbase]
  have hη : η₁ =ᵐ[ρ.fst] η₂ := by
    apply Kernel.compProd_eq_iff.mp
    calc
      ρ.fst.compProd η₁ = (ρ.fst.compProd (κ₁.prod η₁)).map (Prod.map id Prod.snd) :=
        (projectRight ρ.fst κ₁ η₁).symm
      _ = ρ.map (Prod.map id Prod.snd) := congrArg _ hρ.symm
      _ = σ.map (Prod.map id Prod.snd) := hRight
      _ = (σ.fst.compProd (κ₂.prod η₂)).map (Prod.map id Prod.snd) := congrArg _ hσ
      _ = σ.fst.compProd η₂ := projectRight σ.fst κ₂ η₂
      _ = _ := by rw [hbase]
  calc
    ρ = ρ.fst.compProd (κ₁.prod η₁) := hρ
    _ = ρ.fst.compProd (κ₂.prod η₂) := by
      apply Measure.compProd_congr
      filter_upwards [hκ,hη] with x hk he
      rw [Kernel.prod_apply,Kernel.prod_apply,hk,he]
    _ = σ.fst.compProd (κ₂.prod η₂) := by rw [hbase]
    _ = σ := hσ.symm

end HalfSpaceKPZ.Polymer

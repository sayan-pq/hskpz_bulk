import AggarwalHuang.QuantileCoupling
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# A measurable uniform realization of a standard-Borel Markov kernel

Embed the target in the real line, use the checked jointly measurable
scalar quantile, and decode with the measurable left inverse. The
result realizes every conditional law exactly, including atoms.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

def kernelUniformRealizer {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] (κ : Kernel X Y) [IsMarkovKernel κ]
    (p : X × QuantileSeed) : Y :=
  (measurableEmbedding_embeddingReal Y).invFun
    (distributionQuantile ((κ.map (embeddingReal Y)) p.1) p.2)

theorem measurable_kernelUniformRealizer {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] (κ : Kernel X Y) [IsMarkovKernel κ] :
    Measurable (kernelUniformRealizer κ) := by
  haveI : IsMarkovKernel (κ.map (embeddingReal Y)) := Kernel.IsMarkovKernel.map κ (measurable_embeddingReal Y)
  exact (measurableEmbedding_embeddingReal Y).measurable_invFun.comp
    (measurable_distributionQuantile (κ.map (embeddingReal Y)))

theorem measurable_kernelUniformRealizer_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] (κ : Kernel X Y) [IsMarkovKernel κ] (x : X) :
    Measurable (fun u : QuantileSeed => kernelUniformRealizer κ (x,u)) :=
  (measurable_kernelUniformRealizer κ).comp (measurable_const.prodMk measurable_id)

theorem measurable_kernelUniformRealizer_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] (κ : Kernel X Y) [IsMarkovKernel κ] (u : QuantileSeed) :
    Measurable (fun x : X => kernelUniformRealizer κ (x,u)) :=
  (measurable_kernelUniformRealizer κ).comp (measurable_id.prodMk measurable_const)

theorem kernelUniformRealizer_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] (κ : Kernel X Y) [IsMarkovKernel κ] (x : X) :
    quantileUniform.map (fun u : QuantileSeed => kernelUniformRealizer κ (x,u))=κ x := by
  let e := embeddingReal Y
  let he := measurableEmbedding_embeddingReal Y
  haveI : IsMarkovKernel (κ.map e) := Kernel.IsMarkovKernel.map κ he.measurable
  let q (u : QuantileSeed) := distributionQuantile ((κ.map e) x) u
  have hq : Measurable q := by
    simpa only [q] using!
      (measurable_distributionQuantile (κ.map e)).comp (measurable_const.prodMk measurable_id)
  change quantileUniform.map (he.invFun ∘ q)=κ x
  rw [← Measure.map_map he.measurable_invFun hq,distributionQuantile_map,Kernel.map_apply _ he.measurable,
    Measure.map_map he.measurable_invFun he.measurable]
  have hId : he.invFun ∘ e=id := funext he.leftInverse_invFun
  rw [hId,Measure.map_id]

/-- The full input--sample joint law is the genuine composition product. -/
theorem kernelUniformRealizer_joint_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] (μ : Measure X) [SFinite μ]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    (μ.prod quantileUniform).map (fun p : X × QuantileSeed => (p.1,kernelUniformRealizer κ p))=μ ⊗ₘ κ := by
  have hMeas : Measurable (fun p : X × QuantileSeed => (p.1,kernelUniformRealizer κ p)) :=
    measurable_fst.prodMk (measurable_kernelUniformRealizer κ)
  ext E hE
  rw [Measure.map_apply hMeas hE,Measure.prod_apply (hMeas hE),Measure.compProd_apply hE]
  apply lintegral_congr
  intro x
  have hSample := congrArg (fun ν : Measure Y => ν (Prod.mk x ⁻¹' E)) (kernelUniformRealizer_map κ x)
  change (quantileUniform.map (fun u : QuantileSeed => kernelUniformRealizer κ (x,u))) (Prod.mk x ⁻¹' E)=
    (κ x) (Prod.mk x ⁻¹' E) at hSample
  have hSection : MeasurableSet (Prod.mk x ⁻¹' E) := measurable_prodMk_left hE
  rw [Measure.map_apply (measurable_kernelUniformRealizer_left κ x) hSection] at hSample
  exact hSample

end
end AggarwalHuang

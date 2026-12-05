module

public import HalfSpaceKPZ.Polymer.TowerSeparatorJoin
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # Independent exterior weights on opposite sides of a separator -/

public section

open MeasureTheory ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

variable {X Y Z E F A B : Type*}
variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace A] [MeasurableSpace B]

private theorem measurePreserving_shuffle (μ : Measure Y) (ν : Measure Z) (τ : Measure E) (υ : Measure F)
    [SFinite μ] [SFinite ν] [SFinite τ] [SFinite υ] :
    MeasurePreserving (fun p : (Y × Z) × (E × F) ↦ ((p.1.1,p.2.1),(p.1.2,p.2.2)))
      ((μ.prod ν).prod (τ.prod υ)) ((μ.prod τ).prod (ν.prod υ)) := by
  have hswap : MeasurePreserving (Prod.swap : Z × E → E × Z) (ν.prod τ) (τ.prod ν) :=
    Measure.measurePreserving_swap
  have h1 := measurePreserving_prodAssoc μ ν (τ.prod υ)
  have h2 := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc ν τ υ).symm
  have h3 := (MeasurePreserving.id μ).prod (hswap.prod (MeasurePreserving.id υ))
  have h4 := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc τ ν υ)
  have h5 := (measurePreserving_prodAssoc μ τ (ν.prod υ)).symm
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

private theorem kernelAt_apply (κ : Kernel X Y) [IsMarkovKernel κ] (f : X × Y → A)
    (mf : Measurable f) (x : X) : ((Kernel.id.prod κ).map f) x = (κ x).map (fun y ↦ f (x,y)) := by
  rw [Kernel.map_apply _ mf, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map mf measurable_prodMk_left]
  rfl

private theorem map_keep_separator (μ : Measure X) [SFinite μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    (f : X × Y → A) (mf : Measurable f) :
    (μ.compProd κ).map (fun p ↦ (p.1,f p)) = μ.compProd ((Kernel.id.prod κ).map f) := by
  apply Measure.ext_of_lintegral
  intro g hg
  have h : Measurable (fun p : X × Y ↦ (p.1,f p)) := measurable_fst.prodMk mf
  rw [lintegral_map hg h]
  change (∫⁻ p, (g ∘ fun q : X × Y ↦ (q.1,f q)) p ∂(μ.compProd κ)) = _
  rw [Measure.lintegral_compProd (hg.comp h), Measure.lintegral_compProd hg]
  apply lintegral_congr
  intro x
  rw [kernelAt_apply κ f mf x]
  exact (lintegral_map (hg.comp measurable_prodMk_left) (mf.comp measurable_prodMk_left)).symm

/-- Two disjoint independent exterior arrays preserve conditional independence
of the two crossing observables at the common shape. -/
theorem towerSeparator_observation_compProd {μ : Measure X} [IsFiniteMeasure μ]
    (κ : Kernel X Y) (η : Kernel X Z) [IsMarkovKernel κ] [IsMarkovKernel η]
    (τ : Measure E) (υ : Measure F) [IsProbabilityMeasure τ] [IsProbabilityMeasure υ]
    (L : X × (Y × E) → A) (R : X × (Z × F) → B) (mL : Measurable L) (mR : Measurable R) :
    let left := (Kernel.id.prod (κ.prod (Kernel.const X τ))).map L
    let right := (Kernel.id.prod (η.prod (Kernel.const X υ))).map R
    (((μ.compProd (κ.prod η)).prod (τ.prod υ)).map
      (fun p ↦ (p.1.1,L (p.1.1,p.1.2.1,p.2.1),R (p.1.1,p.1.2.2,p.2.2)))) =
      μ.compProd (left.prod right) := by
  intro left right
  let K := (κ.prod η).prod (Kernel.const X (τ.prod υ))
  let G (p : X × ((Y × Z) × (E × F))) :=
    (L (p.1,p.2.1.1,p.2.2.1), R (p.1,p.2.1.2,p.2.2.2))
  have mG : Measurable G :=
    (mL.comp (measurable_fst.prodMk (measurable_snd.fst.fst.prodMk measurable_snd.snd.fst))).prodMk
      (mR.comp (measurable_fst.prodMk (measurable_snd.fst.snd.prodMk measurable_snd.snd.snd)))
  have hK : (κ.prod η).compProd (Kernel.const (X × (Y × Z)) (τ.prod υ)) = K := by
    ext x s hs
    dsimp only [K]
    rw [Kernel.compProd_apply hs,Kernel.prod_apply (κ.prod η),Kernel.const_apply,Measure.prod_apply hs]
    simp only [Kernel.const_apply]
  have hAs : ((μ.compProd (κ.prod η)).prod (τ.prod υ)).map MeasurableEquiv.prodAssoc = μ.compProd K := by
    rw [← Measure.compProd_const,Measure.compProd_assoc',hK]
  have hObs : (Kernel.id.prod K).map G = left.prod right := by
    ext x : 1
    rw [kernelAt_apply K G mG x, Kernel.prod_apply left right]
    dsimp only [left,right]
    rw [kernelAt_apply _ L mL x, kernelAt_apply _ R mR x, Kernel.prod_apply κ,
      Kernel.prod_apply η, Kernel.const_apply, Kernel.const_apply, Kernel.prod_apply (κ.prod η),
      Kernel.prod_apply κ, Kernel.const_apply]
    let l := fun p : Y × E ↦ L (x,p)
    let r := fun p : Z × F ↦ R (x,p)
    have ml : Measurable l := mL.comp measurable_prodMk_left
    have mr : Measurable r := mR.comp measurable_prodMk_left
    change _ = (((κ x).prod τ).map l).prod (((η x).prod υ).map r)
    rw [Measure.map_prod_map _ _ ml mr]
    have e := measurePreserving_shuffle (κ x) (η x) τ υ
    rw [← e.map_eq, Measure.map_map (ml.prodMap mr) e.measurable]
    rfl
  have mOut : Measurable (fun p : X × ((Y × Z) × (E × F)) ↦ (p.1,G p)) := measurable_fst.prodMk mG
  rw [← hObs, ← map_keep_separator μ K G mG, ← hAs,
    Measure.map_map mOut MeasurableEquiv.prodAssoc.measurable]
  rfl

end HalfSpaceKPZ.Polymer

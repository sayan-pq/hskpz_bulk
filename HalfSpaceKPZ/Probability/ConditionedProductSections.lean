module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Disintegration of a conditioned independent product by its sections -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ

/-- For a measurable acceptance event on independent coordinates,
normalized accepted sections are a Markov conditional law for the second
coordinate. Agreement on sections of zero mass is immaterial. -/
theorem prod_restrict_eq_fst_compProd_of_normalized_sections {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {A : Set (X × Y)} (mA : MeasurableSet A)
    (K : Kernel X Y) [IsMarkovKernel K]
    (hK : ∀ x, ν (Prod.mk x ⁻¹' A) ≠ 0 →
      K x = (ν (Prod.mk x ⁻¹' A))⁻¹ • ν.restrict (Prod.mk x ⁻¹' A)) :
    (μ.prod ν).restrict A = ((μ.prod ν).restrict A).fst ⊗ₘ K := by
  let w (x : X) := ν (Prod.mk x ⁻¹' A)
  have mw : Measurable w := measurable_measure_prodMk_left mA
  have hBound : μ.withDensity w ≤ (ν univ) • μ := by
    calc
      _ ≤ μ.withDensity (fun _ ↦ ν univ) := withDensity_mono (Eventually.of_forall fun x ↦ measure_mono (subset_univ _))
      _ = _ := withDensity_const _
  have : IsFiniteMeasure (μ.withDensity w) := ⟨(hBound univ).trans_lt (by
    rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _))⟩
  have hFull : (μ.prod ν).restrict A = μ.withDensity w ⊗ₘ K := by
    ext S mS
    rw [Measure.restrict_apply mS,Measure.prod_apply (mS.inter mA),Measure.compProd_apply mS,
      lintegral_withDensity_eq_lintegral_mul _ mw (Kernel.measurable_kernel_prodMk_left mS)]
    apply lintegral_congr fun x ↦ ?_
    let Aₓ := Prod.mk x ⁻¹' A
    let Sₓ := Prod.mk x ⁻¹' S
    change ν (Sₓ ∩ Aₓ) = w x * K x Sₓ
    by_cases hx : w x = 0
    · rw [hx,zero_mul]
      exact measure_mono_null inter_subset_right hx
    · rw [hK x hx,smul_apply,smul_eq_mul,Measure.restrict_apply (measurable_prodMk_left mS),
        ← mul_assoc,ENNReal.mul_inv_cancel hx (measure_ne_top _ _),one_mul]
  have hFst := congrArg Measure.fst hFull
  rw [Measure.fst_compProd] at hFst
  simpa only [hFst] using hFull

/-- The same conditional section law holds for the probability obtained
by normalizing the accepted independent product. -/
theorem normalized_prod_restrict_eq_fst_compProd_of_normalized_sections {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {A : Set (X × Y)} (mA : MeasurableSet A)
    (K : Kernel X Y) [IsMarkovKernel K]
    (hK : ∀ x, ν (Prod.mk x ⁻¹' A) ≠ 0 →
      K x = (ν (Prod.mk x ⁻¹' A))⁻¹ • ν.restrict (Prod.mk x ⁻¹' A)) :
    let ρ := ((μ.prod ν) A)⁻¹ • (μ.prod ν).restrict A
    ρ = ρ.fst ⊗ₘ K := by
  dsimp only
  rw [Measure.fst,Measure.map_smul _ measurable_fst.aemeasurable,← Measure.fst,Measure.compProd_smul_left]
  exact congrArg (((μ.prod ν) A)⁻¹ • ·) (prod_restrict_eq_fst_compProd_of_normalized_sections μ ν mA K hK)

/-- A fiberwise conditional law remains the conditional law after an
outer observation is sampled and included among the conditioning data. -/
theorem compProd_assoc_of_ae_fiber_sections {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] (μ : Measure X) [SFinite μ]
    (G : Kernel X (Y × Z)) [IsSFiniteKernel G] (K : Kernel (X × Y) Z) [IsMarkovKernel K]
    (h : ∀ᵐ x ∂μ, G x = (G x).fst ⊗ₘ Kernel.sectR K x) :
    let ρ := (μ ⊗ₘ G).map MeasurableEquiv.prodAssoc.symm
    ρ = ρ.fst ⊗ₘ K := by
  let ρ := (μ ⊗ₘ G).map MeasurableEquiv.prodAssoc.symm
  have hK : G =ᵐ[μ] G.fst ⊗ₖ K := by
    filter_upwards [h] with x hx
    rw [Kernel.compProd_apply_eq_compProd_sectR,Kernel.fst_apply]
    exact hx
  have hJoint : ρ = (μ ⊗ₘ G.fst) ⊗ₘ K := by
    unfold ρ
    rw [Measure.compProd_congr hK,Measure.compProd_assoc]
  change ρ = ρ.fst ⊗ₘ K
  rw [hJoint,Measure.fst_compProd]

/-- A measurable change of the interior coordinates and a measurable
reparametrization of the exterior coordinates transport a conditional
law to the corresponding conditional law of the changed pair. -/
theorem map_prodMap_eq_fst_compProd_of_transport {X Y X' Y' : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
    (ρ : Measure (X × Y)) [SFinite ρ] (K : Kernel X Y) [IsMarkovKernel K]
    (hρ : ρ = ρ.fst ⊗ₘ K) (e : X ≃ᵐ X') (g : Y → Y') (mg : Measurable g) :
    let ρ' := ρ.map (Prod.map e g)
    let K' := (K.map g).comap e.symm e.symm.measurable
    ρ' = ρ'.fst ⊗ₘ K' := by
  let ρ' := ρ.map (Prod.map e g)
  let K' := (K.map g).comap e.symm e.symm.measurable
  let _ : IsMarkovKernel (K.map g) := Kernel.IsMarkovKernel.map _ mg
  have hJoint : ρ' = (ρ.fst.map e) ⊗ₘ K' := by
    ext S mS
    unfold ρ'
    rw [Measure.map_apply (e.measurable.prodMap mg) mS,hρ,Measure.fst_compProd,
      Measure.compProd_apply ((e.measurable.prodMap mg) mS),Measure.compProd_apply mS,
      lintegral_map (Kernel.measurable_kernel_prodMk_left mS) e.measurable]
    apply lintegral_congr fun x ↦ ?_
    have hSec : MeasurableSet (Prod.mk (e x) ⁻¹' S) := measurable_prodMk_left mS
    unfold K'
    rw [Kernel.comap_apply,e.symm_apply_apply,Kernel.map_apply _ mg,Measure.map_apply mg hSec]
    rfl
  change ρ' = ρ'.fst ⊗ₘ K'
  rw [hJoint,Measure.fst_compProd]

end HalfSpaceKPZ

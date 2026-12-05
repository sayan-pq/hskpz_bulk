module

public import HalfSpaceKPZ.Polymer.AnchorConditionalDensity
public import Mathlib.Probability.Kernel.Composition.Prod

/-! # Conditional independence of the two patterns at a tower separator -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- A product density over a common shape gives independent normalized
pattern kernels conditional on that shape. The two fibers can have different
dimensions, as required for rectangular crossing cuts. -/
theorem withDensity_eq_compProd_independentPatterns
    (μ : Measure X) (ν : Measure Y) (η : Measure Z)
    [SFinite μ] [SFinite ν] [SFinite η] [NeZero (ν.prod η)]
    (a : X → ℝ≥0∞) (ha : Measurable a) (hapos : ∀ x, 0 < a x)
    (φ : X × Y → ℝ≥0∞) (hφ : Measurable φ) (hφpos : ∀ p, 0 < φ p)
    (ψ : X × Z → ℝ≥0∞) (hψ : Measurable ψ) (hψpos : ∀ p, 0 < ψ p)
    (y₀ : Y) (z₀ : Z)
    [IsFiniteMeasure ((μ.prod (ν.prod η)).withDensity
      (fun p : X × (Y × Z) ↦ a p.1 * (φ (p.1,p.2.1) * ψ (p.1,p.2.2))))] :
    let ρ := (μ.prod (ν.prod η)).withDensity
      (fun p : X × (Y × Z) ↦ a p.1 * (φ (p.1,p.2.1) * ψ (p.1,p.2.2)))
    ρ = ρ.fst.compProd ((anchorPatternKernel ν φ hφ y₀).prod (anchorPatternKernel η ψ hψ z₀)) := by
  let F (p : X × (Y × Z)) := φ (p.1,p.2.1) * ψ (p.1,p.2.2)
  let ρ := (μ.prod (ν.prod η)).withDensity (fun p ↦ a p.1 * F p)
  let K := anchorPatternKernel ν φ hφ y₀
  let L := anchorPatternKernel η ψ hψ z₀
  have hF : Measurable F :=
    (hφ.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (hψ.comp (measurable_fst.prodMk measurable_snd.snd))
  have hmass (x : X) : anchorFiberMass (ν.prod η) F x = anchorFiberMass ν φ x * anchorFiberMass η ψ x := by
    unfold anchorFiberMass F
    exact lintegral_prod_mul (hφ.comp measurable_prodMk_left).aemeasurable
      (hψ.comp measurable_prodMk_left).aemeasurable
  have hgood := ae_anchorFiberMass_good (ν.prod η) μ hF
    (fun p ↦ ENNReal.mul_pos (hφpos _).ne' (hψpos _).ne') ha hapos
  change ρ = ρ.fst.compProd (K.prod L)
  have hρ : ρ = ρ.fst.compProd (anchorPatternKernel (ν.prod η) F hF (y₀,z₀)) :=
    withDensity_eq_compProd_anchorPattern (ν.prod η) μ F hF (y₀,z₀) hgood a ha
  refine hρ.trans ?_
  apply Measure.compProd_congr
  have hm : ρ.fst ≪ μ := by
    rw [show ρ.fst = μ.withDensity (fun x ↦ a x * anchorFiberMass (ν.prod η) F x) from
      fst_withDensity_anchorFiber (ν.prod η) μ F hF a ha]
    exact withDensity_absolutelyContinuous _ _
  apply hm.ae_eq
  filter_upwards [hgood] with x hx
  have hprod : 0 < anchorFiberMass ν φ x * anchorFiberMass η ψ x ∧
      anchorFiberMass ν φ x * anchorFiberMass η ψ x < ∞ := hmass x ▸ hx
  have hp : 0 < anchorFiberMass ν φ x ∧ 0 < anchorFiberMass η ψ x :=
    ENNReal.mul_pos_iff.mp hprod.1
  have hY : 0 < anchorFiberMass ν φ x ∧ anchorFiberMass ν φ x < ∞ := by
    refine ⟨hp.1, lt_top_iff_ne_top.mpr ?_⟩
    intro h
    exact hprod.2.ne (by rw [h, ENNReal.top_mul hp.2.ne'])
  have hZ : 0 < anchorFiberMass η ψ x ∧ anchorFiberMass η ψ x < ∞ := by
    refine ⟨hp.2, lt_top_iff_ne_top.mpr ?_⟩
    intro h
    exact hprod.2.ne (by rw [h, ENNReal.mul_top hp.1.ne'])
  have mY : Measurable (fun y ↦ (anchorFiberMass ν φ x)⁻¹ * φ (x,y)) :=
    measurable_const.mul (hφ.comp measurable_prodMk_left)
  have mZ : Measurable (fun z ↦ (anchorFiberMass η ψ x)⁻¹ * ψ (x,z)) :=
    measurable_const.mul (hψ.comp measurable_prodMk_left)
  rw [anchorPatternKernel_apply (ν.prod η) F hF _ hx, Kernel.prod_apply K L,
    show K x = _ from anchorPatternKernel_apply ν φ hφ _ hY,
    show L x = _ from anchorPatternKernel_apply η ψ hψ _ hZ,
    prod_withDensity mY mZ, hmass]
  congr 1
  funext p
  rw [ENNReal.mul_inv (Or.inl hY.1.ne') (Or.inl hY.2.ne)]
  simp only [F]
  ac_rfl

end HalfSpaceKPZ.Polymer

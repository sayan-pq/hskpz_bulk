module

public import HalfSpaceKPZ.Probability.ConsecutiveGridDensity

/-! # Conditional kernels from positive weighted product sections -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ

/-- Integrate the interior weight against its independent reference law. -/
@[expose] def weightedSectionMass {X Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (g : X × Y → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ∫⁻ y, g (x,y) ∂ν

theorem measurable_weightedSectionMass {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] {g : X × Y → ℝ≥0∞} (mg : Measurable g) :
    Measurable (weightedSectionMass ν g) :=
  mg.lintegral_prod_right'

/-- Normalize an interior weight pointwise against a fixed reference
measure. Positivity and the uniform bound give a Markov kernel. -/
@[expose] def normalizedWeightedSectionKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] (g : X × Y → ℝ≥0∞) : Kernel X Y :=
  (Kernel.const X ν).withDensity (fun x y ↦ (weightedSectionMass ν g x)⁻¹ * g (x,y))

theorem normalizedWeightedSectionKernel_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] {g : X × Y → ℝ≥0∞} (mg : Measurable g) (x : X) :
    normalizedWeightedSectionKernel ν g x =
      ν.withDensity (fun y ↦ (weightedSectionMass ν g x)⁻¹ * g (x,y)) := by
  have m : Measurable (fun p : X × Y ↦ (weightedSectionMass ν g p.1)⁻¹*g p) :=
    ((measurable_weightedSectionMass ν mg).inv.comp measurable_fst).mul mg
  rw [normalizedWeightedSectionKernel,Kernel.withDensity_apply _ m,Kernel.const_apply]

private theorem weightedSectionMass_pos {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {g : X × Y → ℝ≥0∞} (mg : Measurable g)
    (hpos : ∀ p, 0 < g p) (x : X) : 0 < weightedSectionMass ν g x := by
  have m : Measurable (fun y ↦ g (x,y)) := mg.comp measurable_prodMk_left
  unfold weightedSectionMass
  rw [lintegral_pos_iff_support m,show Function.support (fun y ↦ g (x,y)) = univ by
    ext y
    exact ⟨fun _ ↦ mem_univ _,fun _ ↦ (hpos (x,y)).ne'⟩,measure_univ]
  exact zero_lt_one

private theorem weightedSectionMass_le_one {X Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {g : X × Y → ℝ≥0∞}
    (hbound : ∀ p, g p ≤ 1) (x : X) : weightedSectionMass ν g x ≤ 1 := by
  unfold weightedSectionMass
  exact (lintegral_mono fun y ↦ hbound (x,y)).trans_eq (by simp)

theorem isMarkovKernel_normalizedWeightedSectionKernel {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    {g : X × Y → ℝ≥0∞} (mg : Measurable g) (hpos : ∀ p, 0 < g p) (hbound : ∀ p, g p ≤ 1) :
    IsMarkovKernel (normalizedWeightedSectionKernel ν g) := by
  constructor
  intro x
  constructor
  rw [normalizedWeightedSectionKernel_apply ν mg,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have m : Measurable (fun y ↦ g (x,y)) := mg.comp measurable_prodMk_left
  rw [lintegral_const_mul _ m]
  exact ENNReal.inv_mul_cancel (weightedSectionMass_pos ν mg hpos x).ne'
    ((weightedSectionMass_le_one ν hbound x).trans_lt ENNReal.one_lt_top).ne

/-- A joint positive tilt with an exterior-only factor disintegrates
into its tilted exterior marginal and its normalized section kernel.
The formula also holds after jointly normalizing the tilt. -/
theorem normalized_weightedProduct_eq_fst_compProd {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    [SFinite μ] [IsProbabilityMeasure ν]
    (f : X → ℝ≥0∞) {g : X × Y → ℝ≥0∞} (mf : Measurable f) (mg : Measurable g)
    (hpos : ∀ p, 0 < g p) (hbound : ∀ p, g p ≤ 1) :
    let ρ := (μ.prod ν).withDensity (fun p ↦ f p.1*g p)
    let η := (ρ univ)⁻¹ • ρ
    η = η.fst ⊗ₘ normalizedWeightedSectionKernel ν g := by
  let z := weightedSectionMass ν g
  let f' (x : X) := f x*z x
  let g' (p : X × Y) := (z p.1)⁻¹*g p
  let K := normalizedWeightedSectionKernel ν g
  have mz : Measurable z := measurable_weightedSectionMass ν mg
  have mf' : Measurable f' := mf.mul mz
  have mg' : Measurable g' := (mz.inv.comp measurable_fst).mul mg
  let _ : IsMarkovKernel K := isMarkovKernel_normalizedWeightedSectionKernel ν mg hpos hbound
  have hρ : (μ.prod ν).withDensity (fun p ↦ f p.1*g p) = (μ.withDensity f') ⊗ₘ K := by
    have h := withDensity_prod_eq_compProd_of_ae_sections μ ν f' g' mf' mg' K
      (ae_of_all _ (normalizedWeightedSectionKernel_apply ν mg))
    have hW : (fun p : X × Y ↦ f' p.1*g' p) = (fun p : X × Y ↦ f p.1*g p) := by
      funext p
      have hz := (weightedSectionMass_pos ν mg hpos p.1).ne'
      have hz' := ((weightedSectionMass_le_one ν hbound p.1).trans_lt ENNReal.one_lt_top).ne
      change (f p.1*z p.1)*((z p.1)⁻¹*g p) = _
      rw [mul_assoc,← mul_assoc (z p.1),ENNReal.mul_inv_cancel hz hz',one_mul]
    rwa [hW] at h
  let ρ := (μ.prod ν).withDensity (fun p ↦ f p.1*g p)
  change (ρ univ)⁻¹ • ρ = ((ρ univ)⁻¹ • ρ).fst ⊗ₘ K
  rw [Measure.fst,Measure.map_smul _ measurable_fst.aemeasurable,← Measure.fst,Measure.compProd_smul_left]
  have hFst : ρ.fst = μ.withDensity f' := by
    rw [show ρ = (μ.withDensity f') ⊗ₘ K from hρ,Measure.fst_compProd]
  rw [hFst,← hρ]


/-- A measurable normalized tilt of a reference kernel with varying
parameters. -/
@[expose] def normalizedWeightedKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (R : Kernel X Y) [IsMarkovKernel R] (g : X × Y → ℝ≥0∞) : Kernel X Y :=
  R.withDensity (fun x y ↦ (∫⁻ z, g (x,z) ∂R x)⁻¹ * g (x,y))

theorem normalizedWeightedKernel_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (R : Kernel X Y) [IsMarkovKernel R] {g : X × Y → ℝ≥0∞} (mg : Measurable g) (x : X) :
    normalizedWeightedKernel R g x =
      (R x).withDensity (fun y ↦ (∫⁻ z, g (x,z) ∂R x)⁻¹*g (x,y)) := by
  have mZ : Measurable (fun x ↦ ∫⁻ z, g (x,z) ∂R x) := mg.lintegral_kernel_prod_right'
  have m : Measurable (fun p : X × Y ↦ (∫⁻ z, g (p.1,z) ∂R p.1)⁻¹*g p) :=
    (mZ.inv.comp measurable_fst).mul mg
  unfold normalizedWeightedKernel
  exact Kernel.withDensity_apply (f := fun x y ↦ (∫⁻ z, g (x,z) ∂R x)⁻¹*g (x,y)) R m x

theorem normalizedWeightedKernel_apply_eq_smul {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (R : Kernel X Y) [IsMarkovKernel R]
    {g : X × Y → ℝ≥0∞} (mg : Measurable g) (x : X) :
    let ρ := (R x).withDensity (fun y ↦ g (x,y))
    normalizedWeightedKernel R g x = (ρ univ)⁻¹ • ρ := by
  ext S mS
  rw [normalizedWeightedKernel_apply R mg,smul_apply,smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,withDensity_apply _ mS,withDensity_apply _ mS]
  have m : Measurable (fun y ↦ g (x,y)) := mg.comp measurable_prodMk_left
  exact lintegral_const_mul _ m

theorem isMarkovKernel_normalizedWeightedKernel {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (R : Kernel X Y) [IsMarkovKernel R]
    {g : X × Y → ℝ≥0∞} (mg : Measurable g) (hpos : ∀ p, 0 < g p) (hbound : ∀ p, g p ≤ 1) :
    IsMarkovKernel (normalizedWeightedKernel R g) := by
  constructor
  intro x
  constructor
  rw [normalizedWeightedKernel_apply R mg,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have m : Measurable (fun y ↦ g (x,y)) := mg.comp measurable_prodMk_left
  rw [lintegral_const_mul _ m]
  exact ENNReal.inv_mul_cancel (weightedSectionMass_pos (R x) mg hpos x).ne'
    ((weightedSectionMass_le_one (R x) hbound x).trans_lt ENNReal.one_lt_top).ne

end HalfSpaceKPZ

module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.Composition.Prod

/-! # Normalizing a common conditional pattern density -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (ν : Measure Y)

@[expose] noncomputable def anchorFiberMass (φ : X × Y → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ∫⁻ y, φ (x,y) ∂ν

theorem measurable_anchorFiberMass [SFinite ν] {φ : X × Y → ℝ≥0∞}
    (hφ : Measurable φ) : Measurable (anchorFiberMass ν φ) :=
  hφ.lintegral_prod_right'

/-- On fibers with finite positive mass, normalize the common pattern
density. A point mass supplies a Markov kernel on the other fibers. -/
noncomputable def anchorPatternKernel [SFinite ν] (φ : X × Y → ℝ≥0∞)
    (hφ : Measurable φ) (fallback : Y) : Kernel X Y := by
  classical
  exact Kernel.piecewise ((measurableSet_lt (measurable_const (a := (0 : ℝ≥0∞)))
      (measurable_anchorFiberMass ν hφ)).inter
      (measurableSet_lt (measurable_anchorFiberMass ν hφ) (measurable_const (a := (∞ : ℝ≥0∞)))))
    ((Kernel.const X ν).withDensity (fun x y ↦ (anchorFiberMass ν φ x)⁻¹ * φ (x,y)))
    (Kernel.const X (Measure.dirac fallback))

private theorem measurable_normalized_pattern [SFinite ν] {φ : X × Y → ℝ≥0∞}
    (hφ : Measurable φ) : Measurable (fun z : X × Y ↦ (anchorFiberMass ν φ z.1)⁻¹ * φ z) :=
  ((measurable_anchorFiberMass ν hφ).comp measurable_fst).inv.mul hφ

theorem anchorPatternKernel_apply [SFinite ν] (φ : X × Y → ℝ≥0∞)
    (hφ : Measurable φ) (fallback : Y) {x : X}
    (hx : 0 < anchorFiberMass ν φ x ∧ anchorFiberMass ν φ x < ∞) :
    anchorPatternKernel ν φ hφ fallback x =
      ν.withDensity (fun y ↦ (anchorFiberMass ν φ x)⁻¹ * φ (x,y)) := by
  unfold anchorPatternKernel
  have hm : Measurable (Function.uncurry (fun x y ↦ (anchorFiberMass ν φ x)⁻¹ * φ (x,y))) :=
    measurable_normalized_pattern ν hφ
  simp only [Kernel.piecewise_apply, mem_inter_iff, mem_ofPred_eq, hx.1, hx.2, and_self,
    ite_true, Kernel.withDensity_apply _ hm, Kernel.const_apply]

instance anchorPatternKernel_isMarkov [SFinite ν] (φ : X × Y → ℝ≥0∞)
    (hφ : Measurable φ) (fallback : Y) : IsMarkovKernel (anchorPatternKernel ν φ hφ fallback) := by
  constructor
  intro x
  by_cases hx : 0 < anchorFiberMass ν φ x ∧ anchorFiberMass ν φ x < ∞
  · refine ⟨?_⟩
    have hsec : Measurable (fun y ↦ φ (x,y)) := hφ.comp measurable_prodMk_left
    rw [anchorPatternKernel_apply ν φ hφ fallback hx, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, lintegral_const_mul _ hsec]
    change (anchorFiberMass ν φ x)⁻¹ * anchorFiberMass ν φ x = 1
    exact ENNReal.inv_mul_cancel hx.1.ne' hx.2.ne
  · unfold anchorPatternKernel
    simp only [Kernel.piecewise_apply, mem_inter_iff, mem_ofPred_eq, hx, ite_false, Kernel.const_apply]
    infer_instance

/-- Marginalizing a nonnegative product density integrates the fiber. -/
theorem fst_withDensity_anchorFiber (μ : Measure X) [SFinite μ] [SFinite ν]
    (φ : X × Y → ℝ≥0∞) (hφ : Measurable φ) (a : X → ℝ≥0∞) (ha : Measurable a) :
    ((μ.prod ν).withDensity (fun z ↦ a z.1 * φ z)).fst =
      μ.withDensity (fun x ↦ a x * anchorFiberMass ν φ x) := by
  apply Measure.ext
  intro s hs
  have hF : Measurable (fun z : X × Y ↦ a z.1 * φ z) := (ha.comp measurable_fst).mul hφ
  rw [Measure.fst, Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs]
  rw [show Prod.fst ⁻¹' s = s ×ˢ (univ : Set Y) from by ext z; simp]
  rw [setLIntegral_prod _ hF.aemeasurable]
  simp only [Measure.restrict_univ]
  apply lintegral_congr
  intro x
  have hsec : Measurable (fun y ↦ φ (x,y)) := hφ.comp measurable_prodMk_left
  exact lintegral_const_mul _ hsec

/-- A finite joint law with positive fiber densities has a finite positive
normalizer on almost every conditioning fiber. -/
theorem ae_anchorFiberMass_good (μ : Measure X) [SFinite μ] [SFinite ν] [NeZero ν]
    {φ : X × Y → ℝ≥0∞} (hφ : Measurable φ) (hpos : ∀ z, 0 < φ z)
    {a : X → ℝ≥0∞} (ha : Measurable a) (hapos : ∀ x, 0 < a x)
    [IsFiniteMeasure ((μ.prod ν).withDensity (fun z ↦ a z.1 * φ z))] :
    ∀ᵐ x ∂μ, 0 < anchorFiberMass ν φ x ∧ anchorFiberMass ν φ x < ∞ := by
  have hμ : IsFiniteMeasure (μ.withDensity (fun x ↦ a x * anchorFiberMass ν φ x)) := by
    rw [← fst_withDensity_anchorFiber ν μ φ hφ a ha]
    infer_instance
  have hfin : (∫⁻ x, a x * anchorFiberMass ν φ x ∂μ) ≠ ∞ := by
    rw [← Measure.restrict_univ (μ := μ), ← withDensity_apply _ MeasurableSet.univ]
    exact (measure_lt_top _ _).ne
  filter_upwards [ae_lt_top' (ha.mul (measurable_anchorFiberMass ν hφ)).aemeasurable hfin] with x hx
  constructor
  · unfold anchorFiberMass
    have hsec : Measurable (fun y ↦ φ (x,y)) := hφ.comp measurable_prodMk_left
    rw [lintegral_pos_iff_support hsec]
    have hs : Function.support (fun y ↦ φ (x,y)) = univ := by
      ext y
      simp [(hpos (x,y)).ne']
    rw [hs]
    exact Measure.measure_univ_pos.mpr (NeZero.ne ν)
  · by_contra h
    change a x * anchorFiberMass ν φ x < ∞ at hx
    rw [show anchorFiberMass ν φ x = ∞ from le_antisymm le_top (le_of_not_gt h),
      ENNReal.mul_top (hapos x).ne'] at hx
    exact lt_irrefl _ hx

/-- Disintegration of a joint pattern density over its first marginal. -/
theorem withDensity_eq_compProd_anchorPattern (μ : Measure X) [SFinite μ] [SFinite ν]
    (φ : X × Y → ℝ≥0∞) (hφ : Measurable φ) (fallback : Y)
    (hgood : ∀ᵐ x ∂μ, 0 < anchorFiberMass ν φ x ∧ anchorFiberMass ν φ x < ∞)
    (a : X → ℝ≥0∞) (ha : Measurable a)
    [IsFiniteMeasure ((μ.prod ν).withDensity (fun z ↦ a z.1 * φ z))] :
    let ρ := (μ.prod ν).withDensity (fun z ↦ a z.1 * φ z)
    ρ = ρ.fst.compProd (anchorPatternKernel ν φ hφ fallback) := by
  let κ := anchorPatternKernel ν φ hφ fallback
  let ρ := (μ.prod ν).withDensity (fun z ↦ a z.1 * φ z)
  change ρ = ρ.fst.compProd κ
  have hm : ρ.fst = μ.withDensity (fun x ↦ a x * anchorFiberMass ν φ x) :=
    fst_withDensity_anchorFiber ν μ φ hφ a ha
  have hm' : IsFiniteMeasure (μ.withDensity (fun x ↦ a x * anchorFiberMass ν φ x)) :=
    hm ▸ (inferInstance : IsFiniteMeasure ρ.fst)
  apply Measure.ext
  intro s hs
  unfold ρ
  rw [show ((μ.prod ν).withDensity (fun z : X × Y ↦ a z.1 * φ z)).fst = _ from hm,
    Measure.compProd_apply hs]
  have hWeight : Measurable (fun x ↦ a x * anchorFiberMass ν φ x) :=
    ha.mul (measurable_anchorFiberMass ν hφ)
  rw [lintegral_withDensity_eq_lintegral_mul _ hWeight (Kernel.measurable_kernel_prodMk_left (κ := κ) hs)]
  rw [withDensity_apply _ hs, ← lintegral_indicator hs]
  have hF : Measurable (fun z : X × Y ↦ a z.1 * φ z) := (ha.comp measurable_fst).mul hφ
  rw [lintegral_prod _ (hF.indicator hs).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hgood] with x hx
  have hsec : MeasurableSet (Prod.mk x ⁻¹' s) := measurable_prodMk_left hs
  have hMeas : Measurable (fun y ↦ φ (x,y)) := hφ.comp measurable_prodMk_left
  have hInd (y : Y) : s.indicator (fun z : X × Y ↦ a z.1 * φ z) (x,y) =
      (Prod.mk x ⁻¹' s).indicator (fun y ↦ a x * φ (x,y)) y := rfl
  simp_rw [hInd]
  rw [lintegral_indicator hsec, lintegral_const_mul _ hMeas]
  change a x * _ = (a x * anchorFiberMass ν φ x) * (κ x) (Prod.mk x ⁻¹' s)
  rw [anchorPatternKernel_apply ν φ hφ fallback hx, withDensity_apply _ hsec,
    lintegral_const_mul _ hMeas]
  rw [← mul_assoc, mul_assoc (a x), ENNReal.mul_inv_cancel hx.1.ne' hx.2.ne, mul_one]

/-- Integrating out the second pattern multiplies the diagonal factor by
the normalization of that fiber. -/
theorem fst_withDensity_two_anchorPatterns (μ : Measure X) [SFinite μ] [SFinite ν]
    (φ : X × Y → ℝ≥0∞) (hφ : Measurable φ) (a : X → ℝ≥0∞) (ha : Measurable a) :
    (((μ.prod ν).prod ν).withDensity
      (fun z ↦ a z.1.1 * φ z.1 * φ (z.1.1,z.2))).fst =
        (μ.prod ν).withDensity (fun z ↦ (a z.1 * anchorFiberMass ν φ z.1) * φ z) := by
  let f (z : (X × Y) × Y) := φ (z.1.1,z.2)
  let b (z : X × Y) := a z.1 * φ z
  have hf : Measurable f := hφ.comp (measurable_fst.fst.prodMk measurable_snd)
  have hb : Measurable b := (ha.comp measurable_fst).mul hφ
  change (((μ.prod ν).prod ν).withDensity (fun z ↦ b z.1 * f z)).fst = _
  rw [fst_withDensity_anchorFiber ν (μ.prod ν) f hf b hb]
  congr 1
  funext z
  change (a z.1 * φ z) * anchorFiberMass ν φ z.1 = _
  rw [mul_right_comm]

/-- The square with two patterns and the square with one pattern have the
same conditional law of the first pattern given the diagonal. Their
diagonal marginal laws may differ. -/
theorem same_anchorPattern_conditional (μ : Measure X) [SFinite μ] [SFinite ν] [NeZero ν]
    (φ : X × Y → ℝ≥0∞) (hφ : Measurable φ) (hpos : ∀ z, 0 < φ z) (fallback : Y)
    (a b : X → ℝ≥0∞) (ha : Measurable a) (hb : Measurable b) (hbpos : ∀ x, 0 < b x)
    [IsFiniteMeasure (((μ.prod ν).prod ν).withDensity
      (fun z ↦ a z.1.1 * φ z.1 * φ (z.1.1,z.2)))]
    [IsFiniteMeasure ((μ.prod ν).withDensity (fun z ↦ b z.1 * φ z))] :
    let full := ((μ.prod ν).prod ν).withDensity (fun z ↦ a z.1.1 * φ z.1 * φ (z.1.1,z.2))
    let sym := (μ.prod ν).withDensity (fun z ↦ b z.1 * φ z)
    let κ := anchorPatternKernel ν φ hφ fallback
    full.fst = full.fst.fst.compProd κ ∧ sym = sym.fst.compProd κ := by
  have hgood := ae_anchorFiberMass_good ν μ hφ hpos hb hbpos
  have hf := fst_withDensity_two_anchorPatterns ν μ φ hφ a ha
  have hfin : IsFiniteMeasure ((μ.prod ν).withDensity
      (fun z ↦ (a z.1 * anchorFiberMass ν φ z.1) * φ z)) := by
    rw [← hf]
    infer_instance
  dsimp only
  constructor
  · rw [hf]
    exact withDensity_eq_compProd_anchorPattern ν μ φ hφ fallback hgood
      (fun x ↦ a x * anchorFiberMass ν φ x) (ha.mul (measurable_anchorFiberMass ν hφ))
  · exact withDensity_eq_compProd_anchorPattern ν μ φ hφ fallback hgood b hb

/-- Adding an independent exterior and applying a measurable boundary-data
map produces a kernel depending only on the original pattern kernel and
the common exterior law. -/
theorem exists_anchorExterior_observation_kernel {E O : Type*} [MeasurableSpace E] [MeasurableSpace O]
    (κ : Kernel X Y) [IsMarkovKernel κ] (τ : Measure E) [IsProbabilityMeasure τ]
    (F : (X × Y) × E → O) (hF : Measurable F) :
    ∃ η : Kernel X O, IsMarkovKernel η ∧ ∀ (μ : Measure X) [SFinite μ],
      ((μ.compProd κ).prod τ).map (fun z ↦ (z.1.1,F z)) =
        μ.compProd η := by
  let G (z : X × (Y × E)) := F ((z.1,z.2.1),z.2.2)
  have hG : Measurable G := hF.comp
    ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  let out : Kernel X (Y × E) := κ.prod (Kernel.const X τ)
  let η := (Kernel.id.prod out).map G
  refine ⟨η, Kernel.IsMarkovKernel.map _ hG, ?_⟩
  intro μ hμ
  let H (z : (X × Y) × E) := (z.1.1,F z)
  have hH : Measurable H := measurable_fst.fst.prodMk hF
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg hH, Measure.lintegral_compProd hg]
  have hL : Measurable (fun z : (X × Y) × E ↦ g (z.1.1,F z)) := hg.comp hH
  change (∫⁻ z, g (z.1.1,F z) ∂(μ.compProd κ).prod τ) = _
  rw [lintegral_prod _ hL.aemeasurable,
    Measure.lintegral_compProd (hL.lintegral_prod_right' (ν := τ))]
  apply lintegral_congr
  intro x
  change _ = ∫⁻ o, g (x,o) ∂η x
  have hgx : Measurable (fun o ↦ g (x,o)) := hg.comp measurable_prodMk_left
  unfold η
  rw [Kernel.lintegral_map _ hG x hgx, Kernel.prod_apply, Kernel.id_apply]
  have hR : Measurable (fun z : X × (Y × E) ↦ g (x,G z)) := hgx.comp hG
  rw [lintegral_prod _ hR.aemeasurable, lintegral_dirac' _ hR.lintegral_prod_right']
  unfold out
  rw [Kernel.prod_apply, Kernel.const_apply]
  have hS : Measurable (fun z : Y × E ↦ g (x,G (x,z))) := hR.comp measurable_prodMk_left
  rw [lintegral_prod _ hS.aemeasurable]

end HalfSpaceKPZ.Polymer

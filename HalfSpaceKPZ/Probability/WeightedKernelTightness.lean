module

public import HalfSpaceKPZ.Probability.WeightedProductSections
public import Mathlib.MeasureTheory.Measure.Tight

/-! # Tightness of a normalized kernel when its acceptance is controlled -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ

/-- Independently sampled coordinates with tight marginal families have
tight product laws. -/
theorem isTightMeasureSet_prod_of_tight {I X Y : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : I → Measure X) (ν : I → Measure Y)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (hμ : IsTightMeasureSet (range μ)) (hν : IsTightMeasureSet (range ν)) :
    IsTightMeasureSet (range fun i ↦ (μ i).prod (ν i)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hμ hν ⊢
  intro ε hε
  have hHalf : 0 < ε/2 := ENNReal.half_pos hε.ne'
  obtain ⟨A,hA,hAM⟩ := hμ (ε/2) hHalf
  obtain ⟨B,hB,hBM⟩ := hν (ε/2) hHalf
  refine ⟨A ×ˢ B,hA.prod hB,?_⟩
  rintro _ ⟨i,rfl⟩
  have hSub : (A ×ˢ B)ᶜ ⊆ (Aᶜ ×ˢ (univ : Set Y)) ∪ ((univ : Set X) ×ˢ Bᶜ) := by
    intro p hp
    simp only [mem_compl_iff,mem_prod,not_and_or] at hp
    exact hp.elim (fun h ↦ Or.inl ⟨h,mem_univ _⟩) (fun h ↦ Or.inr ⟨mem_univ _,h⟩)
  refine ((measure_mono hSub).trans (measure_union_le ..)).trans ?_
  rw [Measure.prod_prod,Measure.prod_prod,measure_univ,measure_univ,mul_one,one_mul]
  exact (add_le_add (hAM _ (mem_range_self i)) (hBM _ (mem_range_self i))).trans_eq (ENNReal.add_halves ε)

/-- A normalized soft tilt preserves the reference tail bound up to the
inverse acceptance threshold and the probability of falling below it. -/
theorem measure_map_snd_normalizedWeightedKernel_le {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) [IsFiniteMeasure μ]
    (R : Kernel X Y) [IsMarkovKernel R] {g : X × Y → ℝ≥0∞} (mg : Measurable g)
    (hPos : ∀ p, 0 < g p) (hLe : ∀ p, g p ≤ 1) {δ : ℝ≥0∞} (hδ : δ ≠ 0)
    {S : Set Y} (mS : MeasurableSet S) :
    ((μ.compProd (normalizedWeightedKernel R g)).map Prod.snd) S ≤
      μ {x | (∫⁻ y, g (x,y) ∂R x) < δ} + δ⁻¹ * ((μ.compProd R).map Prod.snd) S := by
  let Z (x : X) := ∫⁻ y, g (x,y) ∂R x
  let B := {x | Z x < δ}
  let K := normalizedWeightedKernel R g
  let _ : IsMarkovKernel K := isMarkovKernel_normalizedWeightedKernel R mg hPos hLe
  have mZ : Measurable Z := mg.lintegral_kernel_prod_right'
  have mB : MeasurableSet B := measurableSet_lt mZ measurable_const
  have hProd (M : Kernel X Y) [IsMarkovKernel M] : ((μ.compProd M).map Prod.snd) S =
      ∫⁻ x, M x S ∂μ := by
    rw [Measure.map_apply measurable_snd mS,
      show Prod.snd ⁻¹' S = (univ : Set X) ×ˢ S by ext p; simp,
      Measure.compProd_apply_prod MeasurableSet.univ mS,Measure.restrict_univ]
  have hPoint (x : X) : K x S ≤ B.indicator (fun _ ↦ 1) x + δ⁻¹ * R x S := by
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      exact (measure_mono (μ := K x) (subset_univ S)).trans
        (by rw [measure_univ]; exact self_le_add_right _ _)
    · rw [indicator_of_notMem hx,zero_add]
      have hZ : δ ≤ Z x := le_of_not_gt hx
      have hG : Measurable (fun y ↦ g (x,y)) := mg.comp measurable_prodMk_left
      change normalizedWeightedKernel R g x S ≤ _
      rw [normalizedWeightedKernel_apply_eq_smul R mg,smul_apply,smul_eq_mul,
        withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,withDensity_apply _ mS]
      change (Z x)⁻¹ * (∫⁻ y in S, g (x,y) ∂R x) ≤ δ⁻¹ * R x S
      refine mul_le_mul' (ENNReal.inv_le_inv.mpr hZ) ?_
      exact (lintegral_mono fun y ↦ hLe (x,y)).trans_eq (by simp)
  rw [show normalizedWeightedKernel R g = K from rfl,hProd K,hProd R]
  refine (lintegral_mono hPoint).trans_eq ?_
  rw [lintegral_add_left (measurable_const.indicator mB),lintegral_indicator_const mB,
    lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hδ),one_mul]

/-- A tight family of reference interior mixtures and a uniform lower
tail bound for the acceptances give tightness of the tilted interiors. -/
theorem isTightMeasureSet_normalizedWeightedKernel_of_reference {I X Y : Type*}
    [MeasurableSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : I → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (R : I → Kernel X Y) [∀ i, IsMarkovKernel (R i)]
    (g : I → X × Y → ℝ≥0∞) (mg : ∀ i, Measurable (g i))
    (hPos : ∀ i p, 0 < g i p) (hLe : ∀ i p, g i p ≤ 1)
    (hTight : IsTightMeasureSet (range fun i ↦ ((μ i).compProd (R i)).map Prod.snd))
    (hAcceptance : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ δ ≠ ∞ ∧ ∀ i,
      μ i {x | (∫⁻ y, g i (x,y) ∂R i x) < δ} ≤ ε) :
    IsTightMeasureSet (range fun i ↦ ((μ i).compProd (normalizedWeightedKernel (R i) (g i))).map Prod.snd) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hTight ⊢
  intro ε hε
  have hHalf : 0 < ε/2 := ENNReal.half_pos hε.ne'
  obtain ⟨δ,hδ,hδ',hZ⟩ := hAcceptance (ε/2) hHalf
  obtain ⟨K,hK,hMass⟩ := hTight (δ*(ε/2)) (ENNReal.mul_pos hδ hHalf.ne')
  refine ⟨K,hK,?_⟩
  rintro _ ⟨i,rfl⟩
  refine (measure_map_snd_normalizedWeightedKernel_le (μ i) (R i) (mg i) (hPos i) (hLe i)
    hδ hK.isClosed.measurableSet.compl).trans ?_
  have hBound : δ⁻¹*((μ i).compProd (R i)).map Prod.snd Kᶜ ≤ δ⁻¹*(δ*(ε/2)) :=
    mul_le_mul' le_rfl (hMass _ (mem_range_self i))
  refine (add_le_add (hZ i) hBound).trans_eq ?_
  rw [← mul_assoc,ENNReal.inv_mul_cancel hδ hδ',one_mul,ENNReal.add_halves]

end HalfSpaceKPZ

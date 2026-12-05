module

public import HalfSpaceKPZ.Polymer.KPZHardRankedRecognition
import Mathlib.Probability.ConditionalProbability

/-! # Independence of ranked ensembles from independence of their top paths -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

private abbrev Paths := ℕ → C(ℝ,ℝ)

private theorem map_cond_eq_of_map_pair_eq_prod {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure Ω) (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Ω → X} {B : Ω → Y} (mA : Measurable A) (mB : Measurable B)
    (h : ρ.map (fun p ↦ (A p,B p)) = μ.prod ν) {s : Set X} (ms : MeasurableSet s) (hs : μ s ≠ 0) :
    (ρ[|A ⁻¹' s]).map B = ν := by
  have hRect (t : Set Y) (mt : MeasurableSet t) : ρ ((A ⁻¹' s) ∩ (B ⁻¹' t)) = μ s*ν t := by
    have hR := congrArg (fun P : Measure (X × Y) ↦ P (s ×ˢ t)) h
    rw [Measure.map_apply (mA.prodMk mB) (ms.prod mt), Measure.prod_prod] at hR
    exact hR
  have hMass : ρ (A ⁻¹' s) = μ s := by
    simpa only [preimage_univ, inter_univ, measure_univ, mul_one] using hRect univ MeasurableSet.univ
  ext t mt
  rw [Measure.map_apply mB mt, cond_apply' (mB mt), hRect t mt, hMass, ← mul_assoc,
    ENNReal.inv_mul_cancel hs (measure_ne_top _ _), one_mul]

private theorem map_pair_eq_prod_of_map_cond {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure Ω) [IsFiniteMeasure ρ] (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y)
    [IsProbabilityMeasure ν] {A : Ω → X} {B : Ω → Y} (mA : Measurable A) (mB : Measurable B)
    (hA : ρ.map A = μ) (h : ∀ s, MeasurableSet s → μ s ≠ 0 → (ρ[|A ⁻¹' s]).map B = ν) :
    ρ.map (fun p ↦ (A p,B p)) = μ.prod ν := by
  apply Measure.ext_prod
  intro s t ms mt
  rw [Measure.map_apply (mA.prodMk mB) (ms.prod mt),Measure.prod_prod]
  have hMass : ρ (A ⁻¹' s) = μ s := by rw [← Measure.map_apply mA ms, hA]
  by_cases hs : μ s = 0
  · rw [hs,zero_mul]
    have hSub : (fun p ↦ (A p,B p)) ⁻¹' (s ×ˢ t) ⊆ A ⁻¹' s := by
      intro p hp
      change A p ∈ s ∧ B p ∈ t at hp
      exact hp.1
    exact le_antisymm ((measure_mono hSub).trans_eq (hMass.trans hs)) zero_le
  · have hE := congrArg (fun P : Measure Y ↦ P t) (h s ms hs)
    rw [Measure.map_apply mB mt, cond_apply' (mB mt), hMass] at hE
    have hNorm := congrArg (fun a : ℝ≥0∞ ↦ μ s*a) hE
    rw [← mul_assoc, ENNReal.mul_inv_cancel hs (measure_ne_top _ _),one_mul] at hNorm
    exact hNorm

/-- A law has the deterministic-window hard Gibbs identities on every top block. -/
@[expose] def IsKPZHardGibbsLaw (μ : Measure (ℕ → C(ℝ,ℝ))) : Prop :=
  ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
    let E := oySpatialTopBlockExterior m a T
    μ.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
      (μ.map E).compProd (kpzHardKernel m a hT)

private theorem eq_of_ordered_hardGibbs_and_top {μ : ProbabilityMeasure Paths}
    (hOrder : ∀ x : ℝ, ∀ᵐ f ∂μ.toMeasure, StrictAnti (fun i : ℕ ↦ f i x))
    (hGibbs : IsKPZHardGibbsLaw μ.toMeasure) {ν : Measure Paths} [IsProbabilityMeasure ν]
    (hAbs : ν ≪ μ.toMeasure) (hN : IsKPZHardGibbsLaw ν)
    (hTop : ν.map (fun f ↦ f 0) = μ.toMeasure.map (fun f ↦ f 0)) : ν = μ.toMeasure := by
  let P := ν.toProbabilityMeasure
  have hP : P = μ := eq_of_topCurveLaw_of_kpzHardGibbs
    (fun x ↦ hAbs.ae_le (hOrder x)) hOrder hN hGibbs hTop
  exact congrArg ProbabilityMeasure.toMeasure hP

/-- In a coupling of a strictly ordered hard Gibbs path law with itself,
independent top paths force independent ranked paths when conditioning on
an event of either other copy preserves the hard Gibbs identities. -/
theorem eq_prod_of_kpzHardGibbs_conditioned_marginals
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ)))
    (ρ : Measure ((ℕ → C(ℝ,ℝ)) × (ℕ → C(ℝ,ℝ)))) [IsProbabilityMeasure ρ]
    (h₁ : ρ.map Prod.fst = μ.toMeasure) (h₂ : ρ.map Prod.snd = μ.toMeasure)
    (hOrder : ∀ x : ℝ, ∀ᵐ f ∂μ.toMeasure, StrictAnti (fun i : ℕ ↦ f i x))
    (hGibbs : IsKPZHardGibbsLaw μ.toMeasure)
    (hRight : ∀ s : Set (ℕ → C(ℝ,ℝ)), MeasurableSet s → μ.toMeasure s ≠ 0 →
      IsKPZHardGibbsLaw ((ρ[|Prod.fst ⁻¹' s]).map Prod.snd))
    (hLeft : ∀ s : Set (ℕ → C(ℝ,ℝ)), MeasurableSet s → μ.toMeasure s ≠ 0 →
      IsKPZHardGibbsLaw ((ρ[|Prod.snd ⁻¹' s]).map Prod.fst))
    (hTop : ρ.map (fun p ↦ (p.1 0,p.2 0)) =
      (μ.toMeasure.map (fun f ↦ f 0)).prod (μ.toMeasure.map (fun f ↦ f 0))) :
    ρ = μ.toMeasure.prod μ.toMeasure := by
  let T (f : Paths) := f 0
  let P := μ.toMeasure.map T
  have mT : Measurable T := measurable_pi_apply (0:ℕ)
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff mT.aemeasurable).mpr inferInstance
  have hA : ρ.map (T ∘ Prod.fst) = P := by rw [← Measure.map_map mT measurable_fst, h₁]
  have hMixed : ρ.map (fun p ↦ (T p.1,p.2)) = P.prod μ.toMeasure := by
    apply map_pair_eq_prod_of_map_cond ρ P μ.toMeasure (mT.comp measurable_fst) measurable_snd hA
    intro s ms hs
    let C := ρ[|Prod.fst ⁻¹' (T ⁻¹' s)]
    have hPos : μ.toMeasure (T ⁻¹' s) ≠ 0 := by rwa [← Measure.map_apply mT ms]
    have hMass : ρ (Prod.fst ⁻¹' (T ⁻¹' s)) ≠ 0 := by
      rwa [← Measure.map_apply measurable_fst (mT ms), h₁]
    have : IsProbabilityMeasure C := cond_isProbabilityMeasure hMass
    have : IsProbabilityMeasure (C.map Prod.snd) :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
    have hAbs : C.map Prod.snd ≪ μ.toMeasure := h₂ ▸ cond_absolutelyContinuous.map measurable_snd
    have hG : IsKPZHardGibbsLaw (C.map Prod.snd) := hRight _ (mT ms) hPos
    have hC : (C.map Prod.snd).map T = P := by
      rw [Measure.map_map mT measurable_snd]
      exact map_cond_eq_of_map_pair_eq_prod ρ P P (mT.comp measurable_fst) (mT.comp measurable_snd) hTop ms hs
    change C.map Prod.snd = μ.toMeasure
    exact eq_of_ordered_hardGibbs_and_top hOrder hGibbs hAbs hG hC
  have hMixed' : ρ.map (fun p ↦ (p.2,T p.1)) = μ.toMeasure.prod P := by
    have h := congrArg (fun M : Measure (C(ℝ,ℝ) × Paths) ↦ M.map Prod.swap) hMixed
    have mF : Measurable (fun p : Paths × Paths ↦ (T p.1,p.2)) :=
      (mT.comp measurable_fst).prodMk measurable_snd
    rw [Measure.map_map measurable_swap mF, Measure.prod_swap] at h
    exact h
  have hSwap : ρ.map Prod.swap = μ.toMeasure.prod μ.toMeasure := by
    apply map_pair_eq_prod_of_map_cond ρ μ.toMeasure μ.toMeasure measurable_snd measurable_fst h₂
    intro s ms hs
    let C := ρ[|Prod.snd ⁻¹' s]
    have hMass : ρ (Prod.snd ⁻¹' s) ≠ 0 := by rwa [← Measure.map_apply measurable_snd ms, h₂]
    have : IsProbabilityMeasure C := cond_isProbabilityMeasure hMass
    have : IsProbabilityMeasure (C.map Prod.fst) :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
    have hAbs : C.map Prod.fst ≪ μ.toMeasure := h₁ ▸ cond_absolutelyContinuous.map measurable_fst
    have hG : IsKPZHardGibbsLaw (C.map Prod.fst) := hLeft s ms hs
    have hC : (C.map Prod.fst).map T = P := by
      rw [Measure.map_map mT measurable_fst]
      exact map_cond_eq_of_map_pair_eq_prod ρ μ.toMeasure P measurable_snd (mT.comp measurable_fst) hMixed' ms hs
    exact eq_of_ordered_hardGibbs_and_top hOrder hGibbs hAbs hG hC
  have h := congrArg (fun M : Measure (Paths × Paths) ↦ M.map Prod.swap) hSwap
  have hSwapId : Prod.swap ∘ Prod.swap = (id : Paths × Paths → Paths × Paths) := by funext p; cases p; rfl
  rw [Measure.map_map measurable_swap measurable_swap, hSwapId, Measure.map_id, Measure.prod_swap] at h
  exact h

end HalfSpaceKPZ.Polymer

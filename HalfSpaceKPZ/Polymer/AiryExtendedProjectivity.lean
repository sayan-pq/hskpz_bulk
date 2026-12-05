module

public import HalfSpaceKPZ.Polymer.AiryExtendedFredholm
public import HalfSpaceKPZ.Polymer.FredholmRegionLimit

/-! # Removing observations from the extended Airy Fredholm series -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem map_count_finEmbedding {j k : ℕ} (f : Fin j ↪ Fin k) :
    (Measure.count : Measure (Fin j)).map f =
      (Measure.count : Measure (Fin k)).restrict (range f) := by
  ext s hs
  rw [Measure.map_apply (measurable_of_countable _) hs,Measure.restrict_apply hs,
    ← Measure.count_injective_image f.injective,image_preimage_eq_inter_range]

/-- Reindexing the retained rays preserves their observation measure. -/
theorem measurePreserving_finEmbedding_airyGapRegion {j k : ℕ} (b : Fin k → ℝ)
    (f : Fin j ↪ Fin k) :
    MeasurePreserving (Prod.map f (id : ℝ → ℝ))
      (extendedAiryGapRegion (b ∘ f))
      ((extendedAiryGapRegion b).restrict (Prod.fst ⁻¹' range f)) := by
  let e := Prod.map f (id : ℝ → ℝ)
  let μ := (Measure.count : Measure (Fin j)).prod (volume : Measure ℝ)
  let ν := (Measure.count : Measure (Fin k)).prod (volume : Measure ℝ)
  let U : Set (Fin k × ℝ) := {p | b p.1 < p.2}
  let B : Set (Fin k × ℝ) := Prod.fst ⁻¹' range f
  have me : Measurable e := (measurable_of_countable f).prodMap measurable_id
  have hU : MeasurableSet U := measurableSet_lt ((measurable_of_countable b).comp measurable_fst) measurable_snd
  have hB : MeasurableSet B := (finite_range f).measurableSet.preimage measurable_fst
  have hBase : μ.map e = ν.restrict B := by
    unfold μ e
    rw [← Measure.map_prod_map _ _ (measurable_of_countable f) measurable_id,
      Measure.map_id,map_count_finEmbedding,Measure.restrict_prod_eq_prod_univ]
    congr 1
    ext p
    simp [B]
  refine ⟨me,?_⟩
  change (μ.restrict (e ⁻¹' U)).map e = (ν.restrict U).restrict B
  rw [← Measure.restrict_map me hU,hBase,Measure.restrict_restrict hU,
    Measure.restrict_restrict hB,inter_comm]

/-- Restricting to an embedded finite subfamily is the same as relabelling
the corresponding observation region. -/
theorem extendedAiryGapFunction_reindex {j k : ℕ} (t b : Fin k → ℝ) (f : Fin j ↪ Fin k) :
    extendedAiryGapFunction (t ∘ f) (b ∘ f) =
      gramFredholmDet ((extendedAiryGapRegion b).restrict (Prod.fst ⁻¹' range f))
        (fun p q => extendedAiryKernel (t p.1) p.2 (t q.1) q.2) := by
  let ν := (extendedAiryGapRegion b).restrict (Prod.fst ⁻¹' range f)
  have : SigmaFinite ν := by dsimp [ν,extendedAiryGapRegion]; infer_instance
  exact gramFredholmDet_eq_of_measurePreserving (measurePreserving_finEmbedding_airyGapRegion b f)
    (fun p q => extendedAiryKernel (t p.1) p.2 (t q.1) q.2) (measurable_extendedAiryKernel_at_labels t)

/-- The extended Airy gap series is continuous in the entire threshold vector. -/
theorem continuous_extendedAiryGapFunction {k : ℕ} (t : Fin k → ℝ) :
    Continuous (extendedAiryGapFunction t) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  let c (i : Fin k) := b i-1
  let U : Set (Fin k × ℝ) := {p | c p.1 < p.2}
  let S : Set (Fin k × ℝ) := {p | c p.1 < p.2 ∧ p.2 ≠ b p.1}
  let A (x : Fin k → ℝ) : Set (Fin k × ℝ) := {p | x p.1 < p.2}
  let μ₀ := (Measure.count : Measure (Fin k)).prod (volume : Measure ℝ)
  let μ := extendedAiryGapRegion c
  let K (p q : Fin k × ℝ) := extendedAiryKernel (t p.1) p.2 (t q.1) q.2
  have : SigmaFinite μ := by dsimp [μ,extendedAiryGapRegion]; infer_instance
  have mA (x : Fin k → ℝ) : MeasurableSet (A x) :=
    measurableSet_lt ((measurable_of_countable x).comp measurable_fst) measurable_snd
  have hS : ∀ᵐ p ∂μ, p ∈ S := by
    have hnull : μ₀ {p | p.2 = b p.1} = 0 := by
      apply (Measure.prod_apply (measurableSet_eq_fun measurable_snd
        ((measurable_of_countable b).comp measurable_fst))).trans
      have hsec (i : Fin k) : (volume : Measure ℝ) ((Prod.mk i) ⁻¹' {p | p.2 = b p.1}) = 0 := by
        change volume ({b i} : Set ℝ) = 0
        exact measure_singleton _
      have hf : (fun i : Fin k => (volume : Measure ℝ) ((Prod.mk i) ⁻¹' {p | p.2 = b p.1})) =
          fun _ => 0 := funext hsec
      change (∫⁻ i, (volume : Measure ℝ) ((Prod.mk i) ⁻¹' {p | p.2 = b p.1})
        ∂(Measure.count : Measure (Fin k))) = 0
      rw [hf,lintegral_zero]
    have hne₀ : ∀ᵐ p ∂μ₀, p.2 ≠ b p.1 := ae_iff.mpr (by simpa only [not_not] using hnull)
    have hne : ∀ᵐ p ∂μ, p.2 ≠ b p.1 :=
      (Measure.absolutelyContinuous_of_le (Measure.restrict_le_self (s := U))).ae_le hne₀
    filter_upwards [ae_restrict_mem (μ := μ₀) (mA c),hne] with p hp hpb
    exact ⟨hp,hpb⟩
  obtain ⟨g,hi,hg,hKg⟩ := exists_extendedAiryKernel_rowEnvelope t c
  have hAB (p : Fin k × ℝ) (hp : p ∈ S) : ∀ᶠ x in 𝓝 b, p ∈ A x ↔ p ∈ A b := by
    rcases lt_or_gt_of_ne hp.2 with h | h
    · filter_upwards [(continuous_apply p.1).continuousAt.eventually_const_lt h] with x hx
      exact ⟨fun h' => False.elim (not_lt_of_gt hx h'),fun h' => False.elim (not_lt_of_gt h h')⟩
    · filter_upwards [(continuous_apply p.1).continuousAt.eventually_lt_const h] with x hx
      exact ⟨fun _ => h,fun _ => hx⟩
  have hLim := tendsto_fredholmDet_restrict_of_eventually_mem_iff μ K
    (measurable_extendedAiryKernel_at_labels t) hi hg hS
    (fun p _ q hq => hKg p q hq.1) A mA (A b) (mA b) hAB
  have heq (x : Fin k → ℝ) (hx : ∀ i, c i ≤ x i) : μ.restrict (A x) = extendedAiryGapRegion x := by
    change (μ₀.restrict U).restrict (A x) = μ₀.restrict (A x)
    exact Measure.restrict_restrict_of_subset (fun p hp => (hx p.1).trans_lt hp)
  rw [heq b (fun i => sub_le_self _ zero_le_one)] at hLim
  apply hLim.congr'
  have hh : ∀ᶠ x : Fin k → ℝ in 𝓝 b, ∀ i, c i ≤ x i := by
    apply Filter.eventually_all.mpr
    intro i
    have hcont : Tendsto (fun x : Fin k → ℝ => x i) (𝓝 b) (𝓝 (b i)) :=
      (continuous_apply i).continuousAt
    exact (hcont.eventually_const_lt (show c i < b i by dsimp [c]; linarith)).mono fun x hx => hx.le
  filter_upwards [hh] with x hx
  rw [heq x hx]
  rfl

end HalfSpaceKPZ.Polymer

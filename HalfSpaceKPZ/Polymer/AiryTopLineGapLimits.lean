module

public import HalfSpaceKPZ.Polymer.HermiteSoftEdgeGapIdentity
public import HalfSpaceKPZ.Polymer.HermiteSoftEdgeOccupiedLimit

/-! # Finite Hermite approximation and marginal gaps for the Airy top line -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The Hermite maxima distribution functions converge to the extended Airy
Fredholm series at strictly increasing times. -/
theorem tendsto_hermiteSoftEdgeMaximaLaw_real_Iic {k : ℕ} (t : Fin (k+1) → ℝ)
    (ht : StrictMono t) (b : Fin (k+1) → ℝ) :
    Tendsto (fun n ↦ (hermiteSoftEdgeMaximaLaw n t ht).real (Iic b)) atTop
      (𝓝 (extendedAiryGapFunction t b)) := by
  have hE := (hermiteOccupiedSoftEdgeConvergence t).to_extended
  obtain ⟨g,hi,hg,hK⟩ := hE.2 b
  have mU : MeasurableSet {p : Fin (k+1) × ℝ | b p.1 < p.2} :=
    measurableSet_lt ((measurable_of_countable b).comp measurable_fst) measurable_snd
  have : SigmaFinite (extendedAiryGapRegion b) := by
    unfold extendedAiryGapRegion
    infer_instance
  have h := tendsto_fredholmDet_of_rowEnvelope (extendedAiryGapRegion b) (hermiteSoftEdgeKernel · t)
    (fun p q ↦ extendedAiryKernel (t p.1) p.2 (t q.1) q.2)
    (Eventually.of_forall fun n ↦ measurable_hermiteSoftEdgeKernel n t) hi hg
    (ae_restrict_mem mU) hK (fun p _ q _ ↦ hE.1 p q)
  exact h.congr fun n ↦ (hermiteSoftEdgeMaximaLaw_gap_eq n t ht b).symm

/-- Keep thresholds fixed on the selected labels and raise the others. -/
@[expose] def airyRaiseOmittedThresholds {j k : ℕ} (b : Fin k → ℝ) (e : Fin j ↪ Fin k)
    (R : ℝ) (i : Fin k) : ℝ := by
  classical
  exact if i ∈ range e then b i else max (b i) R

/-- All unselected labelled rays can be removed at once by sending their
thresholds to infinity, leaving the Fredholm series on the selected labels. -/
theorem tendsto_extendedAiryGapFunction_raiseOmitted {j k : ℕ}
    (t b : Fin k → ℝ) (e : Fin j ↪ Fin k) :
    Tendsto (fun R : ℝ ↦ extendedAiryGapFunction t (airyRaiseOmittedThresholds b e R))
      atTop (𝓝 (extendedAiryGapFunction (t ∘ e) (b ∘ e))) := by
  classical
  let U : Set (Fin k × ℝ) := {p | b p.1 < p.2}
  let A (R : ℝ) : Set (Fin k × ℝ) := {p | airyRaiseOmittedThresholds b e R p.1 < p.2}
  let B : Set (Fin k × ℝ) := Prod.fst ⁻¹' range e
  let μ := extendedAiryGapRegion b
  let K (p q : Fin k × ℝ) := extendedAiryKernel (t p.1) p.2 (t q.1) q.2
  have : SigmaFinite μ := by dsimp [μ,extendedAiryGapRegion]; infer_instance
  have mB : MeasurableSet B := (finite_range e).measurableSet.preimage measurable_fst
  have mA (R : ℝ) : MeasurableSet (A R) :=
    measurableSet_lt ((measurable_of_countable (airyRaiseOmittedThresholds b e R)).comp measurable_fst)
      measurable_snd
  have mU : MeasurableSet U :=
    measurableSet_lt ((measurable_of_countable b).comp measurable_fst) measurable_snd
  obtain ⟨g,hi,hg,hKg⟩ := exists_extendedAiryKernel_rowEnvelope t b
  have hAB (p : Fin k × ℝ) (hp : p ∈ U) :
      ∀ᶠ R : ℝ in atTop, p ∈ A R ↔ p ∈ B := by
    filter_upwards [eventually_ge_atTop p.2] with R hR
    change b p.1 < p.2 at hp
    change airyRaiseOmittedThresholds b e R p.1 < p.2 ↔ p.1 ∈ range e
    by_cases h : p.1 ∈ range e
    · simp [airyRaiseOmittedThresholds, h, hp]
    · simp [airyRaiseOmittedThresholds, h, not_lt.mpr hR]
  have hLim := tendsto_fredholmDet_restrict_of_eventually_mem_iff μ K
    (measurable_extendedAiryKernel_at_labels t) hi hg (ae_restrict_mem mU)
    (fun p _ q hq ↦ hKg p q hq) A mA B mB hAB
  rw [extendedAiryGapFunction_reindex t b e]
  apply hLim.congr
  intro R
  have hμ : μ.restrict (A R) = extendedAiryGapRegion (airyRaiseOmittedThresholds b e R) := by
    apply Measure.restrict_restrict_of_subset
    intro p hp
    change airyRaiseOmittedThresholds b e R p.1 < p.2 at hp
    change b p.1 < p.2
    by_cases h : p.1 ∈ range e
    · simpa [airyRaiseOmittedThresholds, h] using hp
    · exact (le_max_left _ R).trans_lt (by simpa [airyRaiseOmittedThresholds, h] using hp)
  rw [hμ]
  rfl

/-- No time labels give an empty gap event. -/
@[simp] theorem extendedAiryGapFunction_fin_zero (t b : Fin 0 → ℝ) :
    extendedAiryGapFunction t b = 1 := by
  unfold extendedAiryGapFunction gramFredholmDet
  rw [tsum_eq_single 0,fredholmTerm_zero]
  intro n hn
  have : IsEmpty (Fin n → Fin 0 × ℝ) := ⟨fun f ↦ Fin.elim0 (f ⟨0,Nat.pos_of_ne_zero hn⟩).1⟩
  simp [fredholmTerm, integral_of_isEmpty]

/-- Sending the common threshold to infinity gives mass one. -/
theorem tendsto_extendedAiryGapFunction_const_atTop {k : ℕ} (t : Fin k → ℝ) :
    Tendsto (fun R : ℝ ↦ extendedAiryGapFunction t (fun _ ↦ R)) atTop (𝓝 1) := by
  let e : Fin 0 ↪ Fin k := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  have h := tendsto_extendedAiryGapFunction_raiseOmitted t (fun _ ↦ 0) e
  simp only [extendedAiryGapFunction_fin_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  congr 1
  funext i
  simp [airyRaiseOmittedThresholds, max_eq_right hR]

/-- The limiting Hermite CDF remains monotone in every threshold. -/
theorem monotone_extendedAiryGapFunction_of_strictMono {k : ℕ} {t : Fin (k+1) → ℝ}
    (ht : StrictMono t) : Monotone (extendedAiryGapFunction t) := by
  intro a b hab
  let (n : ℕ) := isProbabilityMeasure_hermiteSoftEdgeMaximaLaw n t ht
  exact le_of_tendsto_of_tendsto' (tendsto_hermiteSoftEdgeMaximaLaw_real_Iic t ht a)
    (tendsto_hermiteSoftEdgeMaximaLaw_real_Iic t ht b)
    (fun n ↦ measureReal_mono (Iic_subset_Iic.mpr hab))

/-- A joint upper orthant gap has at most its one-label Tracy–Widom probability. -/
theorem extendedAiryGapFunction_le_oneLabel {k : ℕ} {t : Fin (k+1) → ℝ}
    (ht : StrictMono t) (b : Fin (k+1) → ℝ) (i : Fin (k+1)) :
    extendedAiryGapFunction t b ≤ airyFredholmFunction (b i) := by
  classical
  let e : Fin 1 ↪ Fin (k+1) := ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have h := tendsto_extendedAiryGapFunction_raiseOmitted t b e
  change Tendsto _ _ (𝓝 (extendedAiryGapFunction (fun _ : Fin 1 ↦ t i) (fun _ ↦ b i))) at h
  rw [extendedAiryGapFunction_one_eq_cdf,cdf_gueTracyWidomMeasure] at h
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds h fun R ↦
    monotone_extendedAiryGapFunction_of_strictMono ht (fun j ↦ by
      unfold airyRaiseOmittedThresholds
      split_ifs
      · rfl
      · exact le_max_left _ _)

end HalfSpaceKPZ.Polymer

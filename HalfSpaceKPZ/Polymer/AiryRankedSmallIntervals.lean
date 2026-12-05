module

public import HalfSpaceKPZ.Polymer.AiryRankedLowerTail

/-! # No particles in shrinking Airy observation intervals -/

noncomputable section
public section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem gramFredholmDet_zero_observation {X : Type*} [MeasurableSpace X] (K : X → X → ℝ) :
    gramFredholmDet (0 : Measure X) K = 1 := by
  unfold gramFredholmDet
  rw [tsum_eq_single 0]
  · exact fredholmTerm_zero _ _
  · intro n hn
    have hp : Measure.pi (fun _ : Fin n ↦ (0 : Measure X)) = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      rw [Measure.pi_univ]
      simp [hn]
    simp only [fredholmTerm,hp,integral_zero_measure,mul_zero]

/-- The full deletion weight on a shrinking half-open interval at a
single time has limiting Airy Fredholm determinant one. -/
theorem tendsto_extendedAiryCountFredholm_single_short_interval {k : ℕ} (t : Fin k → ℝ)
    (j : Fin k) (b : ℝ) :
    Tendsto (fun r : ℝ ↦ extendedAiryCountFredholm t (fun _ ↦ b)
      (fun p ↦ if p.1=j ∧ p.2 ≤ b+r then 1 else 0)) (𝓝[>] 0) (𝓝 1) := by
  let μ := extendedAiryGapRegion (fun _ : Fin k ↦ b)
  let K (p q : Fin k × ℝ) := extendedAiryKernel (t p.1) p.2 (t q.1) q.2
  let S : Set (Fin k × ℝ) := {p | b < p.2}
  let A (r : ℝ) : Set (Fin k × ℝ) := {p | p.1=j ∧ p.2 ≤ b+r}
  have mA (r : ℝ) : MeasurableSet (A r) :=
    (measurable_fst (measurableSet_singleton _)).inter (measurableSet_le measurable_snd measurable_const)
  have mS : MeasurableSet S := measurableSet_lt measurable_const measurable_snd
  let _ : SigmaFinite μ := by unfold μ extendedAiryGapRegion; infer_instance
  obtain ⟨g,hi,hg,hK⟩ := exists_extendedAiryKernel_rowEnvelope t (fun _ ↦ b)
  have h := tendsto_fredholmDet_restrict_of_eventually_mem_iff (l := 𝓝[>] (0:ℝ))
    μ K (measurable_extendedAiryKernel_at_labels t) hi hg (ae_restrict_mem mS)
    (fun x _ y hy ↦ hK x y hy) A mA ∅ MeasurableSet.empty
    (fun x hx ↦ by
      have hx' : b < x.2 := hx
      have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, r < x.2-b :=
        nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hx'))
      filter_upwards [hr] with r hr
      simp only [A,mem_ofPred_eq,mem_empty_iff_false,iff_false]
      exact fun h ↦ (not_le_of_gt (by linarith)) h.2)
  rw [Measure.restrict_empty,gramFredholmDet_zero_observation] at h
  refine h.congr fun r ↦ ?_
  unfold extendedAiryCountFredholm
  have hD : (fun p : Fin k × ℝ ↦ ENNReal.ofReal (if p.1=j ∧ p.2 ≤ b+r then 1 else 0)) =
      (A r).indicator 1 := by
    funext p
    by_cases hp : p.1=j ∧ p.2 ≤ b+r
    · rw [indicator_of_mem (show p ∈ A r from hp)]
      simp [hp]
    · rw [indicator_of_notMem (show p ∉ A r from hp)]
      simp [hp]
  rw [hD,withDensity_indicator_one (mA r)]

private theorem hermiteSoftEdgeCountWeight_shortInterval {k : ℕ} (n : ℕ) (j : Fin k)
    (b r : ℝ) (ω : ℕ → Fin (n+1) → ℝ) :
    hermiteSoftEdgeCountWeight n (fun _ ↦ b) (fun p ↦ if p.1=j ∧ p.2 ≤ b+r then 1 else 0) ω =
      if ∀ i, hermiteSoftEdgeConfiguration n ω j i ∉ Ioc b (b+r) then 1 else 0 := by
  unfold hermiteSoftEdgeCountWeight
  rw [Fintype.prod_prod_type,Finset.prod_eq_single j]
  · simp only [true_and]
    have h (i : Fin (n+1)) :
        (if b < hermiteSoftEdgeConfiguration n ω j i then
          1 - (if hermiteSoftEdgeConfiguration n ω j i ≤ b+r then 1 else 0) else (1:ℝ)) =
        if hermiteSoftEdgeConfiguration n ω j i ∉ Ioc b (b+r) then 1 else 0 := by
      by_cases h₁ : b < hermiteSoftEdgeConfiguration n ω j i <;>
        by_cases h₂ : hermiteSoftEdgeConfiguration n ω j i ≤ b+r <;> simp [h₁,h₂]
    simp_rw [h]
    simp only [Fintype.prod_ite_zero,prod_const_one]
  · intro j' _ hj'
    apply Finset.prod_eq_one
    intro p _
    simp [hj']
  · simp

/-- At each time and height there is a positive interval length for
which the edge ensemble has arbitrarily small probability of a particle
in the interval immediately above the height, uniformly for large ranks. -/
theorem eventually_hermiteSoftEdge_short_interval {k : ℕ} (t : Fin (k+1) → ℝ)
    (ht : StrictMono t) (hE : HermiteSoftEdgeConvergence t) (j : Fin (k+1)) (b : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, (noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)).real
      {ω | ∃ i, hermiteSoftEdgeConfiguration n ω j i ∈ Ioc b (b+r)} < ε := by
  have h := (tendsto_extendedAiryCountFredholm_single_short_interval t j b).eventually_const_lt
    (show 1-ε < 1 by linarith)
  obtain ⟨r,hr,hrF⟩ := (eventually_mem_nhdsWithin.and h).exists
  let d (p : Fin (k+1) × ℝ) := if p.1=j ∧ p.2 ≤ b+r then (1:ℝ) else 0
  have md : Measurable d := Measurable.ite ((measurable_fst (measurableSet_singleton _)).inter
    (measurableSet_le measurable_snd measurable_const)) measurable_const measurable_const
  have h₀ := tendsto_hermiteSoftEdgeCountWeight_of_generatingIdentity t (fun _ ↦ b) ht
    (hermiteMultitimeCountGeneratingIdentity_proved t ht) hE d md
    (fun p ↦ by unfold d; split <;> norm_num) (fun p ↦ by unfold d; split <;> norm_num)
  refine ⟨r,hr,(h₀.eventually_const_lt (show 1-ε < extendedAiryCountFredholm t (fun _ ↦ b) d from hrF)).mono ?_⟩
  intro n hn
  let μ := noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)
  let U : Set (ℕ → Fin (n+1) → ℝ) := {ω | ∃ i, hermiteSoftEdgeConfiguration n ω j i ∈ Ioc b (b+r)}
  have mU : MeasurableSet U := by
    have hU : U = ⋃ i : Fin (n+1), (fun ω ↦ hermiteSoftEdgeConfiguration n ω j i) ⁻¹' Ioc b (b+r) := by
      ext ω
      simp only [U,mem_ofPred_eq,mem_iUnion,Set.mem_preimage]
    rw [hU]
    apply MeasurableSet.iUnion
    intro i
    have mj : Measurable (fun ω : ℕ → Fin (n+1) → ℝ ↦ ω j.val) := measurable_pi_apply _
    exact ((((measurable_pi_apply i).comp mj).sub_const _).const_mul _) measurableSet_Ioc
  have hW (ω : ℕ → Fin (n+1) → ℝ) : hermiteSoftEdgeCountWeight n (fun _ ↦ b) d ω =
      Uᶜ.indicator (fun _ ↦ (1:ℝ)) ω := by
    rw [hermiteSoftEdgeCountWeight_shortInterval]
    simp only [Set.indicator,mem_compl_iff,U,mem_ofPred_eq,not_exists]
  simp_rw [hW] at hn
  rw [integral_indicator mU.compl,integral_const] at hn
  change 1-ε < (μ.restrict Uᶜ).real univ * 1 at hn
  rw [mul_one,Measure.real,Measure.restrict_apply_univ,← Measure.real,measureReal_compl mU,probReal_univ] at hn
  show μ.real U < ε
  linarith

end HalfSpaceKPZ.Polymer

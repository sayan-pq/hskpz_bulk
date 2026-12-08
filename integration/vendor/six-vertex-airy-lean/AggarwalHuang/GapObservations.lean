import AHPortCompat
import SixVertexJams.BrownianGibbs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Probability.ConditionalProbability

/-!
# Adjacent gaps and the conditioning step in Section 3.5

Equations (3.19)–(3.20) of Aggarwal–Huang condition the gap observables on
events whose probabilities tend to one. The resulting joint upper-tail
probabilities determine the law of the finite vector of adjacent gaps.
-/

namespace AggarwalHuang

open Filter MeasureTheory ProbabilityTheory Set
open SixVertexJams.LineEnsemble
open scoped ENNReal ProbabilityTheory Topology

/-- The gap between ranks `j` and `j+1`, with rank zero the top curve. -/
def adjacentGap (L : Ensemble) (j : ℕ) (t : ℝ) : ℝ :=
  L j t - L (j + 1) t

theorem continuous_adjacentGap (j : ℕ) (t : ℝ) :
    Continuous (fun L : Ensemble => adjacentGap L j t) := by
  exact ((continuous_eval_const t).comp (continuous_apply j)).sub
    ((continuous_eval_const t).comp (continuous_apply (j + 1)))

/-- The first `k` adjacent gaps at one time, with the chosen vertical normalization. -/
def gapObservation (scale t : ℝ) (k : ℕ) (L : Ensemble) : Fin k → ℝ :=
  fun j => scale * adjacentGap L j.val t

theorem continuous_gapObservation (scale t : ℝ) (k : ℕ) :
    Continuous (gapObservation scale t k) := by
  apply continuous_pi
  intro j
  exact continuous_const.mul (continuous_adjacentGap j.val t)

theorem measurable_gapObservation (scale t : ℝ) (k : ℕ) :
    Measurable (gapObservation scale t k) := by
  apply measurable_pi_lambda
  intro j
  exact measurable_const.mul ((measurable_eval j.val t).sub (measurable_eval (j.val + 1) t))

/-- The joint law of the normalized gaps. -/
noncomputable def gapObservationLaw (μ : Measure Ensemble) (scale t : ℝ) (k : ℕ) :
    Measure (Fin k → ℝ) :=
  μ.map (gapObservation scale t k)

/-- The event that each normalized gap reaches its specified threshold. -/
def gapTailEvent (scale t : ℝ) {k : ℕ} (r : Fin k → ℝ) : Set Ensemble :=
  gapObservation scale t k ⁻¹' Ici r

theorem measurableSet_gapTailEvent (scale t : ℝ) {k : ℕ} (r : Fin k → ℝ) :
    MeasurableSet (gapTailEvent scale t r) :=
  measurable_gapObservation scale t k measurableSet_Ici

theorem gapObservationLaw_apply_Ici (μ : Measure Ensemble) (scale t : ℝ)
    {k : ℕ} (r : Fin k → ℝ) :
    gapObservationLaw μ scale t k (Ici r) = μ (gapTailEvent scale t r) :=
  Measure.map_apply (measurable_gapObservation scale t k) measurableSet_Ici

/-- Conditioning on measurable events of probability tending to one
asymptotically preserves the probability of any fixed event. -/
theorem tendsto_cond_of_measure_tendsto_one {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {l : Filter ι} {A : ι → Set Ω}
    (hA : ∀ n, MeasurableSet (A n))
    (hProb : Tendsto (fun n => μ (A n)) l (𝓝 1)) (B : Set Ω) :
    Tendsto (fun n => μ[B | A n]) l (𝓝 (μ B)) := by
  have hCompl : Tendsto (fun n => μ ((A n)ᶜ)) l (𝓝 0) := by
    simpa only [Function.comp_def, tsub_self, prob_compl_eq_one_sub (hA _)] using
      ((ENNReal.continuous_sub_left ENNReal.one_ne_top).tendsto 1).comp hProb
  have hDiff : Tendsto (fun n => μ (B \ A n)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hCompl
      (fun _ => zero_le) (fun _ => measure_mono (diff_subset_compl _ _))
  have hInter : Tendsto (fun n => μ (A n ∩ B)) l (𝓝 (μ B)) := by
    have heq (n : ι) : μ B - μ (B \ A n) = μ (A n ∩ B) := by
      exact (ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) (by
        rw [inter_comm]
        exact measure_inter_add_diff B (hA n))).symm
    have h := ((ENNReal.continuous_sub_left (measure_ne_top μ B)).tendsto 0).comp hDiff
    change Tendsto (fun n => μ B - μ (B \ A n)) l (𝓝 (μ B - 0)) at h
    simpa only [tsub_zero, heq] using h
  have hInv : Tendsto (fun n => (μ (A n))⁻¹) l (𝓝 1) := by
    simpa only [inv_one] using tendsto_inv_iff.mpr hProb
  simpa only [one_mul, cond_apply (hA _)] using
    ENNReal.Tendsto.mul hInv (by simp) hInter (by simp)

private theorem generateFrom_upperOrthants (ι : Type*) [Fintype ι] :
    (inferInstance : MeasurableSpace (ι → ℝ)) =
      MeasurableSpace.generateFrom (range (Ici : (ι → ℝ) → Set (ι → ℝ))) := by
  classical
  let S := MeasurableSpace.generateFrom (range (Ici : (ι → ℝ) → Set (ι → ℝ)))
  apply le_antisymm
  · change MeasurableSpace.pi ≤ S
    have hm : @Measurable (ι → ℝ) (ι → ℝ) S MeasurableSpace.pi id := by
      apply measurable_pi_iff.mpr
      intro j
      change @Measurable (ι → ℝ) ℝ S (borel ℝ) (fun r => r j)
      rw [borel_eq_generateFrom_Ici]
      apply measurable_generateFrom
      rintro _ ⟨a, rfl⟩
      let v (n : ℕ) (i : ι) : ℝ := if i = j then a else -(n : ℝ)
      have hSet : (fun r : ι → ℝ => r j) ⁻¹' Ici a = ⋃ n : ℕ, Ici (v n) := by
        ext r
        change a ≤ r j ↔ r ∈ ⋃ n : ℕ, Ici (v n)
        constructor
        · intro hr
          let n := ∑ i, ⌈|r i|⌉₊
          refine mem_iUnion.mpr ⟨n, fun i => ?_⟩
          by_cases h : i = j
          · simpa [v, h] using hr
          · have hceil : ⌈|r i|⌉₊ ≤ n := Finset.single_le_sum
              (f := fun j => ⌈|r j|⌉₊) (fun _ _ => zero_le) (Finset.mem_univ i)
            have hn : |r i| ≤ (n : ℝ) :=
              (Nat.le_ceil _).trans (by exact_mod_cast hceil)
            simpa [v, h] using (neg_le_neg hn).trans (neg_abs_le (r i))
        · rintro hr
          obtain ⟨n, hn⟩ := mem_iUnion.mp hr
          simpa [v] using (hn : v n ≤ r) j
      rw [hSet]
      letI : MeasurableSpace (ι → ℝ) := S
      exact MeasurableSet.iUnion fun n =>
        MeasurableSpace.measurableSet_generateFrom ⟨v n, rfl⟩
    simpa only [MeasurableSpace.comap_id] using hm.comap_le
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨r, rfl⟩
    exact measurableSet_Ici

/-- A probability measure on a finite real vector is determined by the joint
probabilities of its closed upper orthants. -/
theorem eq_of_upperOrthants {ι : Type*} [Fintype ι]
    {μ ν : Measure (ι → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ r, μ (Ici r) = ν (Ici r)) :
    μ = ν := by
  refine ext_of_generate_finite (range (Ici : (ι → ℝ) → Set (ι → ℝ)))
    (generateFrom_upperOrthants ι) ?_ ?_ (by simp)
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact ⟨a ⊔ b, Ici_inter_Ici.symm⟩
  · rintro _ ⟨r, rfl⟩
    exact h r

/-- If the conditional gap tails converge on the events in (3.19), then the
unconditional gap vector has the limiting law in (3.20). -/
theorem gapObservationLaw_eq_of_conditional_tails {μ : Measure Ensemble}
    [IsProbabilityMeasure μ] {scale t : ℝ} {k : ℕ}
    {ν : Measure (Fin k → ℝ)} [IsProbabilityMeasure ν]
    {A : ℕ → Set Ensemble} (hA : ∀ n, MeasurableSet (A n))
    (hProb : Tendsto (fun n => μ (A n)) atTop (𝓝 1))
    (hTails : ∀ r : Fin k → ℝ,
      Tendsto (fun n => μ[gapTailEvent scale t r | A n]) atTop (𝓝 (ν (Ici r)))) :
    gapObservationLaw μ scale t k = ν := by
  letI : IsProbabilityMeasure (gapObservationLaw μ scale t k) :=
    Measure.isProbabilityMeasure_map (measurable_gapObservation scale t k).aemeasurable
  apply eq_of_upperOrthants
  intro r
  rw [gapObservationLaw_apply_Ici]
  exact tendsto_nhds_unique
    (tendsto_cond_of_measure_tendsto_one hA hProb (gapTailEvent scale t r)) (hTails r)

/-- The first `k` gaps in a resampled block of `m+1` paths. -/
def blockGapObservation (scale : ℝ) (u : SixVertexJams.Brownian.UnitTime)
    {k m : ℕ} (hk : k ≤ m) (Z : Block m) : Fin k → ℝ :=
  fun j =>
    let i := Fin.castLE hk j
    scale * (Z i.castSucc u - Z i.succ u)

theorem measurable_blockGapObservation (scale : ℝ) (u : SixVertexJams.Brownian.UnitTime)
    {k m : ℕ} (hk : k ≤ m) :
    Measurable (blockGapObservation scale u hk) := by
  apply measurable_pi_lambda
  intro j
  exact measurable_const.mul
    ((continuous_eval_const u).measurable.comp
      (measurable_pi_apply (Fin.castLE hk j).castSucc) |>.sub
        ((continuous_eval_const u).measurable.comp
          (measurable_pi_apply (Fin.castLE hk j).succ)))

theorem blockGapObservation_extract_top (a b scale : ℝ) (u : SixVertexJams.Brownian.UnitTime)
    {k m : ℕ} (hk : k ≤ m) (L : Ensemble) :
    blockGapObservation scale u hk (extractBlock a b 0 m L) =
      gapObservation scale (physicalTime a b u) k L := by
  ext j
  simp [blockGapObservation, extractBlock, gapObservation, adjacentGap]

/-- Equation (3.19) as a conditional probability identity. The integral
samples an exterior conditioned on `A`, then resamples the top block using
its avoiding Brownian bridge law. -/
theorem cond_gapTailEvent_eq_resampling_integral {μ : Measure Ensemble} {diffusion a b : ℝ}
    (hGibbs : HasBrownianGibbs diffusion μ) (hab : a < b) {k m : ℕ} (hk : k ≤ m)
    (scale : ℝ) (u : SixVertexJams.Brownian.UnitTime) (r : Fin k → ℝ)
    {A : Set Ensemble} (hA : MeasurableSet[exteriorSigma 0 m a b] A) :
    μ[gapTailEvent scale (physicalTime a b u) r | A] =
      (μ A)⁻¹ * ∫⁻ L in A, avoidanceBlockMeasure diffusion a b 0 m L
        (blockGapObservation scale u hk ⁻¹' Ici r) ∂μ := by
  have hMeas : MeasurableSet (blockGapObservation scale u hk ⁻¹' Ici r) :=
    measurable_blockGapObservation scale u hk measurableSet_Ici
  have hSet : gapTailEvent scale (physicalTime a b u) r =
      extractBlock a b 0 m ⁻¹' (blockGapObservation scale u hk ⁻¹' Ici r) := by
    ext L
    change gapObservation scale (physicalTime a b u) k L ∈ Ici r ↔
      blockGapObservation scale u hk (extractBlock a b 0 m L) ∈ Ici r
    rw [blockGapObservation_extract_top]
  have hA' : MeasurableSet A := exteriorSigma_le 0 m a b A hA
  rw [cond_apply hA', hSet]
  rw [((hGibbs.2.2 a b 0 m hab).2 _ hMeas).2 A hA]

/-- The implication of (3.19)–(3.20) for a fixed physical time. Once the
resampling integrals converge to the upper tails of the target gap law,
the original ensemble has that law for its first `k` gaps, scaled by `√2`. -/
theorem gapObservationLaw_eq_of_resampled_tails {μ : Measure Ensemble}
    [IsProbabilityMeasure μ] (hGibbs : HasBrownianGibbs 1 μ)
    {t : ℝ} {k : ℕ} {ν : Measure (Fin k → ℝ)} [IsProbabilityMeasure ν]
    {a b : ℕ → ℝ} {m : ℕ → ℕ} {u : ℕ → SixVertexJams.Brownian.UnitTime}
    (hab : ∀ n, a n < b n) (hk : ∀ n, k ≤ m n)
    (ht : ∀ n, physicalTime (a n) (b n) (u n) = t)
    {A : ℕ → Set Ensemble}
    (hA : ∀ n, MeasurableSet[exteriorSigma 0 (m n) (a n) (b n)] (A n))
    (hProb : Tendsto (fun n => μ (A n)) atTop (𝓝 1))
    (hLimit : ∀ r : Fin k → ℝ,
      Tendsto (fun n => (μ (A n))⁻¹ * ∫⁻ L in A n,
        avoidanceBlockMeasure 1 (a n) (b n) 0 (m n) L
          (blockGapObservation (Real.sqrt 2) (u n) (hk n) ⁻¹' Ici r) ∂μ)
        atTop (𝓝 (ν (Ici r)))) :
    gapObservationLaw μ (Real.sqrt 2) t k = ν := by
  apply gapObservationLaw_eq_of_conditional_tails
    (fun n => exteriorSigma_le 0 (m n) (a n) (b n) (A n) (hA n)) hProb
  intro r
  refine (hLimit r).congr fun n => ?_
  rw [← cond_gapTailEvent_eq_resampling_integral hGibbs (hab n) (hk n)
    (Real.sqrt 2) (u n) r (hA n), ht n]

end AggarwalHuang

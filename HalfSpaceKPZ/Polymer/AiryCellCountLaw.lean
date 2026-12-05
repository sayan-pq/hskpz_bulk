module

public import HalfSpaceKPZ.Polymer.HermiteSoftEdgeCountIdentity
public import HalfSpaceKPZ.Polymer.AiryCountTightness
public import HalfSpaceKPZ.Polymer.FiniteCountGeneratingLimit

/-! # Limiting Airy laws for finite partitions of labelled upper rays -/

noncomputable section
public section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- A cell count at the Hermite edge includes only particles on the
specified upper rays. Each upper ray can be split into measurable cells. -/
@[expose] def hermiteSoftEdgeCellCounts {k m : ℕ} (n : ℕ) (b : Fin k → ℝ)
    (label : Fin k × ℝ → Fin m) (ω : ℕ → Fin (n+1) → ℝ) (c : Fin m) : ℕ :=
  (univ.filter fun p : Fin k × Fin (n+1) ↦
    let x := hermiteSoftEdgeConfiguration n ω p.1 p.2
    b p.1 < x ∧ label (p.1,x)=c).card

theorem measurable_hermiteSoftEdgeCellCounts {k m : ℕ} (n : ℕ) (b : Fin k → ℝ)
    (label : Fin k × ℝ → Fin m) (mlabel : Measurable label) :
    Measurable (hermiteSoftEdgeCellCounts n b label) := by
  apply Measurable.of_eval
  intro c
  simp_rw [hermiteSoftEdgeCellCounts,card_eq_sum_ones,sum_filter]
  apply Finset.measurable_fun_sum
  intro p _
  have hp' : Measurable (fun ω : ℕ → Fin (n+1) → ℝ ↦ ω p.1.val) := measurable_pi_apply _
  have hp : Measurable (fun ω : ℕ → Fin (n+1) → ℝ ↦ hermiteSoftEdgeConfiguration n ω p.1 p.2) :=
    (((measurable_pi_apply p.2).comp hp').sub_const _).const_mul _
  have hl : Measurable (fun ω : ℕ → Fin (n+1) → ℝ ↦
      label (p.1,hermiteSoftEdgeConfiguration n ω p.1 p.2)) :=
    mlabel.comp (measurable_const.prodMk hp)
  exact Measurable.ite ((measurableSet_lt measurable_const hp).inter
    (hl (measurableSet_singleton c))) measurable_const measurable_const

/-- The finite Hermite law pushed forward to the counts of a prescribed
finite partition of the labelled upper rays. -/
@[expose] def hermiteSoftEdgeCellCountLaw {k m : ℕ} (n : ℕ) (t b : Fin (k+1) → ℝ) (ht : StrictMono t)
    (label : Fin (k+1) × ℝ → Fin m) (mlabel : Measurable label) : ProbabilityMeasure (Fin m → ℕ) :=
  ⟨(noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)).map
      (hermiteSoftEdgeCellCounts n b label),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_hermiteSoftEdgeCellCounts n b label mlabel).aemeasurable).mpr inferInstance⟩

private theorem integrand_hermiteSoftEdgeCellCountLaw {k m : ℕ} (n : ℕ) (b : Fin k → ℝ)
    (label : Fin k × ℝ → Fin m) (z : Fin m → ℝ) (ω : ℕ → Fin (n+1) → ℝ) :
    (∏ c, (z c)^(hermiteSoftEdgeCellCounts n b label ω c)) =
      hermiteSoftEdgeCountWeight n b (fun p ↦ 1-z (label p)) ω := by
  let x (p : Fin k × Fin (n+1)) := hermiteSoftEdgeConfiguration n ω p.1 p.2
  let A := univ.filter fun p : Fin k × Fin (n+1) ↦ b p.1 < x p
  let L (p : Fin k × Fin (n+1)) := label (p.1,x p)
  have hA (c : Fin m) : A.filter (fun p ↦ L p=c) =
      univ.filter (fun p : Fin k × Fin (n+1) ↦ b p.1 < x p ∧ L p=c) := by
    rw [Finset.filter_filter]
  calc
    _ = ∏ c, ∏ p ∈ A.filter (fun p ↦ L p=c), z c := by
          simp only [hermiteSoftEdgeCellCounts,hA,prod_const,x,L]
    _ = ∏ p ∈ A, z (L p) := Finset.prod_fiberwise' A L z
    _ = _ := by
          unfold A hermiteSoftEdgeCountWeight
          simp only [prod_filter,sub_sub_cancel,L,x]

private theorem generating_hermiteSoftEdgeCellCountLaw {k m : ℕ} (n : ℕ)
    (t b : Fin (k+1) → ℝ) (ht : StrictMono t)
    (label : Fin (k+1) × ℝ → Fin m) (mlabel : Measurable label) (z : Fin m → ℝ) :
    (∫ x, ∏ i, (z i)^(x i) ∂(hermiteSoftEdgeCellCountLaw n t b ht label mlabel : Measure (Fin m → ℕ))) =
      ∫ ω, hermiteSoftEdgeCountWeight n b (fun p ↦ 1-z (label p)) ω
        ∂noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht) := by
  change (∫ x, ∏ i, (z i)^(x i) ∂(noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)).map
    (hermiteSoftEdgeCellCounts n b label)) = _
  rw [integral_map (measurable_hermiteSoftEdgeCellCounts n b label mlabel).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall (integrand_hermiteSoftEdgeCellCountLaw n b label z))

/-- For any finite measurable partition of finitely many labelled
upper rays, the finite Hermite count laws converge to a probability
law with the exact Airy Fredholm generating function, conditional on
the analytic Hermite soft-edge kernel convergence. -/
theorem exists_tendsto_airyCellCountLaw_of_hermite {k m : ℕ} (t b : Fin (k+1) → ℝ) (ht : StrictMono t)
    (hE : HermiteSoftEdgeConvergence t) (label : Fin (k+1) × ℝ → Fin m) (mlabel : Measurable label) :
    ∃ P : ProbabilityMeasure (Fin m → ℕ),
      Tendsto (fun n ↦ hermiteSoftEdgeCellCountLaw n t b ht label mlabel) atTop (𝓝 P) ∧
      ∀ z : Fin m → ℝ, (∀ c, z c ∈ Ioo (0:ℝ) 1) →
        (∫ x, ∏ i, (z i)^(x i) ∂(P : Measure (Fin m → ℕ))) =
          extendedAiryCountFredholm t b (fun p ↦ 1-z (label p)) := by
  let μ n := hermiteSoftEdgeCellCountLaw n t b ht label mlabel
  let G (z : Fin m → ℝ) := extendedAiryCountFredholm t b (fun p ↦ 1-z (label p))
  have hG (z : Fin m → ℝ) (hz : ∀ c, z c ∈ Ioo (0:ℝ) 1) :
      Tendsto (fun n ↦ ∫ x, ∏ i, (z i)^(x i) ∂(μ n : Measure (Fin m → ℕ))) atTop (𝓝 (G z)) := by
    have md : Measurable (fun p ↦ 1-z (label p)) :=
      measurable_const.sub ((measurable_of_countable z).comp mlabel)
    have h := tendsto_hermiteSoftEdgeCountWeight_of_generatingIdentity t b ht
      (hermiteMultitimeCountGeneratingIdentity_proved t ht) hE _
      md (fun p ↦ sub_nonneg.mpr (hz (label p)).2.le) (fun p ↦ sub_le_self _ (hz (label p)).1.le)
    exact h.congr fun n ↦ (generating_hermiteSoftEdgeCellCountLaw n t b ht label mlabel z).symm
  apply exists_tendsto_probabilityMeasure_of_jointCountGenerating μ G hG
  intro ε hε
  apply eventually_real_measure_countSum_ge_le_of_generating
    (fun n ↦ (μ n : Measure (Fin m → ℕ))) (fun _ ↦ inferInstance)
    (fun z ↦ extendedAiryCountFredholm t b (fun _ ↦ 1-z)) _ (tendsto_extendedAiryCountFredholm_retention_one t b) hε
  intro v hv
  simpa only [countSumGenerating_eq_joint_diagonal,G] using hG (fun _ ↦ v) (fun _ ↦ hv)

/-- The cell-count limit generating function also holds at retention
probabilities zero and one, including exact omission of cells. -/
theorem integral_airyCellCountLaw_eq_fredholm_of_tendsto {k m : ℕ} (t b : Fin (k+1) → ℝ)
    (ht : StrictMono t) (hE : HermiteSoftEdgeConvergence t)
    (label : Fin (k+1) × ℝ → Fin m) (mlabel : Measurable label)
    (Q : ProbabilityMeasure (Fin m → ℕ))
    (hQ : Tendsto (fun n ↦ hermiteSoftEdgeCellCountLaw n t b ht label mlabel) atTop (𝓝 Q))
    (z : Fin m → ℝ) (hz : ∀ c, z c ∈ Icc (0:ℝ) 1) :
    (∫ x, ∏ c, (z c)^(x c) ∂(Q : Measure (Fin m → ℕ))) =
      extendedAiryCountFredholm t b (fun p ↦ 1-z (label p)) := by
  let f (x : Fin m → ℕ) := ∏ c, (z c)^(x c)
  have hf (x : Fin m → ℕ) : f x ∈ Icc (0:ℝ) 1 :=
    ⟨prod_nonneg (fun c _ ↦ pow_nonneg (hz c).1 _),
      prod_le_one₀ (fun c _ ↦ pow_nonneg (hz c).1 _) (fun c _ ↦ pow_le_one₀ (hz c).1 (hz c).2)⟩
  let F : BoundedContinuousFunction (Fin m → ℕ) ℝ := BoundedContinuousFunction.mkOfBound
    ⟨f,continuous_of_discreteTopology⟩ 1 fun x y ↦ by
      change dist (f x) (f y) ≤ 1
      rw [Real.dist_eq]
      exact abs_le.mpr ⟨by linarith [(hf x).1,(hf y).2],by linarith [(hf x).2,(hf y).1]⟩
  have h₀ := ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).continuousAt
    (x := Q)).tendsto.comp hQ
  have md : Measurable (fun p ↦ 1-z (label p)) :=
    measurable_const.sub ((measurable_of_countable z).comp mlabel)
  have h₁ := tendsto_hermiteSoftEdgeCountWeight_of_generatingIdentity t b ht
    (hermiteMultitimeCountGeneratingIdentity_proved t ht) hE _ md
    (fun p ↦ sub_nonneg.mpr (hz (label p)).2) (fun p ↦ sub_le_self _ (hz (label p)).1)
  exact tendsto_nhds_unique h₀ (h₁.congr fun n ↦ (generating_hermiteSoftEdgeCellCountLaw n t b ht label mlabel z).symm)

end HalfSpaceKPZ.Polymer

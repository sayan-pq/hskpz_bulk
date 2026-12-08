import SixVertexJams.OrthantConvergence

/-!
# Tightness from convergence of the joint lower-orthant probabilities
-/

namespace SixVertexJams

open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators

noncomputable section

set_option maxHeartbeats 1500000 in
theorem isTightMeasureSet_of_eventual_isCompact {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μs : ℕ → ProbabilityMeasure X)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ᶠ n in atTop, (μs n : Measure X) Kᶜ ≤ ε) :
    IsTightMeasureSet (range fun n => (μs n : Measure X)) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  obtain ⟨K,hK,hTail⟩ := h ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp hTail
  have hFirst (i : Fin N) : ∃ C : Set X, IsCompact C ∧ (μs i.val : Measure X) Cᶜ ≤ ε := by
    have hS : IsTightMeasureSet {(μs i.val : Measure X)} := isTightMeasureSet_singleton
    obtain ⟨C,hC,h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hS ε hε
    exact ⟨C,hC,h _ (mem_singleton _)⟩
  choose C hC hCF using hFirst
  refine ⟨K ∪ ⋃ i : Fin N, C i,hK.union (isCompact_iUnion hC),?_⟩
  rintro _ ⟨n,rfl⟩
  by_cases hn : N ≤ n
  · exact (measure_mono (compl_subset_compl.mpr subset_union_left)).trans (hN n hn)
  · let i : Fin N := ⟨n, lt_of_not_ge hn⟩
    exact (measure_mono (compl_subset_compl.mpr
      ((subset_iUnion C i).trans subset_union_right))).trans (hCF i)

theorem isTightMeasureSet_of_lower_orthants {ι : Type*} [Fintype ι]
    {μs : ℕ → ProbabilityMeasure (ι → ℝ)} {ν : ProbabilityMeasure (ι → ℝ)}
    (hCDF : ∀ x, Tendsto (fun n => (μs n : Measure (ι → ℝ)) (Iic x)) atTop
      (𝓝 ((ν : Measure (ι → ℝ)) (Iic x)))) :
    IsTightMeasureSet (range fun n => (μs n : Measure (ι → ℝ))) := by
  classical
  apply isTightMeasureSet_of_eventual_isCompact
  intro ε hε
  by_cases hBig : 1 ≤ ε
  · refine ⟨∅, isCompact_empty, Eventually.of_forall fun n => ?_⟩
    simpa only [compl_empty, measure_univ] using hBig
  let δ := ε / (Fintype.card ι + 1)
  have hδ : 0 < δ := ENNReal.div_pos hε.ne' (by simp)
  let upper (j : ℕ) : ι → ℝ := fun _ => j
  have hUpper : Tendsto (fun j => (ν : Measure (ι → ℝ)) (Iic (upper j))ᶜ) atTop (𝓝 0) := by
    have hAnti : Antitone (fun j => (Iic (upper j))ᶜ) := fun i j hij =>
      compl_subset_compl.mpr (Iic_subset_Iic.mpr fun _ => by
        dsimp only [upper]; exact_mod_cast hij)
    have hEmpty : (⋂ j, (Iic (upper j))ᶜ) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hNat (i : ι) : ∀ᶠ j : ℕ in atTop, x i ≤ j :=
        tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (x i))
      obtain ⟨j,hj⟩ := (eventually_all.mpr hNat).exists
      exact (mem_iInter.mp hx j) hj
    have h := tendsto_measure_iInter_atTop (μ := (ν : Measure (ι → ℝ)))
      (fun j => measurableSet_Iic.compl.nullMeasurableSet) hAnti ⟨0, measure_ne_top _ _⟩
    simpa only [Function.comp_def, hEmpty, measure_empty] using h
  obtain ⟨B,hB⟩ := (hUpper.eventually_lt_const hδ).exists
  have hB' : ∀ᶠ n in atTop, (μs n : Measure (ι → ℝ)) (Iic (upper B))ᶜ ≤ δ := by
    have he (μ : ProbabilityMeasure (ι → ℝ)) :
        (μ : Measure (ι → ℝ)) (Iic (upper B))ᶜ = 1 - (μ : Measure (ι → ℝ)) (Iic (upper B)) :=
      prob_compl_eq_one_sub measurableSet_Iic
    have h := (ENNReal.continuous_sub_left ENNReal.one_ne_top).continuousAt.tendsto.comp (hCDF (upper B))
    change Tendsto (fun n => 1 - (μs n : Measure (ι → ℝ)) (Iic (upper B))) atTop
      (𝓝 (1 - (ν : Measure (ι → ℝ)) (Iic (upper B)))) at h
    simp_rw [← he] at h
    exact (h.eventually_lt_const hB).mono (fun _ hn => hn.le)
  let low (i : ι) (j : ℕ) : ι → ℝ := fun k => if k = i then -(j : ℝ) else B
  have hLow (i : ι) : Tendsto (fun j => (ν : Measure (ι → ℝ)) (Iic (low i j))) atTop (𝓝 0) := by
    have hAnti : Antitone (fun j => Iic (low i j)) := fun j k hjk =>
      Iic_subset_Iic.mpr fun l => by
        by_cases hl : l = i
        · simpa only [low, if_pos hl, neg_le_neg_iff] using (show (j : ℝ) ≤ k by exact_mod_cast hjk)
        · simp only [low, if_neg hl, le_refl]
    have hEmpty : (⋂ j, Iic (low i j)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨j,hj⟩ := exists_nat_gt (-x i)
      have hi : x i ≤ -(j : ℝ) := by simpa only [low, if_pos rfl] using (mem_iInter.mp hx j) i
      linarith only [hj,hi]
    have h := tendsto_measure_iInter_atTop (μ := (ν : Measure (ι → ℝ)))
      (fun j => measurableSet_Iic.nullMeasurableSet) hAnti ⟨0, measure_ne_top _ _⟩
    simpa only [Function.comp_def, hEmpty, measure_empty] using h
  obtain ⟨J,hJ⟩ := (eventually_all.mpr (fun i => (hLow i).eventually_lt_const hδ)).exists
  let K : Set (ι → ℝ) := Icc (fun _ => -(J : ℝ)) (upper B)
  refine ⟨K, isCompact_Icc, ?_⟩
  have hSmall : ∀ᶠ n in atTop, ∀ i, (μs n : Measure (ι → ℝ)) (Iic (low i J)) ≤ δ :=
    eventually_all.mpr fun i => ((hCDF (low i J)).eventually_lt_const (hJ i)).mono (fun _ h => h.le)
  filter_upwards [hB',hSmall] with n hnB hnJ
  have hK : Kᶜ ⊆ (Iic (upper B))ᶜ ∪ ⋃ i, Iic (low i J) := by
    intro x hx
    by_cases h : x ≤ upper B
    · right
      have hNot : ¬ (fun _ => -(J : ℝ)) ≤ x := fun hl => hx ⟨hl,h⟩
      obtain ⟨i,hi⟩ := not_forall.mp hNot
      refine mem_iUnion.mpr ⟨i, fun k => ?_⟩
      by_cases hk : k = i
      · subst k
        simpa only [low, if_pos rfl] using (lt_of_not_ge hi).le
      · simpa only [low, if_neg hk] using h k
    · exact Or.inl h
  calc
    _ ≤ (μs n : Measure (ι → ℝ)) ((Iic (upper B))ᶜ ∪ ⋃ i, Iic (low i J)) := measure_mono hK
    _ ≤ _ := measure_union_le _ _
    _ ≤ δ + ∑ i : ι, δ := add_le_add hnB
      ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => hnJ i))
    _ = ε := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_comm δ]
      calc
        _ = ((Fintype.card ι : ℝ≥0∞)+1) * δ := by rw [add_mul, one_mul]
        _ = ε := by
          dsimp only [δ]
          rw [mul_comm, ENNReal.div_mul_cancel (by simp) (by simp)]

theorem tendsto_probabilityMeasure_of_jointCDF {ι : Type*} [Fintype ι]
    {μs : ℕ → ProbabilityMeasure (ι → ℝ)} {ν : ProbabilityMeasure (ι → ℝ)}
    (hCDF : ∀ x, Tendsto (fun n => ((μs n : Measure (ι → ℝ)) (Iic x)).toReal) atTop
      (𝓝 (((ν : Measure (ι → ℝ)) (Iic x)).toReal))) :
    Tendsto μs atTop (𝓝 ν) := by
  have h' x : Tendsto (fun n => (μs n : Measure (ι → ℝ)) (Iic x)) atTop
      (𝓝 ((ν : Measure (ι → ℝ)) (Iic x))) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hCDF x)
    change Tendsto (fun n => ENNReal.ofReal (((μs n : Measure (ι → ℝ)) (Iic x)).toReal))
      atTop (𝓝 (ENNReal.ofReal (((ν : Measure (ι → ℝ)) (Iic x)).toReal))) at h
    simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using h
  exact tendsto_probabilityMeasure_of_lower_orthants (isTightMeasureSet_of_lower_orthants h') h'

end

end SixVertexJams

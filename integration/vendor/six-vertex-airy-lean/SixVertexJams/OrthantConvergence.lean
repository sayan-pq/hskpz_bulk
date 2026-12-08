import SixVertexJams.TightProbabilityLaws
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Weak convergence of finite-dimensional laws from their lower orthants
-/

namespace SixVertexJams

open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators

noncomputable section

private theorem generateFrom_lower_orthants (ι : Type*) [Fintype ι] :
    (inferInstance : MeasurableSpace (ι → ℝ)) =
      MeasurableSpace.generateFrom (Set.range (Set.Iic : (ι → ℝ) → Set (ι → ℝ))) := by
  classical
  let B := MeasurableSpace.generateFrom (Set.range (Set.Iic : (ι → ℝ) → Set (ι → ℝ)))
  apply le_antisymm
  · change MeasurableSpace.pi ≤ B
    have h : @Measurable (ι → ℝ) (ι → ℝ) B MeasurableSpace.pi id := by
      apply measurable_pi_iff.mpr
      intro i
      change @Measurable (ι → ℝ) ℝ B (borel ℝ) (fun x => x i)
      rw [borel_eq_generateFrom_Iic]
      apply measurable_generateFrom
      rintro _ ⟨a, rfl⟩
      let v (n : ℕ) (j : ι) := if j = i then a else (n : ℝ)
      have he : (fun x : ι → ℝ => x i) ⁻¹' Iic a =
          ⋃ n : ℕ, Iic (v n) := by
        ext x
        change x i ≤ a ↔ x ∈ ⋃ n : ℕ, Iic (v n)
        constructor
        · intro hx
          let n := ∑ j, ⌈|x j|⌉₊
          have hN (j : ι) : x j ≤ (n : ℝ) := by
            have hn : ⌈|x j|⌉₊ ≤ n := Finset.single_le_sum (f := fun l => ⌈|x l|⌉₊)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            exact (le_abs_self (x j)).trans ((Nat.le_ceil _).trans (by exact_mod_cast hn))
          refine mem_iUnion.mpr ⟨n, fun j => ?_⟩
          by_cases hji : j = i
          · simpa [v, hji] using hx
          · simpa [v, hji] using hN j
        · intro hx
          obtain ⟨n, hn⟩ := mem_iUnion.mp hx
          simpa [v] using (hn : x ≤ v n) i
      rw [he]
      letI : MeasurableSpace (ι → ℝ) := B
      exact MeasurableSet.iUnion fun n => MeasurableSpace.measurableSet_generateFrom ⟨v n, rfl⟩
    simpa only [MeasurableSpace.comap_id] using h.comap_le
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨x, rfl⟩
    exact measurableSet_Iic

theorem probabilityMeasure_eq_of_lower_orthants {ι : Type*} [Fintype ι]
    {μ ν : ProbabilityMeasure (ι → ℝ)}
    (h : ∀ x, (μ : Measure (ι → ℝ)) (Iic x) = (ν : Measure (ι → ℝ)) (Iic x)) :
    μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite (range (Iic : (ι → ℝ) → Set (ι → ℝ)))
    (generateFrom_lower_orthants ι) ?_ ?_ (by simp)
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    refine ⟨a ⊓ b, ?_⟩
    ext x
    change x ≤ a ⊓ b ↔ (x ≤ a ∧ x ≤ b)
    exact le_inf_iff
  · rintro _ ⟨x, rfl⟩
    exact h x

private theorem probabilityMeasure_eq_of_weak_lower_orthants {ι : Type*} [Fintype ι]
    {μs : ℕ → ProbabilityMeasure (ι → ℝ)} {ν₀ ν : ProbabilityMeasure (ι → ℝ)}
    (hWeak : Tendsto μs atTop (𝓝 ν₀))
    (hCDF : ∀ x, Tendsto (fun n => (μs n : Measure (ι → ℝ)) (Iic x)) atTop
      (𝓝 ((ν : Measure (ι → ℝ)) (Iic x)))) :
    ν₀ = ν := by
  apply probabilityMeasure_eq_of_lower_orthants
  intro x
  refine le_antisymm ?_ ?_
  · let y (n : ℕ) (i : ι) := x i + 1 / (n + 1 : ℝ)
    have hLe (n : ℕ) : (ν₀ : Measure (ι → ℝ)) (Iic x) ≤ (ν : Measure (ι → ℝ)) (Iic (y n)) := by
      let U := ⋂ i, {z : ι → ℝ | z i < y n i}
      have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
        isOpen_lt (continuous_apply i) continuous_const
      have h₁ : Iic x ⊆ U := by
        intro z hz
        refine mem_iInter.mpr fun i => ?_
        change z i < x i + 1 / (n + 1 : ℝ)
        exact (hz i).trans_lt (lt_add_of_pos_right _ (by positivity))
      have h₂ : U ⊆ Iic (y n) := fun z hz i => (mem_iInter.mp hz i).le
      calc
        _ ≤ (ν₀ : Measure (ι → ℝ)) U := measure_mono h₁
        _ ≤ atTop.liminf (fun j => (μs j : Measure (ι → ℝ)) U) :=
          ProbabilityMeasure.le_liminf_measure_open_of_tendsto hWeak hU
        _ ≤ atTop.liminf (fun j => (μs j : Measure (ι → ℝ)) (Iic (y n))) :=
          liminf_le_liminf (Eventually.of_forall fun _ => measure_mono h₂)
        _ = _ := (hCDF (y n)).liminf_eq
    have hAnti : Antitone (fun n => Iic (y n)) := by
      intro i j hij
      apply Iic_subset_Iic.mpr
      intro k
      dsimp only [y]
      exact add_le_add_right (one_div_le_one_div_of_le (by positivity : (0:ℝ) < (i:ℝ) + 1)
        (by exact_mod_cast Nat.succ_le_succ hij)) _
    have hSet : (⋂ n, Iic (y n)) = Iic x := by
      ext z
      simp only [mem_iInter, mem_Iic]
      refine ⟨fun hz i => le_of_not_gt (fun h => ?_), fun hz n i => ?_⟩
      · obtain ⟨n, hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const
          (sub_pos.mpr h)).exists
        have hi : z i ≤ x i + 1 / (n + 1 : ℝ) := hz n i
        linarith only [hi, hn]
      · exact (hz i).trans (le_add_of_nonneg_right (by positivity))
    have hConv := tendsto_measure_iInter_atTop (μ := (ν : Measure (ι → ℝ)))
      (fun n => measurableSet_Iic.nullMeasurableSet) hAnti ⟨0, measure_ne_top _ _⟩
    rw [hSet] at hConv
    exact ge_of_tendsto' hConv hLe
  · have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hWeak (isClosed_Iic (a := x))
    rwa [(hCDF x).limsup_eq] at h

/-- Tightness and the joint orthant CDF limit imply joint weak convergence. -/
theorem tendsto_probabilityMeasure_of_lower_orthants {ι : Type*} [Fintype ι]
    {μs : ℕ → ProbabilityMeasure (ι → ℝ)} {ν : ProbabilityMeasure (ι → ℝ)}
    (hT : IsTightMeasureSet (range fun n => (μs n : Measure (ι → ℝ))))
    (hCDF : ∀ x, Tendsto (fun n => (μs n : Measure (ι → ℝ)) (Iic x)) atTop
      (𝓝 ((ν : Measure (ι → ℝ)) (Iic x)))) :
    Tendsto μs atTop (𝓝 ν) := by
  apply tendsto_of_subseq_tendsto
  intro f hf
  have hTf : IsTightMeasureSet (range fun n => (μs (f n) : Measure (ι → ℝ))) :=
    hT.subset (by rintro _ ⟨n, rfl⟩; exact mem_range_self (f n))
  obtain ⟨ν₀, g, hg, hWeak⟩ := exists_weakSubsequence_of_tight (μs ∘ f) hTf
  have hN := hf.comp hg.tendsto_atTop
  have hEq : ν₀ = ν :=
    probabilityMeasure_eq_of_weak_lower_orthants hWeak (fun x => (hCDF x).comp hN)
  exact ⟨g, hEq ▸ hWeak⟩

end

end SixVertexJams

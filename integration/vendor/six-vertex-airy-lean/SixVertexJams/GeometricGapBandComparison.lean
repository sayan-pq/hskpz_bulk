import Mathlib.MeasureTheory.Measure.Real

/-! # Compare an integer particle gap with the top-particle distribution -/

namespace SixVertexJams.GeometricLPP

open Set MeasureTheory
open scoped ENNReal

noncomputable section

variable {Ω ι : Type*}

/-- The lower orthant cut by an integer threshold at each observed time. -/
def latticeTopCDFEvent (H : ι → Ω → ℤ) (level : ι → ℤ) : Set Ω :=
  {ω | ∀ i, H i ω ≤ level i}

/-- Exclude only the first `m+1` integer heights above each threshold. -/
def latticeGapBandEvent (P : ι → ℤ → Set Ω) (level : ι → ℤ) (m : ℕ) : Set Ω :=
  {ω | ∀ i (k : Fin (m+1)), ω ∉ P i (level i+1+(k.val : ℤ))}

/-- The singleton probabilities of finitely many particle ranks have a
summable total along any injective sequence of lattice heights. -/
theorem summable_latticeMarkProbability {J : Type*} [Fintype J] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : J → Ω → ℤ) (hX : ∀ j, Measurable (X j))
    (z : ℕ → ℤ) (hz : Function.Injective z) :
    Summable fun k : ℕ => μ.real {ω | ∃ j, X j ω = z k} := by
  classical
  let S (j : J) (k : ℕ) := {ω | X j ω = z k}
  have hS (j : J) : Summable (fun k => μ.real (S j k)) := by
    apply summable_measure_toReal (μ := μ)
    · intro k
      exact (hX j) (measurableSet_singleton _)
    · intro k k' hne
      change Disjoint (S j k) (S j k')
      rw [Set.disjoint_left]
      intro ω hk hk'
      exact hne (hz (hk.symm.trans hk'))
  refine Summable.of_nonneg_of_le (fun k => measureReal_nonneg) ?_
    (summable_sum (s := Finset.univ) (fun j _ => hS j))
  intro k
  have hEq : {ω | ∃ j, X j ω = z k} = ⋃ j, S j k := by ext ω; simp [S]
  rw [hEq]
  have h := measure_iUnion_le (μ := μ) (fun j => S j k)
  rw [tsum_fintype] at h
  have hF : (∑ j, μ (S j k)) ≠ ∞ := ENNReal.sum_ne_top.mpr (fun j _ => by finiteness)
  have hR := (ENNReal.toReal_le_toReal (measure_ne_top _ _) hF).mpr h
  rwa [ENNReal.toReal_sum (fun j _ => measure_ne_top _ _)] at hR

/-- Every threshold failure missed by the band is a mark above the band. -/
theorem latticeGapBandEvent_diff_subset_tail {P : ι → ℤ → Set Ω} {H : ι → Ω → ℤ}
    (hTop : ∀ i ω, ω ∈ P i (H i ω)) (level : ι → ℤ) (m : ℕ) :
    latticeGapBandEvent P level m \ latticeTopCDFEvent H level ⊆
      ⋃ i, ⋃ k : ℕ, P i (level i+1+((m+1+k : ℕ) : ℤ)) := by
  intro ω h
  have hGap : ∀ i (k : Fin (m+1)), ω ∉ P i (level i+1+(k.val:ℤ)) := h.1
  have hN : ¬ ∀ i, H i ω ≤ level i := h.2
  push_neg at hN
  obtain ⟨i,hi⟩ := hN
  let j := (H i ω-(level i+1)).toNat
  have hj : (j:ℤ) = H i ω-(level i+1) := Int.toNat_of_nonneg (by omega)
  have hjm : m+1 ≤ j := by
    by_contra! ht
    have he : H i ω = level i+1+((⟨j,ht⟩ : Fin (m+1)).val:ℤ) := by simpa using (show H i ω = level i+1+(j:ℤ) by omega)
    exact hGap i ⟨j,ht⟩ (he ▸ hTop i ω)
  let k := j-(m+1)
  have hk : m+1+k = j := Nat.add_sub_of_le hjm
  have he : level i+1+((m+1+k : ℕ):ℤ) = H i ω := by rw [hk]; omega
  exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨k, he.symm ▸ hTop i ω⟩⟩

/-- The probability error from finite height truncation is bounded by the
sum of the singleton probabilities above the retained band. -/
theorem latticeGapBandEvent_error_le [Fintype ι] [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {P : ι → ℤ → Set Ω} {H : ι → Ω → ℤ}
    (hTop : ∀ i ω, ω ∈ P i (H i ω))
    (hBound : ∀ i k ω, ω ∈ P i k → k ≤ H i ω)
    (level : ι → ℤ) (m : ℕ)
    (hCDF : MeasurableSet (latticeTopCDFEvent H level))
    (hSum : ∀ i, Summable (fun k : ℕ => μ.real (P i (level i+1+((m+1+k : ℕ):ℤ))))) :
    |μ.real (latticeGapBandEvent P level m) - μ.real (latticeTopCDFEvent H level)| ≤
      ∑ i, ∑' k : ℕ, μ.real (P i (level i+1+((m+1+k : ℕ):ℤ))) := by
  have hCDFsub : latticeTopCDFEvent H level ⊆ latticeGapBandEvent P level m := by
    intro ω hω i k hM
    have h := hBound i _ ω hM
    have h' : H i ω ≤ level i := hω i
    have hK : 0 ≤ (k.val : ℤ) := Int.natCast_nonneg _
    omega
  rw [abs_of_nonneg (sub_nonneg.mpr (measureReal_mono hCDFsub))]
  rw [← measureReal_diff hCDFsub hCDF (by finiteness)]
  let S (i : ι) (k : ℕ) := P i (level i+1+((m+1+k : ℕ):ℤ))
  have h := measure_mono (μ := μ) (latticeGapBandEvent_diff_subset_tail hTop level m)
  have hUnion : μ (⋃ i, ⋃ k, S i k) ≤ ∑ i, ENNReal.ofReal (∑' k, μ.real (S i k)) := by
    classical
    refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
    apply Finset.sum_le_sum
    intro i _
    change μ (⋃ k, S i k) ≤ ENNReal.ofReal (∑' k, μ.real (S i k))
    have hTerm (k : ℕ) : ENNReal.ofReal (μ.real (S i k)) = μ (S i k) :=
      ENNReal.ofReal_toReal (by finiteness)
    have hf : Summable (fun k => μ.real (S i k)) := hSum i
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k => measureReal_nonneg) hf]
    calc
      _ ≤ ∑' k, μ (S i k) := measure_iUnion_le _
      _ = _ := tsum_congr fun k => (hTerm k).symm
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => tsum_nonneg (fun k => measureReal_nonneg))] at hUnion
  have hProb := h.trans hUnion
  exact (ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top).mpr hProb |>.trans_eq
    (ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => tsum_nonneg fun k => measureReal_nonneg))

end

end SixVertexJams.GeometricLPP

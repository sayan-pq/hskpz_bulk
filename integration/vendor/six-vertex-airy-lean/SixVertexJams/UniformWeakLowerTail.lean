import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Uniform lower quantiles by weak subsequence compactness -/

namespace SixVertexJams

open Set Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

/-- Sequential weak precompactness along an admissible triangular array
gives uniform lower-tail tightness. This statement uses only weak
subsequences and is independent of the law identifying their limits. -/
theorem exists_eventually_uniform_lower_of_weak_subsequences {ι : Type*}
    (μ : ℕ → ι → ProbabilityMeasure ℝ) (D : ℕ → Set ι)
    (hSubseq : ∀ (n : ℕ → ℕ) (x : ℕ → ι), Tendsto n atTop atTop →
      (∀ j, x j ∈ D (n j)) →
        ∃ (φ : ℕ → ℕ) (ν : ProbabilityMeasure ℝ), Tendsto φ atTop atTop ∧
          Tendsto (fun i => μ (n (φ i)) (x (φ i))) atTop (𝓝 ν))
    {p : ℝ≥0∞} (hp : p < 1) :
    ∃ A ≥ 0, ∀ᶠ n in atTop, ∀ x ∈ D n, p ≤ (μ n x : Measure ℝ) (Ici (-A)) := by
  classical
  by_contra! hBad
  have h (j : ℕ) : ∃ n ≥ j, ∃ x ∈ D n, (μ n x : Measure ℝ) (Ici (-(j:ℝ))) < p := by
    have he := frequently_atTop.mp (not_eventually.mp (hBad (j:ℝ) (Nat.cast_nonneg j))) j
    obtain ⟨n, hn, hN⟩ := he
    push_neg at hN
    exact ⟨n, hn, hN⟩
  choose n hn x hx hLow using h
  have hT : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  obtain ⟨φ, ν, hφ, hConv⟩ := hSubseq n x hT hx
  let E (k : ℕ) := Ioi (-(k:ℝ))
  have hUnion : (⋃ k, E k) = (univ : Set ℝ) := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨k, hk⟩ := exists_nat_gt (-z)
    exact mem_iUnion.mpr ⟨k, by change -(k:ℝ) < z; linarith only [hk]⟩
  have hMono : Monotone E := fun a b h => Ioi_subset_Ioi (by exact neg_le_neg (Nat.cast_le.mpr h))
  have hMass : (⨆ k, (ν : Measure ℝ) (E k)) = 1 := by
    rw [← hMono.measure_iUnion, hUnion, measure_univ]
  have hR : ∃ k, p < (ν : Measure ℝ) (E k) := by
    by_contra! hAll
    exact hp.not_ge (hMass ▸ iSup_le hAll)
  obtain ⟨R,hR⟩ := hR
  have hPort := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hConv
    (isOpen_Ioi : IsOpen (E R))
  have hEventually : ∀ᶠ i in atTop,
      p < (μ (n (φ i)) (x (φ i)) : Measure ℝ) (E R) :=
    eventually_lt_of_lt_liminf (hR.trans_le hPort)
  have hBig := hφ.eventually (eventually_ge_atTop R)
  obtain ⟨i, hAbove, hI⟩ := (hEventually.and hBig).exists
  have hSubset : E R ⊆ Ici (-(φ i : ℝ)) := by
    intro z hz
    have h := neg_le_neg (show (R:ℝ) ≤ (φ i:ℝ) by exact_mod_cast hI)
    exact h.trans (show -(R:ℝ) < z from hz).le
  exact (hAbove.trans_le (measure_mono hSubset)).not_gt (hLow (φ i))

end

end SixVertexJams

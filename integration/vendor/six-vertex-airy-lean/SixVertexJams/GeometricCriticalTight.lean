import SixVertexJams.GeometricCriticalUpperTight
import SixVertexJams.GeometricContinuationTight
import Mathlib.MeasureTheory.Measure.Tight

/-! # Tightness of the critical boundary height laws -/

namespace SixVertexJams.GeometricLPP

open Set Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

theorem isTightMeasureSet_of_eventual_real_tails (μs : ℕ → ProbabilityMeasure ℝ)
    (hU : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ᶠ n in atTop, (μs n : Measure ℝ) (Ioi R) ≤ ε)
    (hL : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ᶠ n in atTop, (μs n : Measure ℝ) (Iio R) ≤ ε) :
    IsTightMeasureSet (range fun n => (μs n : Measure ℝ)) := by
  classical
  refine IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  have hHalf : 0 < ε/2 := ENNReal.div_pos hε.ne' (by finiteness)
  obtain ⟨b,hb⟩ := hU (ε/2) hHalf
  obtain ⟨a,ha⟩ := hL (ε/2) hHalf
  have hE : ∀ᶠ n in atTop, (μs n : Measure ℝ) (Icc a b)ᶜ ≤ ε := by
    filter_upwards [ha,hb] with n hA hB
    have hS : (Icc a b)ᶜ = Iio a ∪ Ioi b := by
      ext x
      change (¬ (a ≤ x ∧ x ≤ b)) ↔ (x < a ∨ b < x)
      constructor
      · intro h
        by_cases hx : a ≤ x
        · exact Or.inr (lt_of_not_ge fun hy => h ⟨hx,hy⟩)
        · exact Or.inl (lt_of_not_ge hx)
      · rintro (hx | hy) h
        · exact not_lt_of_ge h.1 hx
        · exact not_lt_of_ge h.2 hy
    rw [hS]
    exact (measure_union_le _ _).trans ((add_le_add hA hB).trans_eq (ENNReal.add_halves ε))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hE
  have hK (k : Fin N) : ∃ K : Set ℝ, IsCompact K ∧ (μs k.val : Measure ℝ) Kᶜ ≤ ε := by
    have h : IsTightMeasureSet {(μs k.val : Measure ℝ)} := isTightMeasureSet_singleton
    obtain ⟨K,hK,hB⟩ := IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h ε hε
    exact ⟨K,hK,hB _ (mem_singleton _)⟩
  choose K hK hKB using hK
  refine ⟨Icc a b ∪ ⋃ k : Fin N, K k, isCompact_Icc.union (isCompact_iUnion hK), ?_⟩
  rintro _ ⟨n,rfl⟩
  by_cases hn : N ≤ n
  · exact (measure_mono (compl_subset_compl.mpr subset_union_left)).trans (hN _ hn)
  · let j : Fin N := ⟨n, lt_of_not_ge hn⟩
    have hSub : K j ⊆ Icc a b ∪ ⋃ k : Fin N, K k :=
      (subset_iUnion _ j).trans subset_union_right
    exact (measure_mono (compl_subset_compl.mpr hSub)).trans (hKB j)

private theorem diagonal_clear_boundary_lower {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    {p v : ℝ} (hp : p < 1) (hv : v < 1) (n L : ℕ) (A : ℝ) {η : ℝ≥0∞}
    (hLow : lowerContinuation q n L (A * exitFluctuationUnit n) η) :
    η ≤ diagonalHeightMeasure q (n+1) p v (Ici (-A / geometricCubicScale q)) := by
  let d := ENNReal.ofReal q * ENNReal.ofReal q
  let μ := rectangleLaw (n+1) (n+1) (ENNReal.ofReal p) (ENNReal.ofReal v) d
  let X := exitFluctuationUnit n
  let χ := geometricCubicScale q
  let cut := -A/χ
  have hqE : ENNReal.ofReal q < 1 := ENNReal.ofReal_lt_one.mpr hq₁
  have hd : d < 1 := (mul_le_mul_right' hqE.le _).trans_lt (by simpa using hqE)
  have hX : 0 < X := zero_lt_one.trans_le (exitFluctuationUnit_one_le n)
  have hχ : 0 < χ := geometricCubicScale_pos hq hq₁
  have hEq (z : ℕ) :
      cut ≤ centeredDiagonalHeight q (n+1) z ↔
        -(A*X) ≤ (z : ℝ) - (2*((n:ℝ)+1))*geometricMean q 0 := by
    have hx : (((n+1:ℕ):ℝ) ^ (-(1/3:ℝ))) = X⁻¹ := by
      rw [Real.rpow_neg (Nat.cast_nonneg _)]
      simp only [X, exitFluctuationUnit, Nat.cast_add, Nat.cast_one]
    have hz : centeredDiagonalHeight q (n+1) z =
        ((z : ℝ) - (2*((n:ℝ)+1))*geometricMean q 0) / X / χ := by
      unfold centeredDiagonalHeight diagonalReciprocalScale
      rw [hx, geometricMean_zero_eq_boundary, Nat.cast_add, Nat.cast_one]
      unfold geometricDiagonalSpeed geometricBoundaryMean
      ring
    rw [hz, div_le_div_iff_of_pos_right hχ, le_div_iff₀ hX, neg_mul]
  let E := {w : Fin (n+1) → Fin (n+1) → ℕ | -(A*X) ≤
    (interiorHeight (gridWeight w) n n : ℝ) -
      (2*((n:ℝ)+1))*geometricMean q 0}
  let F := {x : Rectangle (n+1) (n+1) | -(A*X) ≤
    (lastPassage (n+1) (n+1) x : ℝ) -
      (2*((n:ℝ)+1))*geometricMean q 0}
  have h := hLow 0 (Nat.zero_le L)
  have hE : η ≤ geometricBulkLaw (n+1) (n+1) d E := by
    have hh : (n:ℝ)+1+((n:ℝ)+1) = 2*((n:ℝ)+1) := by ring
    simpa only [E, X, d, add_zero, Nat.cast_add, Nat.cast_one, hh] using h
  have hMeasure : geometricBulkLaw (n+1) (n+1) d E =
      rectangleLaw (n+1) (n+1) 0 0 d F := by
    rw [← geometricBulkLaw_map_zeroBoundary (n+1) (n+1) hd,
      Measure.map_apply (measurable_of_countable _) (Set.to_countable F).measurableSet]
    congr 1
    ext w
    change (_ ≤ (interiorHeight (gridWeight w) n n : ℝ) - _) ↔
      (_ ≤ (lastPassage (n+1) (n+1) (0,0,w) : ℝ) - _)
    rw [lastPassage_zero_boundary_eq_interior]
  rw [hMeasure, ← rectangleLaw_map_clearBoundary (n+1) (n+1)
    (ENNReal.ofReal_lt_one.mpr hp) (ENNReal.ofReal_lt_one.mpr hv) hd,
    Measure.map_apply (measurable_of_countable _) (Set.to_countable F).measurableSet] at hE
  rw [diagonalHeightMeasure, Measure.map_apply (measurable_of_countable _) measurableSet_Ici]
  refine hE.trans (measure_mono ?_)
  intro x hx
  change cut ≤ centeredDiagonalHeight q (n+1) (lastPassage (n+1) (n+1) x)
  rw [hEq]
  have hm := lastPassage_clearBoundary_le (n+1) (n+1) x
  change _ ≤ (lastPassage (n+1) (n+1) (clearBoundary x) : ℝ) -
       (2*((n:ℝ)+1))*geometricMean q 0 at hx
  exact hx.trans (sub_le_sub_right (by exact_mod_cast hm) _)

/-- Uniform tightness of the critical geometric height laws follows from
one-point lower precompactness and the global exit envelope. -/
theorem criticalDiagonalHeightLaw_isTight (W : Weights) (hW : W.c = W.b)
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (r₁ r₂ : ℝ)
    (μs : ℕ → ProbabilityMeasure ℝ)
    (hLaw : ∀ᶠ n in atTop, (μs n : Measure ℝ) = diagonalHeightMeasure q n
      (criticalBoundaryHeightParam q r₁ n) (criticalBoundaryHeightParam q r₂ n))
    (hLow : ∀ η : ℝ≥0∞, η < 1 → ∃ A, ∀ᶠ n in atTop,
      lowerContinuation q n (exitBlockWidth n) (A * exitFluctuationUnit n) η) :
    IsTightMeasureSet (range fun n => (μs n : Measure ℝ)) := by
  apply isTightMeasureSet_of_eventual_real_tails μs
  · obtain ⟨A,hA⟩ := hLow (1/2) (by norm_num)
    intro ε hε
    obtain ⟨R,hR⟩ := criticalDiagonalHeightMeasure_upper_tight W hW hq hq₁ r₁ r₂ A hA ε hε
    exact ⟨R, by filter_upwards [hR,hLaw] with n hn h; rwa [h]⟩
  · intro ε hε
    let η := 1-ε
    have hη : η < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hε.ne'
    obtain ⟨A,hA⟩ := hLow η hη
    refine ⟨-A/geometricCubicScale q, ?_⟩
    obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hA
    filter_upwards [eventually_ge_atTop (N₀+1), hLaw, eventually_rainsCriticalTilt_valid hq₁ r₁,
      eventually_rainsCriticalTilt_valid hq₁ r₂] with N hN hLawN hP hV
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, N = n+1 := ⟨N-1,by omega⟩
    have h := diagonal_clear_boundary_lower hq hq₁ hP.1 hV.1 n (exitBlockWidth n) A
      (hN₀ n (by omega))
    change η ≤ diagonalHeightMeasure q (n+1) (criticalBoundaryHeightParam q r₁ (n+1))
      (criticalBoundaryHeightParam q r₂ (n+1)) (Ici (-A/geometricCubicScale q)) at h
    rw [← hLawN] at h
    rw [← compl_Ici, prob_compl_eq_one_sub measurableSet_Ici]
    exact (tsub_le_tsub_left h 1).trans tsub_tsub_le

end

end SixVertexJams.GeometricLPP

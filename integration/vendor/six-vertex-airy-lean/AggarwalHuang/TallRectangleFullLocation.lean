import AggarwalHuang.TallRectangleUpperLocation
import AggarwalHuang.TallRectanglePreliminaryReduction

/-!
# Completed tall rectangles from the parabolic Airy reference

The free bridge lower envelope and the Airy supersolution give the
two sides of the complete rectangular location event in Lemma 12.6.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

/-- The complete rectangle event from Definition 12.5. -/
def completeTallRectangleEvent (N k : ℕ) (A B L : ℝ) : Set Ensemble :=
  boundaryTallRectangleEvent N k A B L ∩ tallPathLocationEvent k N A B

theorem eventually_tallRectangle_fullLocation_of_Airy
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry)) :
    ∃ C > 0, ∃ c > 0, ∀ (P : ℕ), 0 < P → ∀ B ≥ 1,
      ∀ᶠ k : ℕ in atTop, ∀ L : ℝ,
        μ (boundaryTallRectangleEvent (P*k) k 4 B L \
          completeTallRectangleEvent (P*k) k 4 (192*B^3) L) ≤
            ENNReal.ofReal (C*Real.exp (-c*(Real.log (k:ℝ))^2)) := by
  obtain ⟨C,hC,hLower⟩ := eventually_tallPathLowerLocationEstimate hG
  obtain ⟨c,hc,hUpper⟩ := eventually_tallPathUpperLocationEstimate hG hA hAG
  let d := min c (1/4)
  refine ⟨C+2,by positivity,d,lt_min hc (by norm_num),?_⟩
  intro P hP B hB
  filter_upwards [hLower P hP B hB,hUpper P hP B hB] with k hL hU L
  let n := P*k
  let D := 192*B^3
  let E := boundaryTallRectangleEvent n k 4 B L
  have hD : B ≤ D := (le_self_pow₀ hB (by decide : (3:ℕ) ≠ 0)).trans
    (by linarith only [one_le_pow₀ (n := 3) hB])
  have hLoc (i : ℕ) : tallRectangleLocation k i B ⊆ tallRectangleLocation k i D := by
    have hInv := inv_anti₀ (zero_lt_one.trans_le hB) hD
    have hi : 0 ≤ onScaleRankHeight i := Real.rpow_nonneg (by positivity) _
    have hT := sq_nonneg (onScaleTime k)
    intro x hx
    refine ⟨?_,?_⟩
    · exact (show -D*onScaleRankHeight i-D*onScaleTime k^2 ≤
        -B*onScaleRankHeight i-B*onScaleTime k^2 from by
          linarith only [mul_le_mul_of_nonneg_right hD hi,mul_le_mul_of_nonneg_right hD hT]).trans hx.1
    · exact hx.2.trans (show B*onScaleTime k^2-B⁻¹*onScaleRankHeight i ≤
        D*onScaleTime k^2-D⁻¹*onScaleRankHeight i from by
          linarith only [mul_le_mul_of_nonneg_right hD hT,mul_le_mul_of_nonneg_right hInv hi])
  have hSub : E \ completeTallRectangleEvent n k 4 D L ⊆
      (E \ tallPathLowerLocationEvent k n D) ∪ (E \ tallPathUpperLocationEvent k n D) := by
    rintro X ⟨hX,hBad⟩
    by_cases h₁ : X ∈ tallPathLowerLocationEvent k n D
    · apply Or.inr
      refine ⟨hX,fun h₂ => hBad ⟨?_,?_⟩⟩
      · exact ⟨fun i hi t ht => hLoc i (hX.1 i hi t ht),
          fun t ht => hLoc n (hX.2.1 t ht),hX.2.2⟩
      · exact fun i hi t ht => ⟨h₁ i hi t ht,h₂ i hi t ht⟩
    · exact Or.inl ⟨hX,h₁⟩
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ((add_le_add (hL L) (hU L)).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hR (r : ℝ) (hr : d ≤ r) :
      Real.exp (-r*(Real.log (k:ℝ))^2) ≤ Real.exp (-d*(Real.log (k:ℝ))^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) (sq_nonneg _))
  calc
    _ ≤ C*Real.exp (-d*(Real.log (k:ℝ))^2)+2*Real.exp (-d*(Real.log (k:ℝ))^2) :=
      add_le_add (mul_le_mul_of_nonneg_left (hR (1/4) (min_le_right ..)) hC.le)
        (mul_le_mul_of_nonneg_left (hR c (min_le_left ..)) (by norm_num))
    _ = _ := by ring

/-- The location hypothesis in the reduction of Theorem 12.4 follows
from the Airy reference and the quantitative completed rectangle bound. -/
theorem hasTallPathLocationEstimate_of_Airy
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry)) :
    HasTallPathLocationEstimate μ := by
  obtain ⟨C,hC,c,hc,hLoc⟩ := eventually_tallRectangle_fullLocation_of_Airy hG hA hAG
  intro B hB
  refine ⟨2,one_lt_two,C,hC,c,hc,?_⟩
  intro q hq _
  let P := (tallExactAspectRoot q)^3
  have hP : 0 < P := pow_pos (tallExactAspectRoot_pos hq) _
  filter_upwards [hLoc P hP B hB] with k hK
  dsimp only
  refine (measure_mono ?_).trans (hK (tallExactAspect q))
  rintro X ⟨hX,hBad⟩
  refine ⟨hX,fun hFull => hBad ?_⟩
  intro i hi s hs
  have hRank := (tallExactAspect_count_le hq k).2
  have hTime : onScaleInterval k 2 ⊆ onScaleInterval k 4 := by
    intro t ht
    have hT : 0 ≤ onScaleTime k := Real.rpow_nonneg (Nat.cast_nonneg _) _
    change -2*onScaleTime k ≤ t ∧ t ≤ 2*onScaleTime k at ht
    constructor <;> linarith only [hT,ht.1,ht.2]
  exact hFull.2 i (hi.trans_le hRank) s (hTime hs)

theorem hasTallBoundaryRemovalEstimate_of_preliminary_and_Airy
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    (hHold : HasTallImprovedHolderEstimate μ) (hPre : HasTallPreliminaryUpperCoupling) :
    HasTallBoundaryRemovalEstimate μ :=
  hasTallBoundaryRemovalEstimate_of_preliminary hG hHold (hasTallPathLocationEstimate_of_Airy hG hA hAG) hPre

end
end AggarwalHuang

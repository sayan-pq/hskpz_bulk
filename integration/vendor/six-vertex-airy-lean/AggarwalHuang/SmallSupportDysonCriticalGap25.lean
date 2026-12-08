import AggarwalHuang.SmallSupportDysonNormalizedBrackets
import AggarwalHuang.DysonGapCountBracketBound
import AggarwalHuang.DysonStrictSupportOpenBound

/-!
# The actual critical-time small-source gap bound with coefficient 25

The proved count-mean and variance estimates give classical brackets
with coefficient at most twenty-five.  Their two-rank union bound
has the explicit Gaussian logarithmic failure probability.  Feller
continuity and openness transfer this estimate to coincident sources.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Dyson
open scoped ENNReal Topology

noncomputable section

theorem eventually_smallSupport_dysonCritical_gap_twentyFive_strict :
    ∀ᶠ m : ℕ in atTop, ∀ x : strictChamber (m+1),
      (∀ i,|x.val i| ≤ (1/100:ℝ)) →
      dysonMotionMeasure (criticalCount m)⁻¹ ⟨x.val,x.property.monotone⟩
        (spectralGapFailure (m+1) (25/onScaleTime (m+1)^2)
          ((Real.log (criticalCount m))^19/onScaleTime (m+1)^2)) ≤
        ENNReal.ofReal (2*Real.exp (-(1/2:ℝ)*(Real.log (criticalCount m))^2)) := by
  obtain ⟨R,_hR,hR25,hBrackets⟩ :=
    exists_smallSupport_dysonNormalized_countBrackets_coefficient_bound
  have hLogInfinity : Tendsto (fun m : ℕ => Real.log (criticalCount m)) atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  filter_upwards [hBrackets,hLogInfinity.eventually_ge_atTop 2,eventually_ge_atTop (1:ℕ)]
    with m hBrackets hLog hm
  intro x hx
  obtain ⟨γ,hGap,hCounts⟩ := hBrackets x hx
  let N := criticalCount m
  let t := N⁻¹
  let ℓ := Real.log N
  let S := onScaleTime (m+1)
  let ε := ℓ^17/S^2
  let η := ℓ^19/S^2
  have hN : 0 < N := criticalCount_pos m
  have ht : 0 < t := inv_pos.mpr hN
  have hS : 0 < S := onScaleTime_pos (by omega)
  have hS2 : 0 < S^2 := pow_pos hS 2
  have hℓ : 2 ≤ ℓ := hLog
  have hℓ0 : 0 ≤ ℓ := by linarith only [hℓ]
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hPower : 2*ℓ^17 ≤ ℓ^19 := by
    have hSq : (2:ℝ) ≤ ℓ^2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hℓ 2
      norm_num at h
      linarith only [h]
    have h := mul_le_mul_of_nonneg_left hSq (pow_nonneg hℓ0 17)
    convert h using 1 <;> ring
  have hη : 2*ε ≤ η := by
    dsimp only [ε,η]
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hPower hS2.le
  have hGeom (i j : Fin (m+1)) (hij : i < j) (hj : j.val < (m+1)/2) :
      γ i-γ j ≤ (25/S^2)*(onScaleRankHeight j-onScaleRankHeight i) := by
    have hRank : 0 ≤ onScaleRankHeight j-onScaleRankHeight i := by
      apply sub_nonneg.mpr
      unfold onScaleRankHeight
      exact Real.rpow_le_rpow (by positivity)
        (add_le_add_left (Nat.cast_le.mpr (Fin.le_def.mp hij.le)) _) (by norm_num)
    have hScaled : S^2*(γ i-γ j) ≤ R*(onScaleRankHeight j-onScaleRankHeight i) :=
      hGap i j hij hj
    calc
      _ ≤ (R*(onScaleRankHeight j-onScaleRankHeight i))/S^2 :=
        (le_div_iff₀ hS2).mpr (by simpa only [mul_comm] using hScaled)
      _ ≤ (25*(onScaleRankHeight j-onScaleRankHeight i))/S^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hR25 hRank) hS2.le
      _ = _ := by ring
  have hCount (i : Fin (m+1)) (hi : i.val < (m+1)/2) :
      let e := ε*onScaleInverseRank i
      (deformedDysonCountMean t x.val (γ i+e)+deformedDysonCountVariance t x.val (γ i+e)+ℓ^2 ≤
        (i.val:ℝ)+1 ∨ deformedDysonCountMean t x.val (γ i+e) ≤ Real.exp (-ℓ^2)) ∧
      (i.val:ℝ)+deformedDysonCountVariance t x.val (γ i-e)+ℓ^2 ≤
        deformedDysonCountMean t x.val (γ i-e) := by
    simpa only [ε,N,t,ℓ,S,div_mul_eq_mul_div] using hCounts i hi
  have hLaw := dysonMotionMeasure_spectralGapFailure_le_of_count_brackets (by omega : 2 ≤ m+1)
    ht x γ (25/S^2) ε η (ℓ^2) hε hη hGeom hCount
  have hLogCast : 2 ≤ Real.log ((m+1:ℕ):ℝ) := by
    simpa only [criticalCount,Nat.cast_add,Nat.cast_one] using hLog
  have hFailure := two_mul_count_gaussian_failure_le (by omega : 0 < m+1) hLogCast
  have hFailure' : 2*((m+1:ℕ):ℝ)*Real.exp (-ℓ^2) ≤
      2*Real.exp (-(1/2:ℝ)*ℓ^2) := by
    simpa only [ℓ,N,criticalCount,Nat.cast_add,Nat.cast_one] using hFailure
  exact hLaw.trans (ENNReal.ofReal_le_ofReal hFailure')

/-- The actual critical-time gap bound for every ordered closed
source in the smaller support interval, including repeated points. -/
theorem eventually_smallSupport_dysonCritical_gap_twentyFive :
    ∀ᶠ m : ℕ in atTop, ∀ x : closedChamber (m+1),
      (∀ i,|x.val i| ≤ (1/200:ℝ)) →
      dysonMotionMeasure (criticalCount m)⁻¹ x
        (spectralGapFailure (m+1) (25/onScaleTime (m+1)^2)
          ((Real.log (criticalCount m))^19/onScaleTime (m+1)^2)) ≤
        ENNReal.ofReal (2*Real.exp (-(1/2:ℝ)*(Real.log (criticalCount m))^2)) := by
  filter_upwards [eventually_smallSupport_dysonCritical_gap_twentyFive_strict] with m hStrict
  intro x hx
  apply dysonMotionMeasure_open_le_of_strict_support (inv_pos.mpr (criticalCount_pos m))
    (by norm_num : 0 < (1/200:ℝ)) (isOpen_spectralGapFailure _ _ _)
    (ENNReal.ofReal (2*Real.exp (-(1/2:ℝ)*(Real.log (criticalCount m))^2))) ?_ x hx
  intro z hz
  apply hStrict z
  intro i
  simpa only [show 2*(1/200:ℝ)=1/100 by norm_num] using hz i

end
end AggarwalHuang

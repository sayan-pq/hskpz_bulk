import AggarwalHuang.SmallSupportDysonGlobalCountMean
import AggarwalHuang.SmallSupportDysonLogVariance
import AggarwalHuang.SmallSupportDysonDensityMargin
import AggarwalHuang.SmallSupportDysonClassicalLocations
import AggarwalHuang.SmallSupportDysonTopRankCount
import AggarwalHuang.SquareRootQuantileCountBrackets
import AggarwalHuang.ContinuousDensityTailMinimum
import AggarwalHuang.SmallSupportDysonQuantileCoefficient

/-!
# Actual count brackets for the normalized small-source Dyson law
-/

namespace AggarwalHuang

open Set MeasureTheory Filter
open SixVertexJams.Dyson
open scoped Topology Interval

noncomputable section

set_option maxHeartbeats 2000000

theorem exists_smallSupport_dysonNormalized_countBrackets_coefficient_bound :
    ∃ R>(1:ℝ),R ≤ 25 ∧ ∀ᶠ m : ℕ in atTop,∀ x : strictChamber (m+1),
      (∀ j,|x.val j|≤(1/100:ℝ)) → ∃ γ : Fin (m+1) → ℝ,
        (∀ i j : Fin (m+1),i<j → j.val<(m+1)/2 →
          onScaleTime (m+1)^2*(γ i-γ j)≤R*(onScaleRankHeight j-onScaleRankHeight i)) ∧
        (∀ i : Fin (m+1),i.val<(m+1)/2 →
          let N := criticalCount m
          let t := N⁻¹
          let ℓ := Real.log N
          let ε := ℓ^17*onScaleInverseRank i/onScaleTime (m+1)^2
          (deformedDysonCountMean t x.val (γ i+ε)+deformedDysonCountVariance t x.val (γ i+ε)+ℓ^2≤
            (i.val:ℝ)+1 ∨ deformedDysonCountMean t x.val (γ i+ε)≤Real.exp (-ℓ^2)) ∧
          (i.val:ℝ)+deformedDysonCountVariance t x.val (γ i-ε)+ℓ^2≤deformedDysonCountMean t x.val (γ i-ε)) := by
  let A : ℝ := 1/(Real.sqrt 30*Real.pi)
  let B : ℝ := Real.sqrt 3/Real.pi
  have hA : 0<A := by unfold A; positivity
  have hB : 0<B := by unfold B; positivity
  let G := 3*((2/3:ℝ)*B)^(1/3:ℝ)/(2*A)
  have hG : 0<G := by unfold G; positivity
  let R := 1+G
  obtain ⟨KM,Err,hKM,hErr,hMean⟩ := exists_smallSupport_dysonCountMean_error_bound
  obtain ⟨KV,V,hKV,hV,hVar⟩ := exists_smallSupport_dysonCountVariance_logSquare_bound
  have hBud := eventually_edgeQuantile_countBudgets (Err:=Err) (V:=V) hA hB
  have hWin : ∀ᶠ n : ℕ in atTop,(Real.log (n:ℝ))^17/(n:ℝ)^(2/3:ℝ)≤1/10000 :=
    (tendsto_logSeventeen_div_twoThirdPower.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/10000))).mono fun _ h => h.le
  have hSucc : Tendsto (fun m : ℕ => m+1) atTop atTop := tendsto_add_atTop_nat 1
  have hBudM := hSucc.eventually hBud
  have hWinM := hSucc.eventually hWin
  have hTop := eventually_smallSupport_topRank_upper_count (bD:=B) hA
  have hR25 : R ≤ 25 := by
    have h := smallSupportDyson_classicalGapCoefficient_le_twentyFour
    have hG24 : G ≤ 24 := by simpa only [G,A,B,mul_one_div] using h
    dsimp only [R]
    linarith only [hG24]
  refine ⟨R,by unfold R; linarith only [hG],hR25,?_⟩
  filter_upwards [eventually_ge_atTop KM,eventually_ge_atTop KV,hBudM,hWinM,hTop] with m hmM hmV hBudget hWindow hTop
  intro x hx
  let N := criticalCount m
  let t := N⁻¹
  let ℓ := Real.log N
  let hτ := mul_pos (inv_pos.mpr (criticalCount_pos m)) (criticalCount_pos m)
  let ρ := semicircleConvolutionDensity (dysonEmpiricalLaw x.val : Measure ℝ) (dysonEmpiricalLaw_ne_zero x.val) hτ
  let ν := semicircleFreeConvolutionMeasure (dysonEmpiricalLaw x.val : Measure ℝ) (dysonEmpiricalLaw_ne_zero x.val) hτ
  have hN : 0<N := criticalCount_pos m
  have ht : 0<t := inv_pos.mpr hN
  have hρ : Continuous ρ := continuous_semicircleConvolutionDensity _ _ _
  have hLog : 1≤ℓ := by simpa only [N,ℓ,criticalCount,Nat.cast_add,Nat.cast_one] using hBudget.1
  have hBudgetLeft : Err+(V+1)*ℓ^2≤edgeLeftCountSlope A B*ℓ^17 := by
    simpa only [N,ℓ,criticalCount,Nat.cast_add,Nat.cast_one] using hBudget.2.1
  have hBudgetRight : Err+(V+1)*ℓ^2≤edgeCountWindowSlope A B*ℓ^6 := by
    simpa only [N,ℓ,criticalCount,Nat.cast_add,Nat.cast_one] using hBudget.2.2
  have hWindow' : ℓ^17/N^(2/3:ℝ)≤1/10000 := by
    simpa only [N,ℓ,criticalCount,Nat.cast_add,Nat.cast_one] using hWindow
  have hMean' (q : ℝ) : |deformedDysonCountMean t x.val q-N*ν.real (Ioi q)|≤Err :=
    hMean m (by omega) x.property hx q
  have hVar' (q : ℝ) : deformedDysonCountVariance t x.val q≤V*ℓ^2 :=
    hVar m (by omega) x.property hx q
  obtain ⟨L,E,b,hb,hMassB,hEdge,hLE,hWidth,hAbove,hBounds,hMass⟩ := exists_smallSupport_actualDensity_with_margin hx
  change (∀ y≥E,ρ y=0) at hAbove
  change (∀ y∈Icc L E,A*Real.sqrt (E-y)≤ρ y ∧ ρ y≤B*Real.sqrt (E-y)) at hBounds
  change (501/1000:ℝ)<∫ y in L..E,ρ y at hMass
  obtain ⟨γ,hLoc,hGap⟩ := exists_onScale_quantiles_of_edgeDensity hρ hLE.le hA hB hBounds
    (by linarith only [hMass] : (1/2:ℝ)<∫ y in L..E,ρ y) (m+1) (by omega)
  have hTail (q : ℝ) : ν.real (Ioi q)=∫ y in min q E..E,ρ y :=
    semicircleFreeConvolutionMeasure_tail_eq_min_density_integral
      (dysonEmpiricalLaw x.val : Measure ℝ) (dysonEmpiricalLaw_ne_zero x.val) hτ
      (ae_bound_dysonEmpiricalLaw hx) hAbove q
  have hMeanProfile (q : ℝ) (_hq : L≤q) :
      |deformedDysonCountMean t x.val q-N*(∫ y in min q E..E,ρ y)|≤Err := by
    rw [←hTail q]
    exact hMean' q
  refine ⟨γ,?_,?_⟩
  · intro i j hij hj
    have hRank : onScaleRankHeight i≤onScaleRankHeight j := by
      unfold onScaleRankHeight
      exact Real.rpow_le_rpow (by positivity) (add_le_add_left (Nat.cast_le.mpr (Fin.le_def.mp hij.le)) _)
        (by norm_num)
    exact (hGap i j hij hj).trans (mul_le_mul_of_nonneg_right
      (by unfold R; linarith only [hG] : G≤R) (sub_nonneg.mpr hRank))
  · intro i hi
    let k : ℝ := (i.val:ℝ)+1
    let ε := ℓ^17*k^(-(1/3:ℝ))/N^(2/3:ℝ)
    have hk : 0<k := by unfold k; positivity
    have hkOne : 1≤k := by unfold k; have hI := Nat.cast_nonneg (α:=ℝ) i.val; linarith only [hI]
    have hε : 0≤ε := by unfold ε; have hℓ := zero_le_one.trans hLog; positivity
    have hLocI := hLoc i hi
    have hCount : (∫ y in γ i..E,ρ y)=k/N := by
      simpa only [k,N,criticalCount,Nat.cast_add,Nat.cast_one] using hLocI.2
    have hHalf : k/N≤1/2 := by
      have hiN : k≤((m+1)/2:ℕ) := by unfold k; exact_mod_cast (show i.val+1≤(m+1)/2 by omega)
      have hFloor := Nat.cast_div_le (m:=m+1) (n:=2) (α:=ℝ)
      norm_num at hFloor
      apply (div_le_iff₀ hN).2
      dsimp only [N,criticalCount] at hFloor ⊢
      linarith only [hiN,hFloor]
    have hMargin := left_margin_of_upperHalf_edgeDensity hρ hWidth (fun q hq => (hBounds q hq).2) hMass hLocI.1
      (hCount.trans_le hHalf)
    have hInv : k^(-(1/3:ℝ))≤1 := Real.rpow_le_one_of_one_le_of_nonpos hkOne (by norm_num)
    have hεSmall : ε≤1/10000 := by
      have hMul := mul_le_mul_of_nonneg_left hInv (show 0≤ℓ^17 by have hℓ := zero_le_one.trans hLog; positivity)
      have hDiv := div_le_div_of_nonneg_right hMul (Real.rpow_nonneg hN.le (2/3:ℝ))
      exact (by simpa only [mul_one] using hDiv : ε≤ℓ^17/N^(2/3:ℝ)).trans hWindow'
    have hLeft : L≤γ i-ε := by linarith only [hMargin,hεSmall]
    have hLower := edgeQuantile_lower_countBracket hρ hA hB hBounds hLocI.1 hN hk (zero_le_one.trans hLog)
      hCount hLeft hMeanProfile hVar' hBudgetLeft
    change k-1+deformedDysonCountVariance t x.val (γ i-ε)+ℓ^2≤deformedDysonCountMean t x.val (γ i-ε) at hLower
    have hεEq : ε=ℓ^17*onScaleInverseRank i/onScaleTime (m+1)^2 := by
      rw [onScaleTime_sq]
      simp only [ε,N,k,onScaleInverseRank,criticalCount,Nat.cast_add,Nat.cast_one]
    change (deformedDysonCountMean t x.val (γ i+_) + deformedDysonCountVariance t x.val (γ i+_) + ℓ^2≤k ∨
      deformedDysonCountMean t x.val (γ i+_)≤Real.exp (-ℓ^2)) ∧
      (i.val:ℝ)+deformedDysonCountVariance t x.val (γ i-_)+ℓ^2≤deformedDysonCountMean t x.val (γ i-_)
    rw [←hεEq]
    refine ⟨?_,?_⟩
    · by_cases hkSmall : k≤ℓ^6
      · right
        have hMoment : finiteDysonReciprocalMoment x.val b 2=N := by rw [←dysonHeightMass_zero]; exact hMassB
        rw [←hEdge] at hBounds hLocI hCount
        have h := hTop x hx b hb hMoment L ρ hρ hBounds i (γ i) hkSmall hLocI.1 hCount
        simpa only [N,t,ℓ,ε,hεEq] using h
      · left
        exact edgeQuantile_upper_countBracket hρ hA hB hBounds hLocI.1 hN hk hLog
          (le_of_not_ge hkSmall) hCount hMeanProfile hVar' hBudgetRight
    · simpa only [k,add_sub_cancel_right] using hLower

theorem exists_smallSupport_dysonNormalized_countBrackets :
    ∃ R>(1:ℝ),∀ᶠ m : ℕ in atTop,∀ x : strictChamber (m+1),
      (∀ j,|x.val j|≤(1/100:ℝ)) → ∃ γ : Fin (m+1) → ℝ,
        (∀ i j : Fin (m+1),i<j → j.val<(m+1)/2 →
          onScaleTime (m+1)^2*(γ i-γ j)≤R*(onScaleRankHeight j-onScaleRankHeight i)) ∧
        (∀ i : Fin (m+1),i.val<(m+1)/2 →
          let N := criticalCount m
          let t := N⁻¹
          let ℓ := Real.log N
          let ε := ℓ^17*onScaleInverseRank i/onScaleTime (m+1)^2
          (deformedDysonCountMean t x.val (γ i+ε)+deformedDysonCountVariance t x.val (γ i+ε)+ℓ^2≤
            (i.val:ℝ)+1 ∨ deformedDysonCountMean t x.val (γ i+ε)≤Real.exp (-ℓ^2)) ∧
          (i.val:ℝ)+deformedDysonCountVariance t x.val (γ i-ε)+ℓ^2≤deformedDysonCountMean t x.val (γ i-ε)) := by
  obtain ⟨R,hR,_hR25,h⟩ := exists_smallSupport_dysonNormalized_countBrackets_coefficient_bound
  exact ⟨R,hR,h⟩

end
end AggarwalHuang

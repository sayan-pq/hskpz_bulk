import AggarwalHuang.TallRectangleExteriorProfile
import AggarwalHuang.CriticalExteriorGlobalLaw

/-!
# Proposition 16.1 from the remaining continuum and removal inputs

The proof uses the fixed exact aspect family so that the reference
aspect in Proposition 16.3 is independent of the growing base rank.
The outer probability bookkeeping and all conditioning are explicit.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

theorem LocalAiryProfileGood.mono_const {μ : Measure Ensemble} {C D θ ϖ : ℝ} {k : ℕ}
    (hC : 1 < C) (hCD : C ≤ D) (hθ : 0 ≤ θ)
    (h : LocalAiryProfileGood μ C θ ϖ k) : LocalAiryProfileGood μ D θ ϖ k := by
  obtain ⟨E,hE,hProb,hP⟩ := h
  refine ⟨E,hE,hProb,fun X hX => ?_⟩
  obtain ⟨a,b,c,hc,hGood⟩ := hP X hX
  have hCi : D⁻¹ ≤ C⁻¹ := inv_anti₀ (zero_lt_one.trans hC) hCD
  refine ⟨a,b,c,⟨hCi.trans hc.1,hc.2.trans hCD⟩,fun i t ht => (hGood i t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD (pow_nonneg hθ _)) (sq_nonneg _)

private theorem exactAspect_base_pos {q : ℕ} (h : 1 ≤ tallExactAspect q) : 1 ≤ q := by
  by_contra! hn
  rw [tallExactAspect,tallExactAspectRoot_eq_zero (show q=0 by omega)] at h
  norm_num at h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
/-- The global-profile argument in Section 16.3, with the three
substantive inputs stated explicitly. The inner-location estimate is
the use of Lemma 12.6 that precedes boundary removal. -/
theorem hasExactTallRectangleAiryProfiles_of_continuum_removal
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    (hLimit : HasTallFixedBridgeLimits) (hEdge : HasCenteredTallEdge)
    (hLocIn : HasTallInnerLocationEstimate μ) (hRem : HasTallBoundaryRemovalEstimate μ) :
    HasExactTallRectangleAiryProfiles μ := by
  intro B hB R hR
  let B₀ := 192*B^3
  have hB₀ : 1 ≤ B₀ := by
    have hPow := one_le_pow₀ hB (n := 3)
    dsimp [B₀]
    linarith only [hPow]
  obtain ⟨C₀,hC₀,hProfile⟩ := eventually_tallRectangle_conditionalProfileLimit hLimit hEdge
    (B := B₀+R) (R := R) (hB₀.trans (le_add_of_nonneg_right (zero_le_one.trans hR)))
    (zero_le_one.trans hR)
  obtain ⟨D,hD,hAspect⟩ := tallExactReferenceAspect_eventually_ge (zero_lt_one.trans hC₀)
  obtain ⟨C₁,_,hInterior⟩ := hLocIn B hB
  obtain ⟨C₂,_,hRemove⟩ := hRem B hB
  let C := max C₀ (max D (max C₁ C₂))
  have hC₀' : C₀ ≤ C := le_max_left _ _
  have hC : 1 < C := hC₀.trans_le hC₀'
  have hD' : D ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₁' : C₁ ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC₂' : C₂ ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C,hC,?_⟩
  intro θ hθ hθC ϖ hϖ q hQ
  let L := tallExactAspect q
  let J := tallExactReferenceAspect q
  let p := q^((2:ℕ)^1001)
  let δ := ϖ/4
  have hδ : 0 < δ := div_pos hϖ.1 (by norm_num)
  have hLC : C ≤ L := (le_add_of_nonneg_right (Real.rpow_nonneg hθ.1.le _)).trans hQ
  have hL1 : 1 ≤ L := hC.le.trans hLC
  have hq : 1 ≤ q := exactAspect_base_pos hL1
  have hp : 1 ≤ p := one_le_pow₀ hq
  have hJC : C₀ ≤ J := hAspect q (hD'.trans hLC)
  have hθC₀ : θ < C₀⁻¹ := hθC.trans_le (inv_anti₀ (zero_lt_one.trans hC₀) hC₀')
  have he := tallRectangle_error_le hθ ((le_add_of_nonneg_left (zero_lt_one.trans hC).le).trans hQ)
  have hRoot : 1 ≤ (tallExactAspectRoot q)^3 := one_le_pow₀ (tallExactAspectRoot_pos hq)
  filter_upwards [hInterior δ hδ q hq (hC₁'.trans hLC),hRemove δ hδ q hq (hC₂'.trans hLC),
    hProfile θ hθ hθC₀ ϖ hϖ.1 J hJC p hp (tallExactReferenceAspect_mass q),
    eventually_log25_le_log30 hRoot hp,
    eventually_tallRectangle_log hL1 hθ.1,eventually_gt_atTop (0:ℕ)]
    with k hInner hCouplings hRef hLogGap hLog hk
  let N := (tallExactAspectRoot q)^3*k
  let n := p*k
  let M := q^2*k
  let m := n-1
  let a := -2*onScaleTime k
  let b := 2*onScaleTime k
  let E := boundaryTallRectangleEvent N k 4 B L
  let F := onScaleGapEvent N (onScaleInterval k 4) R
  have hMk : k ≤ M := Nat.le_mul_of_pos_left _ (pow_pos hq 2)
  have ⟨hMn,hnN⟩ : M ≤ n ∧ n ≤ N := tallExactAspect_count_le hq k
  have hkn : k ≤ n := hMk.trans hMn
  have hkN : k ≤ N := hkn.trans hnN
  have hn : 0 < n := hk.trans_le hkn
  have hm : m+1 = n := Nat.sub_add_cancel hn
  have hMm : M ≤ m+1 := hMn.trans_eq hm.symm
  have hEqN : (N:ℝ) = L^(3/2:ℝ)*(k:ℝ) := by
    simp only [N,L,Nat.cast_mul,Nat.cast_pow,tallExactAspect_mass]
  have hEqn : (n:ℝ) = J^(3/2:ℝ)*(k:ℝ) := by
    simp only [n,p,J,Nat.cast_mul,tallExactReferenceAspect_mass]
  change μ (E ∩ F)ᶜ ≤ ENNReal.ofReal ϖ → LocalAiryProfileGood μ C θ ϖ k
  intro hHigh
  have hLg : (Real.log (N:ℝ))^25 ≤ (Real.log ((m+1:ℕ):ℝ))^30 := by
    rw [hm]
    exact hLogGap
  have h := localAiryProfileGood_of_tallExterior hG hk hMk hMm (hm.trans_le hnN)
    hB₀ (zero_le_one.trans hR) hC₀ hθ hϖ he (hLog N hkN hEqN) hLg
    (hRef (m+1) (hkn.trans_eq hm.symm) ((congrArg (fun j : ℕ => (j:ℝ)) hm).trans hEqn))
    hHigh (hInner m hm) (hCouplings m hm)
  exact LocalAiryProfileGood.mono_const hC₀ hC₀' hθ.1.le h

/-- The global law follows from the checked deterministic and stochastic
reductions when the fixed-boundary limit, edge expansion, and boundary
removal results are available. -/
theorem hasGlobalLawEstimates_of_continuum_removal
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    (hDecay : HasParabolicDecay μ) (hScale : HasOnScaleEstimates μ)
    (hLimit : HasTallFixedBridgeLimits) (hEdge : HasCenteredTallEdge)
    (hLocIn : HasTallInnerLocationEstimate μ) (hRem : HasTallBoundaryRemovalEstimate μ) :
    HasGlobalLawEstimates μ :=
  hasGlobalLawEstimates_of_localAiryProfiles hG hDecay
    (hasLocalAiryProfiles_of_exactTallRectangle (hasFixedTallRectangleEstimates_of_onScale hG hDecay hScale)
      (hasExactTallRectangleAiryProfiles_of_continuum_removal hG hLimit hEdge hLocIn hRem))

end

end AggarwalHuang

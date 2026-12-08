import AggarwalHuang.SmallSupportDysonGlobalCountMean
import AggarwalHuang.ClosedDysonCountMomentLimit
import AggarwalHuang.ClosedDysonEmpiricalQuantileBand

/-!
# Actual small-source count moments and quantiles for repeated sources

The uniform strict-source contour error passes through the actual
count and convolution-tail limits. It combines with the proved closed
variance bound and count concentration to give unconditional quantile
brackets, including for coincident starting particles.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open SixVertexJams.Dyson
open scoped Topology ENNReal

noncomputable section

set_option maxHeartbeats 1000000

theorem exists_smallSupport_closedDysonCountMean_error_bound :
    ∃ (K : ℕ) (E : ℝ),2 ≤ K ∧ 0 < E ∧ ∀ (m : ℕ),K ≤ m+1 →
      ∀ x : closedChamber (m+1),(∀ i,|x.val i| ≤ (1/200:ℝ)) → ∀ s : ℝ,
        let N := criticalCount m
        let hτ := mul_pos (inv_pos.mpr (criticalCount_pos m)) (criticalCount_pos m)
        let ν := semicircleFreeConvolutionMeasure (dysonEmpiricalLaw x.val : Measure ℝ)
          (dysonEmpiricalLaw_ne_zero x.val) hτ
        |closedDysonCountMean N⁻¹ x s-N*ν.real (Ioi s)| ≤ E := by
  obtain ⟨K,E,hK,hE,hBound⟩ := exists_smallSupport_dysonCountMean_error_bound
  refine ⟨K,E,hK,hE,?_⟩
  intro m hm x hx s N hτ ν
  have hLimit := abs_closedDysonCountMean_sub_convolutionOpenTail_le_of_strictApprox
    (inv_pos.mpr (criticalCount_pos m)) (by norm_num : (0:ℝ) < 1) hτ x s N E
  apply (show (|closedDysonCountMean N⁻¹ x s-N*ν.real (Ioi s)| ≤ E) from ?_)
  apply (by simpa only [Real.toNNReal_one,one_smul] using hLimit)
  filter_upwards [eventually_smallSupport_strictBridgeEndpointApprox x hx] with j hj
  have h := hBound m hm (strictBridgeEndpointApprox x j).property hj s
  simpa only [Real.toNNReal_one,one_smul] using h

/-- Both actual moment bounds hold simultaneously, uniformly at every
threshold and every sufficiently large closed small source. -/
theorem exists_smallSupport_closedDysonCountMoment_bounds :
    ∃ (K : ℕ) (E V : ℝ),2 ≤ K ∧ 0 < E ∧ 0 < V ∧ ∀ (m : ℕ),K ≤ m+1 →
      ∀ x : closedChamber (m+1),(∀ i,|x.val i| ≤ (1/200:ℝ)) →
        let N := criticalCount m
        let ν := semicircleFreeConvolutionMeasure (dysonEmpiricalLaw x.val : Measure ℝ)
          (dysonEmpiricalLaw_ne_zero x.val) zero_lt_one
        (∀ s : ℝ,|closedDysonCountMean N⁻¹ x s-N*ν.real (Ici s)| ≤ E) ∧
        (∀ s : ℝ,closedDysonCountVariance N⁻¹ x s ≤ V*(Real.log N)^2) := by
  obtain ⟨Km,E,hKm,hE,hMean⟩ := exists_smallSupport_closedDysonCountMean_error_bound
  obtain ⟨Kv,V,hKv,hV,hVariance⟩ := exists_smallSupport_closedDysonCountVariance_logSquare_bound
  refine ⟨max Km Kv,E,V,hKm.trans (le_max_left _ _),hE,hV,?_⟩
  intro m hm x hx N ν
  constructor
  · intro s
    have h := hMean m ((le_max_left _ _).trans hm) x hx s
    dsimp only at h
    simp only [inv_mul_cancel₀ (criticalCount_pos m).ne'] at h
    simpa only [semicircleFreeConvolutionMeasure_real_Ioi_eq_Ici] using h
  · exact hVariance m ((le_max_right _ _).trans hm) x hx

theorem exists_smallSupport_closedDysonCountMoment_logSquare_bounds :
    ∃ (K : ℕ) (C : ℝ),2 ≤ K ∧ 0 < C ∧ ∀ (m : ℕ),K ≤ m+1 →
      ∀ x : closedChamber (m+1),(∀ i,|x.val i| ≤ (1/200:ℝ)) →
        let N := criticalCount m
        let ν := semicircleFreeConvolutionMeasure (dysonEmpiricalLaw x.val : Measure ℝ)
          (dysonEmpiricalLaw_ne_zero x.val) zero_lt_one
        (∀ s : ℝ,|closedDysonCountMean N⁻¹ x s-N*ν.real (Ici s)| ≤ C*(Real.log N)^2) ∧
        (∀ s : ℝ,closedDysonCountVariance N⁻¹ x s ≤ C*(Real.log N)^2) := by
  obtain ⟨K,E,V,hK,hE,hV,hBounds⟩ := exists_smallSupport_closedDysonCountMoment_bounds
  refine ⟨K,max (4*E) V,hK,lt_max_of_lt_right hV,?_⟩
  intro m hm x hx N ν
  obtain ⟨hMean,hVariance⟩ := hBounds m hm x hx
  have hNP : (2:ℝ) ≤ N := by
    dsimp only [N,criticalCount]
    exact_mod_cast hK.trans hm
  have hLogSq := smallSupport_variance_logSquare_lower hNP
  constructor
  · intro s
    apply (hMean s).trans
    have hELog := mul_le_mul_of_nonneg_left hLogSq (by positivity : 0 ≤ 4*E)
    have hMax := mul_le_mul_of_nonneg_right (le_max_left (4*E) V) (sq_nonneg (Real.log N))
    nlinarith only [hELog,hMax]
  · intro s
    exact (hVariance s).trans (mul_le_mul_of_nonneg_right (le_max_right (4*E) V) (sq_nonneg (Real.log N)))

/-- Actual simultaneous finite classical-location brackets follow from
the proved moment estimates, with no source separation premise. -/
theorem exists_smallSupport_closedDyson_quantileBand_bound :
    ∃ (K : ℕ) (E V : ℝ),2 ≤ K ∧ 0 < E ∧ 0 < V ∧ ∀ (m : ℕ),K ≤ m+1 →
      ∀ x : closedChamber (m+1),(∀ i,|x.val i| ≤ (1/200:ℝ)) →
      ∀ (padding : ℕ) (δ : ℝ),0 ≤ δ →
        let N := criticalCount m
        let ν := semicircleFreeConvolutionMeasure (dysonEmpiricalLaw x.val : Measure ℝ)
          (dysonEmpiricalLaw_ne_zero x.val) zero_lt_one
        dysonMotionMeasure N⁻¹ x {y | ¬∀ i : Fin (m+1),
          finiteClassicalLocation ν (m+1) ((i.val:ℤ)+1+(padding:ℤ))-(δ:EReal) ≤ (y i.rev:EReal) ∧
          (y i.rev:EReal) ≤ finiteClassicalLocation ν (m+1) ((i.val:ℤ)+1-(padding:ℤ))+(δ:EReal)} ≤
            ENNReal.ofReal (2*N*Real.exp (V*(Real.log N)^2+E-(padding:ℝ)-1/2)) := by
  obtain ⟨K,E,V,hK,hE,hV,hBounds⟩ := exists_smallSupport_closedDysonCountMoment_bounds
  refine ⟨K,E,V,hK,hE,hV,?_⟩
  intro m hm x hx padding δ hδ N ν
  obtain ⟨hMean,hVariance⟩ := hBounds m hm x hx
  have hNZ : ((m+1:ℕ):ℝ) ≠ 0 := by positivity
  have hMass : ((m+1:ℕ):ℝ)/((m+1:ℕ):ℝ)=1 := div_self hNZ
  have hMass' : ((m:ℝ)+1)/((m:ℝ)+1)=1 := div_self (by positivity)
  have hMean' : ∀ s : ℝ,
      let M := ((m+1:ℕ):ℝ)/((m+1:ℕ):ℝ)
      let hM : 0 < M := div_pos (by positivity) (by positivity)
      let ν' := semicircleFreeConvolutionMeasure (M.toNNReal • (dysonEmpiricalLaw x.val : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero x.val hM) zero_lt_one
      |closedDysonCountMean N⁻¹ x s-((m+1:ℕ):ℝ)*ν'.real (Ici s)| ≤ E := by
    intro s
    simpa only [hMass,hMass',Real.toNNReal_one,one_smul,N,criticalCount,Nat.cast_add,Nat.cast_one] using hMean s
  have h := closedDyson_empirical_finiteClassicalLocation_band_tail_of_count_control
    (m:=m) (k:=m+1) (by omega) (by omega) (inv_pos.mpr (criticalCount_pos m)) zero_lt_one
    x padding hδ hMean' hVariance
  simpa only [hMass,hMass',Real.toNNReal_one,one_smul,N,criticalCount,Nat.cast_add,Nat.cast_one,ν] using h

end
end AggarwalHuang

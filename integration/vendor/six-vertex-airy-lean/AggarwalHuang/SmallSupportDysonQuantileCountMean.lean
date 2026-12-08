import AggarwalHuang.SmallSupportDysonQuantileSaddles
import AggarwalHuang.ContinuousDensityTail
import AggarwalHuang.SmallSupportDysonFreeConvolution

/-!
# The actual count-mean bound at upper-edge free-convolution quantiles
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped Interval

noncomputable section

set_option maxHeartbeats 1000000

theorem exists_smallSupport_countMean_nearEdge {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : StrictMono x) (hX : ∀ i, |x i| ≤ (1/100:ℝ)) :
    let N := criticalCount m
    let t := N⁻¹
    let hτ := mul_pos (inv_pos.mpr (criticalCount_pos m)) (criticalCount_pos m)
    let ρ := semicircleConvolutionDensity (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) hτ
    let ν := semicircleFreeConvolutionMeasure (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) hτ
    ∃ L E : ℝ, L < E ∧ (∀ y ≥ E, ρ y = 0) ∧
      (∀ y ∈ Icc L E, 1/(Real.sqrt 30*Real.pi)*Real.sqrt (E-y) ≤ ρ y ∧
        ρ y ≤ (Real.sqrt 3/Real.pi)*Real.sqrt (E-y)) ∧
      1/2 < ∫ y in L..E, ρ y ∧
      ∀ y ∈ Icc L E, E-y < (1/768:ℝ) → 200 ≤ N*ν.real (Ioi y) →
        |deformedDysonCountMean t x y-N*ν.real (Ioi y)| ≤ 3000000000 := by
  intro N t hτ ρ ν
  obtain ⟨a,b,v,ha,hb,hInside,_,hBM,hv,_,hZero,hMid⟩ := exists_smallSupport_dysonHeightGraph x hX
  let ξ (u : ℝ) := dysonGraphEdge t x u (v u)
  let L := ξ (-(3/4:ℝ))
  let E := dysonGraphEdge t x b 0
  have hN : 0 < N := criticalCount_pos m
  have ht : 0 < t := inv_pos.mpr hN
  have htN : t*N = 1 := inv_mul_cancel₀ hN.ne'
  have hEdgeMass : dysonHeightMass x b 0 = N := (dysonHeightMass_zero x b).trans hBM
  obtain ⟨f,hf,hfGraph,hfBounds,hfMass⟩ := exists_smallSupport_dysonDensity_of_heightGraph hX
    ha.2 hb hv hZero hMid hEdgeMass
  have hEb : ξ b = E := by dsimp only [ξ]; rw [hZero]
  have hBounds : ∀ y ∈ Icc L E,
      1/(Real.sqrt 30*Real.pi)*Real.sqrt (E-y) ≤ f y ∧
        f y ≤ (Real.sqrt 3/Real.pi)*Real.sqrt (E-y) := by
    simpa only [hZero] using hfBounds
  have hMass : 1/2 < ∫ y in L..E, f y := by simpa only [hZero] using hfMass
  have hMono := strictMonoOn_dysonGraphEdge_along x ht hInside hv (by
    intro u hu
    simpa only [t,N,inv_inv] using hMid u hu)
  have hl : -(3/4:ℝ) ∈ Icc a b := ⟨by linarith only [ha.2],by linarith only [hb.1]⟩
  have hb' : b ∈ Icc a b := ⟨by linarith only [ha.2,hb.1],le_rfl⟩
  have hLE : L < E := by
    rw [← hEb]
    exact hMono hl hb' (by linarith only [hb.1])
  have hρGraph (u : ℝ) (hu : u ∈ Icc (-(3/4:ℝ)) b) : ρ (ξ u) = v u/Real.pi := by
    have hGraph : 0 ≤ v u ∧ (∀ i, 0 < dysonDistanceSq (u-x i) (v u)) ∧
        dysonHeightMass x u (v u) = t⁻¹ := by
      rcases hu.2.eq_or_lt with hEq | hLt
      · rw [hEq,hZero]
        refine ⟨le_rfl,fun i => ?_,?_⟩
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr (hInside i).2)) (sq_nonneg _)
        · simpa only [t,N,inv_inv] using hEdgeMass
      · have hU : a < u := by linarith only [ha.2,hu.1]
        obtain ⟨hPos,hMass⟩ := hMid u ⟨hU,hLt⟩
        exact ⟨hPos.le,fun _ => add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hPos),
          by simpa only [t,N,inv_inv] using hMass⟩
    have h := semicircleConvolutionDensity_at_dysonGraphEdge x ht hGraph.1 hGraph.2.1 hGraph.2.2
    change ρ (ξ u) = v u/(t*N*Real.pi) at h
    rwa [htN,one_mul] at h
  have hρf : EqOn ρ f (Icc L E) := by
    intro y hy
    rcases hy.2.eq_or_lt with rfl | hyLt
    · rw [← hEb,hρGraph b ⟨by linarith only [hb.1],le_rfl⟩]
      exact (hfGraph b ⟨by linarith only [hb.1],le_rfl⟩).symm
    · obtain ⟨u,hu,hV,hM,hY⟩ := exists_smallSupport_saddle_of_graph_observation hX ha.2 hb
        hInside hv hZero hMid ⟨hy.1,hyLt⟩
      rw [hY,hρGraph u ⟨hu.1,hu.2.le⟩]
      exact (hfGraph u ⟨hu.1,hu.2.le⟩).symm
  have hAbove : ∀ y ≥ E, ρ y = 0 := by
    intro y hy
    exact semicircleConvolutionDensity_eq_zero_above_dysonEdge x ht
      (fun i => (hInside i).2) (by simpa only [t,N,inv_inv] using hEdgeMass) hy
  refine ⟨L,E,hLE,hAbove,fun y hy => ?_,?_,?_⟩
  · rw [hρf hy]
    exact hBounds y hy
  · rw [intervalIntegral.integral_congr (fun y hy => hρf (by rwa [uIcc_of_le hLE.le] at hy))]
    exact hMass
  · intro y hy hNear hRank
    have hTail := semicircleFreeConvolutionMeasure_tail_eq_density_integral
      (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x) hτ
      (ae_bound_dysonEmpiricalLaw hX) hy.2 hAbove
    change ν.real (Ioi y) = ∫ z in y..E, ρ z at hTail
    have hTailf : ν.real (Ioi y) = ∫ z in y..E, f z := hTail.trans
      (intervalIntegral.integral_congr fun z hz => hρf
        ⟨hy.1.trans (by rw [uIcc_of_le hy.2] at hz; exact hz.1),
          by rw [uIcc_of_le hy.2] at hz; exact hz.2⟩)
    have hRank' : 200 ≤ N*(∫ z in y..E, f z) := by rwa [← hTailf]
    exact smallSupport_countMean_bound_of_graph_quantile hx hX ha.2 hb hInside hv hZero hMid
      hEdgeMass hf hBounds hy hNear hRank'

end

end AggarwalHuang

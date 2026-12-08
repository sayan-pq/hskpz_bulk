import AggarwalHuang.SmallSupportDysonQuantileHeight
import AggarwalHuang.SmallSupportDysonDensity

/-!
# Positive saddles associated with the upper-half density quantiles
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped Interval

noncomputable section

theorem exists_smallSupport_saddle_of_graph_observation {m : ℕ} {x : Fin (m+1) → ℝ}
    (hX : ∀ i, |x i| ≤ (1/100:ℝ)) {a b : ℝ} {v : ℝ → ℝ}
    (ha : a ≤ -(99/100:ℝ)) (hb : b ∈ Icc (99/100:ℝ) (101/100:ℝ))
    (hInside : ∀ i, x i ∈ Ioo a b) (hv : Continuous v) (hZero : v b = 0)
    (hMid : ∀ u ∈ Ioo a b, 0 < v u ∧ dysonHeightMass x u (v u) = criticalCount m)
    {y : ℝ}
    (hy : y ∈ Ico (dysonGraphEdge (criticalCount m)⁻¹ x (-(3/4:ℝ)) (v (-(3/4:ℝ))))
      (dysonGraphEdge (criticalCount m)⁻¹ x b 0)) :
    ∃ u ∈ Ico (-(3/4:ℝ)) b, 0 < v u ∧
      dysonHeightMass x u (v u) = criticalCount m ∧
      y = dysonGraphEdge (criticalCount m)⁻¹ x u (v u) := by
  let l : ℝ := -(3/4:ℝ)
  let ξ (u : ℝ) := dysonGraphEdge (criticalCount m)⁻¹ x u (v u)
  have hlb : l < b := by dsimp only [l]; linarith only [hb.1]
  have hD (u : ℝ) (hu : u ∈ Icc l b) (i : Fin (m+1)) :
      0 < dysonDistanceSq (u-x i) (v u) := by
    rcases hu.2.eq_or_lt with hEq | hLt
    · rw [hEq,hZero]
      exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr (hInside i).2)) (sq_nonneg _)
    · have hPos := (hMid u ⟨by have h := hu.1; dsimp only [l] at h; linarith only [ha,h],hLt⟩).1
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hPos)
  have hCont : ContinuousOn ξ (Icc l b) := by
    have hTerm (i : Fin (m+1)) : ContinuousOn
        (fun u => (u-x i) / dysonDistanceSq (u-x i) (v u)) (Icc l b) := by
      exact (continuousOn_id.sub continuousOn_const).div
        (((continuousOn_id.sub continuousOn_const).pow 2).add (hv.continuousOn.pow 2))
        (fun u hu => (hD u hu i).ne')
    have hSum : ContinuousOn
        (fun u => ∑ i, (u-x i) / dysonDistanceSq (u-x i) (v u)) (Icc l b) :=
      continuousOn_finsetSum _ (fun i _ => hTerm i)
    have hScaled := (continuousOn_const (c := (criticalCount m)⁻¹)).mul hSum
    exact continuousOn_id.add hScaled
  have hEnd : ξ b = dysonGraphEdge (criticalCount m)⁻¹ x b 0 := by dsimp only [ξ]; rw [hZero]
  obtain ⟨u,hu,hEq⟩ := intermediate_value_Icc hlb.le hCont
    (show y ∈ Icc (ξ l) (ξ b) from ⟨hy.1,hy.2.le.trans_eq hEnd.symm⟩)
  have huLt : u < b := by
    rcases hu.2.eq_or_lt with rfl | huLt
    · have hBad := hy.2
      rw [← hEnd,hEq] at hBad
      exact (lt_irrefl _ hBad).elim
    · exact huLt
  have huA : a < u := by have h := hu.1; dsimp only [l] at h; linarith only [ha,h]
  obtain ⟨hV,hM⟩ := hMid u ⟨huA,huLt⟩
  exact ⟨u,⟨hu.1,huLt⟩,hV,hM,hEq.symm⟩

theorem smallSupport_countMean_bound_of_graph_quantile {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : StrictMono x) (hX : ∀ i, |x i| ≤ (1/100:ℝ)) {a b : ℝ} {v f : ℝ → ℝ}
    (ha : a ≤ -(99/100:ℝ)) (hb : b ∈ Icc (99/100:ℝ) (101/100:ℝ))
    (hInside : ∀ i, x i ∈ Ioo a b) (hv : Continuous v) (hZero : v b = 0)
    (hMid : ∀ u ∈ Ioo a b, 0 < v u ∧ dysonHeightMass x u (v u) = criticalCount m)
    (hEdgeMass : dysonHeightMass x b 0 = criticalCount m)
    (hf : Continuous f)
    (hDensity : ∀ z ∈ Icc
      (dysonGraphEdge (criticalCount m)⁻¹ x (-(3/4:ℝ)) (v (-(3/4:ℝ))))
      (dysonGraphEdge (criticalCount m)⁻¹ x b 0),
      1/(Real.sqrt 30*Real.pi)*Real.sqrt (dysonGraphEdge (criticalCount m)⁻¹ x b 0-z) ≤ f z ∧
      f z ≤ (Real.sqrt 3/Real.pi)*Real.sqrt (dysonGraphEdge (criticalCount m)⁻¹ x b 0-z))
    {y : ℝ}
    (hy : y ∈ Icc
      (dysonGraphEdge (criticalCount m)⁻¹ x (-(3/4:ℝ)) (v (-(3/4:ℝ))))
      (dysonGraphEdge (criticalCount m)⁻¹ x b 0))
    (hNear : dysonGraphEdge (criticalCount m)⁻¹ x b 0-y < (1/768:ℝ))
    (hRank : 200 ≤ criticalCount m*(∫ z in y..dysonGraphEdge (criticalCount m)⁻¹ x b 0, f z)) :
    let N := criticalCount m
    let ν := semicircleFreeConvolutionMeasure (dysonEmpiricalLaw x : Measure ℝ)
      (dysonEmpiricalLaw_ne_zero x) (mul_pos (inv_pos.mpr (criticalCount_pos m)) (criticalCount_pos m))
    |deformedDysonCountMean N⁻¹ x y-N*ν.real (Ioi y)| ≤ 3000000000 := by
  intro N ν
  have hN : 0 < N := criticalCount_pos m
  have hyLt : y < dysonGraphEdge N⁻¹ x b 0 := by
    rcases hy.2.eq_or_lt with hEq | hLt
    · rw [hEq,intervalIntegral.integral_same,mul_zero] at hRank
      norm_num at hRank
    · exact hLt
  obtain ⟨u,hu,hV,hMass,hY⟩ := exists_smallSupport_saddle_of_graph_observation hX ha hb
    hInside hv hZero hMid ⟨hy.1,hyLt⟩
  obtain ⟨hU,hSmall,hHeight⟩ := smallSupport_quantile_saddle_conditions hX hb
    ⟨hu.1,hu.2.le⟩ hV hMass hEdgeMass rfl hY hNear
  have hB : Real.sqrt 3/Real.pi ≤ 1 := by
    apply (div_le_one Real.pi_pos).mpr
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    have hRoot : Real.sqrt 3 ≤ 2 := by nlinarith only [hs,Real.sqrt_nonneg 3]
    linarith only [hRoot,Real.pi_gt_three]
  have hTail := edgeMass_le_dysonHeight_cube hf hV.le hB hDensity hy hHeight
  have hTail' := mul_le_mul_of_nonneg_left hTail hN.le
  have hNv : 1 ≤ N*(v u)^3 := by
    change 200 ≤ N*(∫ z in y..dysonGraphEdge N⁻¹ x b 0, f z) at hRank
    nlinarith only [hRank,hTail']
  have h := abs_smallSupport_dysonCountMean_sub_freeMass_le hx hX hU hV hSmall hMass hNv
  dsimp only at h
  rwa [← hY] at h

end

end AggarwalHuang

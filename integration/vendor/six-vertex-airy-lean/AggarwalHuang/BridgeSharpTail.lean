import AggarwalHuang.BridgeDyadicApproximation

/-!
# Nearly sharp Gaussian norm tails for a unit Brownian bridge

The finite interpolation is controlled by its Gaussian vertex values.
The higher-level midpoint coefficients have an arbitrarily small
contribution to the norm once the starting level is large.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory SixVertexJams.Brownian
open scoped Topology ENNReal

noncomputable section

private def noiseScale (n : ℕ) : ℝ := splitAmplitude n / 2 * levelNoiseBound n

private theorem norm_centeredInterpolation_error_le (m : ℕ) (ω : NoiseSpace)
    (hConv : Tendsto (fun n => brownianApprox n ω) atTop (𝓝 (brownianUnitSample ω)))
    {Q : ℝ} (hQ : 0 ≤ Q)
    (hCut : ∀ n (i : Fin (2^n)), |ω (freshIndex n i)| ≤ Q * levelNoiseBound n) :
    ‖bridgeFromBrownian (brownianUnitSample ω) - dyadicBridgeApprox m ω‖ ≤
      2 * Q * ∑' n, noiseScale (n+m) := by
  let d (n : ℕ) := Q * noiseScale n
  have hd (n : ℕ) : dist (brownianApprox n ω) (brownianApprox n.succ ω) ≤ d n := by
    rw [dist_comm, dist_eq_norm]
    have h := norm_brownianApprox_succ_sub_le n ω
      (mul_nonneg hQ (show 0 ≤ levelNoiseBound n by unfold levelNoiseBound; positivity)) (hCut n)
    exact h.trans_eq (by dsimp only [d, noiseScale]; ring)
  have hS : Summable d := summable_level_increments.mul_left _
  have hh := dist_le_tsum_of_dist_le_of_tendsto d hd hS hConv m
  rw [dist_comm, dist_eq_norm] at hh
  simp only [d, tsum_mul_left] at hh
  have hsub : bridgeFromBrownian (brownianUnitSample ω) - dyadicBridgeApprox m ω =
      bridgeFromBrownian (brownianUnitSample ω - brownianApprox m ω) := by
    ext t
    simp only [dyadicBridgeApprox, ContinuousMap.sub_apply, bridgeFromBrownian_apply]
    ring
  rw [hsub]
  exact (norm_bridgeFromBrownian_le _).trans ((mul_le_mul_of_nonneg_left hh (by norm_num)).trans_eq (by
    simp only [mul_assoc, add_comm m]))

/-- For any exponent strictly below the sharp exponent 2, the unit
bridge sup norm has a uniform Gaussian tail bound. -/
theorem exists_brownianUnitBridgeMeasure_nearSharpTail {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    ∃ C > 0, ∀ R ≥ 0, brownianUnitBridgeMeasure {p | R < ‖p‖} ≤
      ENNReal.ofReal (C * Real.exp (-2*(1-η)^2*R^2)) := by
  have hL := tendsto_sum_nat_add noiseScale
  obtain ⟨M, hM⟩ := (hL.eventually (gt_mem_nhds (div_pos hη (by norm_num : (0:ℝ)<6)))).exists
  have hS : 6 * (∑' n, noiseScale (n+M)) ≤ η := by linarith only [hM.le]
  let p := bridgeFromBrownian ∘ brownianUnitSample
  have hp : AEMeasurable p normalProduct :=
    continuous_bridgeFromBrownian.measurable.comp_aemeasurable aemeasurable_brownianUnitSample
  have hmap : normalProduct.map p = brownianUnitBridgeMeasure := by
    unfold brownianUnitBridgeMeasure brownianUnitMeasure
    exact (AEMeasurable.map_map_of_aemeasurable continuous_bridgeFromBrownian.measurable.aemeasurable
      aemeasurable_brownianUnitSample).symm
  let D := (1 - expLevelRatio 3)⁻¹
  have hD : D ≠ ∞ := ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (expLevelRatio_lt_one le_rfl)).ne'
  let C₁ := 2 * ((2^M+1 : ℕ) : ℝ)
  let C₂ := 2 * D.toReal
  let C := max (C₁+C₂) (Real.exp 2)
  refine ⟨C, (Real.exp_pos _).trans_le (le_max_right _ _), ?_⟩
  intro R hR
  let E : Set UnitPath := {f | R < ‖f‖}
  have hE : MeasurableSet E := measurableSet_lt measurable_const continuous_norm.measurable
  have hα : 0 ≤ 1-η := sub_nonneg.mpr hη'.le
  have hα' : 1-η ≤ 1 := by linarith only [hη]
  have hc : (1-η)^2 ≤ 1 := by simpa using pow_le_pow_left₀ hα hα' 2
  by_cases hR' : 1 ≤ R
  · let Q := 3*R
    let U : Set NoiseSpace := (⋃ n, expBadLevel Q n)
    let V (i : Fin (2^M+1)) := {ω : NoiseSpace | (1-η)*R < |p ω (dyadicBridgeNode M i)|}
    let W : Set NoiseSpace := U ∪ ⋃ i, V i
    have hSub : (p ⁻¹' E) ≤ᵐ[normalProduct] W := by
      filter_upwards [ae_tendsto_brownianUnitSample, ae_dyadicBridgeApprox_nodes M] with ω hConv hNodes
      intro hω
      by_contra hn
      have hQ : 0 ≤ Q := mul_nonneg (by norm_num) hR
      have hCut (n : ℕ) (i : Fin (2^n)) : |ω (freshIndex n i)| ≤ Q*levelNoiseBound n :=
        le_of_not_gt (fun h => by
          have hn' : ω ∈ expBadLevel Q n := mem_iUnion.mpr ⟨i,h⟩
          exact hn (Or.inl (mem_iUnion.mpr ⟨n,hn'⟩)))
      have hNode (i : Fin (2^M+1)) : |dyadicBridgeApprox M ω (dyadicBridgeNode M i)| ≤ (1-η)*R := by
        rw [hNodes i]
        exact le_of_not_gt (fun h => by
          have hi : ω ∈ V i := h
          exact hn (Or.inr (mem_iUnion.mpr ⟨i,hi⟩)))
      have hA := norm_dyadicBridgeApprox_le_of_nodes M ω (mul_nonneg hα hR) hNode
      have hB := norm_centeredInterpolation_error_le M ω hConv hQ hCut
      have hB' : ‖p ω-dyadicBridgeApprox M ω‖ ≤ η*R := hB.trans (by
        have h := mul_le_mul_of_nonneg_right hS hR
        dsimp only [Q] at *
        nlinarith only [h])
      have he : p ω = (p ω-dyadicBridgeApprox M ω) + dyadicBridgeApprox M ω :=
        (sub_add_cancel _ _).symm
      change R < ‖p ω‖ at hω
      rw [he] at hω
      have hh := (norm_add_le _ _).trans (add_le_add hB' hA)
      linarith only [hω,hh]
    have hV (i : Fin (2^M+1)) :
        normalProduct (V i) ≤ ENNReal.ofReal (2*Real.exp (-2*((1-η)*R)^2)) := by
      let J : Set UnitPath := {f | (1-η)*R < |f (dyadicBridgeNode M i)|}
      have hJ : MeasurableSet J := measurableSet_lt measurable_const
        (continuous_eval_const _).measurable.abs
      change normalProduct (p ⁻¹' J) ≤ _
      rw [← Measure.map_apply_of_aemeasurable hp hJ, hmap]
      exact brownianUnitBridgeMeasure_eval_tail _ (mul_nonneg hα hR)
    have hVU : normalProduct (⋃ i,V i) ≤ ENNReal.ofReal (C₁ * Real.exp (-2*(1-η)^2*R^2)) := by
      refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun i _ => hV i).trans_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_pow]
      dsimp only [C₁]
      ring_nf
    have hU : normalProduct U ≤ ENNReal.ofReal (C₂ * Real.exp (-2*(1-η)^2*R^2)) := by
      have h3 : 3 ≤ Q := by dsimp only [Q]; linarith only [hR']
      have h1 : 1 ≤ Q := (by norm_num : (1:ℝ) ≤ 3).trans h3
      let F := ENNReal.ofReal (2*Real.exp (-(Q^2)/2))
      have hb (n : ℕ) : normalProduct (expBadLevel Q n) ≤ F * expLevelRatio Q ^ n := by
        have h := expBadLevel_mass_le (zero_le_one.trans h1) h1 n
        simpa only [F, show Q^2 / 2 - Q*Q = -(Q^2)/2 by ring] using h
      have hbound := (measure_iUnion_le (fun n => expBadLevel Q n)).trans (ENNReal.tsum_le_tsum hb)
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric] at hbound
      have hmono : expLevelRatio Q ≤ expLevelRatio 3 := by
        unfold expLevelRatio
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [h3]))) _
      refine hbound.trans ((mul_le_mul_right (ENNReal.inv_le_inv.mpr (tsub_le_tsub_left hmono 1)) _).trans ?_)
      change ENNReal.ofReal (2 * Real.exp (-(Q^2)/2)) * D ≤ _
      rw [← ENNReal.ofReal_toReal hD, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hpow := mul_le_mul_of_nonneg_right hc (sq_nonneg R)
      dsimp only [C₂,Q]
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hpow]))
        (by positivity)
    change brownianUnitBridgeMeasure E ≤ _
    rw [← hmap, Measure.map_apply_of_aemeasurable hp hE]
    refine ((measure_mono_ae hSub).trans (measure_union_le _ _)).trans ((add_le_add hU hVU).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      ((add_comm _ _).le.trans (le_max_left _ _)) (Real.exp_nonneg _))
  · have hR2 : R^2 ≤ 1 := by simpa using pow_le_pow_left₀ hR (le_of_not_ge hR') 2
    have hpow := mul_le_mul_of_nonneg_right hc (sq_nonneg R)
    have hOne : 1 ≤ C * Real.exp (-2*(1-η)^2*R^2) := by
      calc
        _ ≤ Real.exp 2 * Real.exp (-2*(1-η)^2*R^2) := by
          rw [← Real.exp_add]
          exact Real.exp_zero.ge.trans (Real.exp_le_exp.mpr (by linarith only [hpow,hR2]))
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
    exact (prob_le_one : brownianUnitBridgeMeasure E ≤ 1).trans
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hOne)

end

end AggarwalHuang

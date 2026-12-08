import AggarwalHuang.SmallSupportDysonExtremeVariance

/-!
# Variance caps beyond the two microscopic support cutoffs

The actual count mean is antitone in its observation threshold. The
mean cap at the right cutoff therefore controls every larger threshold.
Reflection supplies the complement mean at the left cutoff and controls
every smaller threshold.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Dyson

noncomputable section

theorem antitone_deformedDysonCountMean {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) : Antitone (deformedDysonCountMean t x.val) := by
  let μ := dysonMotionMeasure t (⟨x.val,x.property.monotone⟩ : closedChamber n)
  haveI : IsProbabilityMeasure μ := dysonMotionMeasure_isProbability ht _
  have hI (s : ℝ) : Integrable (fun y : Fin n → ℝ => (gueCountAbove s y:ℝ)) μ := by
    simpa only [dysonCountIn_Ioi] using
      (memLp_real_dysonCountIn μ (measurableSet_Ioi (a := s))).integrable (by norm_num)
  intro s r hsr
  rw [← integral_gueCountAbove_eq_deformedDysonCountMean hn ht x r,
    ← integral_gueCountAbove_eq_deformedDysonCountMean hn ht x s]
  apply integral_mono (hI r) (hI s)
  intro y
  have hCount : gueCountAbove r y ≤ gueCountAbove s y := by
    unfold gueCountAbove
    apply Finset.sum_le_sum
    intro i _
    by_cases hri : r < y i
    · simp [hri,hsr.trans_lt hri]
    · rw [if_neg hri]
      exact Nat.zero_le _
  change (gueCountAbove r y:ℝ) ≤ (gueCountAbove s y:ℝ)
  exact_mod_cast hCount

/-- Reflection gives a finite cap for the expected count below the
left microscopic cutoff. -/
theorem smallSupport_dysonCountComplementMean_left_microscopic_edgeCutoff_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hxStrict : StrictMono x) (hx : ∀ i,|x i| ≤ (1/100:ℝ)) {a : ℝ}
    (ha : a ∈ Icc (-(101/100:ℝ)) (-(99/100:ℝ)))
    (hMass : dysonHeightMass x a 0=criticalCount m)
    (hSmall : 30*(criticalCount m)^(-(2/3:ℝ)) < 1/768) :
    criticalCount m-deformedDysonCountMean (criticalCount m)⁻¹ x
      (dysonGraphEdge (criticalCount m)⁻¹ x a 0+30*(criticalCount m)^(-(2/3:ℝ))) ≤
      3000000000+(30:ℝ)^(3/2:ℝ) := by
  have ha' : -a ∈ Icc (99/100:ℝ) (101/100:ℝ) :=
    ⟨by linarith only [ha.2],by linarith only [ha.1]⟩
  have hMass' : dysonHeightMass (reflectDysonSource x) (-a) 0=criticalCount m := by
    rw [dysonHeightMass_reflectDysonSource]
    exact hMass
  have h := smallSupport_dysonCountMean_microscopic_edgeCutoff_le
    (strictMono_reflectDysonSource hxStrict) (abs_reflectDysonSource_le hx) ha' hMass' hSmall
  rw [deformedDysonCountMean_reflectDysonSource (by omega : 1 ≤ m+1)
    (inv_pos.mpr (criticalCount_pos m)) (⟨x,hxStrict⟩ : strictChamber (m+1)),
    dysonGraphEdge_reflectDysonSource] at h
  simpa only [neg_sub,sub_neg_eq_add,add_comm,criticalCount,Nat.cast_add,Nat.cast_one] using h

/-- Every threshold beyond the right microscopic cutoff has the same
absolute count variance cap. -/
theorem smallSupport_dysonCountVariance_of_rightCutoff_le {m : ℕ} (hm : 1 ≤ m)
    {x : Fin (m+1) → ℝ} (hxStrict : StrictMono x) (hx : ∀ i,|x i| ≤ (1/100:ℝ)) {b s : ℝ}
    (hb : b ∈ Icc (99/100:ℝ) (101/100:ℝ))
    (hMass : dysonHeightMass x b 0=criticalCount m)
    (hSmall : 30*(criticalCount m)^(-(2/3:ℝ)) < 1/768)
    (hs : dysonGraphEdge (criticalCount m)⁻¹ x b 0-30*(criticalCount m)^(-(2/3:ℝ)) ≤ s) :
    deformedDysonCountVariance (criticalCount m)⁻¹ x s ≤ 3000000000+(30:ℝ)^(3/2:ℝ) := by
  have ht := inv_pos.mpr (criticalCount_pos m)
  have hVar := (deformedDysonCountVariance_le_min_trace (by omega : 2 ≤ m+1) ht hxStrict s).trans
    (min_le_left _ _)
  have hMean := antitone_deformedDysonCountMean (by omega : 1 ≤ m+1) ht
    (⟨x,hxStrict⟩ : strictChamber (m+1)) hs
  exact hVar.trans (hMean.trans (smallSupport_dysonCountMean_microscopic_edgeCutoff_le
    hxStrict hx hb hMass hSmall))

/-- Every threshold beyond the left microscopic cutoff has the same
absolute variance cap through the complement-count mean. -/
theorem smallSupport_dysonCountVariance_of_le_leftCutoff {m : ℕ} (hm : 1 ≤ m)
    {x : Fin (m+1) → ℝ} (hxStrict : StrictMono x) (hx : ∀ i,|x i| ≤ (1/100:ℝ)) {a s : ℝ}
    (ha : a ∈ Icc (-(101/100:ℝ)) (-(99/100:ℝ)))
    (hMass : dysonHeightMass x a 0=criticalCount m)
    (hSmall : 30*(criticalCount m)^(-(2/3:ℝ)) < 1/768)
    (hs : s ≤ dysonGraphEdge (criticalCount m)⁻¹ x a 0+30*(criticalCount m)^(-(2/3:ℝ))) :
    deformedDysonCountVariance (criticalCount m)⁻¹ x s ≤ 3000000000+(30:ℝ)^(3/2:ℝ) := by
  have ht := inv_pos.mpr (criticalCount_pos m)
  have hVar := (deformedDysonCountVariance_le_min_trace (by omega : 2 ≤ m+1) ht hxStrict s).trans
    (min_le_right _ _)
  have hMean := antitone_deformedDysonCountMean (by omega : 1 ≤ m+1) ht
    (⟨x,hxStrict⟩ : strictChamber (m+1)) hs
  have hComp := smallSupport_dysonCountComplementMean_left_microscopic_edgeCutoff_le
    hxStrict hx ha hMass hSmall
  have hVar' : deformedDysonCountVariance (criticalCount m)⁻¹ x s ≤
      criticalCount m-deformedDysonCountMean (criticalCount m)⁻¹ x s := by
    simpa only [criticalCount,Nat.cast_add,Nat.cast_one,deformedDysonCountMean] using hVar
  exact hVar'.trans ((sub_le_sub_left hMean _).trans hComp)

end
end AggarwalHuang

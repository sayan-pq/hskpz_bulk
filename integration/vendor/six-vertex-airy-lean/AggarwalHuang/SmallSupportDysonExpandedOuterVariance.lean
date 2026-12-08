import AggarwalHuang.SmallSupportDysonOuterVariance

/-!
# Actual variance caps on the doubled microscopic outer bands

The near-edge contour sector is applied at depth twice the natural
microscopic cutoff.  The true mean estimate at this enlarged cutoff,
monotonicity of the actual count mean, and reflection give uniform
variance bounds on both complete outer bands.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open SixVertexJams.Dyson
open scoped Topology

noncomputable section

theorem expanded_microscopic_edgeCutoff_rpow {N : ℝ} (hN : 0 < N) :
    let δ := 60*N^(-(2/3:ℝ))
    0 < δ ∧ 1 ≤ N*(δ/30)^(3/2:ℝ) ∧ N*δ^(3/2:ℝ)=(60:ℝ)^(3/2:ℝ) := by
  intro δ
  have hPower : (N^(-(2/3:ℝ)))^(3/2:ℝ)=N⁻¹ := by
    rw [← Real.rpow_mul hN.le]
    norm_num [Real.rpow_neg_one]
  have hScale := (microscopic_edgeCutoff_rpow hN).2.1
  have hRadius : 30*N^(-(2/3:ℝ))/30 ≤ δ/30 := by
    dsimp only [δ]
    have hPow := Real.rpow_nonneg hN.le (-(2/3:ℝ))
    nlinarith only [hPow]
  refine ⟨by dsimp only [δ]; positivity,?_,?_⟩
  · rw [← hScale]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hRadius (by norm_num)) hN.le
  · dsimp only [δ]
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 60) (Real.rpow_nonneg hN.le _),hPower]
    field_simp

theorem smallSupport_dysonCountMean_expanded_edgeCutoff_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hxStrict : StrictMono x) (hx : ∀ i,|x i| ≤ (1/100:ℝ)) {b : ℝ}
    (hb : b ∈ Icc (99/100:ℝ) (101/100:ℝ))
    (hMass : dysonHeightMass x b 0=criticalCount m)
    (hSmall : 60*(criticalCount m)^(-(2/3:ℝ)) < 1/768) :
    deformedDysonCountMean (criticalCount m)⁻¹ x
      (dysonGraphEdge (criticalCount m)⁻¹ x b 0-60*(criticalCount m)^(-(2/3:ℝ))) ≤
      3000000000+(60:ℝ)^(3/2:ℝ) := by
  obtain ⟨hδ,hScale,hMassScale⟩ := expanded_microscopic_edgeCutoff_rpow (criticalCount_pos m)
  have h := smallSupport_dysonCountMean_edgeCutoff_le hxStrict hx hb hMass hδ hSmall hScale
  rwa [hMassScale] at h

theorem smallSupport_dysonCountComplementMean_left_expanded_edgeCutoff_le {m : ℕ}
    {x : Fin (m+1) → ℝ} (hxStrict : StrictMono x) (hx : ∀ i,|x i| ≤ (1/100:ℝ)) {a : ℝ}
    (ha : a ∈ Icc (-(101/100:ℝ)) (-(99/100:ℝ)))
    (hMass : dysonHeightMass x a 0=criticalCount m)
    (hSmall : 60*(criticalCount m)^(-(2/3:ℝ)) < 1/768) :
    criticalCount m-deformedDysonCountMean (criticalCount m)⁻¹ x
      (dysonGraphEdge (criticalCount m)⁻¹ x a 0+60*(criticalCount m)^(-(2/3:ℝ))) ≤
      3000000000+(60:ℝ)^(3/2:ℝ) := by
  have ha' : -a ∈ Icc (99/100:ℝ) (101/100:ℝ) :=
    ⟨by linarith only [ha.2],by linarith only [ha.1]⟩
  have hMass' : dysonHeightMass (reflectDysonSource x) (-a) 0=criticalCount m := by
    rw [dysonHeightMass_reflectDysonSource]
    exact hMass
  have h := smallSupport_dysonCountMean_expanded_edgeCutoff_le
    (strictMono_reflectDysonSource hxStrict) (abs_reflectDysonSource_le hx) ha' hMass' hSmall
  rw [deformedDysonCountMean_reflectDysonSource (by omega : 1 ≤ m+1)
    (inv_pos.mpr (criticalCount_pos m)) (⟨x,hxStrict⟩ : strictChamber (m+1)),
    dysonGraphEdge_reflectDysonSource] at h
  simpa only [neg_sub,sub_neg_eq_add,add_comm,criticalCount,Nat.cast_add,Nat.cast_one] using h

theorem smallSupport_dysonCountVariance_of_rightExpandedCutoff_le {m : ℕ} (hm : 1 ≤ m)
    {x : Fin (m+1) → ℝ} (hxStrict : StrictMono x) (hx : ∀ i,|x i| ≤ (1/100:ℝ)) {b s : ℝ}
    (hb : b ∈ Icc (99/100:ℝ) (101/100:ℝ))
    (hMass : dysonHeightMass x b 0=criticalCount m)
    (hSmall : 60*(criticalCount m)^(-(2/3:ℝ)) < 1/768)
    (hs : dysonGraphEdge (criticalCount m)⁻¹ x b 0-60*(criticalCount m)^(-(2/3:ℝ)) ≤ s) :
    deformedDysonCountVariance (criticalCount m)⁻¹ x s ≤ 3000000000+(60:ℝ)^(3/2:ℝ) := by
  have ht := inv_pos.mpr (criticalCount_pos m)
  have hVar := (deformedDysonCountVariance_le_min_trace (by omega : 2 ≤ m+1) ht hxStrict s).trans
    (min_le_left _ _)
  have hMean := antitone_deformedDysonCountMean (by omega : 1 ≤ m+1) ht
    (⟨x,hxStrict⟩ : strictChamber (m+1)) hs
  exact hVar.trans (hMean.trans (smallSupport_dysonCountMean_expanded_edgeCutoff_le
    hxStrict hx hb hMass hSmall))

theorem smallSupport_dysonCountVariance_of_le_leftExpandedCutoff {m : ℕ} (hm : 1 ≤ m)
    {x : Fin (m+1) → ℝ} (hxStrict : StrictMono x) (hx : ∀ i,|x i| ≤ (1/100:ℝ)) {a s : ℝ}
    (ha : a ∈ Icc (-(101/100:ℝ)) (-(99/100:ℝ)))
    (hMass : dysonHeightMass x a 0=criticalCount m)
    (hSmall : 60*(criticalCount m)^(-(2/3:ℝ)) < 1/768)
    (hs : s ≤ dysonGraphEdge (criticalCount m)⁻¹ x a 0+60*(criticalCount m)^(-(2/3:ℝ))) :
    deformedDysonCountVariance (criticalCount m)⁻¹ x s ≤ 3000000000+(60:ℝ)^(3/2:ℝ) := by
  have ht := inv_pos.mpr (criticalCount_pos m)
  have hVar := (deformedDysonCountVariance_le_min_trace (by omega : 2 ≤ m+1) ht hxStrict s).trans
    (min_le_right _ _)
  have hMean := antitone_deformedDysonCountMean (by omega : 1 ≤ m+1) ht
    (⟨x,hxStrict⟩ : strictChamber (m+1)) hs
  have hComp := smallSupport_dysonCountComplementMean_left_expanded_edgeCutoff_le
    hxStrict hx ha hMass hSmall
  have hVar' : deformedDysonCountVariance (criticalCount m)⁻¹ x s ≤
      criticalCount m-deformedDysonCountMean (criticalCount m)⁻¹ x s := by
    simpa only [criticalCount,Nat.cast_add,Nat.cast_one,deformedDysonCountMean] using hVar
  exact hVar'.trans ((sub_le_sub_left hMean _).trans hComp)

theorem eventually_expanded_microscopic_edgeCutoff_small :
    ∀ᶠ n : ℕ in atTop,2 ≤ n ∧ 60*(n:ℝ)^(-(2/3:ℝ)) < 1/768 := by
  have hLim : Tendsto (fun n : ℕ => 60*(n:ℝ)^(-(2/3:ℝ))) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero,Function.comp_def] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2/3)).comp
        tendsto_natCast_atTop_atTop).const_mul 60)
  exact (eventually_ge_atTop (2:ℕ)).and (hLim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/768)))

/-- Both entire outer bands have an absolute variance cap. The depth is
exactly twice the cutoff `δ = 30 N^(-2/3)` used for the central integral. -/
theorem smallSupport_dysonExpandedOuter_variance_caps {m : ℕ} (hm : 1 ≤ m)
    {x : Fin (m+1) → ℝ} (hxStrict : StrictMono x) (hx : ∀ i,|x i| ≤ (1/100:ℝ))
    {El Er : ℝ}
    (hLeft : ∃ a ∈ Icc (-(101/100:ℝ)) (-(99/100:ℝ)),
      dysonHeightMass x a 0=criticalCount m ∧ dysonGraphEdge (criticalCount m)⁻¹ x a 0=El)
    (hRight : ∃ b ∈ Icc (99/100:ℝ) (101/100:ℝ),
      dysonHeightMass x b 0=criticalCount m ∧ dysonGraphEdge (criticalCount m)⁻¹ x b 0=Er)
    (hSmall : 60*(criticalCount m)^(-(2/3:ℝ)) < 1/768) :
    let δ := 30*(criticalCount m)^(-(2/3:ℝ))
    (∀ s,Er-2*δ ≤ s → deformedDysonCountVariance (criticalCount m)⁻¹ x s ≤
      3000000000+(60:ℝ)^(3/2:ℝ)) ∧
    (∀ s,s ≤ El+2*δ → deformedDysonCountVariance (criticalCount m)⁻¹ x s ≤
      3000000000+(60:ℝ)^(3/2:ℝ)) := by
  intro δ
  obtain ⟨a,ha,hMassA,hEl⟩ := hLeft
  obtain ⟨b,hb,hMassB,hEr⟩ := hRight
  have hDouble : 2*δ=60*(criticalCount m)^(-(2/3:ℝ)) := by dsimp only [δ]; ring
  constructor
  · intro s hs
    apply smallSupport_dysonCountVariance_of_rightExpandedCutoff_le hm hxStrict hx hb hMassB hSmall
    simpa only [hEr,← hDouble] using hs
  · intro s hs
    apply smallSupport_dysonCountVariance_of_le_leftExpandedCutoff hm hxStrict hx ha hMassA hSmall
    simpa only [hEl,← hDouble] using hs

theorem exists_smallSupport_dysonExpandedOuter_variance_cutoff :
    ∃ (K : ℕ),2 ≤ K ∧ ∀ (m : ℕ),K ≤ m+1 →
      ∀ {x : Fin (m+1) → ℝ},StrictMono x → (∀ i,|x i| ≤ (1/100:ℝ)) →
      ∀ {El Er : ℝ},
      (∃ a ∈ Icc (-(101/100:ℝ)) (-(99/100:ℝ)),
        dysonHeightMass x a 0=criticalCount m ∧ dysonGraphEdge (criticalCount m)⁻¹ x a 0=El) →
      (∃ b ∈ Icc (99/100:ℝ) (101/100:ℝ),
        dysonHeightMass x b 0=criticalCount m ∧ dysonGraphEdge (criticalCount m)⁻¹ x b 0=Er) →
      let δ := 30*(criticalCount m)^(-(2/3:ℝ))
      (∀ s,Er-2*δ ≤ s → deformedDysonCountVariance (criticalCount m)⁻¹ x s ≤
        3000000000+(60:ℝ)^(3/2:ℝ)) ∧
      (∀ s,s ≤ El+2*δ → deformedDysonCountVariance (criticalCount m)⁻¹ x s ≤
        3000000000+(60:ℝ)^(3/2:ℝ)) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp eventually_expanded_microscopic_edgeCutoff_small
  let K' := max K 2
  refine ⟨K',le_max_right _ _,?_⟩
  intro m hm x hxStrict hx El Er hLeft hRight
  have hN := hK (m+1) ((le_max_left _ _).trans hm)
  apply smallSupport_dysonExpandedOuter_variance_caps (by omega) hxStrict hx hLeft hRight
  simpa only [criticalCount,Nat.cast_add,Nat.cast_one] using hN.2

end
end AggarwalHuang

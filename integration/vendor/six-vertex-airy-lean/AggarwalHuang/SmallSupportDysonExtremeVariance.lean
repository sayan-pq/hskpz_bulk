import AggarwalHuang.SmallSupportDysonExtremeCount
import AggarwalHuang.DeformedDysonCountReflection

/-!
# Two actual extreme variance caps on a common support interval

The upper count cap transfers to the left edge through the actual
Dyson reflection law. Zero-height edge witnesses identify both cutoffs
with the endpoints used in the full variance integral.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Dyson

noncomputable section

/-- Reflection gives the actual lower extreme variance cap at the same
microscopic distance from a left zero-height edge. -/
theorem smallSupport_dysonCountVariance_left_microscopic_edgeCutoff_le {m : ℕ} (hm : 1 ≤ m)
    {x : Fin (m+1) → ℝ} (hxStrict : StrictMono x) (hx : ∀ i,|x i| ≤ (1/100:ℝ)) {a : ℝ}
    (ha : a ∈ Icc (-(101/100:ℝ)) (-(99/100:ℝ)))
    (hMass : dysonHeightMass x a 0=criticalCount m)
    (hSmall : 30*(criticalCount m)^(-(2/3:ℝ)) < 1/768) :
    deformedDysonCountVariance (criticalCount m)⁻¹ x
      (dysonGraphEdge (criticalCount m)⁻¹ x a 0+30*(criticalCount m)^(-(2/3:ℝ))) ≤
      3000000000+(30:ℝ)^(3/2:ℝ) := by
  let δ := 30*(criticalCount m)^(-(2/3:ℝ))
  have ha' : -a ∈ Icc (99/100:ℝ) (101/100:ℝ) :=
    ⟨by linarith only [ha.2],by linarith only [ha.1]⟩
  have hMass' : dysonHeightMass (reflectDysonSource x) (-a) 0=criticalCount m := by
    rw [dysonHeightMass_reflectDysonSource]
    exact hMass
  have h := smallSupport_dysonCountVariance_microscopic_edgeCutoff_le hm
    (strictMono_reflectDysonSource hxStrict) (abs_reflectDysonSource_le hx) ha' hMass' hSmall
  rw [deformedDysonCountVariance_reflectDysonSource (by omega : 2 ≤ m+1)
    (inv_pos.mpr (criticalCount_pos m)) (⟨x,hxStrict⟩ : strictChamber (m+1)),
    dysonGraphEdge_reflectDysonSource] at h
  simpa only [neg_sub,sub_neg_eq_add,add_comm] using h

/-- The two small-source support edges have uniformly positive width. -/
theorem smallSupport_dysonEdge_width_lower {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i,|x i| ≤ (1/100:ℝ)) {a b : ℝ}
    (ha : a ∈ Icc (-(101/100:ℝ)) (-(99/100:ℝ)))
    (hb : b ∈ Icc (99/100:ℝ) (101/100:ℝ))
    (hMassA : dysonHeightMass x a 0=criticalCount m)
    (hMassB : dysonHeightMass x b 0=criticalCount m) :
    (39/10:ℝ) ≤ dysonGraphEdge (criticalCount m)⁻¹ x b 0-
      dysonGraphEdge (criticalCount m)⁻¹ x a 0 := by
  have hLeft := abs_le.mp (smallSupport_dysonGraphEdge_offset_abs_le_closed hx hMassA)
  have hRight := abs_le.mp (smallSupport_dysonGraphEdge_offset_abs_le_closed hx hMassB)
  linarith only [hLeft.2,hRight.1,ha.2,hb.1]

/-- Both extreme variance caps and the nonempty truncated interval hold
for any pair of actual zero-height support endpoints. -/
theorem smallSupport_dysonExtreme_variance_caps {m : ℕ} (hm : 1 ≤ m)
    {x : Fin (m+1) → ℝ} (hxStrict : StrictMono x) (hx : ∀ i,|x i| ≤ (1/100:ℝ))
    {El Er : ℝ}
    (hLeft : ∃ a ∈ Icc (-(101/100:ℝ)) (-(99/100:ℝ)),
      dysonHeightMass x a 0=criticalCount m ∧ dysonGraphEdge (criticalCount m)⁻¹ x a 0=El)
    (hRight : ∃ b ∈ Icc (99/100:ℝ) (101/100:ℝ),
      dysonHeightMass x b 0=criticalCount m ∧ dysonGraphEdge (criticalCount m)⁻¹ x b 0=Er)
    (hSmall : 30*(criticalCount m)^(-(2/3:ℝ)) < 1/768) :
    let δ := 30*(criticalCount m)^(-(2/3:ℝ))
    0 < δ ∧ 2*δ ≤ Er-El ∧
      deformedDysonCountVariance (criticalCount m)⁻¹ x (El+δ) ≤ 3000000000+(30:ℝ)^(3/2:ℝ) ∧
      deformedDysonCountVariance (criticalCount m)⁻¹ x (Er-δ) ≤ 3000000000+(30:ℝ)^(3/2:ℝ) := by
  intro δ
  obtain ⟨a,ha,hMassA,hEl⟩ := hLeft
  obtain ⟨b,hb,hMassB,hEr⟩ := hRight
  have hδ : 0 < δ := (microscopic_edgeCutoff_rpow (criticalCount_pos m)).1
  have hWidth := smallSupport_dysonEdge_width_lower hx ha hb hMassA hMassB
  rw [hEl,hEr] at hWidth
  have hLow := smallSupport_dysonCountVariance_left_microscopic_edgeCutoff_le hm hxStrict hx ha hMassA hSmall
  have hHigh := smallSupport_dysonCountVariance_microscopic_edgeCutoff_le hm hxStrict hx hb hMassB hSmall
  rw [hEl] at hLow
  rw [hEr] at hHigh
  exact ⟨hδ,by linarith only [hWidth,hSmall],hLow,hHigh⟩

/-- A universal particle cutoff suffices simultaneously for the actual
left and right extreme variance caps at every small source. -/
theorem exists_smallSupport_dysonExtreme_variance_cutoff :
    ∃ (K : ℕ),2 ≤ K ∧ ∀ (m : ℕ),K ≤ m+1 →
      ∀ {x : Fin (m+1) → ℝ},StrictMono x → (∀ i,|x i| ≤ (1/100:ℝ)) →
      ∀ {El Er : ℝ},
      (∃ a ∈ Icc (-(101/100:ℝ)) (-(99/100:ℝ)),
        dysonHeightMass x a 0=criticalCount m ∧ dysonGraphEdge (criticalCount m)⁻¹ x a 0=El) →
      (∃ b ∈ Icc (99/100:ℝ) (101/100:ℝ),
        dysonHeightMass x b 0=criticalCount m ∧ dysonGraphEdge (criticalCount m)⁻¹ x b 0=Er) →
      let δ := 30*(criticalCount m)^(-(2/3:ℝ))
      0 < δ ∧ 2*δ ≤ Er-El ∧
        deformedDysonCountVariance (criticalCount m)⁻¹ x (El+δ) ≤ 3000000000+(30:ℝ)^(3/2:ℝ) ∧
        deformedDysonCountVariance (criticalCount m)⁻¹ x (Er-δ) ≤ 3000000000+(30:ℝ)^(3/2:ℝ) := by
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp eventually_microscopic_edgeCutoff_small
  let K' := max K 2
  refine ⟨K',le_max_right _ _,?_⟩
  intro m hm x hxStrict hx El Er hLeft hRight
  have hN := hK (m+1) ((le_max_left _ _).trans hm)
  apply smallSupport_dysonExtreme_variance_caps (by omega) hxStrict hx hLeft hRight
  simpa only [criticalCount,Nat.cast_add,Nat.cast_one] using hN.2

end
end AggarwalHuang

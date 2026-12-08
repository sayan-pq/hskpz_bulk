import AggarwalHuang.SmallSupportDysonLeftEdge

/-!
# A common actual two-edge geometry, preserved by source reflection
-/

namespace AggarwalHuang

open Set

noncomputable section

structure SmallSupportDysonEdgeGeometry {m : ℕ} (x : Fin (m+1) → ℝ) (El Er : ℝ) : Prop where
  left_bound : El∈Icc (-3:ℝ) 3
  right_bound : Er∈Icc (-3:ℝ) 3
  ordered : El<Er
  width : Er-El≤6
  left_root : ∃ a∈Icc (-(101/100:ℝ)) (-(99/100:ℝ)),dysonHeightMass x a 0=criticalCount m ∧
    dysonGraphEdge (criticalCount m)⁻¹ x a 0=El
  right_root : ∃ b∈Icc (99/100:ℝ) (101/100:ℝ),dysonHeightMass x b 0=criticalCount m ∧
    dysonGraphEdge (criticalCount m)⁻¹ x b 0=Er
  saddle : ∀ y∈Ioo El Er,∃ u v : ℝ,0<v ∧ dysonHeightMass x u v=criticalCount m ∧
    dysonGraphEdge (criticalCount m)⁻¹ x u v=y ∧ min (y-El) (Er-y)/30≤v^2

theorem exists_smallSupportDysonEdgeGeometry {m : ℕ} (x : Fin (m+1) → ℝ)
    (hx : ∀ i,|x i|≤(1/100:ℝ)) : ∃ El Er,SmallSupportDysonEdgeGeometry x El Er := by
  obtain ⟨El,Er,hEl,hEr,hOrder,hWidth,hLeft,hRight,hSaddle⟩ :=
    exists_smallSupport_globalDepthSaddle_witnesses x hx
  exact ⟨El,Er,⟨hEl,hEr,hOrder,hWidth,hLeft,hRight,hSaddle⟩⟩

theorem SmallSupportDysonEdgeGeometry.reflect {m : ℕ} {x : Fin (m+1) → ℝ} {El Er : ℝ}
    (h : SmallSupportDysonEdgeGeometry x El Er) :
    SmallSupportDysonEdgeGeometry (reflectDysonSource x) (-Er) (-El) := by
  refine ⟨⟨by linarith only [h.right_bound.2],by linarith only [h.right_bound.1]⟩,
    ⟨by linarith only [h.left_bound.2],by linarith only [h.left_bound.1]⟩,
    by linarith only [h.ordered],by linarith only [h.width],?_,?_,?_⟩
  · obtain ⟨b,hb,hM,hE⟩ := h.right_root
    refine ⟨-b,⟨by linarith only [hb.2],by linarith only [hb.1]⟩,?_,?_⟩
    · rw [dysonHeightMass_reflectDysonSource]
      exact hM
    · rw [dysonGraphEdge_reflectDysonSource,hE]
  · obtain ⟨a,ha,hM,hE⟩ := h.left_root
    refine ⟨-a,⟨by linarith only [ha.2],by linarith only [ha.1]⟩,?_,?_⟩
    · rw [dysonHeightMass_reflectDysonSource]
      exact hM
    · rw [dysonGraphEdge_reflectDysonSource,hE]
  · intro y hy
    obtain ⟨u,v,hv,hM,hY,hLow⟩ := h.saddle (-y)
      ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
    refine ⟨-u,v,hv,?_,?_,?_⟩
    · rw [dysonHeightMass_reflectDysonSource]
      exact hM
    · rw [dysonGraphEdge_reflectDysonSource,hY,neg_neg]
    · have hDepth : min (-y-El) (Er- -y)=min (y- -Er) (-El-y) := by
        rw [min_comm]
        congr 1 <;> ring
      rwa [hDepth] at hLow

end
end AggarwalHuang

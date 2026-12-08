import AggarwalHuang.DysonTiltedContourLength

/-!
# Almost-everywhere velocity bounds on both enclosing-contour arcs
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory
open scoped ComplexConjugate Interval

noncomputable section

theorem tiltedEnclosingContour_velocity_ae_le {r s b α : ℝ} (hr : 0<r) (hs : 0<s)
    (hα : α∈Icc 0 Real.pi) (Γ : DysonEnclosingContour (-r) b)
    (hPath : Γ.upper.path=joinedContourPath s
      (fun q => circleMap (0:ℂ) r (Real.pi-(Real.pi-α)*(q+r)/(s+r)))
      (fun q => (q:ℂ)+((2*(b-q):ℝ):ℂ)*I))
    (hConj : Γ.lower.path=(fun q => conj (Γ.upper.path q))) :
    (∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc (-r) b)), ‖Γ.lower.velocity q‖≤4) ∧
      (∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc (-r) b)), ‖Γ.upper.velocity q‖≤4) := by
  have hN : ∀ᵐ q : ℝ ∂volume, q∉({b,s}:Set ℝ) := by
    rw [ae_iff]
    simp only [not_not,Set.setOf_mem_eq]
    exact ((Set.countable_singleton s).insert b).measure_zero volume
  have hBoth : ∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc (-r) b)),
      ‖Γ.lower.velocity q‖≤4 ∧ ‖Γ.upper.velocity q‖≤4 := by
    filter_upwards [ae_restrict_of_ae hN,ae_restrict_mem measurableSet_Ioc] with q hq hRange
    have hqB : q≠b := by intro he; exact hq (by simp [he])
    have hqS : q≠s := by intro he; exact hq (by simp [he])
    have hI : q∈Ioo (-r) b := ⟨hRange.1,lt_of_le_of_ne hRange.2 hqB⟩
    have hU := norm_tiltedContourArc_velocity_le hr hs hα Γ.upper hPath hI hqS
    have hD := Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt q (Γ.upper.hasDerivWithinAt_path q hI)
    change HasDerivWithinAt (fun q => conj (Γ.upper.path q)) (conj (Γ.upper.velocity q)) (Ioi q) q at hD
    rw [← hConj] at hD
    have hV := ((Γ.lower.hasDerivWithinAt_path q hI).derivWithin (uniqueDiffWithinAt_Ioi q)).symm.trans
      (hD.derivWithin (uniqueDiffWithinAt_Ioi q))
    have hL : ‖Γ.lower.velocity q‖≤4 := by rw [hV,norm_conj]; exact hU
    exact ⟨hL,hU⟩
  exact ⟨hBoth.mono (fun _ h => h.1),hBoth.mono (fun _ h => h.2)⟩

end
end AggarwalHuang

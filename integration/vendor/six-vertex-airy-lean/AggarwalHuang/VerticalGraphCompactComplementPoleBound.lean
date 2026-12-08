import AggarwalHuang.VerticalGraphUniformPoleDistance
import Mathlib.Topology.Order.IntermediateValue

/-! # Compact complement separation for a proper vertical graph -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

theorem isOpen_image_Ioo_of_continuousOn_injOn_Icc {a b : ℝ} (hab : a ≤ b)
    {h : ℝ → ℝ} (hC : ContinuousOn h (Icc a b)) (hI : InjOn h (Icc a b)) :
    IsOpen (h '' Ioo a b) := by
  rcases hC.strictMonoOn_of_injOn_Icc' hab hI with hM|hA
  · have hEq : h '' Ioo a b=Ioo (h a) (h b) :=
      subset_antisymm hM.image_Ioo_subset (intermediate_value_Ioo hab hC)
    rw [hEq]
    exact isOpen_Ioo
  · have hEq : h '' Ioo a b=Ioo (h b) (h a) :=
      subset_antisymm hA.image_Ioo_subset (intermediate_value_Ioo' hab hC)
    rw [hEq]
    exact isOpen_Ioo

theorem VerticalGraph.exists_inverse_norm_bound_compact_arc_outside
    (G : VerticalGraph) {a b : ℝ} (S : ℝ → ℂ) (hS : ContinuousOn S (Icc a b))
    {O : Set ℝ} (hO : IsOpen O)
    (hCollision : ∀ y : ℝ,∀ r ∈ Icc a b,G.path y=S r → y ∈ O) :
    ∃ C : ℝ,1 ≤ C ∧ ∀ y : ℝ,y ∉ O →∀ r ∈ Icc a b,‖(G.path y-S r)⁻¹‖ ≤ C := by
  obtain ⟨B₀,hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hS
  let B := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hSB (r : ℝ) (hr : r ∈ Icc a b) : ‖S r‖ ≤ B := (hB₀ r hr).trans (le_max_left _ _)
  let Y := Icc (-(B+1)) (B+1) ∩ Oᶜ
  have hY : IsCompact Y := isCompact_Icc.inter_right hO.isClosed_compl
  have hCont : ContinuousOn (fun p : ℝ×ℝ => (G.path p.1-S p.2)⁻¹) (Y ×ˢ Icc a b) := by
    have hMaps : MapsTo (Prod.snd : ℝ × ℝ → ℝ) (Y ×ˢ Icc a b) (Icc a b) :=
      fun _ hp => hp.2
    apply (((G.continuous_path.comp continuous_fst).continuousOn).sub
      (hS.comp continuousOn_snd hMaps)).inv₀
    intro p hp hZero
    exact hp.1.2 (hCollision p.1 p.2 hp.2 (sub_eq_zero.mp hZero))
  obtain ⟨C₀,hC₀⟩ := (hY.prod isCompact_Icc).exists_bound_of_continuousOn hCont
  refine ⟨max C₀ 1,le_max_right _ _,?_⟩
  intro y hy r hr
  by_cases hyB : |y| ≤ B+1
  · exact (hC₀ (y,r) ⟨⟨abs_le.mp hyB,hy⟩,hr⟩).trans (le_max_left _ _)
  · have hFar : 1 ≤ ‖G.path y-S r‖ := by
      have hTri := abs_sub_abs_le_abs_sub y (S r).im
      have hSIm : |(S r).im| ≤ B := (Complex.abs_im_le_norm _).trans (hSB r hr)
      have hIm : |y-(S r).im| ≤ ‖G.path y-S r‖ := by
        simpa only [Complex.sub_im,G.im_path] using Complex.abs_im_le_norm (G.path y-S r)
      have hYB : B+1 < |y| := lt_of_not_ge hyB
      linarith only [hTri,hSIm,hIm,hYB]
    rw [norm_inv]
    exact (inv_le_one_of_one_le₀ hFar).trans (le_max_right _ _)

end
end AggarwalHuang

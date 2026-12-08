import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Bounding a compact kernel with a locally bounded isolated singularity
-/

namespace AggarwalHuang

open Set

theorem IsCompact.exists_norm_bound_of_continuousOn_except_point
    {α V : Type*} [TopologicalSpace α] [T2Space α] [NormedAddCommGroup V]
    {S U : Set α} {p : α} {f : α → V} {M : ℝ}
    (hS : IsCompact S) (hU : IsOpen U) (hp : p ∈ U)
    (hCont : ContinuousOn f (S \ {p}))
    (hBound : ∀ z ∈ S ∩ U,‖f z‖ ≤ M) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ z ∈ S,‖f z‖ ≤ C := by
  have hSub : S \ U ⊆ S \ {p} := by
    intro z hz
    refine ⟨hz.1,?_⟩
    intro he
    exact hz.2 ((mem_singleton_iff.mp he) ▸ hp)
  obtain ⟨C,hC⟩ := (hS.diff hU).exists_bound_of_continuousOn (hCont.mono hSub)
  refine ⟨max 0 (max M C),le_max_left _ _,?_⟩
  intro z hz
  by_cases hzU : z ∈ U
  · exact (hBound z ⟨hz,hzU⟩).trans ((le_max_left M C).trans (le_max_right 0 _))
  · exact (hC z ⟨hz,hzU⟩).trans ((le_max_right M C).trans (le_max_right 0 _))

end AggarwalHuang

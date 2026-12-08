import SixVertexJams.Gibbs

namespace SixVertexJams.Gibbs

open scoped BigOperators

noncomputable section

theorem probabilityOn_compl_of_partition_pos {Ω : Type*} (S : Finset Ω) (w : Ω → ℝ)
    (E : Ω → Prop) [DecidablePred E] (hS : 0 < ∑ x ∈ S, w x) :
    probabilityOn S w (fun x => ¬ E x) = 1 - probabilityOn S w E := by
  unfold probabilityOn
  have h := Finset.sum_filter_add_sum_filter_not S E w
  have he : (∑ x ∈ S.filter E, w x) / (∑ x ∈ S, w x) +
      (∑ x ∈ S.filter (fun x => ¬ E x), w x) / (∑ x ∈ S, w x) = 1 := by
    rw [← add_div, h, div_self hS.ne']
  linarith only [he]

end

end SixVertexJams.Gibbs

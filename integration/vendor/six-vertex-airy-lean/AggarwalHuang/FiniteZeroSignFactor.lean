import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Complex.Exponential

/-!
# Sign changes of a continuous function with finitely many zeros
-/

namespace AggarwalHuang

open Set

private theorem positive_or_negative_of_no_zeros {D : Set ℝ} (hD : D.OrdConnected)
    {f : ℝ → ℝ} (hf : ContinuousOn f D) (hZ : ∀ x ∈ D, f x ≠ 0) :
    (∀ x ∈ D, 0 < f x) ∨ (∀ x ∈ D, f x < 0) := by
  by_cases h : ∀ x ∈ D, 0 < f x
  · exact Or.inl h
  right
  push_neg at h
  obtain ⟨a,ha,ha'⟩ := h
  intro b hb
  by_contra! hb'
  obtain ⟨z,hz,hval⟩ := hD.isPreconnected.intermediate_value ha hb hf
    (show (0:ℝ) ∈ Icc (f a) (f b) from ⟨ha',hb'⟩)
  exact hZ z hz hval

private theorem exists_sign_factor_on_lowerSet {f : ℝ → ℝ} (hf : Continuous f) (T : Finset ℝ) :
    ∀ {D : Set ℝ}, IsLowerSet D → (↑T : Set ℝ) ⊆ D →
      (∀ z ∈ D, f z=0 ↔ z∈T) →
      ∃ S ⊆ T, ∃ c : ℝ, (c=1 ∨ c= -1) ∧ ∀ z ∈ D, z∉T → 0 < c*f z*(∏ r ∈ S, (z-r)) := by
  classical
  induction T using Finset.induction_on_max with
  | empty =>
    intro D hD _ hZero
    have hNoZero (z : ℝ) (hz : z∈D) : f z ≠ 0 := by
      simpa using (hZero z hz).not
    rcases positive_or_negative_of_no_zeros hD.ordConnected hf.continuousOn hNoZero with h | h
    · refine ⟨∅,Finset.empty_subset _,1,Or.inl rfl,?_⟩
      simpa using h
    · refine ⟨∅,Finset.empty_subset _,-1,Or.inr rfl,?_⟩
      simpa using h
  | insert a T hUpper ih =>
    intro D hD hSub hZero
    have haD : a ∈ D := hSub (Finset.mem_insert_self a T)
    have hLower : Iio a ⊆ D := fun _ hz => hD hz.le haD
    have hZero' (z : ℝ) (hz : z∈Iio a) : f z=0 ↔ z∈T := by
      rw [hZero z (hLower hz),Finset.mem_insert]
      simp only [ne_of_lt (mem_Iio.mp hz),false_or]
    obtain ⟨S,hST,c,hc,hLeft⟩ := ih (D := Iio a) (isLowerSet_Iio a) (fun z hz => hUpper z hz) hZero'
    let U := D ∩ Ioi a
    let g (z : ℝ) := c*f z*(∏ r ∈ S, (z-r))
    have hg : Continuous g := by
      exact (continuous_const.mul hf).mul (continuous_finsetProd _ fun _ _ => continuous_id.sub continuous_const)
    have hNE (z : ℝ) (hz : z ∈ U) : g z ≠ 0 := by
      apply mul_ne_zero
      · apply mul_ne_zero
        · rcases hc with h | h <;> simp [h]
        · intro h
          rcases Finset.mem_insert.mp ((hZero _ hz.1).mp h) with ho | ho
          · exact (ne_of_gt hz.2) ho
          · exact (not_lt_of_ge hz.2.le) (hUpper z ho)
      · exact ne_of_gt (Finset.prod_pos fun r hr => sub_pos.mpr ((hUpper r (hST hr)).trans hz.2))
    rcases positive_or_negative_of_no_zeros (hD.ordConnected.inter ordConnected_Ioi) hg.continuousOn hNE with hR | hR
    · refine ⟨S,hST.trans (Finset.subset_insert a T),c,hc,?_⟩
      intro z hz hZ
      rcases lt_or_gt_of_ne (show z ≠ a from fun h => hZ (h.symm ▸ Finset.mem_insert_self a T)) with hz' | hz'
      · exact hLeft z hz' (fun h => hZ (Finset.mem_insert_of_mem h))
      · exact hR z ⟨hz,hz'⟩
    · refine ⟨insert a S,Finset.insert_subset_insert a hST,-c,?_ ,?_⟩
      · rcases hc with h | h
        · exact Or.inr (by rw [h])
        · exact Or.inl (by simp [h])
      intro z hz hZ
      have haS : a ∉ S := fun h => (lt_irrefl a) (hUpper a (hST h))
      rw [Finset.prod_insert haS,show -c*f z*((z-a)*∏ r ∈ S, (z-r)) = (a-z)*g z by
        unfold g
        ring]
      rcases lt_or_gt_of_ne (show z ≠ a from fun h => hZ (h.symm ▸ Finset.mem_insert_self a T)) with hz' | hz'
      · exact mul_pos (sub_pos.mpr hz') (hLeft z hz' (fun h => hZ (Finset.mem_insert_of_mem h)))
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr hz') (hR z ⟨hz,hz'⟩)

/-- Some subset of the zeros of a continuous function with finitely many
zeros cancels its sign changes. The resulting sign is strict off the zeros. -/
theorem exists_sign_factor_of_finite_zeros {f : ℝ → ℝ} (hf : Continuous f)
    (T : Finset ℝ) (hZ : ∀ z, f z = 0 ↔ z ∈ T) :
    ∃ S ⊆ T, ∃ c : ℝ, c ≠ 0 ∧
      ∀ z, 0 ≤ c*f z*(∏ r ∈ S, (z-r)) ∧ (z ∉ T → 0 < c*f z*(∏ r ∈ S, (z-r))) := by
  classical
  obtain ⟨S,hST,c,hc,h⟩ := exists_sign_factor_on_lowerSet hf T (D := univ)
    isLowerSet_univ (Set.subset_univ _) (fun z _ => hZ z)
  have hC : c ≠ 0 := by rcases hc with hc | hc <;> simp [hc]
  refine ⟨S,hST,c,hC,fun z => ⟨?_,h z (mem_univ _)⟩⟩
  by_cases hz : z∈T
  · simp [(hZ z).mpr hz]
  · exact (h z (mem_univ _) hz).le

end AggarwalHuang

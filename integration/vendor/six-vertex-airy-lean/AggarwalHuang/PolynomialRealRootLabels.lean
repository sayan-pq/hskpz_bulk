import AggarwalHuang.HeatHalflinePencil
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stability of polynomial root labels across a fixed threshold
-/

namespace AggarwalHuang

open Set Polynomial Filter
open scoped Topology

noncomputable section

private theorem exists_realRoot_of_sign_bracket {q : Polynomial ℝ} (hq : q ≠ 0)
    {a b : ℝ} (hab : a ≤ b) (hSign : q.eval a*q.eval b < 0) :
    ∃ z, z ∈ Icc a b ∧ z ∈ q.roots := by
  by_cases ha : 0 ≤ q.eval a
  · have ha' : 0 < q.eval a := lt_of_le_of_ne ha (by intro h; simp [← h] at hSign)
    have hb : q.eval b < 0 := lt_of_not_ge fun hb => (not_lt_of_ge (mul_nonneg ha hb)) hSign
    obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc' hab q.continuous.continuousOn
      (show (0:ℝ) ∈ Icc (q.eval b) (q.eval a) from ⟨hb.le,ha'.le⟩)
    exact ⟨z,hz,(Polynomial.mem_roots hq).2 hz'⟩
  · have ha' : q.eval a < 0 := lt_of_not_ge ha
    have hb : 0 < q.eval b := by
      by_contra! h
      exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos ha'.le h)) hSign
    obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc hab q.continuous.continuousOn
      (show (0:ℝ) ∈ Icc (q.eval a) (q.eval b) from ⟨ha'.le,hb.le⟩)
    exact ⟨z,hz,(Polynomial.mem_roots hq).2 hz'⟩

/-- A polynomial of degree at most the number of disjoint sign brackets
has precisely one simple root in each bracket. The threshold counts then
agree with the labels of the brackets. -/
theorem realRoot_label_count_of_sign_brackets {ι : Type*} [Fintype ι] (a b : ι → ℝ) (s : ℝ)
    (hab : ∀ i, a i ≤ b i)
    (hDisj : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hThreshold : ∀ i, b i < s ∨ s < a i)
    {q : Polynomial ℝ} (hq : q ≠ 0) (hDeg : q.natDegree ≤ Fintype.card ι)
    (hSign : ∀ i, q.eval (a i)*q.eval (b i) < 0) :
    q.roots.Nodup ∧ q.roots.card = q.natDegree ∧
      (q.roots.toFinset.filter fun z => s < z).card =
        Fintype.card {i : ι // s < a i} := by
  classical
  choose z hz using fun i => exists_realRoot_of_sign_bracket hq (hab i) (hSign i)
  have hInj : Function.Injective z := by
    intro i j hij
    by_contra hne
    have hd := hDisj hne
    exact (Set.disjoint_left.mp hd (hz i).1) (hij ▸ (hz j).1)
  let T := Finset.univ.image z
  have hT : T.card = Fintype.card ι := by unfold T; rw [Finset.card_image_of_injective _ hInj,Finset.card_univ]
  have hSub : T ⊆ q.roots.toFinset := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr (hz i).2
  have hCard : q.roots.card = q.natDegree :=
    le_antisymm q.card_roots' (hDeg.trans (hT.symm.le.trans
      ((Finset.card_le_card hSub).trans q.roots.toFinset_card_le)))
  have hNd : q.roots.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.mp (le_antisymm q.roots.toFinset_card_le
      (hCard.le.trans (hDeg.trans (hT.symm.le.trans (Finset.card_le_card hSub)))))
  have hEq : T=q.roots.toFinset := Finset.eq_of_subset_of_card_le hSub
    (q.roots.toFinset_card_le.trans (hCard.le.trans (hDeg.trans hT.symm.le)))
  have hLabels (i : ι) : s < z i ↔ s < a i := by
    rcases hThreshold i with hL | hR
    · have hb' := (hz i).1.2.trans_lt hL
      have ha' := (hab i).trans_lt hL
      simp [not_lt_of_ge hb'.le,not_lt_of_ge ha'.le]
    · exact ⟨fun _ => hR,fun h => h.trans_le (hz i).1.1⟩
  refine ⟨hNd,hCard,?_⟩
  rw [← hEq]
  have hF : T.filter (fun z => s < z) = (Finset.univ.filter fun i : ι => s < a i).image z := by
    ext x
    simp only [T,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨i,rfl⟩,h⟩
      exact ⟨i,(hLabels i).mp h,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,rfl⟩,(hLabels i).mpr hi⟩
  rw [hF,Finset.card_image_of_injective _ hInj,Fintype.card_subtype (fun i : ι => s < a i)]

/-- In a continuous finite-degree polynomial family, any collection of
disjoint sign brackets persists in a neighborhood of the parameter. -/
theorem eventually_realRoot_label_count_of_sign_brackets {α ι : Type*} [TopologicalSpace α]
    [Fintype ι] (t : α) (Q : α → Polynomial ℝ) (a b : ι → ℝ) (s : ℝ)
    (hab : ∀ i, a i ≤ b i)
    (hDisj : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hThreshold : ∀ i, b i < s ∨ s < a i)
    (hQ : ∀ᶠ u in 𝓝 t, Q u ≠ 0 ∧ (Q u).natDegree ≤ Fintype.card ι)
    (hContinuity : ∀ z : ℝ, ContinuousAt (fun u => (Q u).eval z) t)
    (hSign : ∀ i, (Q t).eval (a i)*(Q t).eval (b i) < 0) :
    ∀ᶠ u in 𝓝 t, (Q u).roots.Nodup ∧ (Q u).roots.card = (Q u).natDegree ∧
      ((Q u).roots.toFinset.filter fun z => s < z).card =
        Fintype.card {i : ι // s < a i} := by
  have hE (i : ι) : ∀ᶠ u in 𝓝 t, (Q u).eval (a i)*(Q u).eval (b i) < 0 :=
    ((hContinuity (a i)).mul (hContinuity (b i))).tendsto.eventually (gt_mem_nhds (hSign i))
  have hE' : ∀ᶠ u in 𝓝 t, ∀ i, (Q u).eval (a i)*(Q u).eval (b i) < 0 := Filter.eventually_all.mpr hE
  filter_upwards [hQ,hE'] with u hu hs
  exact realRoot_label_count_of_sign_brackets a b s hab hDisj hThreshold hu.1 hu.2 hs

end
end AggarwalHuang

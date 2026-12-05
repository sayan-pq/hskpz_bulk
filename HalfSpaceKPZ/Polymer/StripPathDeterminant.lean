module

public import HalfSpaceKPZ.Polymer.StripPathSwitch
import Mathlib.Order.Preorder.Finite
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith

/-! # The weighted Lindström–Gessel–Viennot identity in a strip -/

public section

namespace HalfSpaceKPZ.Polymer

private abbrev StripMatching (k n m : ℕ) := Equiv.Perm (Fin k) × (Fin k → StripPath n m)

private def switchStripMatching {k n m : ℕ} (t : StripMatching k n m) : StripMatching k n m :=
  if h : (stripCollisions t.2).Nonempty then
    let γ := (stripCollisions t.2).max' h
    (t.1 * Equiv.swap γ.first γ.second, switchStripPrefixes γ.row γ.first γ.second t.2)
  else t

private theorem switchStripMatching_involution {k n m : ℕ} (t : StripMatching k n m)
    (h : (stripCollisions t.2).Nonempty) :
    (stripCollisions (switchStripMatching t).2).Nonempty ∧ switchStripMatching (switchStripMatching t) = t := by
  obtain ⟨hQ, hmax⟩ := max_stripCollisions_switch t.2 h
  let γ := (stripCollisions t.2).max' h
  have he : switchStripMatching t =
      (t.1 * Equiv.swap γ.first γ.second, switchStripPrefixes γ.row γ.first γ.second t.2) :=
    dite_eq_left h
  rw [he]
  refine ⟨hQ, ?_⟩
  rw [switchStripMatching, dite_eq_left hQ]
  change (t.1 * Equiv.swap γ.first γ.second * Equiv.swap ((stripCollisions _).max' hQ).first
      ((stripCollisions _).max' hQ).second,
    switchStripPrefixes ((stripCollisions _).max' hQ).row ((stripCollisions _).max' hQ).first
      ((stripCollisions _).max' hQ).second (switchStripPrefixes γ.row γ.first γ.second t.2)) = t
  rw [hmax]
  apply Prod.ext
  · apply Equiv.ext
    intro i
    simp [γ]
  · exact switchStripPrefixes_involutive γ.row γ.first γ.second t.2

private def stripMatchingEndpoints {k n m : ℕ} (a b : Fin k → Fin n) (t : StripMatching k n m) : Prop :=
  ∀ i, t.2 i 0 = a (t.1 i) ∧ t.2 i (Fin.last m) = b i

private noncomputable def signedStripMatchingWeight {k n : ℕ} (rows : List (Fin n → ℝ))
    (a b : Fin k → Fin n) (t : StripMatching k n rows.length) : ℝ := by
  classical
  exact if stripMatchingEndpoints a b t then
    (Equiv.Perm.sign t.1 : ℝ) * ∏ i, stripPathWeight rows (t.2 i) else 0

private theorem signedStripMatchingWeight_switch {k n : ℕ} (rows : List (Fin n → ℝ))
    (a b : Fin k → Fin n) (t : StripMatching k n rows.length) (h : (stripCollisions t.2).Nonempty) :
    signedStripMatchingWeight rows a b (switchStripMatching t) = -signedStripMatchingWeight rows a b t := by
  classical
  let γ := (stripCollisions t.2).max' h
  let σ := Equiv.swap γ.first γ.second
  have hγ : γ ∈ stripCollisions t.2 := Finset.max'_mem _ _
  obtain ⟨hij, hx, hy⟩ := mem_stripCollisions.1 hγ
  have he : switchStripMatching t =
      (t.1 * σ, switchStripPrefixes γ.row γ.first γ.second t.2) := dite_eq_left h
  have hends : stripMatchingEndpoints a b (switchStripMatching t) ↔ stripMatchingEndpoints a b t := by
    rw [he]
    simp only [stripMatchingEndpoints, Equiv.Perm.mul_apply, switchStripPrefixes_start,
      switchStripPrefixes_finish]
    constructor
    · intro h i
      exact ⟨by simpa only [σ, Equiv.swap_apply_self] using (h (σ i)).1, (h i).2⟩
    · exact fun h i ↦ ⟨(h (σ i)).1, (h i).2⟩
  unfold signedStripMatchingWeight
  rw [hends]
  split_ifs with hv
  · rw [he, Equiv.Perm.sign_mul, show Equiv.Perm.sign σ = -1 from Equiv.Perm.sign_swap hij.ne]
    rw [prod_stripPathWeight_switchStripPrefixes rows hij.ne hx hy]
    push_cast
    ring
  · simp

private theorem stripMatching_order_of_disjoint {k n : ℕ} (rows : List (Fin n → ℝ))
    {a b : Fin k → Fin n} (ha : StrictMono a) (hb : StrictMono b)
    {t : StripMatching k n rows.length} (ht : stripMatchingEndpoints a b t)
    (hd : stripPathFamilyDisjoint t.2) (hweight : (∏ i, stripPathWeight rows (t.2 i)) ≠ 0) :
    t.1 = 1 := by
  have hmono (i : Fin k) : Monotone (t.2 i) := by
    have hi : stripPathWeight rows (t.2 i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hweight i (Finset.mem_univ _)
    apply Fin.monotone_iff_le_succ.2
    intro r
    by_contra! hr
    apply hi
    rw [stripPathWeight]
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    rw [stripRowTransfer, ite_eq_right (not_le.mpr hr)]
  have hs : StrictMono t.1 := by
    intro i j hij
    have hlast : t.2 i (Fin.last rows.length) < t.2 j (Fin.last rows.length) := by
      rw [(ht i).2, (ht j).2]
      exact hb hij
    have hrow (r : Fin (rows.length + 1)) : t.2 i r < t.2 j r := by
      induction r using Fin.reverseInduction with
      | last => exact hlast
      | cast r ih =>
        by_contra! hfalse
        have hp : t.2 i r.castSucc ∈ Finset.Icc (t.2 i r.castSucc) (t.2 i r.succ) :=
          Finset.mem_Icc.2 ⟨le_rfl, hmono i (Fin.castSucc_le_succ r)⟩
        have hq : t.2 i r.castSucc ∈ Finset.Icc (t.2 j r.castSucc) (t.2 j r.succ) :=
          Finset.mem_Icc.2 ⟨hfalse, (hmono i (Fin.castSucc_le_succ r)).trans ih.le⟩
        exact Finset.disjoint_left.1 (hd i j hij.ne r) hp hq
    have hstart := hrow 0
    rw [(ht i).1, (ht j).1] at hstart
    exact ha.lt_iff_lt.mp hstart
  apply Equiv.ext
  intro i
  exact hs.apply_eq

private theorem det_eq_sum_signedStripMatchingWeight {k n : ℕ} (rows : List (Fin n → ℝ))
    (a b : Fin k → Fin n) :
    ((stripTransfer rows).submatrix a b).det =
      ∑ t : StripMatching k n rows.length, signedStripMatchingWeight rows a b t := by
  classical
  rw [det_stripTransfer_eq_signed_path_families, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro P _
  unfold signedStripMatchingWeight
  by_cases h : stripMatchingEndpoints a b (σ, P)
  · rw [ite_eq_left h]
    simp only [show ∀ i, P i 0 = a (σ i) ∧ P i (Fin.last rows.length) = b i from h, and_self, ite_true]
  · rw [ite_eq_right h, show (∏ i : Fin k, if P i 0 = a (σ i) ∧ P i (Fin.last rows.length) = b i then
        stripPathWeight rows (P i) else (0 : ℝ)) = 0 from ?_, mul_zero]
    change ¬ ∀ i, P i 0 = a (σ i) ∧ P i (Fin.last rows.length) = b i at h
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- The weighted lattice-path determinant identity, for increasing starting
and ending columns and inclusively weighted occupied intervals. -/
theorem det_stripTransfer_eq_disjoint_path_families {k n : ℕ} (rows : List (Fin n → ℝ))
    (a b : Fin k → Fin n) (ha : StrictMono a) (hb : StrictMono b) :
    ((stripTransfer rows).submatrix a b).det =
      ∑ P ∈ (Finset.univ : Finset (Fin k → StripPath n rows.length)).filter stripPathFamilyDisjoint,
        if ∀ i, P i 0 = a i ∧ P i (Fin.last rows.length) = b i then
          ∏ i, stripPathWeight rows (P i) else 0 := by
  classical
  let C := (Finset.univ : Finset (StripMatching k n rows.length)).filter fun t ↦ (stripCollisions t.2).Nonempty
  let f := signedStripMatchingWeight rows a b
  have hC : ∑ t ∈ C, f t = 0 := by
    apply Finset.sum_involution (fun t _ ↦ switchStripMatching t)
    · intro t ht
      unfold f
      rw [signedStripMatchingWeight_switch rows a b t (Finset.mem_filter.mp ht).2, add_neg_cancel]
    · intro t ht hn he
      have h := signedStripMatchingWeight_switch rows a b t (Finset.mem_filter.mp ht).2
      rw [he] at h
      exact hn (by change f t = -f t at h; linarith)
    · exact fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (switchStripMatching_involution t (Finset.mem_filter.mp ht).2).1⟩
    · exact fun t ht ↦ (switchStripMatching_involution t (Finset.mem_filter.mp ht).2).2
  have hf (t : StripMatching k n rows.length) :
      (if (stripCollisions t.2).Nonempty then f t else 0) +
      (if stripPathFamilyDisjoint t.2 then f t else 0) = f t := by
    by_cases h : (stripCollisions t.2).Nonempty
    · have hd : ¬ stripPathFamilyDisjoint t.2 := by
        rw [← stripCollisions_eq_empty_iff]
        exact h.ne_empty
      simp [h, hd]
    · have hd : stripPathFamilyDisjoint t.2 :=
        (stripCollisions_eq_empty_iff _).1 (Finset.not_nonempty_iff_eq_empty.mp h)
      simp [h, hd]
  have hsplit : (∑ t : StripMatching k n rows.length, f t) =
      (∑ t ∈ C, f t) + ∑ t : StripMatching k n rows.length, if stripPathFamilyDisjoint t.2 then f t else 0 := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ (hf t).symm
  rw [det_eq_sum_signedStripMatchingWeight, hsplit, hC, zero_add, Fintype.sum_prod_type]
  have hzero (σ : Equiv.Perm (Fin k)) (hσ : σ ≠ 1) :
      (∑ P : Fin k → StripPath n rows.length, if stripPathFamilyDisjoint P then f (σ, P) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro P _
    by_cases hP : stripPathFamilyDisjoint P
    · rw [ite_eq_left hP]
      unfold f signedStripMatchingWeight
      split_ifs with he
      · have hz : (∏ i, stripPathWeight rows (P i)) = 0 := by
          by_contra hn
          exact hσ (stripMatching_order_of_disjoint rows ha hb he hP hn)
        simp [hz]
      · rfl
    · rw [ite_eq_right hP]
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _) (fun σ _ hσ ↦ hzero σ hσ), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro P _
  by_cases hP : stripPathFamilyDisjoint P
  · simp [hP, f, signedStripMatchingWeight, stripMatchingEndpoints]
  · simp [hP]

end HalfSpaceKPZ.Polymer

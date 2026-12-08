import SixVertexJams.MultiBridgeInteraction

namespace SixVertexJams.RowBridge

open scoped BigOperators

noncomputable section

private theorem rank_sum_mass_eq {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B)
    (k : Fin (m + 1)) (E : Array 0 n B → Prop) [DecidablePred E] :
    (∑ x ∈ Finset.univ.filter (fun x : Array m n B => E (rankPath x k)),
      ∏ j, weight W o (D.rankBridge j) (rankPath x j)) =
      (∑ y ∈ Finset.univ.filter E, weight W o (D.rankBridge k) y) *
        ∏ j ∈ Finset.univ.erase k, partition W o (D.rankBridge j) := by
  classical
  let F (j : Fin (m + 1)) (y : Array 0 n B) : Prop := j = k → E y
  have h : Finset.univ.filter (fun x : Array m n B => ∀ j, F j (rankPath x j)) =
      Finset.univ.filter (fun x : Array m n B => E (rankPath x k)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      exact hx k rfl
    · intro hx j hj
      subst j
      exact hx
  have hp (j : Fin (m + 1)) (hj : j ≠ k) :
      ∑ y ∈ Finset.univ.filter (F j), weight W o (D.rankBridge j) y =
        partition W o (D.rankBridge j) := by simp [F, hj, partition]
  have hk : ∑ y ∈ Finset.univ.filter (F k), weight W o (D.rankBridge k) y =
      ∑ y ∈ Finset.univ.filter E, weight W o (D.rankBridge k) y := by simp [F]
  have he := sum_product_rankWeights W o D F
  rw [h] at he
  rw [he, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), hk]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  exact hp j (Finset.ne_of_mem_erase hj)

/-- The marginal of an interacting bridge is bounded by the scalar marginal
divided by the full-product probability of disjoint scalar tubes. -/
theorem eventProbability_rank_le_of_fullInteraction {m n B : ℕ} (W : Weights)
    (hW : W.admissible) (o : ℤ) (D : Data m n B)
    (T : Fin (m + 1) → Array 0 n B → Prop) [∀ j, DecidablePred (T j)]
    (hScalar : ∀ j, 0 < partition W o (D.rankBridge j))
    (hFull : ∀ x : Array m n B, (∀ j, T j (rankPath x j)) → interactionWeight W o D x = 1)
    {κ : ℝ} (hκ : 0 < κ) (hTube : κ ≤ ∏ j, eventProbability W o (D.rankBridge j) (T j))
    (k : Fin (m + 1)) (E : Array 0 n B → Prop) [DecidablePred E] :
    0 < partition W o D ∧
      eventProbability W o D (fun x => E (rankPath x k)) ≤
        eventProbability W o (D.rankBridge k) E / κ := by
  classical
  let Z := ∏ j : Fin (m + 1), partition W o (D.rankBridge j)
  have hZ : 0 < Z := Finset.prod_pos fun j _ => hScalar j
  have hProd : (∏ j, eventProbability W o (D.rankBridge j) (T j)) * Z =
      ∏ j : Fin (m + 1), ∑ y ∈ Finset.univ.filter (T j), weight W o (D.rankBridge j) y := by
    unfold Z
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    exact div_mul_cancel₀ _ (hScalar j).ne'
  have hP : κ * Z ≤ partition W o D := by
    calc
      _ ≤ (∏ j, eventProbability W o (D.rankBridge j) (T j)) * Z :=
        mul_le_mul_of_nonneg_right hTube hZ.le
      _ = ∏ j : Fin (m + 1), ∑ y ∈ Finset.univ.filter (T j), weight W o (D.rankBridge j) y := hProd
      _ = ∑ x ∈ Finset.univ.filter (fun x : Array m n B => ∀ j, T j (rankPath x j)), weight W o D x := by
        rw [← sum_product_rankWeights W o D T]
        apply Finset.sum_congr rfl
        intro x hx
        rw [weight_eq_rankWeights_mul_interaction, hFull x (Finset.mem_filter.mp hx).2, mul_one]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x _ _ => weight_nonneg W o D x)
  have hD : 0 < partition W o D := (mul_pos hκ hZ).trans_le hP
  let A := Finset.univ.filter (fun x : Array m n B => E (rankPath x k))
  let numer := ∑ y ∈ Finset.univ.filter E, weight W o (D.rankBridge k) y
  let rest := ∏ j ∈ Finset.univ.erase k, partition W o (D.rankBridge j)
  have hN : 0 ≤ numer * rest := mul_nonneg
    (Finset.sum_nonneg fun j _ => weight_nonneg W o (D.rankBridge k) j)
    (Finset.prod_nonneg fun j _ => (hScalar j).le)
  have hSum : (∑ x ∈ A, weight W o D x) ≤ numer * rest := by
    rw [← rank_sum_mass_eq]
    apply Finset.sum_le_sum
    intro x _
    rw [weight_eq_rankWeights_mul_interaction]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (interactionWeight_le_one W hW o D x)
      (Finset.prod_nonneg fun j _ => weight_nonneg W o (D.rankBridge j) (rankPath x j))
  refine ⟨hD, ?_⟩
  change (∑ x ∈ A, weight W o D x) / partition W o D ≤ numer / partition W o (D.rankBridge k) / κ
  calc
    _ ≤ (numer * rest) / partition W o D := div_le_div_of_nonneg_right hSum hD.le
    _ ≤ (numer * rest) / (κ * Z) := div_le_div_of_nonneg_left hN (mul_pos hκ hZ) hP
    _ = _ := by
      have hr : 0 < rest := Finset.prod_pos fun j _ => hScalar j
      have ht : Z = partition W o (D.rankBridge k) * rest := by
        exact (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
      rw [ht]
      field_simp

end

end SixVertexJams.RowBridge

import SixVertexJams.RowBridgeCollars
import SixVertexJams.ScalarWallBridge

namespace SixVertexJams.RowBridge

open scoped BigOperators

noncomputable section

/-- The free scalar endpoint data of an individual rank. -/
def Data.rankBridge {m n B : ℕ} (D : Data m n B) (j : Fin (m + 1)) : Data 0 n B :=
  ⟨fun _ => D.start j, fun _ => D.finish j, Wall.absent n, Wall.absent n⟩

def rankPath {m n B : ℕ} (x : Array m n B) (j : Fin (m + 1)) : Array 0 n B :=
  fun p => x (j, p.2)

/-- Every path array is equivalently a tuple of its scalar paths. -/
def rankPathEquiv (m n B : ℕ) : Array m n B ≃ (Fin (m + 1) → Array 0 n B) where
  toFun := rankPath
  invFun := fun paths p => paths p.1 (0, p.2)
  left_inv := fun _ => rfl
  right_inv := by
    intro paths
    funext j p
    have h : p.1 = 0 := Fin.ext (by have h := p.1.isLt; omega)
    change paths j (0, p.2) = paths j p
    congr 1
    exact Prod.ext h.symm rfl

private def drawFactor {m n : ℕ} : Factor m n → Prop
  | .start _ | .finish _ | .step _ _ => True
  | _ => False

private instance {m n : ℕ} : DecidablePred (@drawFactor m n) := by
  intro k
  cases k <;> unfold drawFactor <;> infer_instance

/-- Interaction factor relative to independent free scalar bridges. -/
def interactionFactor {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B)
    (x : Array m n B) (k : Factor m n) : ℝ :=
  if drawFactor k then 1 else factorWeight W o D k x

def interactionWeight {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B) (x : Array m n B) : ℝ :=
  ∏ k : Factor m n, interactionFactor W o D x k

private def drawWeight {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B) (x : Array m n B) : ℝ :=
  ∏ k : Factor m n, if drawFactor k then factorWeight W o D k x else 1

private theorem weight_eq_draw_mul_interaction {m n B : ℕ} (W : Weights) (o : ℤ)
    (D : Data m n B) (x : Array m n B) :
    weight W o D x = drawWeight W o D x * interactionWeight W o D x := by
  unfold weight drawWeight interactionWeight
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  by_cases h : drawFactor k <;> simp [interactionFactor, h]

private abbrev DrawIndex (m n : ℕ) := Fin (m + 1) × (Bool ⊕ Fin n)

private def drawFactorAt {m n : ℕ} : DrawIndex m n → Factor m n
  | (j, .inl false) => .start j
  | (j, .inl true) => .finish j
  | (j, .inr t) => .step j t

private def drawEmbedding (m n : ℕ) : DrawIndex m n ↪ Factor m n :=
  ⟨drawFactorAt, by
    rintro ⟨j, b | t⟩ ⟨k, c | s⟩
    · cases b <;> cases c <;> simp [drawFactorAt]
    · cases b <;> simp [drawFactorAt]
    · cases c <;> simp [drawFactorAt]
    · simp [drawFactorAt]⟩

private theorem drawWeight_eq_rank_products {m n B : ℕ} (W : Weights) (o : ℤ)
    (D : Data m n B) (x : Array m n B) :
    drawWeight W o D x =
      ∏ j : Fin (m + 1), ∏ t : Bool ⊕ Fin n, factorWeight W o D (drawFactorAt (j, t)) x := by
  have hS : Finset.univ.filter (@drawFactor m n) = (Finset.univ.map (drawEmbedding m n)) := by
    apply Finset.ext
    intro k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    change drawFactor k ↔ ∃ a : DrawIndex m n, drawFactorAt a = k
    constructor
    · intro h
      cases k with
      | start j => exact ⟨(j, .inl false), rfl⟩
      | finish j => exact ⟨(j, .inl true), rfl⟩
      | step j t => exact ⟨(j, .inr t), rfl⟩
      | order _ _ | contact _ _ | lowerOrder _ | upperOrder _ | lowerContact _ | upperContact _ =>
        exact False.elim h
    · rintro ⟨⟨j, b | t⟩, rfl⟩
      · cases b <;> trivial
      · trivial
  unfold drawWeight
  rw [← Finset.prod_filter, hS, Finset.prod_map]
  exact Fintype.prod_prod_type (fun p => factorWeight W o D (drawFactorAt p) x)

private theorem rank_drawWeight_eq_weight {m n B : ℕ} (W : Weights) (o : ℤ)
    (D : Data m n B) (x : Array m n B) (j : Fin (m + 1)) :
    drawWeight W o (D.rankBridge j) (rankPath x j) = weight W o (D.rankBridge j) (rankPath x j) := by
  unfold drawWeight weight
  apply Finset.prod_congr rfl
  intro k _
  cases k with
  | order j _ | contact j _ => exact Fin.elim0 j
  | _ => rfl

/-- The weight of a multi-bridge is exactly the product of the scalar
weights times the internal and exterior interaction weights. -/
theorem weight_eq_rankWeights_mul_interaction {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B)
    (x : Array m n B) :
    weight W o D x =
      (∏ j : Fin (m + 1), weight W o (D.rankBridge j) (rankPath x j)) * interactionWeight W o D x := by
  rw [weight_eq_draw_mul_interaction, drawWeight_eq_rank_products]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [← rank_drawWeight_eq_weight, drawWeight_eq_rank_products]
  have h (i : Fin 1) : (∏ t : Bool ⊕ Fin n, factorWeight W o (D.rankBridge j) (drawFactorAt (i, t)) (rankPath x j)) =
      ∏ t : Bool ⊕ Fin n, factorWeight W o D (drawFactorAt (j, t)) x := by
    apply Finset.prod_congr rfl
    intro k _
    rcases k with b | s
    · cases b <;> rfl
    · rfl
  simp_rw [h]
  simp

theorem interactionWeight_nonneg {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B) (x : Array m n B) :
    0 ≤ interactionWeight W o D x := by
  apply Finset.prod_nonneg
  intro k _
  unfold interactionFactor
  split
  · exact zero_le_one
  · exact factorWeight_nonneg W o D k x

private theorem contactFactor_le {eta : ℝ} (h : eta ≤ 1) (a b : ℤ) :
    contactPair eta a b ≤ 1 := by
  unfold contactPair
  split_ifs <;> linarith

theorem interactionWeight_le_one {m n B : ℕ} (W : Weights) (hW : W.admissible) (o : ℤ)
    (D : Data m n B) (x : Array m n B) : interactionWeight W o D x ≤ 1 := by
  have h := (contactFactor_le_one_iff W).mpr hW.1
  unfold interactionWeight
  rw [← Finset.prod_const_one (s := (Finset.univ : Finset (Factor m n)))]
  apply Finset.prod_le_prod₀
  · intro k _
    unfold interactionFactor
    split
    · exact zero_le_one
    · exact factorWeight_nonneg _ _ _ _ _
  · intro k _
    cases k with
    | start | finish | step => exact le_rfl
    | order j t => exact contactFactor_le zero_le_one _ _
    | contact j t =>
      simp only [interactionFactor, drawFactor, if_false, factorWeight, contactKernel_eq_contactPair]
      exact contactFactor_le h _ _
    | lowerOrder t =>
      simp only [interactionFactor, drawFactor, if_false, factorWeight]
      cases hOpt : D.lower.orderAt t with
      | none => exact le_rfl
      | some y => exact contactFactor_le zero_le_one _ _
    | upperOrder t =>
      simp only [interactionFactor, drawFactor, if_false, factorWeight]
      cases hOpt : D.upper.orderAt t with
      | none => exact le_rfl
      | some y => exact contactFactor_le zero_le_one _ _
    | lowerContact t =>
      simp only [interactionFactor, drawFactor, if_false, factorWeight]
      cases hOpt : D.lower.lowerContactAt t with
      | none => exact le_rfl
      | some y => exact contactFactor_le h _ _
    | upperContact t =>
      simp only [interactionFactor, drawFactor, if_false, factorWeight]
      cases hOpt : D.upper.upperContactAt t with
      | none => exact le_rfl
      | some y => exact contactFactor_le h _ _

/-- Strict gaps give full acceptance for interior interactions of a free
multi-bridge. The staggered gap compares the earlier upper path with the
later lower path. -/
theorem interactionWeight_eq_one_of_free_gaps {m n B : ℕ} (W : Weights) (o : ℤ)
    (D : Data m n B) (x : Array m n B) (hLower : D.lower = Wall.absent n) (hUpper : D.upper = Wall.absent n)
    (hOrder : ∀ (j : Fin m) (t : Fin (n + 1)), x (j.succ, t) < x (j.castSucc, t))
    (hStagger : ∀ (j : Fin m) (t : Fin n), x (j.succ, t.succ) < x (j.castSucc, t.castSucc)) :
    interactionWeight W o D x = 1 := by
  unfold interactionWeight
  apply Finset.prod_eq_one
  intro k _
  cases k with
  | start | finish | step => rfl
  | order j t =>
    have hc : column o (x (j.succ, t)) < column o (x (j.castSucc, t)) := by
      unfold column
      exact add_lt_add_right (by exact_mod_cast (show (x (j.succ, t)).val < (x (j.castSucc, t)).val from hOrder j t)) _
    simp [interactionFactor, drawFactor, factorWeight, contactPair, hc]
  | contact j t =>
    have hc : column o (x (j.succ, t.succ)) < column o (x (j.castSucc, t.castSucc)) := by
      unfold column
      exact add_lt_add_right (by exact_mod_cast (show (x (j.succ, t.succ)).val <
        (x (j.castSucc, t.castSucc)).val from hStagger j t)) _
    simp [interactionFactor, drawFactor, factorWeight, contactKernel_eq_contactPair, contactPair, hc]
  | lowerOrder t | lowerContact t =>
    simp only [interactionFactor, drawFactor, if_false, factorWeight, hLower]
    rfl
  | upperOrder t | upperContact t =>
    simp only [interactionFactor, drawFactor, if_false, factorWeight, hUpper]
    rfl

theorem sum_product_rankWeights {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B)
    (E : Fin (m + 1) → Array 0 n B → Prop) [∀ j, DecidablePred (E j)] :
    (by classical
      exact ∑ x ∈ Finset.univ.filter (fun x : Array m n B => ∀ j, E j (rankPath x j)),
        ∏ j, weight W o (D.rankBridge j) (rankPath x j)) =
      (by classical
        exact ∏ j, ∑ x ∈ Finset.univ.filter (E j), weight W o (D.rankBridge j) x) := by
  classical
  rw [Finset.prod_univ_sum]
  have hSet : Fintype.piFinset (fun j : Fin (m + 1) =>
      (Finset.univ : Finset (Array 0 n B)).filter (E j)) =
      Finset.univ.filter (fun paths => ∀ j, E j (paths j)) := by
    ext paths
    simp [Fintype.mem_piFinset]
  rw [hSet, Finset.sum_filter, Finset.sum_filter]
  apply Fintype.sum_equiv (rankPathEquiv m n B)
  intro x
  rfl

/-- The normalizing constant for the interacting bridge is bounded by the
product of the scalar bridge normalizing constants. -/
theorem partition_le_prod_rankPartition {m n B : ℕ} (W : Weights) (hW : W.admissible)
    (o : ℤ) (D : Data m n B) :
    partition W o D ≤ ∏ j : Fin (m + 1), partition W o (D.rankBridge j) := by
  have hEq := sum_product_rankWeights W o D (fun _ _ => True)
  classical
  simp only [forall_const, Finset.filter_true] at hEq
  unfold partition
  rw [← hEq]
  apply Finset.sum_le_sum
  intro x _
  rw [weight_eq_rankWeights_mul_interaction]
  have hNonneg : 0 ≤ ∏ j, weight W o (D.rankBridge j) (rankPath x j) :=
    Finset.prod_nonneg fun j _ => weight_nonneg W o (D.rankBridge j) (rankPath x j)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (interactionWeight_le_one W hW o D x) hNonneg

/-- If simultaneous scalar tube events have full interaction weight, their
joint probability under the row bridge is at least their independent
probability. Positive scalar tube probabilities also prove feasibility. -/
theorem prod_rankEventProbability_le_of_fullInteraction {m n B : ℕ} (W : Weights)
    (hW : W.admissible) (o : ℤ) (D : Data m n B)
    (E : Fin (m + 1) → Array 0 n B → Prop) [∀ j, DecidablePred (E j)]
    (hScalar : ∀ j, 0 < partition W o (D.rankBridge j))
    (hEvents : ∀ j, 0 < eventProbability W o (D.rankBridge j) (E j))
    (hFull : ∀ x : Array m n B, (∀ j, E j (rankPath x j)) → interactionWeight W o D x = 1) :
    0 < partition W o D ∧
      (∏ j, eventProbability W o (D.rankBridge j) (E j)) ≤
        eventProbability W o D (fun x => ∀ j, E j (rankPath x j)) := by
  classical
  let A := Finset.univ.filter (fun x : Array m n B => ∀ j, E j (rankPath x j))
  let P := ∏ j : Fin (m + 1), ∑ x ∈ Finset.univ.filter (E j), weight W o (D.rankBridge j) x
  have hP : 0 < P := by
    apply Finset.prod_pos
    intro j _
    exact (div_pos_iff_of_pos_right (hScalar j)).mp (hEvents j)
  have hA : (∑ x ∈ A, weight W o D x) = P := by
    calc
      _ = ∑ x ∈ A, ∏ j, weight W o (D.rankBridge j) (rankPath x j) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [weight_eq_rankWeights_mul_interaction, hFull x (Finset.mem_filter.mp hx).2, mul_one]
      _ = _ := by
        have hh := sum_product_rankWeights W o D E
        simpa [A, P] using hh
  have hD : 0 < partition W o D := hP.trans_le (by
    rw [← hA]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => weight_nonneg W o D x))
  refine ⟨hD, ?_⟩
  unfold eventProbability
  rw [Finset.prod_div_distrib, hA]
  exact div_le_div_of_nonneg_left hP.le hD (partition_le_prod_rankPartition W hW o D)

end

end SixVertexJams.RowBridge

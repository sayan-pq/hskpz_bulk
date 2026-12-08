import SixVertexJams.Paths

/-!
# Free-fermion weights of a path row
-/

namespace SixVertexJams.FreeFermion

noncomputable section

/-- The symmetric free-fermion specialization. -/
def weights : Weights :=
  ⟨1, 1, Real.sqrt 2, zero_lt_one, zero_lt_one, Real.sqrt_pos.2 (by norm_num)⟩

theorem weights_admissible : weights.admissible := by
  have h : (1 : ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  exact ⟨h, h⟩

theorem weights_anisotropy : weights.anisotropy = 0 := by
  unfold Weights.anisotropy
  norm_num [weights, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem weights_swap : weights.swap = weights := rfl

@[simp] theorem weights_a : weights.a = 1 := rfl
@[simp] theorem weights_b : weights.b = 1 := rfl
@[simp] theorem weights_c : weights.c = Real.sqrt 2 := rfl

@[simp] theorem weights_straightRatio : weights.straightRatio = 1 := by
  simp [Weights.straightRatio]

@[simp] theorem weights_turnRatio : weights.turnRatio = Real.sqrt 2 := by
  simp [Weights.turnRatio]

@[simp] theorem weights_contactFactor : weights.contactFactor = 1 / 2 := by
  rw [Weights.contactFactor, weights_a, weights_c, div_pow, one_pow, Real.sq_sqrt (by norm_num)]

@[simp] theorem rowWeight_weights (d : ℕ) :
    rowWeight weights d = if d = 0 then 1 else 2 := by
  cases d <;> simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem fullVertex_count_ascending {N : ℕ} (P : PathRows N) (r : Fin N) :
    (Finset.univ.filter fun col => P.edges.occupation r col = Vertex.full.occupation).card =
      (Finset.univ.filter fun j : Fin r.val =>
        P.ascendingColumn r.castSucc j = P.ascendingColumn r.succ j.castSucc).card := by
  let A : Finset (Fin r.val) := Finset.univ.filter fun j =>
    P.ascendingColumn r.castSucc j = P.ascendingColumn r.succ j.castSucc
  have hA : A.image (P.ascendingColumn r.castSucc) =
      Finset.univ.filter (fun col => P.edges.occupation r col = Vertex.full.occupation) := by
    ext col
    simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [P.full_iff_ascendingContact r col]
    constructor
    · rintro ⟨j, heq, hcol⟩
      exact ⟨j, hcol, heq.symm.trans hcol⟩
    · rintro ⟨j, hlo, hup⟩
      exact ⟨j, hlo.trans hup.symm, hlo⟩
  rw [← hA, Finset.card_image_of_injective]
  exact ((P.occupied r.castSucc).orderEmbOfFin (P.rowCard r.castSucc)).injective

/-- Each lower-row coordinate contributes one at either neighboring
upper endpoint, and two at a strict interior site. -/
theorem configuration_rowWeight {N : ℕ} (σ : Configuration N) (r : Fin N) :
    (∏ c, (σ.val.occupation r c).weight weights) =
      Real.sqrt 2 * ∏ j : Fin r.val,
        if σ.pathRows.ascendingColumn r.castSucc j = σ.pathRows.ascendingColumn r.succ j.castSucc ∨
          σ.pathRows.ascendingColumn r.castSucc j = σ.pathRows.ascendingColumn r.succ j.succ
        then 1 else 2 := by
  classical
  let P := σ.pathRows
  let a (j : Fin r.val) := P.ascendingColumn r.succ j.castSucc
  let b (j : Fin r.val) := P.ascendingColumn r.succ j.succ
  let x (j : Fin r.val) := P.ascendingColumn r.castSucc j
  have h := P.normalized_row_weight weights r
  have hConfig := congrArg (fun τ : Configuration N =>
    ∏ c, (τ.val.occupation r c).weight weights) (Configuration.pathRows_configuration σ)
  change (∏ c, (P.edges.occupation r c).weight weights) =
    (∏ c, (σ.val.occupation r c).weight weights) at hConfig
  simp only [weights_a, div_one, weights_straightRatio, one_pow, weights_turnRatio, one_mul,
    weights_contactFactor, fullVertex_count_ascending, hConfig] at h
  rw [h]
  change (Real.sqrt 2 * ∏ j, rowWeight weights ((b j).val - (x j).val)) *
    (1 / 2 : ℝ) ^ (Finset.univ.filter fun j => x j = a j).card =
      Real.sqrt 2 * ∏ j, if x j = a j ∨ x j = b j then 1 else 2
  have hCount : (∏ j, if x j = a j then (1 / 2 : ℝ) else 1) =
      (1 / 2 : ℝ) ^ (Finset.univ.filter fun j => x j = a j).card := by
    rw [Finset.prod_ite (fun _ : Fin r.val => (1 / 2 : ℝ)) (fun _ : Fin r.val => (1 : ℝ)),
      Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [← hCount, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  have hj : a j ≤ x j ∧ x j ≤ b j := P.ascendingColumn_stagger r j
  have hab : a j < b j :=
    ((P.occupied r.succ).orderEmbOfFin (P.rowCard r.succ)).strictMono (Fin.castSucc_lt_succ (i := j))
  have hsub : (b j).val - (x j).val = 0 ↔ x j = b j := by
    constructor
    · intro he
      have hj' : (x j).val ≤ (b j).val := hj.2
      exact Fin.ext (by omega)
    · intro he
      rw [he, Nat.sub_self]
  simp only [rowWeight_weights, hsub]
  by_cases hl : x j = a j <;> by_cases hr : x j = b j
  · exact (hab.ne (hl.symm.trans hr)).elim
  · rw [if_neg hr, if_pos hl, if_pos (Or.inl hl)]
    norm_num
  · rw [if_pos hr, if_neg hl, if_pos (Or.inr hr), mul_one]
  · simp [hl, hr]

end

end SixVertexJams.FreeFermion

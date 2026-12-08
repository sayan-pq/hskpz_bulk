import AggarwalHuang.EllipticDiscreteEnergy

/-!
# Discrete 2D Caccioppoli, square-annulus Poincaré, and Widman hole-filling

For any grid solution `w : GridFn M N` of the linear discrete divergence-form
elliptic equation `discLinElliptic ht hy a w = 0` with `0 < λ ≤ a ≤ Λ`, this
module proves:
1. Exact discrete summation by parts (`discLinElliptic_sum_by_parts`).
2. Discrete Caccioppoli inequality (`discLinElliptic_caccioppoli`) from a
   three-squares pointwise edge identity.
3. Discrete rectangle & square-annulus Poincaré inequalities
   (`disc_rect_poincare`, `disc_annulus_poincare`).
4. Discrete 2D Widman hole-filling (`disc_widman_hole_filling`) giving uniform
   energy decay `E(Q_r) ≤ θ E(Q_{2r})` with `θ = θ(λ, Λ) < 1` independent of
   the mesh size `(ht, hy)` and grid dimensions `(M, N)`.
-/

namespace AggarwalHuang

open Set Finset
open scoped BigOperators

noncomputable section

/-- Exact 1D summation by parts for a sequence vanishing at both endpoints `0` and `M + 1`. -/
theorem sum_by_parts_1d {M : ℕ} (F : Fin (M + 1) → ℝ) (g : Fin (M + 2) → ℝ)
    (hg0 : g 0 = 0) (hgEnd : g (Fin.last (M + 1)) = 0) :
    (∑ i : Fin M, (F i.succ - F i.castSucc) * g i.succ.castSucc) =
      -(∑ i : Fin (M + 1), F i * (g i.succ - g i.castSucc)) := by
  -- Expand both sides and reindex by `Fin.sum_univ_succ` and `Fin.sum_univ_castSucc`.
  have h1 : (∑ i : Fin M, (F i.succ - F i.castSucc) * g i.succ.castSucc) =
      (∑ i : Fin M, F i.succ * g i.succ.castSucc) -
      (∑ i : Fin M, F i.castSucc * g i.succ.castSucc) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  have h2 : (∑ i : Fin (M + 1), F i * (g i.succ - g i.castSucc)) =
      (∑ i : Fin (M + 1), F i * g i.succ) -
      (∑ i : Fin (M + 1), F i * g i.castSucc) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hA : (∑ i : Fin (M + 1), F i * g i.castSucc) =
      ∑ i : Fin M, F i.succ * g i.succ.castSucc := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero, hg0, mul_zero, zero_add]
  have hB : (∑ i : Fin (M + 1), F i * g i.succ) =
      ∑ i : Fin M, F i.castSucc * g i.succ.castSucc := by
    rw [Fin.sum_univ_castSucc]
    have hLast : (Fin.last M).succ = Fin.last (M + 1) := by ext; simp
    rw [hLast, hgEnd, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hEq : i.castSucc.succ = i.succ.castSucc := by ext; simp
    rw [hEq]
  rw [h1, h2, hA, hB]
  ring

/-- Exact 2D discrete summation by parts for `discLinElliptic ht hy a w` tested
against any grid function `φ` vanishing on the boundary. -/
theorem discLinElliptic_sum_by_parts {M N : ℕ} {ht hy : ℝ}
    (a : Fin (M + 2) → Fin (N + 1) → ℝ) (w φ : GridFn M N)
    (hφ : ∀ i j, isGridBoundary i j → φ i j = 0) :
    (∑ i : Fin M, ∑ j : Fin N, discLinElliptic ht hy a w i j * φ i.succ.castSucc j.succ.castSucc) =
      -((∑ i : Fin (M + 1), ∑ j : Fin (N + 2), discDt ht w i j * discDt ht φ i j) +
        (∑ i : Fin (M + 2), ∑ j : Fin (N + 1), a i j * discDy hy w i j * discDy hy φ i j)) := by
  have hSplit :
      (∑ i : Fin M, ∑ j : Fin N, discLinElliptic ht hy a w i j * φ i.succ.castSucc j.succ.castSucc) =
      (∑ j : Fin N, ∑ i : Fin M,
        (discDt ht w i.succ j.succ.castSucc - discDt ht w i.castSucc j.succ.castSucc) / ht *
          φ i.succ.castSucc j.succ.castSucc) +
      (∑ i : Fin M, ∑ j : Fin N,
        (a i.succ.castSucc j.succ * discDy hy w i.succ.castSucc j.succ -
         a i.succ.castSucc j.castSucc * discDy hy w i.succ.castSucc j.castSucc) / hy *
          φ i.succ.castSucc j.succ.castSucc) := by
    unfold discLinElliptic
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  have hTime :
      (∑ j : Fin N, ∑ i : Fin M,
        (discDt ht w i.succ j.succ.castSucc - discDt ht w i.castSucc j.succ.castSucc) / ht *
          φ i.succ.castSucc j.succ.castSucc) =
      -(∑ i : Fin (M + 1), ∑ j : Fin (N + 2), discDt ht w i j * discDt ht φ i j) := by
    have hRow (j : Fin N) :
        (∑ i : Fin M, (discDt ht w i.succ j.succ.castSucc - discDt ht w i.castSucc j.succ.castSucc) / ht *
          φ i.succ.castSucc j.succ.castSucc) =
        -(∑ i : Fin (M + 1), discDt ht w i j.succ.castSucc * discDt ht φ i j.succ.castSucc) := by
      have hPull :
          (∑ i : Fin M, (discDt ht w i.succ j.succ.castSucc - discDt ht w i.castSucc j.succ.castSucc) / ht *
            φ i.succ.castSucc j.succ.castSucc) =
          (∑ i : Fin M, (discDt ht w i.succ j.succ.castSucc - discDt ht w i.castSucc j.succ.castSucc) *
            φ i.succ.castSucc j.succ.castSucc) / ht := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hPull, sum_by_parts_1d (fun i => discDt ht w i j.succ.castSucc) (fun i => φ i j.succ.castSucc)
        (hφ 0 _ (Or.inl rfl)) (hφ (Fin.last (M + 1)) _ (Or.inr (Or.inl rfl)))]
      rw [neg_div, div_eq_mul_inv, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold discDt; ring
    simp_rw [hRow, Finset.sum_neg_distrib]
    congr 1
    symm
    rw [Finset.sum_comm]
    -- Extend `j : Fin N` to `j : Fin (N + 2)` since boundary rows `j = 0` and `j = N + 1` vanish.
    rw [Fin.sum_univ_succ]
    have hBot : (∑ i : Fin (M + 1), discDt ht w i 0 * discDt ht φ i 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have h0 : discDt ht φ i 0 = 0 := by
        unfold discDt
        rw [hφ _ 0 (Or.inr (Or.inr (Or.inl rfl))), hφ _ 0 (Or.inr (Or.inr (Or.inl rfl))), sub_self, zero_div]
      rw [h0, mul_zero]
    rw [hBot, zero_add, Fin.sum_univ_castSucc]
    have hTop : (∑ i : Fin (M + 1), discDt ht w i (Fin.last N).succ * discDt ht φ i (Fin.last N).succ) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hLast : (Fin.last N).succ = Fin.last (N + 1) := by ext; simp
      have h0 : discDt ht φ i (Fin.last N).succ = 0 := by
        unfold discDt
        rw [hLast, hφ _ (Fin.last (N + 1)) (Or.inr (Or.inr (Or.inr rfl))),
          hφ _ (Fin.last (N + 1)) (Or.inr (Or.inr (Or.inr rfl))), sub_self, zero_div]
      rw [h0, mul_zero]
    rw [hTop, add_zero]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hj : j.castSucc.succ = j.succ.castSucc := by ext; simp
    rw [hj]
  have hSpace :
      (∑ i : Fin M, ∑ j : Fin N,
        (a i.succ.castSucc j.succ * discDy hy w i.succ.castSucc j.succ -
         a i.succ.castSucc j.castSucc * discDy hy w i.succ.castSucc j.castSucc) / hy *
          φ i.succ.castSucc j.succ.castSucc) =
      -(∑ i : Fin (M + 2), ∑ j : Fin (N + 1), a i j * discDy hy w i j * discDy hy φ i j) := by
    have hCol (i : Fin M) :
        (∑ j : Fin N, (a i.succ.castSucc j.succ * discDy hy w i.succ.castSucc j.succ -
          a i.succ.castSucc j.castSucc * discDy hy w i.succ.castSucc j.castSucc) / hy *
          φ i.succ.castSucc j.succ.castSucc) =
        -(∑ j : Fin (N + 1), a i.succ.castSucc j * discDy hy w i.succ.castSucc j * discDy hy φ i.succ.castSucc j) := by
      have hPull :
          (∑ j : Fin N, (a i.succ.castSucc j.succ * discDy hy w i.succ.castSucc j.succ -
            a i.succ.castSucc j.castSucc * discDy hy w i.succ.castSucc j.castSucc) / hy *
            φ i.succ.castSucc j.succ.castSucc) =
          (∑ j : Fin N, (a i.succ.castSucc j.succ * discDy hy w i.succ.castSucc j.succ -
            a i.succ.castSucc j.castSucc * discDy hy w i.succ.castSucc j.castSucc) *
            φ i.succ.castSucc j.succ.castSucc) / hy := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hPull, sum_by_parts_1d (fun j => a i.succ.castSucc j * discDy hy w i.succ.castSucc j)
        (fun j => φ i.succ.castSucc j)
        (hφ _ 0 (Or.inr (Or.inr (Or.inl rfl)))) (hφ _ (Fin.last (N + 1)) (Or.inr (Or.inr (Or.inr rfl))))]
      rw [neg_div, div_eq_mul_inv, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold discDy; ring
    simp_rw [hCol, Finset.sum_neg_distrib]
    congr 1
    symm
    rw [Fin.sum_univ_succ]
    have hLeft : (∑ j : Fin (N + 1), a 0 j * discDy hy w 0 j * discDy hy φ 0 j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have h0 : discDy hy φ 0 j = 0 := by
        unfold discDy; rw [hφ 0 _ (Or.inl rfl), hφ 0 _ (Or.inl rfl), sub_self, zero_div]
      rw [h0, mul_zero]
    rw [hLeft, zero_add, Fin.sum_univ_castSucc]
    have hRight : (∑ j : Fin (N + 1), a (Fin.last M).succ j * discDy hy w (Fin.last M).succ j *
        discDy hy φ (Fin.last M).succ j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hLast : (Fin.last M).succ = Fin.last (M + 1) := by ext; simp
      have h0 : discDy hy φ (Fin.last M).succ j = 0 := by
        unfold discDy
        rw [hLast, hφ (Fin.last (M + 1)) _ (Or.inr (Or.inl rfl)),
          hφ (Fin.last (M + 1)) _ (Or.inr (Or.inl rfl)), sub_self, zero_div]
      rw [h0, mul_zero]
    rw [hRight, add_zero]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hi : i.castSucc.succ = i.succ.castSucc := by ext; simp
    rw [hi]
  rw [hSplit, hTime, hSpace]
  ring

/-- Exact three-squares pointwise edge inequality for discrete Caccioppoli:
`(1/4)(η_p² + η_q²)(v_q - v_p)² ≤ (v_q - v_p)(η_q² v_q - η_p² v_p) + (v_p² + v_q²)(η_q - η_p)²`. -/
theorem disc_caccioppoli_edge (η_p η_q v_p v_q : ℝ) :
    (1 / 4 : ℝ) * (η_p ^ 2 + η_q ^ 2) * (v_q - v_p) ^ 2 ≤
      (v_q - v_p) * (η_q ^ 2 * v_q - η_p ^ 2 * v_p) + (v_p ^ 2 + v_q ^ 2) * (η_q - η_p) ^ 2 := by
  have hSOS :
      4 * ((v_q - v_p) * (η_q ^ 2 * v_q - η_p ^ 2 * v_p) + (v_p ^ 2 + v_q ^ 2) * (η_q - η_p) ^ 2 -
        (1 / 4 : ℝ) * (η_p ^ 2 + η_q ^ 2) * (v_q - v_p) ^ 2) =
      (η_p * (v_q - v_p) + (v_p + v_q) * (η_q - η_p)) ^ 2 +
      (η_q * (v_q - v_p) + (v_p + v_q) * (η_q - η_p)) ^ 2 +
      2 * (v_p - v_q) ^ 2 * (η_q - η_p) ^ 2 := by ring
  nlinarith only [hSOS,
    sq_nonneg (η_p * (v_q - v_p) + (v_p + v_q) * (η_q - η_p)),
    sq_nonneg (η_q * (v_q - v_p) + (v_p + v_q) * (η_q - η_p)),
    mul_nonneg (sq_nonneg (v_p - v_q)) (sq_nonneg (η_q - η_p))]

/-- Discrete Caccioppoli inequality for any solution `w` of `discLinElliptic ht hy a w = 0`
with `0 < lam ≤ a ≤ Lam`, any cutoff `η` vanishing on the boundary, and any constant `c`. -/
theorem discLinElliptic_caccioppoli {M N : ℕ} {ht hy lam Lam c : ℝ}
    (hht : 0 < ht) (hhy : 0 < hy) (hlam : 0 < lam)
    {a : Fin (M + 2) → Fin (N + 1) → ℝ}
    (haLo : ∀ i j, lam ≤ a i j) (haHi : ∀ i j, a i j ≤ Lam)
    {w η : GridFn M N}
    (hη : ∀ i j, isGridBoundary i j → η i j = 0)
    (hEL : ∀ i j, discLinElliptic ht hy a w i j = 0) :
    (min 1 lam / 4) *
      ((∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
          ((η i.castSucc j) ^ 2 + (η i.succ j) ^ 2) * (discDt ht w i j) ^ 2) +
       (∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
          ((η i j.castSucc) ^ 2 + (η i j.succ) ^ 2) * (discDy hy w i j) ^ 2)) ≤
    max 1 Lam *
      ((∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
          ((w i.castSucc j - c) ^ 2 + (w i.succ j - c) ^ 2) * (discDt ht η i j) ^ 2) +
       (∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
          ((w i j.castSucc - c) ^ 2 + (w i j.succ - c) ^ 2) * (discDy hy η i j) ^ 2)) := by
  let v : GridFn M N := fun i j => w i j - c
  let φ : GridFn M N := fun i j => (η i j) ^ 2 * v i j
  have hφ : ∀ i j, isGridBoundary i j → φ i j = 0 := fun i j hb => by
    simp [φ, hη i j hb]
  have hDtEq (i : Fin (M + 1)) (j : Fin (N + 2)) : discDt ht v i j = discDt ht w i j := by
    unfold discDt v; ring
  have hDyEq (i : Fin (M + 2)) (j : Fin (N + 1)) : discDy hy v i j = discDy hy w i j := by
    unfold discDy v; ring
  have hELv (i : Fin M) (j : Fin N) : discLinElliptic ht hy a v i j = 0 := by
    have hEq : discLinElliptic ht hy a v i j = discLinElliptic ht hy a w i j := by
      unfold discLinElliptic; simp_rw [hDtEq, hDyEq]
    rw [hEq, hEL i j]
  have hIBP := discLinElliptic_sum_by_parts (ht := ht) (hy := hy) a v φ hφ
  have hZeroSum :
      (∑ i : Fin (M + 1), ∑ j : Fin (N + 2), discDt ht v i j * discDt ht φ i j) +
      (∑ i : Fin (M + 2), ∑ j : Fin (N + 1), a i j * discDy hy v i j * discDy hy φ i j) = 0 := by
    have hL : (∑ i : Fin M, ∑ j : Fin N, discLinElliptic ht hy a v i j * φ i.succ.castSucc j.succ.castSucc) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [hELv i j, zero_mul]
    rw [hL] at hIBP
    linarith only [hIBP]
  have hT_edge (i : Fin (M + 1)) (j : Fin (N + 2)) :
      (1 / 4 : ℝ) * ((η i.castSucc j) ^ 2 + (η i.succ j) ^ 2) * (discDt ht v i j) ^ 2 ≤
        discDt ht v i j * discDt ht φ i j +
        ((v i.castSucc j) ^ 2 + (v i.succ j) ^ 2) * (discDt ht η i j) ^ 2 := by
    have h := disc_caccioppoli_edge (η i.castSucc j) (η i.succ j) (v i.castSucc j) (v i.succ j)
    have hDiv := div_le_div_of_nonneg_right h (sq_nonneg ht)
    refine le_trans (le_of_eq ?_) (hDiv.trans_eq ?_)
    · unfold discDt; field_simp [hht.ne']
    · unfold discDt φ; field_simp [hht.ne']
  have hY_edge (i : Fin (M + 2)) (j : Fin (N + 1)) :
      (1 / 4 : ℝ) * a i j * ((η i j.castSucc) ^ 2 + (η i j.succ) ^ 2) * (discDy hy v i j) ^ 2 ≤
        a i j * discDy hy v i j * discDy hy φ i j +
        a i j * ((v i j.castSucc) ^ 2 + (v i j.succ) ^ 2) * (discDy hy η i j) ^ 2 := by
    have h := disc_caccioppoli_edge (η i j.castSucc) (η i j.succ) (v i j.castSucc) (v i j.succ)
    have hDiv := div_le_div_of_nonneg_right h (sq_nonneg hy)
    have haPos : 0 < a i j := hlam.trans_le (haLo i j)
    have hMul := mul_le_mul_of_nonneg_left hDiv haPos.le
    refine le_trans (le_of_eq ?_) (hMul.trans_eq ?_)
    · unfold discDy; field_simp [hhy.ne']
    · unfold discDy φ; field_simp [hhy.ne']
  have hSumT :
      (1 / 4 : ℝ) * (∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
          ((η i.castSucc j) ^ 2 + (η i.succ j) ^ 2) * (discDt ht v i j) ^ 2) ≤
      (∑ i : Fin (M + 1), ∑ j : Fin (N + 2), discDt ht v i j * discDt ht φ i j) +
      (∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
          ((v i.castSucc j) ^ 2 + (v i.succ j) ^ 2) * (discDt ht η i j) ^ 2) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simpa only [mul_assoc] using hT_edge i j
  have hSumY :
      (lam / 4) * (∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
          ((η i j.castSucc) ^ 2 + (η i j.succ) ^ 2) * (discDy hy v i j) ^ 2) ≤
      (∑ i : Fin (M + 2), ∑ j : Fin (N + 1), a i j * discDy hy v i j * discDy hy φ i j) +
      Lam * (∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
          ((v i j.castSucc) ^ 2 + (v i j.succ) ^ 2) * (discDy hy η i j) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hL1 : (lam / 4) * (((η i j.castSucc) ^ 2 + (η i j.succ) ^ 2) * (discDy hy v i j) ^ 2) ≤
        (1 / 4 : ℝ) * a i j * ((η i j.castSucc) ^ 2 + (η i j.succ) ^ 2) * (discDy hy v i j) ^ 2 := by
      have hNon : 0 ≤ ((η i j.castSucc) ^ 2 + (η i j.succ) ^ 2) * (discDy hy v i j) ^ 2 := by positivity
      have hC : lam / 4 ≤ (1 / 4 : ℝ) * a i j := by linarith only [haLo i j]
      have hM := mul_le_mul_of_nonneg_right hC hNon
      linarith only [hM]
    have hR1 : a i j * ((v i j.castSucc) ^ 2 + (v i j.succ) ^ 2) * (discDy hy η i j) ^ 2 ≤
        Lam * (((v i j.castSucc) ^ 2 + (v i j.succ) ^ 2) * (discDy hy η i j) ^ 2) := by
      have hNon : 0 ≤ ((v i j.castSucc) ^ 2 + (v i j.succ) ^ 2) * (discDy hy η i j) ^ 2 := by positivity
      have hM := mul_le_mul_of_nonneg_right (haHi i j) hNon
      linarith only [hM]
    exact hL1.trans ((hY_edge i j).trans (add_le_add_right hR1 _))
  have hMin1 : min 1 lam / 4 ≤ 1 / 4 := by linarith only [min_le_left (1 : ℝ) lam]
  have hMin2 : min 1 lam / 4 ≤ lam / 4 := by linarith only [min_le_right (1 : ℝ) lam]
  have hMax1 : (1 : ℝ) ≤ max 1 Lam := le_max_left 1 Lam
  have hMax2 : Lam ≤ max 1 Lam := le_max_right 1 Lam
  have hS1nn : 0 ≤ ∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
      ((η i.castSucc j) ^ 2 + (η i.succ j) ^ 2) * (discDt ht v i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hS2nn : 0 ≤ ∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
      ((η i j.castSucc) ^ 2 + (η i j.succ) ^ 2) * (discDy hy v i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hR1nn : 0 ≤ ∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
      ((v i.castSucc j) ^ 2 + (v i.succ j) ^ 2) * (discDt ht η i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hR2nn : 0 ≤ ∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
      ((v i j.castSucc) ^ 2 + (v i j.succ) ^ 2) * (discDy hy η i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  simp_rw [← hDtEq, ← hDyEq]
  have hAdd := add_le_add hSumT hSumY
  have hL_le := add_le_add (mul_le_mul_of_nonneg_right hMin1 hS1nn) (mul_le_mul_of_nonneg_right hMin2 hS2nn)
  have hR_le := add_le_add (mul_le_mul_of_nonneg_right hMax1 hR1nn) (mul_le_mul_of_nonneg_right hMax2 hR2nn)
  dsimp only [v] at hL_le hAdd hR_le hZeroSum ⊢
  linarith only [hL_le, hAdd, hR_le, hZeroSum]

/-- 1D discrete Poincaré inequality on an interval `{0, ..., L}` of length `L + 1`:
`∑_{i, j} (f i - f j)² ≤ (L + 1) * L * (L + 1) * ∑_{k < L} (f (k+1) - f k)²`. -/
theorem disc_1d_poincare_pairs {L : ℕ} (f : Fin (L + 1) → ℝ) :
    (∑ i : Fin (L + 1), ∑ j : Fin (L + 1), (f i - f j) ^ 2) ≤
      ((L + 1 : ℕ) : ℝ) ^ 2 * (L : ℝ) * (∑ k : Fin L, (f k.succ - f k.castSucc) ^ 2) := by
  have hPair (i j : Fin (L + 1)) :
      (f i - f j) ^ 2 ≤ (L : ℝ) * ∑ k : Fin L, (f k.succ - f k.castSucc) ^ 2 := by
    wlog hij : i ≤ j generalizing i j
    · rw [← neg_sub, neg_sq]; exact this j i (le_of_not_ge hij)
    have hTele : f j - f i = ∑ k ∈ (Finset.univ : Finset (Fin L)).filter
        (fun k => i.val ≤ k.val ∧ k.val < j.val), (f k.succ - f k.castSucc) := by
      -- Prove by induction on `d = j.val - i.val`
      have hGen : ∀ d : ℕ, (hd : i.val + d < L + 1) →
          f ⟨i.val + d, hd⟩ - f i = ∑ k ∈ (Finset.univ : Finset (Fin L)).filter
            (fun k => i.val ≤ k.val ∧ k.val < i.val + d), (f k.succ - f k.castSucc) := by
        intro d hd
        induction d with
        | zero =>
          simp only [add_zero, Fin.eta, sub_self]
          symm
          apply Finset.sum_eq_zero
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          omega
        | succ d ih =>
          let k₀ : Fin L := ⟨i.val + d, by omega⟩
          have hSet : (Finset.univ : Finset (Fin L)).filter (fun k => i.val ≤ k.val ∧ k.val < i.val + (d + 1)) =
              insert k₀ ((Finset.univ : Finset (Fin L)).filter (fun k => i.val ≤ k.val ∧ k.val < i.val + d)) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, k₀]
            omega
          have hNotMem : k₀ ∉ (Finset.univ : Finset (Fin L)).filter (fun k => i.val ≤ k.val ∧ k.val < i.val + d) := by
            simp [k₀]
          rw [hSet, Finset.sum_insert hNotMem, ← ih (by omega)]
          have hS1 : k₀.succ = ⟨i.val + (d + 1), hd⟩ := by ext; simp [k₀]; omega
          have hS2 : k₀.castSucc = ⟨i.val + d, by omega⟩ := by ext; simp [k₀]
          rw [hS1, hS2]
          ring
      have hEq : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le hij
      have h1 := hGen (j.val - i.val) (by omega)
      have hFin : (⟨i.val + (j.val - i.val), by omega⟩ : Fin (L + 1)) = j := Fin.ext hEq
      rw [hFin] at h1
      simpa only [hEq] using h1
    rw [← neg_sub, neg_sq, hTele]
    let S := (Finset.univ : Finset (Fin L)).filter (fun k => i.val ≤ k.val ∧ k.val < j.val)
    let d : Fin L → ℝ := fun k => f k.succ - f k.castSucc
    have hCS : (∑ k ∈ S, d k) ^ 2 ≤ (S.card : ℝ) * ∑ k ∈ S, (d k) ^ 2 := by
      have hNN : (0 : ℝ) ≤ ∑ a ∈ S, ∑ b ∈ S, (d a - d b) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hExp : (∑ a ∈ S, ∑ b ∈ S, (d a - d b) ^ 2) =
          2 * (S.card : ℝ) * (∑ a ∈ S, (d a) ^ 2) - 2 * (∑ a ∈ S, d a) ^ 2 := by
        have hT (a b : Fin L) : (d a - d b) ^ 2 = (d a) ^ 2 - 2 * (d a * d b) + (d b) ^ 2 := by ring
        simp_rw [hT, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      linarith only [hNN, hExp]
    have hCard : (S.card : ℝ) ≤ (L : ℝ) := by
      have h1 : S.card ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      exact_mod_cast h1
    have hSub : (∑ k ∈ S, (f k.succ - f k.castSucc) ^ 2) ≤ ∑ k : Fin L, (f k.succ - f k.castSucc) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have hSumNN : 0 ≤ ∑ k ∈ S, (f k.succ - f k.castSucc) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact hCS.trans ((mul_le_mul_of_nonneg_right hCard hSumNN).trans
      (mul_le_mul_of_nonneg_left hSub (Nat.cast_nonneg L)))
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hPair i j).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf
  exact le_rfl

/-- 2D discrete rectangle Poincaré inequality: for any grid function `f` on an
`(A + 1) × (B + 1)` rectangle, the sum of squared differences from its rectangle
average is bounded by `2 (max A B)²` times the edge gradient energy. -/
theorem disc_rect_poincare {A B : ℕ} (f : Fin (A + 1) → Fin (B + 1) → ℝ) :
    let avg : ℝ := (∑ i : Fin (A + 1), ∑ j : Fin (B + 1), f i j) /
      (((A + 1 : ℕ) : ℝ) * ((B + 1 : ℕ) : ℝ))
    (∑ i : Fin (A + 1), ∑ j : Fin (B + 1), (f i j - avg) ^ 2) ≤
      ((A : ℝ) * ((A + 1 : ℕ) : ℝ)) *
        (∑ i : Fin A, ∑ j : Fin (B + 1), (f i.succ j - f i.castSucc j) ^ 2) +
      ((B : ℝ) * ((B + 1 : ℕ) : ℝ)) *
        (∑ i : Fin (A + 1), ∑ j : Fin B, (f i j.succ - f i j.castSucc) ^ 2) := by
  intro avg
  let N_tot : ℝ := ((A + 1 : ℕ) : ℝ) * ((B + 1 : ℕ) : ℝ)
  have hNpos : 0 < N_tot := by dsimp only [N_tot]; positivity
  -- Standard variance identity: `2 * N_tot * ∑ (f p - avg)² = ∑_p ∑_q (f p - f q)²`.
  have hVar :
      2 * N_tot * (∑ i : Fin (A + 1), ∑ j : Fin (B + 1), (f i j - avg) ^ 2) =
      ∑ i₁ : Fin (A + 1), ∑ j₁ : Fin (B + 1), ∑ i₂ : Fin (A + 1), ∑ j₂ : Fin (B + 1),
        (f i₁ j₁ - f i₂ j₂) ^ 2 := by
    have hAvgSum : (∑ i : Fin (A + 1), ∑ j : Fin (B + 1), f i j) = N_tot * avg := by
      dsimp only [avg, N_tot]; field_simp [hNpos.ne']
    have hExpand1 :
        (∑ i : Fin (A + 1), ∑ j : Fin (B + 1), (f i j - avg) ^ 2) =
        (∑ i : Fin (A + 1), ∑ j : Fin (B + 1), (f i j) ^ 2) - N_tot * avg ^ 2 := by
      have hStep (i : Fin (A + 1)) (j : Fin (B + 1)) :
          (f i j - avg) ^ 2 = (f i j) ^ 2 - 2 * avg * f i j + avg ^ 2 := by ring
      simp_rw [hStep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hAvgSum]
      dsimp only [N_tot]; ring
    have hExpand2 :
        (∑ i₁ : Fin (A + 1), ∑ j₁ : Fin (B + 1), ∑ i₂ : Fin (A + 1), ∑ j₂ : Fin (B + 1),
          (f i₁ j₁ - f i₂ j₂) ^ 2) =
        2 * N_tot * (∑ i : Fin (A + 1), ∑ j : Fin (B + 1), (f i j) ^ 2) -
          2 * (∑ i : Fin (A + 1), ∑ j : Fin (B + 1), f i j) ^ 2 := by
      have hStep (i₁ i₂ : Fin (A + 1)) (j₁ j₂ : Fin (B + 1)) :
          (f i₁ j₁ - f i₂ j₂) ^ 2 = (f i₁ j₁) ^ 2 - 2 * (f i₁ j₁ * f i₂ j₂) + (f i₂ j₂) ^ 2 := by ring
      simp_rw [hStep, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      dsimp only [N_tot]; ring
    rw [hExpand1, hExpand2, hAvgSum]; ring
  -- Bound `(f i₁ j₁ - f i₂ j₂)² ≤ 2 (f i₁ j₁ - f i₂ j₁)² + 2 (f i₂ j₁ - f i₂ j₂)²` and apply 1D Poincaré.
  have hPairs :
      (∑ i₁ : Fin (A + 1), ∑ j₁ : Fin (B + 1), ∑ i₂ : Fin (A + 1), ∑ j₂ : Fin (B + 1),
        (f i₁ j₁ - f i₂ j₂) ^ 2) ≤
      2 * ((B + 1 : ℕ) : ℝ) * (((A + 1 : ℕ) : ℝ) ^ 2 * (A : ℝ) *
        (∑ j₁ : Fin (B + 1), ∑ i : Fin A, (f i.succ j₁ - f i.castSucc j₁) ^ 2)) +
      2 * ((A + 1 : ℕ) : ℝ) * (((B + 1 : ℕ) : ℝ) ^ 2 * (B : ℝ) *
        (∑ i₂ : Fin (A + 1), ∑ j : Fin B, (f i₂ j.succ - f i₂ j.castSucc) ^ 2)) := by
    have hTri (i₁ i₂ : Fin (A + 1)) (j₁ j₂ : Fin (B + 1)) :
        (f i₁ j₁ - f i₂ j₂) ^ 2 ≤ 2 * (f i₁ j₁ - f i₂ j₁) ^ 2 + 2 * (f i₂ j₁ - f i₂ j₂) ^ 2 := by
      nlinarith only [sq_nonneg ((f i₁ j₁ - f i₂ j₁) - (f i₂ j₁ - f i₂ j₂))]
    have hS := Finset.sum_le_sum fun i₁ (_ : i₁ ∈ Finset.univ) =>
      Finset.sum_le_sum fun j₁ (_ : j₁ ∈ Finset.univ) =>
      Finset.sum_le_sum fun i₂ (_ : i₂ ∈ Finset.univ) =>
      Finset.sum_le_sum fun j₂ (_ : j₂ ∈ Finset.univ) => hTri i₁ i₂ j₁ j₂
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hS
    refine hS.trans (add_le_add ?_ ?_)
    · -- First term: sum over `j₂` gives factor `B + 1`, then 1D Poincaré in `i₁, i₂`.
      have hEq1 :
          (∑ i₁ : Fin (A + 1), ∑ j₁ : Fin (B + 1), ∑ i₂ : Fin (A + 1), ∑ _j₂ : Fin (B + 1),
            (f i₁ j₁ - f i₂ j₁) ^ 2) =
          ((B + 1 : ℕ) : ℝ) * ∑ j₁ : Fin (B + 1), ∑ i₁ : Fin (A + 1), ∑ i₂ : Fin (A + 1),
            (f i₁ j₁ - f i₂ j₁) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [hEq1]
      have h1D :
          (∑ j₁ : Fin (B + 1), ∑ i₁ : Fin (A + 1), ∑ i₂ : Fin (A + 1), (f i₁ j₁ - f i₂ j₁) ^ 2) ≤
          ((A + 1 : ℕ) : ℝ) ^ 2 * (A : ℝ) *
            ∑ j₁ : Fin (B + 1), ∑ i : Fin A, (f i.succ j₁ - f i.castSucc j₁) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j₁ _ => disc_1d_poincare_pairs (fun i => f i j₁)
      have hMul := mul_le_mul_of_nonneg_left h1D (show 0 ≤ 2 * ((B + 1 : ℕ) : ℝ) by positivity)
      linarith only [hMul]
    · -- Second term: sum over `i₁` gives factor `A + 1`, then 1D Poincaré in `j₁, j₂`.
      have hEq2 :
          (∑ _i₁ : Fin (A + 1), ∑ j₁ : Fin (B + 1), ∑ i₂ : Fin (A + 1), ∑ j₂ : Fin (B + 1),
            (f i₂ j₁ - f i₂ j₂) ^ 2) =
          ((A + 1 : ℕ) : ℝ) * ∑ i₂ : Fin (A + 1), ∑ j₁ : Fin (B + 1), ∑ j₂ : Fin (B + 1),
            (f i₂ j₁ - f i₂ j₂) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 1
        rw [Finset.sum_comm]
      rw [hEq2]
      have h1D :
          (∑ i₂ : Fin (A + 1), ∑ j₁ : Fin (B + 1), ∑ j₂ : Fin (B + 1), (f i₂ j₁ - f i₂ j₂) ^ 2) ≤
          ((B + 1 : ℕ) : ℝ) ^ 2 * (B : ℝ) *
            ∑ i₂ : Fin (A + 1), ∑ j : Fin B, (f i₂ j.succ - f i₂ j.castSucc) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i₂ _ => disc_1d_poincare_pairs (fun j => f i₂ j)
      have hMul := mul_le_mul_of_nonneg_left h1D (show 0 ≤ 2 * ((A + 1 : ℕ) : ℝ) by positivity)
      linarith only [hMul]
  rw [← hVar] at hPairs
  have hSwap : (∑ j₁ : Fin (B + 1), ∑ i : Fin A, (f i.succ j₁ - f i.castSucc j₁) ^ 2) =
      ∑ i : Fin A, ∑ j₁ : Fin (B + 1), (f i.succ j₁ - f i.castSucc j₁) ^ 2 := Finset.sum_comm
  rw [hSwap] at hPairs
  have hCancel : 0 < 2 * N_tot := mul_pos two_pos hNpos
  apply le_of_mul_le_mul_left _ hCancel
  refine hPairs.trans_eq ?_
  dsimp only [N_tot]
  ring

/-- Abstract Widman hole-filling algebra step: if `E_in ≤ K * (E_out - E_in)` with
`0 ≤ K`, then `E_in ≤ (K / (1 + K)) * E_out`. -/
theorem widman_hole_filling_step {E_in E_out K : ℝ} (hK : 0 ≤ K)
    (hStep : E_in ≤ K * (E_out - E_in)) :
    E_in ≤ (K / (1 + K)) * E_out := by
  have h1K : 0 < 1 + K := by linarith only [hK]
  rw [div_mul_eq_mul_div, le_div_iff₀ h1K]
  linarith only [hStep]

/-- Iterated Widman geometric decay: if `E(m) ≤ θ * E(m + 1)` with `0 ≤ θ` for all `m < d`,
then `E(0) ≤ θ ^ d * E(d)`. -/
theorem widman_geometric_decay {E : ℕ → ℝ} {θ : ℝ} (hθ : 0 ≤ θ) (d : ℕ)
    (hStep : ∀ m < d, E m ≤ θ * E (m + 1)) :
    E 0 ≤ θ ^ d * E d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hPrev := ih (fun m hm => hStep m (Nat.lt_succ_of_lt hm))
    have hLast := hStep d (Nat.lt_succ_self d)
    have hMul := mul_le_mul_of_nonneg_left hLast (pow_nonneg hθ d)
    refine hPrev.trans (hMul.trans_eq ?_)
    rw [pow_succ]; ring

/-! ### Part 2: Discrete 4-Rectangle Annulus Poincaré, Box Widman Decay, and 2D Discrete Morrey -/

/-- `ℓ∞` grid distance between `(i, j)` and `(i₀, j₀)` in `ℕ`. -/
def gridLinfDist (i₀ j₀ i j : ℕ) : ℕ :=
  max (max (i - i₀) (i₀ - i)) (max (j - j₀) (j₀ - j))

lemma gridLinfDist_le_iff {i₀ j₀ r i j : ℕ} (hi₀ : r ≤ i₀) (hj₀ : r ≤ j₀) :
    gridLinfDist i₀ j₀ i j ≤ r ↔ i₀ - r ≤ i ∧ i ≤ i₀ + r ∧ j₀ - r ≤ j ∧ j ≤ j₀ + r := by
  unfold gridLinfDist; omega

lemma gridLinfDist_step_t (i₀ j₀ i j : ℕ) :
    gridLinfDist i₀ j₀ (i + 1) j ≤ gridLinfDist i₀ j₀ i j + 1 ∧
    gridLinfDist i₀ j₀ i j ≤ gridLinfDist i₀ j₀ (i + 1) j + 1 := by
  unfold gridLinfDist; omega

lemma gridLinfDist_step_y (i₀ j₀ i j : ℕ) :
    gridLinfDist i₀ j₀ i (j + 1) ≤ gridLinfDist i₀ j₀ i j + 1 ∧
    gridLinfDist i₀ j₀ i j ≤ gridLinfDist i₀ j₀ i (j + 1) + 1 := by
  unfold gridLinfDist; omega

/-- Scale-invariant discrete Dirichlet energy on all grid edges with both endpoints
inside the `ℓ∞` box `[i₀ - r, i₀ + r] × [j₀ - r, j₀ + r]`. -/
def boxEnergy {M N : ℕ} (ht hy : ℝ) (w : GridFn M N) (i₀ j₀ r : ℕ) : ℝ :=
  (hy / ht) * (∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
    if i₀ - r ≤ i.val ∧ i.val + 1 ≤ i₀ + r ∧ j₀ - r ≤ j.val ∧ j.val ≤ j₀ + r
    then (w i.succ j - w i.castSucc j) ^ 2 else 0) +
  (ht / hy) * (∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
    if i₀ - r ≤ i.val ∧ i.val ≤ i₀ + r ∧ j₀ - r ≤ j.val ∧ j.val + 1 ≤ j₀ + r
    then (w i j.succ - w i j.castSucc) ^ 2 else 0)

/-- Unweighted edge energy on the `ℓ∞` box of radius `r` around `(i₀, j₀)`. -/
def boxUnweightedEnergy {M N : ℕ} (w : GridFn M N) (i₀ j₀ r : ℕ) : ℝ :=
  boxEnergy 1 1 w i₀ j₀ r

lemma boxEnergy_nonneg {M N : ℕ} {ht hy : ℝ} (hht : 0 < ht) (hhy : 0 < hy)
    (w : GridFn M N) (i₀ j₀ r : ℕ) : 0 ≤ boxEnergy ht hy w i₀ j₀ r := by
  unfold boxEnergy
  refine add_nonneg (mul_nonneg (div_nonneg hhy.le hht.le) ?_) (mul_nonneg (div_nonneg hht.le hhy.le) ?_)
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

lemma boxEnergy_mono {M N : ℕ} {ht hy : ℝ} (hht : 0 < ht) (hhy : 0 < hy)
    (w : GridFn M N) {i₀ j₀ r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    boxEnergy ht hy w i₀ j₀ r₁ ≤ boxEnergy ht hy w i₀ j₀ r₂ := by
  unfold boxEnergy
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (div_nonneg hhy.le hht.le))
    (mul_le_mul_of_nonneg_left ?_ (div_nonneg hht.le hhy.le))
  · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2; omega
    · exact sq_nonneg _
    · exact le_rfl
  · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2; omega
    · exact sq_nonneg _
    · exact le_rfl

/-- Sub-rectangle average comparison: if two sub-rectangles `R₁, R₂` of `Fin (M+2) × Fin (N+2)`
overlap in a nonempty set `Q`, then the squared difference of their averages is bounded by
`2 / |Q|` times the sum of their variances on `Q`. -/
lemma avg_sub_sq_le_of_overlap {α : Type*} [DecidableEq α] (f : α → ℝ)
    (Q : Finset α) (hQ : Q.Nonempty) (c₁ c₂ : ℝ) :
    (c₁ - c₂) ^ 2 ≤ (2 / (Q.card : ℝ)) *
      ((∑ p ∈ Q, (f p - c₁) ^ 2) + (∑ p ∈ Q, (f p - c₂) ^ 2)) := by
  have hQpos : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr hQ.card_pos
  have hPt (p : α) : (c₁ - c₂) ^ 2 ≤ 2 * (f p - c₁) ^ 2 + 2 * (f p - c₂) ^ 2 := by
    nlinarith only [sq_nonneg ((f p - c₁) + (f p - c₂))]
  have hSum := Finset.sum_le_sum fun p (_ : p ∈ Q) => hPt p
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hSum
  rw [div_mul_eq_mul_div, le_div_iff₀ hQpos]
  linarith only [hSum]

/-- Variance around an arbitrary shifted constant `c₂` compared to `c₁` on a finite set `S`. -/
lemma sum_sq_sub_le_shift {α : Type*} (f : α → ℝ) (S : Finset α) (c₁ c₂ : ℝ) :
    (∑ p ∈ S, (f p - c₂) ^ 2) ≤
      2 * (∑ p ∈ S, (f p - c₁) ^ 2) + 2 * (S.card : ℝ) * (c₁ - c₂) ^ 2 := by
  have hPt (p : α) : (f p - c₂) ^ 2 ≤ 2 * (f p - c₁) ^ 2 + 2 * (c₁ - c₂) ^ 2 := by
    nlinarith only [sq_nonneg ((f p - c₁) - (c₁ - c₂))]
  have hSum := Finset.sum_le_sum fun p (_ : p ∈ S) => hPt p
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hSum
  linarith only [hSum]

/-- Sub-rectangle Poincaré on a coordinate-aligned sub-box `[a, a + A] × [b, b + B]`
inside `Fin (M + 2) × Fin (N + 2)`. -/
theorem disc_subrect_poincare {M N : ℕ} (w : GridFn M N)
    {a A b B : ℕ} (ha : a + A < M + 2) (hb : b + B < N + 2) :
    let S : Finset (Fin (M + 2) × Fin (N + 2)) :=
      Finset.univ.filter fun p => a ≤ p.1.val ∧ p.1.val ≤ a + A ∧ b ≤ p.2.val ∧ p.2.val ≤ b + B
    let avg : ℝ := (∑ p ∈ S, w p.1 p.2) / (S.card : ℝ)
    (∑ p ∈ S, (w p.1 p.2 - avg) ^ 2) ≤
      ((A : ℝ) * ((A + 1 : ℕ) : ℝ)) *
        (∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
          if a ≤ i.val ∧ i.val + 1 ≤ a + A ∧ b ≤ j.val ∧ j.val ≤ b + B
          then (w i.succ j - w i.castSucc j) ^ 2 else 0) +
      ((B : ℝ) * ((B + 1 : ℕ) : ℝ)) *
        (∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
          if a ≤ i.val ∧ i.val ≤ a + A ∧ b ≤ j.val ∧ j.val + 1 ≤ b + B
          then (w i j.succ - w i j.castSucc) ^ 2 else 0) := by
  intro S avg
  let f : Fin (A + 1) → Fin (B + 1) → ℝ :=
    fun i j => w ⟨a + i.val, by omega⟩ ⟨b + j.val, by omega⟩
  have hSumEq (g : Fin (M + 2) × Fin (N + 2) → ℝ) :
      (∑ p ∈ S, g p) = ∑ i : Fin (A + 1), ∑ j : Fin (B + 1),
        g (⟨a + i.val, by omega⟩, ⟨b + j.val, by omega⟩) := by
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_bij (fun (p : Fin (M + 2) × Fin (N + 2)) hp =>
        (⟨p.1.val - a, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp; omega⟩,
         ⟨p.2.val - b, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp; omega⟩))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ hEq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      simp only [Prod.mk.injEq, Fin.ext_iff] at hEq
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · rintro ⟨i, j⟩ _
      refine ⟨(⟨a + i.val, by omega⟩, ⟨b + j.val, by omega⟩), ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      congr 1; exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  have hCard : (S.card : ℝ) = ((A + 1 : ℕ) : ℝ) * ((B + 1 : ℕ) : ℝ) := by
    have h1 := hSumEq (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hAvg : avg = (∑ i : Fin (A + 1), ∑ j : Fin (B + 1), f i j) /
      (((A + 1 : ℕ) : ℝ) * ((B + 1 : ℕ) : ℝ)) := by
    dsimp only [avg, f]; rw [hCard, hSumEq (fun p => w p.1 p.2)]
  have hP := disc_rect_poincare f
  rw [hSumEq (fun p => (w p.1 p.2 - avg) ^ 2), hAvg]
  refine hP.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · -- Horizontal edges bijection
    rw [← Fintype.sum_prod_type']
    have hRHS : (∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
        if a ≤ i.val ∧ i.val + 1 ≤ a + A ∧ b ≤ j.val ∧ j.val ≤ b + B
        then (w i.succ j - w i.castSucc j) ^ 2 else 0) =
      ∑ p ∈ (Finset.univ : Finset (Fin (M + 1) × Fin (N + 2))).filter
        (fun p => a ≤ p.1.val ∧ p.1.val + 1 ≤ a + A ∧ b ≤ p.2.val ∧ p.2.val ≤ b + B),
        (w p.1.succ p.2 - w p.1.castSucc p.2) ^ 2 := by
      rw [← Fintype.sum_prod_type', Finset.sum_filter]
    rw [hRHS]
    refine le_of_eq (Finset.sum_bij (fun (p : Fin A × Fin (B + 1)) _ =>
        (⟨a + p.1.val, by omega⟩, ⟨b + p.2.val, by omega⟩)) ?_ ?_ ?_ ?_)
    · intro p _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro p₁ _ p₂ _ hEq; simp only [Prod.mk.injEq, Fin.ext_iff] at hEq
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · rintro ⟨i, j⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(⟨i.val - a, by omega⟩, ⟨j.val - b, by omega⟩), Finset.mem_univ _, ?_⟩
      exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    · intro p _
      have h1 : (⟨a + p.1.val, by omega⟩ : Fin (M + 1)).succ = ⟨a + p.1.succ.val, by omega⟩ := by
        ext; simp; omega
      have h2 : (⟨a + p.1.val, by omega⟩ : Fin (M + 1)).castSucc = ⟨a + p.1.castSucc.val, by omega⟩ := by
        ext; simp
      simp only [f, h1, h2]
  · -- Vertical edges bijection
    rw [← Fintype.sum_prod_type']
    have hRHS : (∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
        if a ≤ i.val ∧ i.val ≤ a + A ∧ b ≤ j.val ∧ j.val + 1 ≤ b + B
        then (w i j.succ - w i j.castSucc) ^ 2 else 0) =
      ∑ p ∈ (Finset.univ : Finset (Fin (M + 2) × Fin (N + 1))).filter
        (fun p => a ≤ p.1.val ∧ p.1.val ≤ a + A ∧ b ≤ p.2.val ∧ p.2.val + 1 ≤ b + B),
        (w p.1 p.2.succ - w p.1 p.2.castSucc) ^ 2 := by
      rw [← Fintype.sum_prod_type', Finset.sum_filter]
    rw [hRHS]
    refine le_of_eq (Finset.sum_bij (fun (p : Fin (A + 1) × Fin B) _ =>
        (⟨a + p.1.val, by omega⟩, ⟨b + p.2.val, by omega⟩)) ?_ ?_ ?_ ?_)
    · intro p _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro p₁ _ p₂ _ hEq; simp only [Prod.mk.injEq, Fin.ext_iff] at hEq
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · rintro ⟨i, j⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(⟨i.val - a, by omega⟩, ⟨j.val - b, by omega⟩), Finset.mem_univ _, ?_⟩
      exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    · intro p _
      have h1 : (⟨b + p.2.val, by omega⟩ : Fin (N + 1)).succ = ⟨b + p.2.succ.val, by omega⟩ := by
        ext; simp; omega
      have h2 : (⟨b + p.2.val, by omega⟩ : Fin (N + 1)).castSucc = ⟨b + p.2.castSucc.val, by omega⟩ := by
        ext; simp
      simp only [f, h1, h2]

/-- Discrete 4-rectangle square-annulus Poincaré inequality on the vertex annulus
`Ann(r, 3r) = {p | r + 1 ≤ d_∞(p, (i₀, j₀)) ≤ 3 r}` (100% disjoint from `box(r)`!):
there exists a constant `c` (the average on the bottom strip) such that
`∑_{p ∈ Ann} (w(p) - c)² ≤ 100000 * r² * (boxUnweightedEnergy(3r) - boxUnweightedEnergy(r))`. -/
theorem disc_annulus_poincare {M N : ℕ} (w : GridFn M N)
    {i₀ j₀ r : ℕ} (hr : 1 ≤ r)
    (hiLo : 3 * r ≤ i₀) (hiHi : i₀ + 3 * r < M + 2)
    (hjLo : 3 * r ≤ j₀) (hjHi : j₀ + 3 * r < N + 2) :
    ∃ c : ℝ,
      (∑ p ∈ (Finset.univ : Finset (Fin (M + 2) × Fin (N + 2))).filter
          (fun p => r + 1 ≤ gridLinfDist i₀ j₀ p.1.val p.2.val ∧
            gridLinfDist i₀ j₀ p.1.val p.2.val ≤ 3 * r),
          (w p.1 p.2 - c) ^ 2) ≤
        (100000 : ℝ) * (r : ℝ) ^ 2 *
          (boxUnweightedEnergy w i₀ j₀ (3 * r) - boxUnweightedEnergy w i₀ j₀ r) := by
  let S_B : Finset (Fin (M + 2) × Fin (N + 2)) :=
    Finset.univ.filter fun p => i₀ - 3 * r ≤ p.1.val ∧ p.1.val ≤ i₀ - 3 * r + 6 * r ∧
      j₀ - 3 * r ≤ p.2.val ∧ p.2.val ≤ j₀ - 3 * r + (2 * r - 1)
  let S_T : Finset (Fin (M + 2) × Fin (N + 2)) :=
    Finset.univ.filter fun p => i₀ - 3 * r ≤ p.1.val ∧ p.1.val ≤ i₀ - 3 * r + 6 * r ∧
      j₀ + r + 1 ≤ p.2.val ∧ p.2.val ≤ j₀ + r + 1 + (2 * r - 1)
  let S_L : Finset (Fin (M + 2) × Fin (N + 2)) :=
    Finset.univ.filter fun p => i₀ - 3 * r ≤ p.1.val ∧ p.1.val ≤ i₀ - 3 * r + (2 * r - 1) ∧
      j₀ - 3 * r ≤ p.2.val ∧ p.2.val ≤ j₀ - 3 * r + 6 * r
  let S_R : Finset (Fin (M + 2) × Fin (N + 2)) :=
    Finset.univ.filter fun p => i₀ + r + 1 ≤ p.1.val ∧ p.1.val ≤ i₀ + r + 1 + (2 * r - 1) ∧
      j₀ - 3 * r ≤ p.2.val ∧ p.2.val ≤ j₀ - 3 * r + 6 * r
  let c_B := (∑ p ∈ S_B, w p.1 p.2) / (S_B.card : ℝ)
  let c_T := (∑ p ∈ S_T, w p.1 p.2) / (S_T.card : ℝ)
  let c_L := (∑ p ∈ S_L, w p.1 p.2) / (S_L.card : ℝ)
  let c_R := (∑ p ∈ S_R, w p.1 p.2) / (S_R.card : ℝ)
  refine ⟨c_B, ?_⟩
  let E_ann := boxUnweightedEnergy w i₀ j₀ (3 * r) - boxUnweightedEnergy w i₀ j₀ r
  -- Helper: any edge inside `S_B, S_T, S_L, S_R` lies in `box(3r)` and NOT in `box(r)`!
  have hDiffEq : E_ann =
      (∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
        if (i₀ - 3 * r ≤ i.val ∧ i.val + 1 ≤ i₀ + 3 * r ∧ j₀ - 3 * r ≤ j.val ∧ j.val ≤ j₀ + 3 * r) ∧
           ¬ (i₀ - r ≤ i.val ∧ i.val + 1 ≤ i₀ + r ∧ j₀ - r ≤ j.val ∧ j.val ≤ j₀ + r)
        then (w i.succ j - w i.castSucc j) ^ 2 else 0) +
      (∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
        if (i₀ - 3 * r ≤ i.val ∧ i.val ≤ i₀ + 3 * r ∧ j₀ - 3 * r ≤ j.val ∧ j.val + 1 ≤ j₀ + 3 * r) ∧
           ¬ (i₀ - r ≤ i.val ∧ i.val ≤ i₀ + r ∧ j₀ - r ≤ j.val ∧ j.val + 1 ≤ j₀ + r)
        then (w i j.succ - w i j.castSucc) ^ 2 else 0) := by
    dsimp only [E_ann, boxUnweightedEnergy, boxEnergy]
    rw [div_self one_ne_zero, one_mul, one_mul]
    have hSub {α β : Type} [Fintype α] [Fintype β] (P Q : α → β → Prop)
        [∀ a b, Decidable (P a b)] [∀ a b, Decidable (Q a b)]
        (hQP : ∀ a b, Q a b → P a b) (g : α → β → ℝ) :
        (∑ a : α, ∑ b : β, if P a b then g a b else 0) -
        (∑ a : α, ∑ b : β, if Q a b then g a b else 0) =
        ∑ a : α, ∑ b : β, if P a b ∧ ¬ Q a b then g a b else 0 := by
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases h1 : P a b <;> by_cases h2 : Q a b
      · simp [h1, h2]
      · simp [h1, h2]
      · exact (h1 (hQP a b h2)).elim
      · simp [h1, h2]
    have h1 := hSub (α := Fin (M + 1)) (β := Fin (N + 2))
      (fun i j => i₀ - 3 * r ≤ i.val ∧ i.val + 1 ≤ i₀ + 3 * r ∧ j₀ - 3 * r ≤ j.val ∧ j.val ≤ j₀ + 3 * r)
      (fun i j => i₀ - r ≤ i.val ∧ i.val + 1 ≤ i₀ + r ∧ j₀ - r ≤ j.val ∧ j.val ≤ j₀ + r)
      (fun i j h => by omega) (fun i j => (w i.succ j - w i.castSucc j) ^ 2)
    have h2 := hSub (α := Fin (M + 2)) (β := Fin (N + 1))
      (fun i j => i₀ - 3 * r ≤ i.val ∧ i.val ≤ i₀ + 3 * r ∧ j₀ - 3 * r ≤ j.val ∧ j.val + 1 ≤ j₀ + 3 * r)
      (fun i j => i₀ - r ≤ i.val ∧ i.val ≤ i₀ + r ∧ j₀ - r ≤ j.val ∧ j.val + 1 ≤ j₀ + r)
      (fun i j h => by omega) (fun i j => (w i j.succ - w i j.castSucc) ^ 2)
    linarith only [h1, h2]
  -- Helper: Poincaré bound `∑_{p ∈ R} (w p - c_R)² ≤ 42 * r² * E_ann` for each strip!
  have hStripBound (a A b B : ℕ) (ha : a + A < M + 2) (hb : b + B < N + 2)
      (hA : A ≤ 6 * r) (hB : B ≤ 6 * r)
      (hDisj : ∀ i j : ℕ, a ≤ i → i ≤ a + A → b ≤ j → j ≤ b + B →
        (i₀ - 3 * r ≤ i ∧ i ≤ i₀ + 3 * r ∧ j₀ - 3 * r ≤ j ∧ j ≤ j₀ + 3 * r) ∧
        ¬ (i₀ - r ≤ i ∧ i ≤ i₀ + r ∧ j₀ - r ≤ j ∧ j ≤ j₀ + r)) :
      let S : Finset (Fin (M + 2) × Fin (N + 2)) :=
        Finset.univ.filter fun p => a ≤ p.1.val ∧ p.1.val ≤ a + A ∧ b ≤ p.2.val ∧ p.2.val ≤ b + B
      (∑ p ∈ S, (w p.1 p.2 - (∑ q ∈ S, w q.1 q.2) / (S.card : ℝ)) ^ 2) ≤ 42 * (r : ℝ) ^ 2 * E_ann := by
    intro S
    have hP := disc_subrect_poincare w ha hb
    have hC1 : (A : ℝ) * ((A + 1 : ℕ) : ℝ) ≤ 42 * (r : ℝ) ^ 2 := by
      have hAr : (A : ℝ) ≤ 6 * (r : ℝ) := by exact_mod_cast hA
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      push_cast; nlinarith only [hAr, hr1, Nat.cast_nonneg (α := ℝ) A]
    have hC2 : (B : ℝ) * ((B + 1 : ℕ) : ℝ) ≤ 42 * (r : ℝ) ^ 2 := by
      have hBr : (B : ℝ) ≤ 6 * (r : ℝ) := by exact_mod_cast hB
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      push_cast; nlinarith only [hBr, hr1, Nat.cast_nonneg (α := ℝ) B]
    have hT_le : (∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
        if a ≤ i.val ∧ i.val + 1 ≤ a + A ∧ b ≤ j.val ∧ j.val ≤ b + B
        then (w i.succ j - w i.castSucc j) ^ 2 else 0) ≤
      (∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
        if (i₀ - 3 * r ≤ i.val ∧ i.val + 1 ≤ i₀ + 3 * r ∧ j₀ - 3 * r ≤ j.val ∧ j.val ≤ j₀ + 3 * r) ∧
           ¬ (i₀ - r ≤ i.val ∧ i.val + 1 ≤ i₀ + r ∧ j₀ - r ≤ j.val ∧ j.val ≤ j₀ + r)
        then (w i.succ j - w i.castSucc j) ^ 2 else 0) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        have d1 := hDisj i.val j.val h1.1 (by omega) h1.2.2.1 h1.2.2.2
        have d2 := hDisj (i.val + 1) j.val (by omega) h1.2.1 h1.2.2.1 h1.2.2.2
        exact ⟨⟨d1.1.1, d2.1.2.1, d1.1.2.2.1, d1.1.2.2.2⟩, fun hIn => d1.2 ⟨hIn.1, by omega, hIn.2.2.1, hIn.2.2.2⟩⟩
      · exact sq_nonneg _
      · exact le_rfl
    have hY_le : (∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
        if a ≤ i.val ∧ i.val ≤ a + A ∧ b ≤ j.val ∧ j.val + 1 ≤ b + B
        then (w i j.succ - w i j.castSucc) ^ 2 else 0) ≤
      (∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
        if (i₀ - 3 * r ≤ i.val ∧ i.val ≤ i₀ + 3 * r ∧ j₀ - 3 * r ≤ j.val ∧ j.val + 1 ≤ j₀ + 3 * r) ∧
           ¬ (i₀ - r ≤ i.val ∧ i.val ≤ i₀ + r ∧ j₀ - r ≤ j.val ∧ j.val + 1 ≤ j₀ + r)
        then (w i j.succ - w i j.castSucc) ^ 2 else 0) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        have d1 := hDisj i.val j.val h1.1 h1.2.1 h1.2.2.1 (by omega)
        have d2 := hDisj i.val (j.val + 1) h1.1 h1.2.1 (by omega) h1.2.2.2
        exact ⟨⟨d1.1.1, d1.1.2.1, d1.1.2.2.1, d2.1.2.2.2⟩, fun hIn => d1.2 ⟨hIn.1, hIn.2.1, hIn.2.2.1, by omega⟩⟩
      · exact sq_nonneg _
      · exact le_rfl
    have hTnn : 0 ≤ ∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
        if a ≤ i.val ∧ i.val + 1 ≤ a + A ∧ b ≤ j.val ∧ j.val ≤ b + B
        then (w i.succ j - w i.castSucc j) ^ 2 else 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have hYnn : 0 ≤ ∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
        if a ≤ i.val ∧ i.val ≤ a + A ∧ b ≤ j.val ∧ j.val + 1 ≤ b + B
        then (w i j.succ - w i j.castSucc) ^ 2 else 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    rw [hDiffEq]
    have h1 := mul_le_mul hC1 hT_le hTnn (by positivity)
    have h2 := mul_le_mul hC2 hY_le hYnn (by positivity)
    linarith only [hP, h1, h2]
  have hVB : (∑ p ∈ S_B, (w p.1 p.2 - c_B) ^ 2) ≤ 42 * (r : ℝ) ^ 2 * E_ann :=
    hStripBound _ _ _ _ (by omega) (by omega) le_rfl (by omega) (fun i j _ _ _ _ => by omega)
  have hVT : (∑ p ∈ S_T, (w p.1 p.2 - c_T) ^ 2) ≤ 42 * (r : ℝ) ^ 2 * E_ann :=
    hStripBound _ _ _ _ (by omega) (by omega) le_rfl (by omega) (fun i j _ _ _ _ => by omega)
  have hVL : (∑ p ∈ S_L, (w p.1 p.2 - c_L) ^ 2) ≤ 42 * (r : ℝ) ^ 2 * E_ann :=
    hStripBound _ _ _ _ (by omega) (by omega) (by omega) le_rfl (fun i j _ _ _ _ => by omega)
  have hVR : (∑ p ∈ S_R, (w p.1 p.2 - c_R) ^ 2) ≤ 42 * (r : ℝ) ^ 2 * E_ann :=
    hStripBound _ _ _ _ (by omega) (by omega) (by omega) le_rfl (fun i j _ _ _ _ => by omega)
  -- Helper: cardinality of any sub-box `[a, a+A] × [b, b+B]` is `(A + 1) * (B + 1)`.
  have hBoxCard (a A b B : ℕ) (ha : a + A < M + 2) (hb : b + B < N + 2) :
      ((Finset.univ : Finset (Fin (M + 2) × Fin (N + 2))).filter
        (fun p => a ≤ p.1.val ∧ p.1.val ≤ a + A ∧ b ≤ p.2.val ∧ p.2.val ≤ b + B)).card =
        (A + 1) * (B + 1) := by
    let S := (Finset.univ : Finset (Fin (M + 2) × Fin (N + 2))).filter
      (fun p => a ≤ p.1.val ∧ p.1.val ≤ a + A ∧ b ≤ p.2.val ∧ p.2.val ≤ b + B)
    have hEq := Finset.card_bij (s := S) (t := (Finset.univ : Finset (Fin (A + 1) × Fin (B + 1))))
      (fun p hp => (⟨p.1.val - a, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp; omega⟩,
        ⟨p.2.val - b, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp; omega⟩))
      (fun _ _ => Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ hEq => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        simp only [Prod.mk.injEq, Fin.ext_iff] at hEq
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      (fun ⟨i, j⟩ _ => ⟨(⟨a + i.val, by omega⟩, ⟨b + j.val, by omega⟩),
        by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
        Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))⟩)
    simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using hEq
  have hCardS_le (S : Finset (Fin (M + 2) × Fin (N + 2))) (hEq : S.card = (6 * r + 1) * (2 * r)) :
      (S.card : ℝ) ≤ 14 * (r : ℝ) ^ 2 := by
    rw [hEq]; push_cast
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith only [hr1]
  have hCardL : (S_L.card : ℝ) ≤ 14 * (r : ℝ) ^ 2 :=
    hCardS_le S_L (by rw [hBoxCard _ _ _ _ (by omega) (by omega), show 2 * r - 1 + 1 = 2 * r by omega]; ring)
  have hCardR : (S_R.card : ℝ) ≤ 14 * (r : ℝ) ^ 2 :=
    hCardS_le S_R (by rw [hBoxCard _ _ _ _ (by omega) (by omega), show 2 * r - 1 + 1 = 2 * r by omega]; ring)
  have hCardT : (S_T.card : ℝ) ≤ 14 * (r : ℝ) ^ 2 :=
    hCardS_le S_T (by rw [hBoxCard _ _ _ _ (by omega) (by omega), show 2 * r - 1 + 1 = 2 * r by omega])
  -- Chain averages across the 3 corner squares (`Q_BL ⊆ S_B ∩ S_L`, `Q_BR ⊆ S_B ∩ S_R`, `Q_LT ⊆ S_L ∩ S_T`), each of card `4 r²`!
  have hCornerDiff (S₁ S₂ : Finset (Fin (M + 2) × Fin (N + 2))) (c₁ c₂ : ℝ)
      (a b : ℕ) (ha : a + (2 * r - 1) < M + 2) (hb : b + (2 * r - 1) < N + 2)
      (hSub1 : (Finset.univ.filter fun p : Fin (M + 2) × Fin (N + 2) =>
        a ≤ p.1.val ∧ p.1.val ≤ a + (2 * r - 1) ∧ b ≤ p.2.val ∧ p.2.val ≤ b + (2 * r - 1)) ⊆ S₁)
      (hSub2 : (Finset.univ.filter fun p : Fin (M + 2) × Fin (N + 2) =>
        a ≤ p.1.val ∧ p.1.val ≤ a + (2 * r - 1) ∧ b ≤ p.2.val ∧ p.2.val ≤ b + (2 * r - 1)) ⊆ S₂)
      (hV1 : (∑ p ∈ S₁, (w p.1 p.2 - c₁) ^ 2) ≤ 42 * (r : ℝ) ^ 2 * E_ann)
      (hV2 : (∑ p ∈ S₂, (w p.1 p.2 - c₂) ^ 2) ≤ 42 * (r : ℝ) ^ 2 * E_ann) :
      (c₁ - c₂) ^ 2 ≤ 42 * E_ann := by
    let Q := Finset.univ.filter fun p : Fin (M + 2) × Fin (N + 2) =>
      a ≤ p.1.val ∧ p.1.val ≤ a + (2 * r - 1) ∧ b ≤ p.2.val ∧ p.2.val ≤ b + (2 * r - 1)
    have hQcard : Q.card = 4 * r ^ 2 := by
      rw [hBoxCard _ _ _ _ ha hb, show 2 * r - 1 + 1 = 2 * r by omega]; ring
    have hQne : Q.Nonempty := Finset.card_pos.mp (by rw [hQcard]; positivity)
    have h1 := avg_sub_sq_le_of_overlap (fun p : Fin (M + 2) × Fin (N + 2) => w p.1 p.2) Q hQne c₁ c₂
    have hS1 : (∑ p ∈ Q, (w p.1 p.2 - c₁) ^ 2) ≤ ∑ p ∈ S₁, (w p.1 p.2 - c₁) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub1 fun _ _ _ => sq_nonneg _
    have hS2 : (∑ p ∈ Q, (w p.1 p.2 - c₂) ^ 2) ≤ ∑ p ∈ S₂, (w p.1 p.2 - c₂) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub2 fun _ _ _ => sq_nonneg _
    have hSumLe : (∑ p ∈ Q, (w p.1 p.2 - c₁) ^ 2) + (∑ p ∈ Q, (w p.1 p.2 - c₂) ^ 2) ≤
        84 * (r : ℝ) ^ 2 * E_ann := by linarith only [hS1, hS2, hV1, hV2]
    have hQr : (Q.card : ℝ) = 4 * (r : ℝ) ^ 2 := by rw [hQcard]; push_cast; ring
    have hrPos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    refine h1.trans ((mul_le_mul_of_nonneg_left hSumLe (by positivity)).trans_eq ?_)
    rw [hQr]; field_simp [hrPos.ne']; ring
  have hDiff_BL : (c_B - c_L) ^ 2 ≤ 42 * E_ann :=
    hCornerDiff S_B S_L c_B c_L (i₀ - 3 * r) (j₀ - 3 * r) (by omega) (by omega)
      (fun p hp => by simp only [S_B, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega)
      (fun p hp => by simp only [S_L, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega) hVB hVL
  have hDiff_BR : (c_B - c_R) ^ 2 ≤ 42 * E_ann :=
    hCornerDiff S_B S_R c_B c_R (i₀ + r + 1) (j₀ - 3 * r) (by omega) (by omega)
      (fun p hp => by simp only [S_B, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega)
      (fun p hp => by simp only [S_R, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega) hVB hVR
  have hDiff_LT : (c_L - c_T) ^ 2 ≤ 42 * E_ann :=
    hCornerDiff S_L S_T c_L c_T (i₀ - 3 * r) (j₀ + r + 1) (by omega) (by omega)
      (fun p hp => by simp only [S_L, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega)
      (fun p hp => by simp only [S_T, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega) hVL hVT
  have hDiff_BT : (c_B - c_T) ^ 2 ≤ 168 * E_ann := by
    have hTri : (c_B - c_T) ^ 2 ≤ 2 * (c_B - c_L) ^ 2 + 2 * (c_L - c_T) ^ 2 := by
      nlinarith only [sq_nonneg ((c_B - c_L) - (c_L - c_T))]
    linarith only [hTri, hDiff_BL, hDiff_LT]
  have hAnn_sub : (Finset.univ : Finset (Fin (M + 2) × Fin (N + 2))).filter
      (fun p => r + 1 ≤ gridLinfDist i₀ j₀ p.1.val p.2.val ∧
        gridLinfDist i₀ j₀ p.1.val p.2.val ≤ 3 * r) ⊆ S_B ∪ S_T ∪ S_L ∪ S_R := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, gridLinfDist,
      le_max_iff, max_le_iff] at hp
    simp only [Finset.mem_union, S_B, S_T, S_L, S_R, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  let fSq : Fin (M + 2) × Fin (N + 2) → ℝ := fun p => (w p.1 p.2 - c_B) ^ 2
  have hSumSub : (∑ p ∈ (Finset.univ : Finset (Fin (M + 2) × Fin (N + 2))).filter
      (fun p => r + 1 ≤ gridLinfDist i₀ j₀ p.1.val p.2.val ∧
        gridLinfDist i₀ j₀ p.1.val p.2.val ≤ 3 * r), (w p.1 p.2 - c_B) ^ 2) ≤
      ∑ p ∈ S_B ∪ S_T ∪ S_L ∪ S_R, (w p.1 p.2 - c_B) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hAnn_sub (fun _ _ _ => sq_nonneg _)
  have hSumUn (A B : Finset (Fin (M + 2) × Fin (N + 2))) :
      (∑ p ∈ A ∪ B, fSq p) ≤ (∑ p ∈ A, fSq p) + ∑ p ∈ B, fSq p := by
    have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fSq)
    have h2 : 0 ≤ ∑ p ∈ A ∩ B, fSq p := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [h1, h2]
  have hUn1 := hSumUn (S_B ∪ S_T ∪ S_L) S_R
  have hUn2 := hSumUn (S_B ∪ S_T) S_L
  have hUn3 := hSumUn S_B S_T
  have hUn : (∑ p ∈ S_B ∪ S_T ∪ S_L ∪ S_R, (w p.1 p.2 - c_B) ^ 2) ≤
      (∑ p ∈ S_B, (w p.1 p.2 - c_B) ^ 2) + (∑ p ∈ S_T, (w p.1 p.2 - c_B) ^ 2) +
      (∑ p ∈ S_L, (w p.1 p.2 - c_B) ^ 2) + (∑ p ∈ S_R, (w p.1 p.2 - c_B) ^ 2) := by
    dsimp only [fSq] at hUn1 hUn2 hUn3
    linarith only [hUn1, hUn2, hUn3]
  have hEnn : 0 ≤ E_ann := sub_nonneg.mpr (boxEnergy_mono zero_lt_one zero_lt_one w (by omega : r ≤ 3 * r))
  have hrE : 0 ≤ (r : ℝ) ^ 2 * E_ann := mul_nonneg (sq_nonneg (r : ℝ)) hEnn
  have hSL : (∑ p ∈ S_L, (w p.1 p.2 - c_B) ^ 2) ≤ 2000 * (r : ℝ) ^ 2 * E_ann := by
    have h1 := sum_sq_sub_le_shift (fun p : Fin (M + 2) × Fin (N + 2) => w p.1 p.2) S_L c_L c_B
    rw [← neg_sub c_B c_L, neg_sq] at h1
    have h2 := mul_le_mul hCardL hDiff_BL (sq_nonneg _) (by positivity)
    have h2' : 2 * ((S_L.card : ℝ) * (c_B - c_L) ^ 2) ≤ 1176 * ((r : ℝ) ^ 2 * E_ann) := by
      have hEq : (14 * (r : ℝ) ^ 2) * (42 * E_ann) = 588 * ((r : ℝ) ^ 2 * E_ann) := by ring
      linarith only [h2, hEq]
    have h1' : 2 * (S_L.card : ℝ) * (c_B - c_L) ^ 2 = 2 * ((S_L.card : ℝ) * (c_B - c_L) ^ 2) := by ring
    linarith only [h1, h1', hVL, h2', hrE]
  have hSR : (∑ p ∈ S_R, (w p.1 p.2 - c_B) ^ 2) ≤ 2000 * (r : ℝ) ^ 2 * E_ann := by
    have h1 := sum_sq_sub_le_shift (fun p : Fin (M + 2) × Fin (N + 2) => w p.1 p.2) S_R c_R c_B
    rw [← neg_sub c_B c_R, neg_sq] at h1
    have h2 := mul_le_mul hCardR hDiff_BR (sq_nonneg _) (by positivity)
    have h2' : 2 * ((S_R.card : ℝ) * (c_B - c_R) ^ 2) ≤ 1176 * ((r : ℝ) ^ 2 * E_ann) := by
      have hEq : (14 * (r : ℝ) ^ 2) * (42 * E_ann) = 588 * ((r : ℝ) ^ 2 * E_ann) := by ring
      linarith only [h2, hEq]
    have h1' : 2 * (S_R.card : ℝ) * (c_B - c_R) ^ 2 = 2 * ((S_R.card : ℝ) * (c_B - c_R) ^ 2) := by ring
    linarith only [h1, h1', hVR, h2', hrE]
  have hST : (∑ p ∈ S_T, (w p.1 p.2 - c_B) ^ 2) ≤ 6000 * (r : ℝ) ^ 2 * E_ann := by
    have h1 := sum_sq_sub_le_shift (fun p : Fin (M + 2) × Fin (N + 2) => w p.1 p.2) S_T c_T c_B
    rw [← neg_sub c_B c_T, neg_sq] at h1
    have h2 := mul_le_mul hCardT hDiff_BT (sq_nonneg _) (by positivity)
    have h2' : 2 * ((S_T.card : ℝ) * (c_B - c_T) ^ 2) ≤ 4704 * ((r : ℝ) ^ 2 * E_ann) := by
      have hEq : (14 * (r : ℝ) ^ 2) * (168 * E_ann) = 2352 * ((r : ℝ) ^ 2 * E_ann) := by ring
      linarith only [h2, hEq]
    have h1' : 2 * (S_T.card : ℝ) * (c_B - c_T) ^ 2 = 2 * ((S_T.card : ℝ) * (c_B - c_T) ^ 2) := by ring
    linarith only [h1, h1', hVT, h2', hrE]
  refine hSumSub.trans (hUn.trans ?_)
  nlinarith only [hVB, hSL, hSR, hST, hEnn, sq_nonneg (r : ℝ)]

/-- The `[0, 1]` clamp `u ↦ max 0 (min 1 u)` is 1-Lipschitz. -/
lemma abs_clamp01_sub_le (u₁ u₂ : ℝ) : |max (0 : ℝ) (min 1 u₁) - max 0 (min 1 u₂)| ≤ |u₁ - u₂| := by
  have hMax (a b c : ℝ) : |max c a - max c b| ≤ |a - b| := by
    rw [max_comm c a, max_comm c b]; exact abs_max_sub_max_le_abs a b c
  have hMin (a b c : ℝ) : |min c a - min c b| ≤ |a - b| := by
    have h1 : min c a = -max (-c) (-a) := by rw [← min_neg_neg, neg_neg, neg_neg]
    have h2 : min c b = -max (-c) (-b) := by rw [← min_neg_neg, neg_neg, neg_neg]
    rw [h1, h2, show -max (-c) (-a) - -max (-c) (-b) = -(max (-c) (-a) - max (-c) (-b)) by ring, abs_neg]
    exact (hMax (-a) (-b) (-c)).trans_eq (by rw [show -a - -b = -(a - b) by ring, abs_neg])
  exact (hMax (min 1 u₁) (min 1 u₂) 0).trans (hMin u₁ u₂ 1)

/-- Elementary `sqrt (x ^ n) = (sqrt x) ^ n` for `0 ≤ x`. -/
lemma sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : Real.sqrt (x ^ n) = (Real.sqrt x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih]

/-- Helper bounding a double sum over an injective endpoint map into a finite vertex set `S`. -/
lemma sum_grid_mem_le {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (S : Finset γ) (emb : α × β → γ) (hInj : Function.Injective emb)
    (g : γ → ℝ) (hg : ∀ x, 0 ≤ g x) :
    (∑ i : α, ∑ j : β, if emb (i, j) ∈ S then g (emb (i, j)) else 0) ≤ ∑ x ∈ S, g x := by
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  have hSub : (Finset.univ.filter fun p : α × β => emb p ∈ S).image emb ⊆ S := by
    intro q hq; rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩; exact (Finset.mem_filter.mp hp).2
  rw [← Finset.sum_image (fun p₁ _ p₂ _ h => hInj h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hSub fun x _ _ => hg x

/-- **Discrete 2D Widman Hole-Filling Theorem**: for any solution `w` of
`discLinElliptic ht hy a w = 0` with `0 < lam ≤ a ≤ Lam` and aspect ratio
`max (ht/hy) (hy/ht) ≤ κ`, the scale-invariant box energy decays geometrically
`boxEnergy ht hy w i₀ j₀ r ≤ θ * boxEnergy ht hy w i₀ j₀ (3 * r)` with an explicit
universal factor `θ = K / (1 + K) < 1` independent of `(M, N, ht, hy, r)`. -/
theorem disc_widman_hole_filling_box {M N : ℕ} {ht hy lam Lam κ : ℝ}
    (hht : 0 < ht) (hhy : 0 < hy) (hlam : 0 < lam)
    (hκ1 : 1 ≤ κ) (hκt : ht / hy ≤ κ) (hκy : hy / ht ≤ κ)
    {a : Fin (M + 2) → Fin (N + 1) → ℝ}
    (haLo : ∀ i j, lam ≤ a i j) (haHi : ∀ i j, a i j ≤ Lam)
    {w : GridFn M N} (hEL : ∀ i j, discLinElliptic ht hy a w i j = 0)
    {i₀ j₀ r : ℕ} (hr : 1 ≤ r)
    (hiLo : 3 * r < i₀) (hiHi : i₀ + 3 * r < M + 1)
    (hjLo : 3 * r < j₀) (hjHi : j₀ + 3 * r < N + 1) :
    let K : ℝ := (1600000 * max 1 Lam * κ ^ 2) / min 1 lam
    boxEnergy ht hy w i₀ j₀ r ≤ (K / (1 + K)) * boxEnergy ht hy w i₀ j₀ (3 * r) := by
  intro K
  have hMinPos : 0 < min 1 lam := lt_min zero_lt_one hlam
  have hMaxPos : 0 < max 1 Lam := lt_of_lt_of_le zero_lt_one (le_max_left 1 Lam)
  have hKnn : 0 ≤ K := by dsimp only [K]; positivity
  apply widman_hole_filling_step hKnn
  obtain ⟨c, hPoinc⟩ := disc_annulus_poincare w (i₀ := i₀) (j₀ := j₀) (r := r) hr
    (by omega) (by omega) (by omega) (by omega)
  let η : GridFn M N := fun i j =>
    max 0 (min 1 (((3 * r : ℕ) - (gridLinfDist i₀ j₀ i.val j.val : ℝ)) / ((2 * r - 1 : ℕ) : ℝ)))
  have hηBdry : ∀ i j, isGridBoundary i j → η i j = 0 := by
    intro i j hb
    have hDist : 3 * r < gridLinfDist i₀ j₀ i.val j.val := by
      unfold gridLinfDist; rcases hb with h | h | h | h <;> omega
    have hNum : ((3 * r : ℕ) : ℝ) - (gridLinfDist i₀ j₀ i.val j.val : ℝ) ≤ 0 := by
      have : ((3 * r : ℕ) : ℝ) < (gridLinfDist i₀ j₀ i.val j.val : ℝ) := by exact_mod_cast hDist
      linarith only [this]
    have hDen : (0 : ℝ) < ((2 * r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * r - 1 by omega)
    have hDiv : (((3 * r : ℕ) : ℝ) - (gridLinfDist i₀ j₀ i.val j.val : ℝ)) / ((2 * r - 1 : ℕ) : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hNum hDen.le
    dsimp only [η]
    rw [min_eq_right (hDiv.trans zero_le_one), max_eq_left hDiv]
  have hηOne (i : Fin (M + 2)) (j : Fin (N + 2)) (hd : gridLinfDist i₀ j₀ i.val j.val ≤ r + 1) :
      η i j = 1 := by
    have hDen : (0 : ℝ) < ((2 * r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * r - 1 by omega)
    have hGe1 : 1 ≤ (((3 * r : ℕ) : ℝ) - (gridLinfDist i₀ j₀ i.val j.val : ℝ)) / ((2 * r - 1 : ℕ) : ℝ) := by
      rw [one_le_div hDen]
      have h1 : (gridLinfDist i₀ j₀ i.val j.val : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast hd
      have h2 : ((2 * r - 1 : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) = ((3 * r : ℕ) : ℝ) := by
        rw [← Nat.cast_add]; congr 1; omega
      linarith only [h1, h2]
    dsimp only [η]
    rw [min_eq_left hGe1, max_eq_right zero_le_one]
  have hηZero (i : Fin (M + 2)) (j : Fin (N + 2)) (hd : 3 * r ≤ gridLinfDist i₀ j₀ i.val j.val) :
      η i j = 0 := by
    have hDen : (0 : ℝ) < ((2 * r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * r - 1 by omega)
    have hLe0 : (((3 * r : ℕ) : ℝ) - (gridLinfDist i₀ j₀ i.val j.val : ℝ)) / ((2 * r - 1 : ℕ) : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hd)) hDen.le
    dsimp only [η]
    rw [min_eq_right (hLe0.trans zero_le_one), max_eq_left hLe0]
  have hηLip (p q : Fin (M + 2) × Fin (N + 2))
      (hd : gridLinfDist i₀ j₀ p.1.val p.2.val ≤ gridLinfDist i₀ j₀ q.1.val q.2.val + 1 ∧
        gridLinfDist i₀ j₀ q.1.val q.2.val ≤ gridLinfDist i₀ j₀ p.1.val p.2.val + 1) :
      (η p.1 p.2 - η q.1 q.2) ^ 2 ≤ 1 / (r : ℝ) ^ 2 := by
    have hDen : (0 : ℝ) < ((2 * r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * r - 1 by omega)
    have hDenGe : (r : ℝ) ≤ ((2 * r - 1 : ℕ) : ℝ) := by exact_mod_cast (show r ≤ 2 * r - 1 by omega)
    let u₁ := (((3 * r : ℕ) : ℝ) - (gridLinfDist i₀ j₀ p.1.val p.2.val : ℝ)) / ((2 * r - 1 : ℕ) : ℝ)
    let u₂ := (((3 * r : ℕ) : ℝ) - (gridLinfDist i₀ j₀ q.1.val q.2.val : ℝ)) / ((2 * r - 1 : ℕ) : ℝ)
    have hAbsU : |u₁ - u₂| ≤ 1 / (r : ℝ) := by
      have hSub : |u₁ - u₂| = |(gridLinfDist i₀ j₀ q.1.val q.2.val : ℝ) - (gridLinfDist i₀ j₀ p.1.val p.2.val : ℝ)| /
          ((2 * r - 1 : ℕ) : ℝ) := by
        dsimp only [u₁, u₂]; rw [← sub_div, abs_div, abs_of_pos hDen]; congr 1; ring_nf
      rw [hSub]
      have hD1 : |(gridLinfDist i₀ j₀ q.1.val q.2.val : ℝ) - (gridLinfDist i₀ j₀ p.1.val p.2.val : ℝ)| ≤ 1 := by
        rw [abs_le]
        have h1 : (gridLinfDist i₀ j₀ p.1.val p.2.val : ℝ) ≤ (gridLinfDist i₀ j₀ q.1.val q.2.val : ℝ) + 1 := by exact_mod_cast hd.1
        have h2 : (gridLinfDist i₀ j₀ q.1.val q.2.val : ℝ) ≤ (gridLinfDist i₀ j₀ p.1.val p.2.val : ℝ) + 1 := by exact_mod_cast hd.2
        exact ⟨by linarith only [h1], by linarith only [h2]⟩
      exact (div_le_div_of_nonneg_right hD1 hDen.le).trans (one_div_le_one_div_of_le (by exact_mod_cast hr) hDenGe)
    have hAbsη : |η p.1 p.2 - η q.1 q.2| ≤ 1 / (r : ℝ) := (abs_clamp01_sub_le u₁ u₂).trans hAbsU
    calc
      (η p.1 p.2 - η q.1 q.2) ^ 2 = |η p.1 p.2 - η q.1 q.2| ^ 2 := (sq_abs _).symm
      _ ≤ (1 / (r : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hAbsη 2
      _ = 1 / (r : ℝ) ^ 2 := by ring
  -- Apply `discLinElliptic_caccioppoli` multiplied by `ht * hy`!
  have hCacc := mul_le_mul_of_nonneg_left
    (discLinElliptic_caccioppoli (c := c) hht hhy hlam haLo haHi hηBdry hEL)
    (mul_pos hht hhy).le
  -- Lower bound LHS by `(min 1 lam / 2) * boxEnergy ht hy w i₀ j₀ r`:
  have hLHS : (min 1 lam / 2) * boxEnergy ht hy w i₀ j₀ r ≤
      (ht * hy) * ((min 1 lam / 4) *
        ((∑ i : Fin (M + 1), ∑ j : Fin (N + 2), ((η i.castSucc j) ^ 2 + (η i.succ j) ^ 2) * (discDt ht w i j) ^ 2) +
         (∑ i : Fin (M + 2), ∑ j : Fin (N + 1), ((η i j.castSucc) ^ 2 + (η i j.succ) ^ 2) * (discDy hy w i j) ^ 2))) := by
    have hT : (hy / ht) * (∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
        if i₀ - r ≤ i.val ∧ i.val + 1 ≤ i₀ + r ∧ j₀ - r ≤ j.val ∧ j.val ≤ j₀ + r
        then (w i.succ j - w i.castSucc j) ^ 2 else 0) ≤
      (1 / 2 : ℝ) * (ht * hy) * (∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
        ((η i.castSucc j) ^ 2 + (η i.succ j) ^ 2) * (discDt ht w i j) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with hIn
      · have h1 : η i.castSucc j = 1 := hηOne _ _ (by unfold gridLinfDist; simp; omega)
        have h2 : η i.succ j = 1 := hηOne _ _ (by unfold gridLinfDist; simp; omega)
        rw [h1, h2]; unfold discDt; exact le_of_eq (by field_simp [hht.ne']; ring)
      · rw [mul_zero]; positivity
    have hY : (ht / hy) * (∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
        if i₀ - r ≤ i.val ∧ i.val ≤ i₀ + r ∧ j₀ - r ≤ j.val ∧ j.val + 1 ≤ j₀ + r
        then (w i j.succ - w i j.castSucc) ^ 2 else 0) ≤
      (1 / 2 : ℝ) * (ht * hy) * (∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
        ((η i j.castSucc) ^ 2 + (η i j.succ) ^ 2) * (discDy hy w i j) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with hIn
      · have h1 : η i j.castSucc = 1 := hηOne _ _ (by unfold gridLinfDist; simp; omega)
        have h2 : η i j.succ = 1 := hηOne _ _ (by unfold gridLinfDist; simp; omega)
        rw [h1, h2]; unfold discDy; exact le_of_eq (by field_simp [hhy.ne']; ring)
      · rw [mul_zero]; positivity
    have hAdd := mul_le_mul_of_nonneg_left (add_le_add hT hY) (half_pos hMinPos).le
    unfold boxEnergy; linarith only [hAdd]
  -- Upper bound RHS using `Ann(r, 3r)` and `hPoinc`:
  let Ann : Finset (Fin (M + 2) × Fin (N + 2)) :=
    Finset.univ.filter fun p => r + 1 ≤ gridLinfDist i₀ j₀ p.1.val p.2.val ∧
      gridLinfDist i₀ j₀ p.1.val p.2.val ≤ 3 * r
  have hRHS : (ht * hy) * (max 1 Lam *
      ((∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
          ((w i.castSucc j - c) ^ 2 + (w i.succ j - c) ^ 2) * (discDt ht η i j) ^ 2) +
       (∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
          ((w i j.castSucc - c) ^ 2 + (w i j.succ - c) ^ 2) * (discDy hy η i j) ^ 2))) ≤
      max 1 Lam * (4 * κ / (r : ℝ) ^ 2) * ∑ p ∈ Ann, (w p.1 p.2 - c) ^ 2 := by
    have hT_edge (i : Fin (M + 1)) (j : Fin (N + 2)) :
        (ht * hy) * (((w i.castSucc j - c) ^ 2 + (w i.succ j - c) ^ 2) * (discDt ht η i j) ^ 2) ≤
        (κ / (r : ℝ) ^ 2) * ((if (i.castSucc, j) ∈ Ann then (w i.castSucc j - c) ^ 2 else 0) +
          (if (i.succ, j) ∈ Ann then (w i.succ j - c) ^ 2 else 0)) := by
      by_cases hMem : (i.castSucc, j) ∈ Ann ∧ (i.succ, j) ∈ Ann
      · rw [if_pos hMem.1, if_pos hMem.2]
        have hEq : (ht * hy) * (((w i.castSucc j - c) ^ 2 + (w i.succ j - c) ^ 2) * (discDt ht η i j) ^ 2) =
            (hy / ht) * ((w i.castSucc j - c) ^ 2 + (w i.succ j - c) ^ 2) * (η i.succ j - η i.castSucc j) ^ 2 := by
          unfold discDt; field_simp [hht.ne']
        rw [hEq]
        have hL := hηLip (i.succ, j) (i.castSucc, j) (by
          simpa only [Fin.val_succ, Fin.coe_castSucc] using gridLinfDist_step_t i₀ j₀ i.val j.val)
        have h1 := mul_le_mul_of_nonneg_left hL (mul_nonneg (div_nonneg hhy.le hht.le)
          (add_nonneg (sq_nonneg (w i.castSucc j - c)) (sq_nonneg (w i.succ j - c))))
        have h2 := mul_le_mul_of_nonneg_right hκy
          (mul_nonneg (add_nonneg (sq_nonneg (w i.castSucc j - c)) (sq_nonneg (w i.succ j - c)))
            (div_nonneg zero_le_one (sq_nonneg (r : ℝ))))
        have h3 : (hy / ht) * ((w i.castSucc j - c) ^ 2 + (w i.succ j - c) ^ 2) * (1 / (r : ℝ) ^ 2) ≤
            (κ / (r : ℝ) ^ 2) * ((w i.castSucc j - c) ^ 2 + (w i.succ j - c) ^ 2) := by
          calc (hy / ht) * ((w i.castSucc j - c) ^ 2 + (w i.succ j - c) ^ 2) * (1 / (r : ℝ) ^ 2)
              = (hy / ht) * (((w i.castSucc j - c) ^ 2 + (w i.succ j - c) ^ 2) * (1 / (r : ℝ) ^ 2)) := by ring
            _ ≤ κ * (((w i.castSucc j - c) ^ 2 + (w i.succ j - c) ^ 2) * (1 / (r : ℝ) ^ 2)) := h2
            _ = (κ / (r : ℝ) ^ 2) * ((w i.castSucc j - c) ^ 2 + (w i.succ j - c) ^ 2) := by ring
        exact h1.trans h3
      · have hZero : η i.succ j = η i.castSucc j := by
          have hStep := gridLinfDist_step_t i₀ j₀ i.val j.val
          by_cases h1 : gridLinfDist i₀ j₀ i.val j.val ≤ r
          · rw [hηOne i.castSucc j (by simp; omega), hηOne i.succ j (by simp; omega)]
          · by_cases h2 : 3 * r < gridLinfDist i₀ j₀ i.val j.val
            · rw [hηZero i.castSucc j (by simp; omega), hηZero i.succ j (by simp; omega)]
            · by_cases h3 : gridLinfDist i₀ j₀ (i.val + 1) j.val ≤ r
              · rw [hηOne i.castSucc j (by simp; omega), hηOne i.succ j (by simp; omega)]
              · by_cases h4 : 3 * r < gridLinfDist i₀ j₀ (i.val + 1) j.val
                · rw [hηZero i.castSucc j (by simp; omega), hηZero i.succ j (by simp; omega)]
                · exfalso; apply hMem
                  exact ⟨by simp only [Ann, Finset.mem_filter, Finset.mem_univ, true_and, Fin.coe_castSucc]; omega,
                    by simp only [Ann, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega⟩
        have hDt0 : discDt ht η i j = 0 := by unfold discDt; rw [hZero, sub_self, zero_div]
        rw [hDt0, zero_pow two_ne_zero, mul_zero, mul_zero]
        refine mul_nonneg (div_nonneg (zero_le_one.trans hκ1) (sq_nonneg _)) (add_nonneg ?_ ?_) <;> split_ifs <;> positivity
    have hY_edge (i : Fin (M + 2)) (j : Fin (N + 1)) :
        (ht * hy) * (((w i j.castSucc - c) ^ 2 + (w i j.succ - c) ^ 2) * (discDy hy η i j) ^ 2) ≤
        (κ / (r : ℝ) ^ 2) * ((if (i, j.castSucc) ∈ Ann then (w i j.castSucc - c) ^ 2 else 0) +
          (if (i, j.succ) ∈ Ann then (w i j.succ - c) ^ 2 else 0)) := by
      by_cases hMem : (i, j.castSucc) ∈ Ann ∧ (i, j.succ) ∈ Ann
      · rw [if_pos hMem.1, if_pos hMem.2]
        have hEq : (ht * hy) * (((w i j.castSucc - c) ^ 2 + (w i j.succ - c) ^ 2) * (discDy hy η i j) ^ 2) =
            (ht / hy) * ((w i j.castSucc - c) ^ 2 + (w i j.succ - c) ^ 2) * (η i j.succ - η i j.castSucc) ^ 2 := by
          unfold discDy; field_simp [hhy.ne']
        rw [hEq]
        have hL := hηLip (i, j.succ) (i, j.castSucc) (by
          simpa only [Fin.val_succ, Fin.coe_castSucc] using gridLinfDist_step_y i₀ j₀ i.val j.val)
        have h1 := mul_le_mul_of_nonneg_left hL (mul_nonneg (div_nonneg hht.le hhy.le)
          (add_nonneg (sq_nonneg (w i j.castSucc - c)) (sq_nonneg (w i j.succ - c))))
        have h2 := mul_le_mul_of_nonneg_right hκt
          (mul_nonneg (add_nonneg (sq_nonneg (w i j.castSucc - c)) (sq_nonneg (w i j.succ - c)))
            (div_nonneg zero_le_one (sq_nonneg (r : ℝ))))
        have h3 : (ht / hy) * ((w i j.castSucc - c) ^ 2 + (w i j.succ - c) ^ 2) * (1 / (r : ℝ) ^ 2) ≤
            (κ / (r : ℝ) ^ 2) * ((w i j.castSucc - c) ^ 2 + (w i j.succ - c) ^ 2) := by
          calc (ht / hy) * ((w i j.castSucc - c) ^ 2 + (w i j.succ - c) ^ 2) * (1 / (r : ℝ) ^ 2)
              = (ht / hy) * (((w i j.castSucc - c) ^ 2 + (w i j.succ - c) ^ 2) * (1 / (r : ℝ) ^ 2)) := by ring
            _ ≤ κ * (((w i j.castSucc - c) ^ 2 + (w i j.succ - c) ^ 2) * (1 / (r : ℝ) ^ 2)) := h2
            _ = (κ / (r : ℝ) ^ 2) * ((w i j.castSucc - c) ^ 2 + (w i j.succ - c) ^ 2) := by ring
        exact h1.trans h3
      · have hZero : η i j.succ = η i j.castSucc := by
          have hStep := gridLinfDist_step_y i₀ j₀ i.val j.val
          by_cases h1 : gridLinfDist i₀ j₀ i.val j.val ≤ r
          · rw [hηOne i j.castSucc (by simp; omega), hηOne i j.succ (by simp; omega)]
          · by_cases h2 : 3 * r < gridLinfDist i₀ j₀ i.val j.val
            · rw [hηZero i j.castSucc (by simp; omega), hηZero i j.succ (by simp; omega)]
            · by_cases h3 : gridLinfDist i₀ j₀ i.val (j.val + 1) ≤ r
              · rw [hηOne i j.castSucc (by simp; omega), hηOne i j.succ (by simp; omega)]
              · by_cases h4 : 3 * r < gridLinfDist i₀ j₀ i.val (j.val + 1)
                · rw [hηZero i j.castSucc (by simp; omega), hηZero i j.succ (by simp; omega)]
                · exfalso; apply hMem
                  exact ⟨by simp only [Ann, Finset.mem_filter, Finset.mem_univ, true_and, Fin.coe_castSucc]; omega,
                    by simp only [Ann, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega⟩
        have hDy0 : discDy hy η i j = 0 := by unfold discDy; rw [hZero, sub_self, zero_div]
        rw [hDy0, zero_pow two_ne_zero, mul_zero, mul_zero]
        refine mul_nonneg (div_nonneg (zero_le_one.trans hκ1) (sq_nonneg _)) (add_nonneg ?_ ?_) <;> split_ifs <;> positivity
    have hSumT : (ht * hy) * (∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
        ((w i.castSucc j - c) ^ 2 + (w i.succ j - c) ^ 2) * (discDt ht η i j) ^ 2) ≤
        2 * (κ / (r : ℝ) ^ 2) * ∑ p ∈ Ann, (w p.1 p.2 - c) ^ 2 := by
      rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hT_edge i j).trans ?_
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have hA := sum_grid_mem_le Ann (fun p : Fin (M + 1) × Fin (N + 2) => (p.1.castSucc, p.2))
        (fun _ _ h => by dsimp only at h; exact Prod.ext (Fin.castSucc_injective _ (Prod.mk.inj h).1) (Prod.mk.inj h).2)
        (fun p => (w p.1 p.2 - c) ^ 2) (fun _ => sq_nonneg _)
      have hB := sum_grid_mem_le Ann (fun p : Fin (M + 1) × Fin (N + 2) => (p.1.succ, p.2))
        (fun _ _ h => by dsimp only at h; exact Prod.ext (Fin.succ_injective _ (Prod.mk.inj h).1) (Prod.mk.inj h).2)
        (fun p => (w p.1 p.2 - c) ^ 2) (fun _ => sq_nonneg _)
      have hM := mul_le_mul_of_nonneg_left (add_le_add hA hB) (div_nonneg (zero_le_one.trans hκ1) (sq_nonneg (r : ℝ)))
      linarith only [hM]
    have hSumY : (ht * hy) * (∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
        ((w i j.castSucc - c) ^ 2 + (w i j.succ - c) ^ 2) * (discDy hy η i j) ^ 2) ≤
        2 * (κ / (r : ℝ) ^ 2) * ∑ p ∈ Ann, (w p.1 p.2 - c) ^ 2 := by
      rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hY_edge i j).trans ?_
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have hA := sum_grid_mem_le Ann (fun p : Fin (M + 2) × Fin (N + 1) => (p.1, p.2.castSucc))
        (fun _ _ h => by dsimp only at h; exact Prod.ext (Prod.mk.inj h).1 (Fin.castSucc_injective _ (Prod.mk.inj h).2))
        (fun p => (w p.1 p.2 - c) ^ 2) (fun _ => sq_nonneg _)
      have hB := sum_grid_mem_le Ann (fun p : Fin (M + 2) × Fin (N + 1) => (p.1, p.2.succ))
        (fun _ _ h => by dsimp only at h; exact Prod.ext (Prod.mk.inj h).1 (Fin.succ_injective _ (Prod.mk.inj h).2))
        (fun p => (w p.1 p.2 - c) ^ 2) (fun _ => sq_nonneg _)
      have hM := mul_le_mul_of_nonneg_left (add_le_add hA hB) (div_nonneg (zero_le_one.trans hκ1) (sq_nonneg (r : ℝ)))
      linarith only [hM]
    have hAdd := mul_le_mul_of_nonneg_left (add_le_add hSumT hSumY) hMaxPos.le
    have h4 : max 1 Lam * (2 * (κ / (r : ℝ) ^ 2) * ∑ p ∈ Ann, (w p.1 p.2 - c) ^ 2 +
        2 * (κ / (r : ℝ) ^ 2) * ∑ p ∈ Ann, (w p.1 p.2 - c) ^ 2) =
        max 1 Lam * (4 * κ / (r : ℝ) ^ 2) * ∑ p ∈ Ann, (w p.1 p.2 - c) ^ 2 := by ring
    linarith only [hAdd, h4]
  -- Compare unweighted annulus energy with weighted `boxEnergy(3r) - boxEnergy(r)`:
  have hWeight : boxUnweightedEnergy w i₀ j₀ (3 * r) - boxUnweightedEnergy w i₀ j₀ r ≤
      κ * (boxEnergy ht hy w i₀ j₀ (3 * r) - boxEnergy ht hy w i₀ j₀ r) := by
    have hκinv1 : κ⁻¹ ≤ hy / ht := (inv_le_iff_one_le_mul₀' (zero_lt_one.trans_le hκ1)).mpr (by
      rw [mul_div_assoc', one_le_div hht]; exact (div_le_iff₀ hhy).mp hκt)
    have hκinv2 : κ⁻¹ ≤ ht / hy := (inv_le_iff_one_le_mul₀' (zero_lt_one.trans_le hκ1)).mpr (by
      rw [mul_div_assoc', one_le_div hhy]; exact (div_le_iff₀ hht).mp hκy)
    have hTdiff : 0 ≤ (∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
        if i₀ - 3 * r ≤ i.val ∧ i.val + 1 ≤ i₀ + 3 * r ∧ j₀ - 3 * r ≤ j.val ∧ j.val ≤ j₀ + 3 * r
        then (w i.succ j - w i.castSucc j) ^ 2 else 0) -
        (∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
        if i₀ - r ≤ i.val ∧ i.val + 1 ≤ i₀ + r ∧ j₀ - r ≤ j.val ∧ j.val ≤ j₀ + r
        then (w i.succ j - w i.castSucc j) ^ 2 else 0) := by
      rw [sub_nonneg]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2; omega
      · exact sq_nonneg _
      · exact le_rfl
    have hYdiff : 0 ≤ (∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
        if i₀ - 3 * r ≤ i.val ∧ i.val ≤ i₀ + 3 * r ∧ j₀ - 3 * r ≤ j.val ∧ j.val + 1 ≤ j₀ + 3 * r
        then (w i j.succ - w i j.castSucc) ^ 2 else 0) -
        (∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
        if i₀ - r ≤ i.val ∧ i.val ≤ i₀ + r ∧ j₀ - r ≤ j.val ∧ j.val + 1 ≤ j₀ + r
        then (w i j.succ - w i j.castSucc) ^ 2 else 0) := by
      rw [sub_nonneg]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2; omega
      · exact sq_nonneg _
      · exact le_rfl
    unfold boxUnweightedEnergy boxEnergy
    rw [div_self one_ne_zero, one_mul, one_mul]
    have h1 := mul_le_mul_of_nonneg_right hκinv1 hTdiff
    have h2 := mul_le_mul_of_nonneg_right hκinv2 hYdiff
    have hκPos : 0 < κ := zero_lt_one.trans_le hκ1
    have hSum := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hκPos.le
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hκPos.ne', one_mul] at hSum
    linarith only [hSum]
  have hrPos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hStep1 := hLHS.trans (hCacc.trans hRHS)
  have hStep2 := hStep1.trans (mul_le_mul_of_nonneg_left hPoinc (by positivity))
  have hCancel : max 1 Lam * (4 * κ / (r : ℝ) ^ 2) * (100000 * (r : ℝ) ^ 2 *
      (boxUnweightedEnergy w i₀ j₀ (3 * r) - boxUnweightedEnergy w i₀ j₀ r)) =
      400000 * max 1 Lam * κ * (boxUnweightedEnergy w i₀ j₀ (3 * r) - boxUnweightedEnergy w i₀ j₀ r) := by
    field_simp [hrPos.ne']; ring
  rw [hCancel] at hStep2
  have hStep3 := hStep2.trans (mul_le_mul_of_nonneg_left hWeight (by positivity))
  have hFin : (min 1 lam / 2) * boxEnergy ht hy w i₀ j₀ r ≤
      (min 1 lam / 2) * (K * (boxEnergy ht hy w i₀ j₀ (3 * r) - boxEnergy ht hy w i₀ j₀ r)) := by
    refine hStep3.trans ?_
    have hEq : (min 1 lam / 2) * K = 800000 * max 1 Lam * κ ^ 2 := by
      dsimp only [K]; field_simp [hMinPos.ne']; ring
    rw [← mul_assoc (min 1 lam / 2) K, hEq]
    have hDiffNN : 0 ≤ boxEnergy ht hy w i₀ j₀ (3 * r) - boxEnergy ht hy w i₀ j₀ r :=
      sub_nonneg.mpr (boxEnergy_mono hht hhy w (by omega))
    have hP : 0 ≤ max 1 Lam * κ ^ 2 * (boxEnergy ht hy w i₀ j₀ (3 * r) - boxEnergy ht hy w i₀ j₀ r) :=
      mul_nonneg (mul_nonneg hMaxPos.le (sq_nonneg κ)) hDiffNN
    have hRew : 400000 * max 1 Lam * κ * (κ * (boxEnergy ht hy w i₀ j₀ (3 * r) - boxEnergy ht hy w i₀ j₀ r)) =
        400000 * (max 1 Lam * κ ^ 2 * (boxEnergy ht hy w i₀ j₀ (3 * r) - boxEnergy ht hy w i₀ j₀ r)) := by ring
    have hRew2 : 800000 * max 1 Lam * κ ^ 2 * (boxEnergy ht hy w i₀ j₀ (3 * r) - boxEnergy ht hy w i₀ j₀ r) =
        800000 * (max 1 Lam * κ ^ 2 * (boxEnergy ht hy w i₀ j₀ (3 * r) - boxEnergy ht hy w i₀ j₀ r)) := by ring
    linarith only [hP, hRew, hRew2]
  exact le_of_mul_le_mul_left hFin (half_pos hMinPos)

/-! ### Part 3: 2D Discrete Morrey Embedding (Triadic Box Decay ⇒ Uniform Interior `C^{0, α}`) -/

/-- Average of a grid function `w` over the `ℓ∞` box `[i₀ - r, i₀ + r] × [j₀ - r, j₀ + r]`. -/
def boxAvg {M N : ℕ} (w : GridFn M N) (i₀ j₀ r : ℕ) : ℝ :=
  let S : Finset (Fin (M + 2) × Fin (N + 2)) :=
    Finset.univ.filter fun p => i₀ - r ≤ p.1.val ∧ p.1.val ≤ i₀ + r ∧ j₀ - r ≤ p.2.val ∧ p.2.val ≤ j₀ + r
  (∑ p ∈ S, w p.1 p.2) / (S.card : ℝ)

/-- Jensen inequality for a subset average: if `S ⊆ T` and `S.Nonempty`, then
`(avg_S w - c)² ≤ (1 / |S|) * ∑_{p ∈ T} (w p - c)²`. -/
lemma avg_sub_sq_le_subset_variance {α : Type*} [DecidableEq α] (f : α → ℝ)
    {S T : Finset α} (hST : S ⊆ T) (hS : S.Nonempty) (c : ℝ) :
    ((∑ p ∈ S, f p) / (S.card : ℝ) - c) ^ 2 ≤ (1 / (S.card : ℝ)) * ∑ p ∈ T, (f p - c) ^ 2 := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hDiff : (∑ p ∈ S, f p) / (S.card : ℝ) - c = (∑ p ∈ S, (f p - c)) / (S.card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; field_simp [hSpos.ne']
  rw [hDiff, div_pow]
  have hCS : (∑ p ∈ S, (f p - c)) ^ 2 ≤ (S.card : ℝ) * ∑ p ∈ S, (f p - c) ^ 2 := by
    let g : α → ℝ := fun a => f a - c
    have hNN : (0 : ℝ) ≤ ∑ a ∈ S, ∑ b ∈ S, (g a - g b) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hExp : (∑ a ∈ S, ∑ b ∈ S, (g a - g b) ^ 2) =
        2 * (S.card : ℝ) * (∑ a ∈ S, (g a) ^ 2) - 2 * (∑ a ∈ S, g a) ^ 2 := by
      have hT (a b : α) : (g a - g b) ^ 2 = (g a) ^ 2 - 2 * (g a * g b) + (g b) ^ 2 := by ring
      simp_rw [hT, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith only [hNN, hExp]
  have hSub : (∑ p ∈ S, (f p - c) ^ 2) ≤ ∑ p ∈ T, (f p - c) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hST fun _ _ _ => sq_nonneg _
  rw [div_le_iff₀ (sq_pos_of_pos hSpos)]
  calc
    (∑ p ∈ S, (f p - c)) ^ 2 ≤ (S.card : ℝ) * ∑ p ∈ S, (f p - c) ^ 2 := hCS
    _ ≤ (S.card : ℝ) * ∑ p ∈ T, (f p - c) ^ 2 := mul_le_mul_of_nonneg_left hSub hSpos.le
    _ = 1 / (S.card : ℝ) * (∑ p ∈ T, (f p - c) ^ 2) * (S.card : ℝ) ^ 2 := by
      field_simp [hSpos.ne']

/-- Step bound between nested box averages `box(i₁, j₁, r) ⊆ box(i₂, j₂, 3 * r)` (or `r = 0, R = 1`):
`|boxAvg w i₁ j₁ r - boxAvg w i₂ j₂ R| ≤ 4 * Real.sqrt (boxUnweightedEnergy w i₂ j₂ R)`
whenever `R ≤ 3 * max r 1` and `box(i₁, j₁, r) ⊆ box(i₂, j₂, R)`. -/
lemma abs_boxAvg_sub_le_sqrt_energy {M N : ℕ} (w : GridFn M N)
    {i₁ j₁ r i₂ j₂ R : ℕ}
    (hSubI1 : i₂ - R ≤ i₁ - r) (hSubI2 : i₁ + r ≤ i₂ + R)
    (hSubJ1 : j₂ - R ≤ j₁ - r) (hSubJ2 : j₁ + r ≤ j₂ + R)
    (hi₁ : r ≤ i₁) (hi₁' : i₁ + r < M + 2) (hj₁ : r ≤ j₁) (hj₁' : j₁ + r < N + 2)
    (hi₂ : R ≤ i₂) (hi₂' : i₂ + R < M + 2) (hj₂ : R ≤ j₂) (hj₂' : j₂ + R < N + 2)
    (hRatio : R ≤ 3 * max r 1) :
    |boxAvg w i₁ j₁ r - boxAvg w i₂ j₂ R| ≤ 7 * Real.sqrt (boxUnweightedEnergy w i₂ j₂ R) := by
  let S : Finset (Fin (M + 2) × Fin (N + 2)) :=
    Finset.univ.filter fun p => i₁ - r ≤ p.1.val ∧ p.1.val ≤ i₁ + r ∧ j₁ - r ≤ p.2.val ∧ p.2.val ≤ j₁ + r
  let T : Finset (Fin (M + 2) × Fin (N + 2)) :=
    Finset.univ.filter fun p => i₂ - R ≤ p.1.val ∧ p.1.val ≤ i₂ + R ∧ j₂ - R ≤ p.2.val ∧ p.2.val ≤ j₂ + R
  have hST : S ⊆ T := by
    intro p hp; simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; omega
  have hSne : S.Nonempty :=
    ⟨(⟨i₁, by omega⟩, ⟨j₁, by omega⟩), by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
  have hScard : S.card = (2 * r + 1) ^ 2 := by
    have hEq := Finset.card_bij (s := S) (t := (Finset.univ : Finset (Fin (2 * r + 1) × Fin (2 * r + 1))))
      (fun p hp => (⟨p.1.val - (i₁ - r), by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp; omega⟩,
        ⟨p.2.val - (j₁ - r), by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp; omega⟩))
      (fun _ _ => Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ hEq => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        simp only [Prod.mk.injEq, Fin.ext_iff] at hEq
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      (fun ⟨a, b⟩ _ => ⟨(⟨i₁ - r + a.val, by omega⟩, ⟨j₁ - r + b.val, by omega⟩),
        by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
        Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))⟩)
    simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq] using hEq
  have hJen := avg_sub_sq_le_subset_variance (fun p : Fin (M + 2) × Fin (N + 2) => w p.1 p.2) hST hSne (boxAvg w i₂ j₂ R)
  have hPoinc := disc_subrect_poincare w (a := i₂ - R) (A := 2 * R) (b := j₂ - R) (B := 2 * R) (by omega) (by omega)
  have hTeq : T = Finset.univ.filter fun p : Fin (M + 2) × Fin (N + 2) =>
      i₂ - R ≤ p.1.val ∧ p.1.val ≤ i₂ - R + 2 * R ∧ j₂ - R ≤ p.2.val ∧ p.2.val ≤ j₂ - R + 2 * R := by
    ext p; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hEeq : boxUnweightedEnergy w i₂ j₂ R =
      (∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
        if i₂ - R ≤ i.val ∧ i.val + 1 ≤ i₂ - R + 2 * R ∧ j₂ - R ≤ j.val ∧ j.val ≤ j₂ - R + 2 * R
        then (w i.succ j - w i.castSucc j) ^ 2 else 0) +
      (∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
        if i₂ - R ≤ i.val ∧ i.val ≤ i₂ - R + 2 * R ∧ j₂ - R ≤ j.val ∧ j.val + 1 ≤ j₂ - R + 2 * R
        then (w i j.succ - w i j.castSucc) ^ 2 else 0) := by
    unfold boxUnweightedEnergy boxEnergy; rw [div_self one_ne_zero, one_mul, one_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [show i₂ - R + 2 * R = i₂ + R by omega, show j₂ - R + 2 * R = j₂ + R by omega]
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [show i₂ - R + 2 * R = i₂ + R by omega, show j₂ - R + 2 * R = j₂ + R by omega]
  have hPoincT : (∑ p ∈ T, (w p.1 p.2 - boxAvg w i₂ j₂ R) ^ 2) ≤
      ((2 * R : ℕ) : ℝ) * ((2 * R + 1 : ℕ) : ℝ) * boxUnweightedEnergy w i₂ j₂ R := by
    have hAvgEq : boxAvg w i₂ j₂ R = (∑ p ∈ T, w p.1 p.2) / (T.card : ℝ) := rfl
    rw [hAvgEq, hTeq, hEeq, mul_add]
    exact hPoinc
  have hCoef : ((2 * R : ℕ) : ℝ) * ((2 * R + 1 : ℕ) : ℝ) / (S.card : ℝ) ≤ 49 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hSne.card_pos), hScard]
    by_cases hr0 : r = 0
    · subst hr0
      have hR3 : R ≤ 3 := by omega
      have hRr : (R : ℝ) ≤ 3 := by exact_mod_cast hR3
      push_cast; nlinarith only [hRr, Nat.cast_nonneg (α := ℝ) R]
    · have hR3 : R ≤ 3 * r := by omega
      have hRr : (R : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast hR3
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
      push_cast; nlinarith only [hRr, hr1]
  have hSq : (boxAvg w i₁ j₁ r - boxAvg w i₂ j₂ R) ^ 2 ≤ 49 * boxUnweightedEnergy w i₂ j₂ R := by
    calc
      (boxAvg w i₁ j₁ r - boxAvg w i₂ j₂ R) ^ 2
        ≤ (1 / (S.card : ℝ)) * ∑ p ∈ T, (w p.1 p.2 - boxAvg w i₂ j₂ R) ^ 2 := hJen
      _ ≤ (1 / (S.card : ℝ)) * (((2 * R : ℕ) : ℝ) * ((2 * R + 1 : ℕ) : ℝ) * boxUnweightedEnergy w i₂ j₂ R) :=
        mul_le_mul_of_nonneg_left hPoincT (by positivity)
      _ = (((2 * R : ℕ) : ℝ) * ((2 * R + 1 : ℕ) : ℝ) / (S.card : ℝ)) * boxUnweightedEnergy w i₂ j₂ R := by ring
      _ ≤ 49 * boxUnweightedEnergy w i₂ j₂ R :=
        mul_le_mul_of_nonneg_right hCoef (boxEnergy_nonneg zero_lt_one zero_lt_one w i₂ j₂ R)
  rw [← Real.sqrt_sq_eq_abs]
  exact (Real.sqrt_le_sqrt hSq).trans_eq (by
    rw [Real.sqrt_mul (by norm_num), show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])

lemma boxAvg_zero {M N : ℕ} (w : GridFn M N) (i : Fin (M + 2)) (j : Fin (N + 2)) :
    boxAvg w i.val j.val 0 = w i j := by
  unfold boxAvg
  have hFilt : (Finset.univ.filter fun p : Fin (M + 2) × Fin (N + 2) =>
      i.val - 0 ≤ p.1.val ∧ p.1.val ≤ i.val + 0 ∧ j.val - 0 ≤ p.2.val ∧ p.2.val ≤ j.val + 0) = {(i, j)} := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
    omega
  rw [hFilt]; simp

/-- Telescoping pointwise-to-box-average bound from triadic energy decay:
if `boxUnweightedEnergy w i j (3 ^ k) ≤ E₀ * θ ^ (m - k)` for all `k ≤ m` with `0 ≤ θ < 1`,
then for every `d ≤ m`,
`|w i j - boxAvg w i j (3 ^ d)| ≤ (7 / (1 - Real.sqrt θ)) * Real.sqrt E₀ * (Real.sqrt θ) ^ (m - d)`. -/
theorem disc_morrey_point_to_boxAvg {M N : ℕ} (w : GridFn M N)
    {i : Fin (M + 2)} {j : Fin (N + 2)} {E₀ θ : ℝ} (hE₀ : 0 ≤ E₀) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {m d : ℕ} (hdm : d ≤ m)
    (hiLo : 3 ^ m ≤ i.val) (hiHi : i.val + 3 ^ m < M + 2)
    (hjLo : 3 ^ m ≤ j.val) (hjHi : j.val + 3 ^ m < N + 2)
    (hDecay : ∀ k ≤ m, boxUnweightedEnergy w i.val j.val (3 ^ k) ≤ E₀ * θ ^ (m - k)) :
    |w i j - boxAvg w i.val j.val (3 ^ d)| ≤
      (7 / (1 - Real.sqrt θ)) * Real.sqrt E₀ * (Real.sqrt θ) ^ (m - d) := by
  let q := Real.sqrt θ
  have hq0 : 0 ≤ q := Real.sqrt_nonneg θ
  have hq1 : q < 1 := by
    have : Real.sqrt θ < Real.sqrt 1 := Real.sqrt_lt_sqrt hθ0 hθ1
    simpa only [Real.sqrt_one] using this
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hPow (k : ℕ) (hk : k ≤ m) :
      Real.sqrt (boxUnweightedEnergy w i.val j.val (3 ^ k)) ≤ Real.sqrt E₀ * q ^ (m - k) := by
    refine (Real.sqrt_le_sqrt (hDecay k hk)).trans_eq ?_
    rw [Real.sqrt_mul hE₀, sqrt_pow_eq hθ0]
  -- Prove by induction on `d`: `|w i j - boxAvg w i j (3 ^ d)| ≤ 7 * √E₀ * ∑_{k=0}^d q^(m - k)`.
  have hInd : ∀ t ≤ m,
      |w i j - boxAvg w i.val j.val (3 ^ t)| ≤
        7 * Real.sqrt E₀ * ∑ k ∈ Finset.range (t + 1), q ^ (m - k) := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [Finset.sum_range_one, Nat.sub_zero, pow_zero, ← boxAvg_zero w i j]
      have hStep := abs_boxAvg_sub_le_sqrt_energy w (i₁ := i.val) (j₁ := j.val) (r := 0)
        (i₂ := i.val) (j₂ := j.val) (R := 1)
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
        (by have := one_le_pow₀ (by decide : 1 ≤ 3) (n := m); omega)
        (by have := one_le_pow₀ (by decide : 1 ≤ 3) (n := m); omega)
        (by have := one_le_pow₀ (by decide : 1 ≤ 3) (n := m); omega)
        (by have := one_le_pow₀ (by decide : 1 ≤ 3) (n := m); omega) (by omega)
      have h0 := hPow 0 (Nat.zero_le m)
      rw [pow_zero, Nat.sub_zero] at h0
      linarith only [hStep, mul_le_mul_of_nonneg_left h0 (by norm_num : (0 : ℝ) ≤ 7)]
    | succ t ih =>
      intro ht
      have h3t : 3 ^ t ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
      have h3t1 : 3 ^ (t + 1) ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) ht
      have h3tt1 : 3 ^ t ≤ 3 ^ (t + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ t)
      have hStep := abs_boxAvg_sub_le_sqrt_energy w (i₁ := i.val) (j₁ := j.val) (r := 3 ^ t)
        (i₂ := i.val) (j₂ := j.val) (R := 3 ^ (t + 1))
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
        (by rw [pow_succ']; exact Nat.mul_le_mul_left 3 (le_max_left _ _))
      have hPrev := ih (by omega)
      have hLast := mul_le_mul_of_nonneg_left (hPow (t + 1) ht) (by norm_num : (0 : ℝ) ≤ 7)
      have hTri := abs_sub_le (w i j) (boxAvg w i.val j.val (3 ^ t)) (boxAvg w i.val j.val (3 ^ (t + 1)))
      rw [Finset.sum_range_succ, mul_add]
      linarith only [hTri, hPrev, hStep, hLast]
  -- Bound geometric sum `∑_{k=0}^d q^(m - k) ≤ q^(m - d) / (1 - q)`:
  have hGeom : (∑ k ∈ Finset.range (d + 1), q ^ (m - k)) ≤ q ^ (m - d) / (1 - q) := by
    have hEq : (∑ k ∈ Finset.range (d + 1), q ^ (m - k)) =
        q ^ (m - d) * ∑ r ∈ Finset.range (d + 1), q ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => d - k) ?_ ?_ ?_ ?_
      · intro k hk
        exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
      · intro k₁ hk₁ k₂ hk₂ hEq
        try dsimp only at hEq
        have h1 := Finset.mem_range.mp hk₁; have h2 := Finset.mem_range.mp hk₂; omega
      · intro r hr
        have hr' := Finset.mem_range.mp hr
        exact ⟨d - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [← pow_add]; congr 1; omega
    rw [hEq, div_eq_mul_one_div (q ^ (m - d))]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq0 _)
    rw [geom_sum_eq hq1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith only [pow_nonneg hq0 (d + 1)]) h1q.le
  refine (hInd d hdm).trans ?_
  have h1 := mul_le_mul_of_nonneg_left hGeom (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) (Real.sqrt_nonneg E₀))
  refine h1.trans_eq ?_; ring

/-- **Discrete 2D Morrey Hölder Bound**: combining `disc_widman_hole_filling_box`
with `disc_morrey_point_to_boxAvg` gives a uniform interior `C^{0, α}` oscillation
bound on ANY solution of `discLinElliptic ht hy a w = 0`, completely independent
of `(M, N, ht, hy)`! -/
theorem discLinElliptic_interior_holder {M N : ℕ} {ht hy lam Lam κ : ℝ}
    (hht : 0 < ht) (hhy : 0 < hy) (hlam : 0 < lam)
    (hκ1 : 1 ≤ κ) (hκt : ht / hy ≤ κ) (hκy : hy / ht ≤ κ)
    {a : Fin (M + 2) → Fin (N + 1) → ℝ}
    (haLo : ∀ i j, lam ≤ a i j) (haHi : ∀ i j, a i j ≤ Lam)
    {w : GridFn M N} (hEL : ∀ i j, discLinElliptic ht hy a w i j = 0)
    {m : ℕ} (_hm : 1 ≤ m)
    {i₁ i₂ : Fin (M + 2)} {j₁ j₂ : Fin (N + 2)}
    (hi₁Lo : 3 ^ m < i₁.val) (hi₁Hi : i₁.val + 3 ^ m < M + 1)
    (hj₁Lo : 3 ^ m < j₁.val) (hj₁Hi : j₁.val + 3 ^ m < N + 1)
    (hi₂Lo : 3 ^ m < i₂.val) (hi₂Hi : i₂.val + 3 ^ m < M + 1)
    (hj₂Lo : 3 ^ m < j₂.val) (hj₂Hi : j₂.val + 3 ^ m < N + 1)
    {d : ℕ} (hdm : d + 1 ≤ m) (hDist : gridLinfDist i₁.val j₁.val i₂.val j₂.val ≤ 3 ^ d)
    {E_tot : ℝ}
    (hE1 : boxEnergy ht hy w i₁.val j₁.val (3 ^ m) ≤ E_tot)
    (hE2 : boxEnergy ht hy w i₂.val j₂.val (3 ^ m) ≤ E_tot) :
    let K : ℝ := (1600000 * max 1 Lam * κ ^ 2) / min 1 lam
    let θ : ℝ := K / (1 + K)
    |w i₁ j₁ - w i₂ j₂| ≤
      (21 / (1 - Real.sqrt θ)) * Real.sqrt (κ * E_tot) * (Real.sqrt θ) ^ (m - (d + 1)) := by
  intro K θ
  have hMinPos : 0 < min 1 lam := lt_min zero_lt_one hlam
  have hMaxPos : 0 < max 1 Lam := lt_of_lt_of_le zero_lt_one (le_max_left 1 Lam)
  have hKpos : 0 < K := by dsimp only [K]; positivity
  have hθ0 : 0 ≤ θ := div_nonneg hKpos.le (by linarith only [hKpos])
  have hθ1 : θ < 1 := (div_lt_one (by linarith only [hKpos])).mpr (by linarith)
  have hE_tot_nn : 0 ≤ E_tot := (boxEnergy_nonneg hht hhy w i₁.val j₁.val (3 ^ m)).trans hE1
  have hUnwLe (i j r : ℕ) : boxUnweightedEnergy w i j r ≤ κ * boxEnergy ht hy w i j r := by
    have hκinv1 : κ⁻¹ ≤ hy / ht := (inv_le_iff_one_le_mul₀' (zero_lt_one.trans_le hκ1)).mpr (by
      rw [mul_div_assoc', one_le_div hht]; exact (div_le_iff₀ hhy).mp hκt)
    have hκinv2 : κ⁻¹ ≤ ht / hy := (inv_le_iff_one_le_mul₀' (zero_lt_one.trans_le hκ1)).mpr (by
      rw [mul_div_assoc', one_le_div hhy]; exact (div_le_iff₀ hht).mp hκy)
    unfold boxUnweightedEnergy boxEnergy
    rw [div_self one_ne_zero, one_mul, one_mul]
    have hTnn : 0 ≤ ∑ ii : Fin (M + 1), ∑ jj : Fin (N + 2),
        if i - r ≤ ii.val ∧ ii.val + 1 ≤ i + r ∧ j - r ≤ jj.val ∧ jj.val ≤ j + r
        then (w ii.succ jj - w ii.castSucc jj) ^ 2 else 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have hYnn : 0 ≤ ∑ ii : Fin (M + 2), ∑ jj : Fin (N + 1),
        if i - r ≤ ii.val ∧ ii.val ≤ i + r ∧ j - r ≤ jj.val ∧ jj.val + 1 ≤ j + r
        then (w ii jj.succ - w ii jj.castSucc) ^ 2 else 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have hSum := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hκinv1 hTnn)
      (mul_le_mul_of_nonneg_right hκinv2 hYnn)) (zero_lt_one.trans_le hκ1).le
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (zero_lt_one.trans_le hκ1).ne', one_mul, one_mul] at hSum
    exact hSum
  have hPtDecay (i : Fin (M + 2)) (j : Fin (N + 2))
      (hiLo : 3 ^ m < i.val) (hiHi : i.val + 3 ^ m < M + 1)
      (hjLo : 3 ^ m < j.val) (hjHi : j.val + 3 ^ m < N + 1)
      (hE : boxEnergy ht hy w i.val j.val (3 ^ m) ≤ E_tot) :
      ∀ k ≤ m, boxUnweightedEnergy w i.val j.val (3 ^ k) ≤ (κ * E_tot) * θ ^ (m - k) := by
    intro k hk
    have hW := widman_geometric_decay (E := fun s => boxEnergy ht hy w i.val j.val (3 ^ (k + s)))
      hθ0 (m - k) (fun s hs => by
        try dsimp only
        have h3s : 3 * 3 ^ (k + s) = 3 ^ (k + (s + 1)) := by rw [← pow_succ', show k + s + 1 = k + (s + 1) by omega]
        have h3m : 3 ^ (k + (s + 1)) ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
        rw [← h3s]
        exact disc_widman_hole_filling_box hht hhy hlam hκ1 hκt hκy haLo haHi hEL
          (one_le_pow₀ (by decide : 1 ≤ 3)) (by omega) (by omega) (by omega) (by omega))
    simp only [add_zero, Nat.add_sub_of_le hk] at hW
    have hBound : boxEnergy ht hy w i.val j.val (3 ^ k) ≤ E_tot * θ ^ (m - k) := by
      have := hW.trans (mul_le_mul_of_nonneg_left hE (pow_nonneg hθ0 _))
      linarith only [this]
    refine (hUnwLe i.val j.val (3 ^ k)).trans ?_
    have := mul_le_mul_of_nonneg_left hBound (zero_le_one.trans hκ1)
    linarith only [this]
  have hDec1 := hPtDecay i₁ j₁ hi₁Lo hi₁Hi hj₁Lo hj₁Hi hE1
  have hDec2 := hPtDecay i₂ j₂ hi₂Lo hi₂Hi hj₂Lo hj₂Hi hE2
  have hP1 := disc_morrey_point_to_boxAvg w (mul_nonneg (zero_le_one.trans hκ1) hE_tot_nn) hθ0 hθ1
    (by omega : d ≤ m) (by omega) (by omega) (by omega) (by omega) hDec1
  have hP2 := disc_morrey_point_to_boxAvg w (mul_nonneg (zero_le_one.trans hκ1) hE_tot_nn) hθ0 hθ1
    hdm (by omega) (by omega) (by omega) (by omega) hDec2
  -- Bridge `boxAvg w i₁ j₁ (3^d)` to `boxAvg w i₂ j₂ (3^(d+1))` since `d_∞(p₁, p₂) ≤ 3^d` ⇒ `box(p₁, 3^d) ⊆ box(p₂, 3^(d+1))`!
  have h3d : 3 ^ d ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  have h3d1 : 3 ^ (d + 1) ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hdm
  have h3d_eq : 3 ^ (d + 1) = 3 * 3 ^ d := pow_succ' 3 d
  have hBridge := abs_boxAvg_sub_le_sqrt_energy w (i₁ := i₁.val) (j₁ := j₁.val) (r := 3 ^ d)
    (i₂ := i₂.val) (j₂ := j₂.val) (R := 3 ^ (d + 1))
    (by unfold gridLinfDist at hDist; omega) (by unfold gridLinfDist at hDist; omega)
    (by unfold gridLinfDist at hDist; omega) (by unfold gridLinfDist at hDist; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [h3d_eq]; exact Nat.mul_le_mul_left 3 (le_max_left _ _))
  have hBrBound : Real.sqrt (boxUnweightedEnergy w i₂.val j₂.val (3 ^ (d + 1))) ≤
      Real.sqrt (κ * E_tot) * (Real.sqrt θ) ^ (m - (d + 1)) := by
    refine (Real.sqrt_le_sqrt (hDec2 (d + 1) hdm)).trans_eq ?_
    rw [Real.sqrt_mul (mul_nonneg (zero_le_one.trans hκ1) hE_tot_nn), sqrt_pow_eq hθ0]
  have hqLe1 : Real.sqrt θ ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hθ1.le
  have hqPos1 : 0 < 1 - Real.sqrt θ := sub_pos.mpr (by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hθ0 hθ1)
  have hPowMono : (Real.sqrt θ) ^ (m - d) ≤ (Real.sqrt θ) ^ (m - (d + 1)) := by
    rw [show m - d = (m - (d + 1)) + 1 by omega, pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (Real.sqrt_nonneg θ) _) hqLe1
  have hOneLeInv : (1 : ℝ) ≤ 1 / (1 - Real.sqrt θ) :=
    (one_le_div hqPos1).mpr (by linarith only [Real.sqrt_nonneg θ])
  have hTri1 := abs_sub_le (w i₁ j₁) (boxAvg w i₁.val j₁.val (3 ^ d)) (w i₂ j₂)
  have hTri2 := abs_sub_le (boxAvg w i₁.val j₁.val (3 ^ d)) (boxAvg w i₂.val j₂.val (3 ^ (d + 1))) (w i₂ j₂)
  rw [abs_sub_comm (boxAvg w i₂.val j₂.val (3 ^ (d + 1))) (w i₂ j₂)] at hTri2
  have hP1' : |w i₁ j₁ - boxAvg w i₁.val j₁.val (3 ^ d)| ≤
      (7 / (1 - Real.sqrt θ)) * Real.sqrt (κ * E_tot) * (Real.sqrt θ) ^ (m - (d + 1)) :=
    hP1.trans (mul_le_mul_of_nonneg_left hPowMono (mul_nonneg (div_nonneg (by norm_num) hqPos1.le) (Real.sqrt_nonneg _)))
  have hBr' : |boxAvg w i₁.val j₁.val (3 ^ d) - boxAvg w i₂.val j₂.val (3 ^ (d + 1))| ≤
      (7 / (1 - Real.sqrt θ)) * Real.sqrt (κ * E_tot) * (Real.sqrt θ) ^ (m - (d + 1)) := by
    have h1 := hBridge.trans (mul_le_mul_of_nonneg_left hBrBound (by norm_num : (0 : ℝ) ≤ 7))
    have h2 : 7 * (Real.sqrt (κ * E_tot) * (Real.sqrt θ) ^ (m - (d + 1))) ≤
        (7 / (1 - Real.sqrt θ)) * Real.sqrt (κ * E_tot) * (Real.sqrt θ) ^ (m - (d + 1)) := by
      have hM := mul_le_mul_of_nonneg_right hOneLeInv (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7)
        (mul_nonneg (Real.sqrt_nonneg (κ * E_tot)) (pow_nonneg (Real.sqrt_nonneg θ) (m - (d + 1)))))
      have hEq : 1 / (1 - Real.sqrt θ) * (7 * (Real.sqrt (κ * E_tot) * (Real.sqrt θ) ^ (m - (d + 1)))) =
          (7 / (1 - Real.sqrt θ)) * Real.sqrt (κ * E_tot) * (Real.sqrt θ) ^ (m - (d + 1)) := by ring
      linarith only [hM, hEq]
    exact h1.trans h2
  have hSum21 :
      (7 / (1 - Real.sqrt θ)) * Real.sqrt (κ * E_tot) * (Real.sqrt θ) ^ (m - (d + 1)) +
      (7 / (1 - Real.sqrt θ)) * Real.sqrt (κ * E_tot) * (Real.sqrt θ) ^ (m - (d + 1)) +
      (7 / (1 - Real.sqrt θ)) * Real.sqrt (κ * E_tot) * (Real.sqrt θ) ^ (m - (d + 1)) =
      (21 / (1 - Real.sqrt θ)) * Real.sqrt (κ * E_tot) * (Real.sqrt θ) ^ (m - (d + 1)) := by ring
  linarith only [hTri1, hTri2, hP1', hBr', hP2, hSum21]

/-! ### Part 4: Uniform Interior Energy Bound from `L^∞` Bound and Discrete Gradients of `discEL = 0` -/

/-- Scaling invariance of `discLinElliptic`. -/
lemma discLinElliptic_smul {M N : ℕ} {ht hy : ℝ}
    (a : Fin (M + 2) → Fin (N + 1) → ℝ) (c : ℝ) (w : GridFn M N) (i : Fin M) (j : Fin N) :
    discLinElliptic ht hy a (fun p q => c * w p q) i j = c * discLinElliptic ht hy a w i j := by
  unfold discLinElliptic discDt discDy
  ring

/-- The forward time difference `discDt ht u` of a discrete inverse-height solution `u`
on `GridFn (M + 1) N` solves `discLinElliptic ht hy a_t (discDt ht u) = 0` on `GridFn M N`
with uniformly elliptic secant weights `a_t ∈ [π²/C⁴, π²/c⁴]`. -/
theorem discDt_solves_linElliptic {M N : ℕ} {ht hy c C : ℝ} (_hht : 0 < ht) (hc : 0 < c)
    {u : GridFn (M + 1) N}
    (hDyLo : ∀ i j, c ≤ -discDy hy u i j) (hDyHi : ∀ i j, -discDy hy u i j ≤ C)
    (hEL : ∀ i j, discEL ht hy u i j = 0) :
    ∃ a : Fin (M + 2) → Fin (N + 1) → ℝ,
      (∀ i j, Real.pi ^ 2 / C ^ 4 ≤ a i j ∧ a i j ≤ Real.pi ^ 2 / c ^ 4) ∧
      (∀ i j, discLinElliptic ht hy a (fun p q => discDt ht u p q) i j = 0) := by
  let u₀ : GridFn M N := fun i j => u i.castSucc j
  let u₁ : GridFn M N := fun i j => u i.succ j
  have hDy0 (i : Fin (M + 2)) (j : Fin (N + 1)) : discDy hy u₀ i j = discDy hy u i.castSucc j := rfl
  have hDy1 (i : Fin (M + 2)) (j : Fin (N + 1)) : discDy hy u₁ i j = discDy hy u i.succ j := rfl
  have hu0Dec (i : Fin (M + 2)) (j : Fin (N + 1)) : discDy hy u₀ i j < 0 := by
    rw [hDy0]; linarith only [hc, hDyLo i.castSucc j]
  have hu1Dec (i : Fin (M + 2)) (j : Fin (N + 1)) : discDy hy u₁ i j < 0 := by
    rw [hDy1]; linarith only [hc, hDyLo i.succ j]
  have hu0EL (i : Fin M) (j : Fin N) : discEL ht hy u₀ i j = 0 := by
    have hEq : discEL ht hy u₀ i j = discEL ht hy u i.castSucc j := by
      unfold discEL discDt discDy u₀
      have h1 : i.succ.castSucc = i.castSucc.succ := by ext; simp
      have h2 : i.succ.succ.castSucc = i.castSucc.succ.succ := by ext; simp
      have h3 : i.castSucc.castSucc.castSucc = i.castSucc.castSucc.castSucc := rfl
      have h4 : i.castSucc.succ.castSucc = i.castSucc.castSucc.succ := by ext; simp
      rw [h1, h2, h4]
    rw [hEq]; exact hEL i.castSucc j
  have hu1EL (i : Fin M) (j : Fin N) : discEL ht hy u₁ i j = 0 := by
    have hEq : discEL ht hy u₁ i j = discEL ht hy u i.succ j := by
      unfold discEL discDt discDy u₁
      have h1 : i.succ.castSucc.succ = i.succ.succ.castSucc := by ext; simp
      have h2 : i.castSucc.castSucc.succ = i.succ.castSucc.castSucc := by ext; simp
      have h3 : i.castSucc.succ.succ = i.succ.castSucc.succ := by ext; simp
      simp only [h1, h2, h3]
    rw [hEq]; exact hEL i.succ j
  let a : Fin (M + 2) → Fin (N + 1) → ℝ :=
    fun i j => inverseHeightSecant (discDy hy u₁ i j) (discDy hy u₀ i j)
  refine ⟨a, fun i j => ?_, fun i j => ?_⟩
  · exact inverseHeightSecant_bounds hc (by rw [hDy1]; exact hDyLo _ _) (by rw [hDy1]; exact hDyHi _ _)
      (by rw [hDy0]; exact hDyLo _ _) (by rw [hDy0]; exact hDyHi _ _)
  · have hSub := discEL_sub_solves_linElliptic hu1Dec hu0Dec hu1EL hu0EL i j
    have hFn : (fun p q => discDt ht u p q) = (fun p q => ht⁻¹ * (u₁ p q - u₀ p q)) := by
      funext p q; unfold discDt u₁ u₀; ring
    rw [hFn, discLinElliptic_smul]
    change ht⁻¹ * discLinElliptic ht hy a (fun p q => u₁ p q - u₀ p q) i j = 0
    rw [hSub, mul_zero]

/-- The forward vertical difference `discDy hy u` of a discrete inverse-height solution `u`
on `GridFn M (N + 1)` solves `discLinElliptic ht hy a_y (discDy hy u) = 0` on `GridFn M N`
with uniformly elliptic secant weights `a_y ∈ [π²/C⁴, π²/c⁴]`. -/
theorem discDy_solves_linElliptic {M N : ℕ} {ht hy c C : ℝ} (_hhy : 0 < hy) (hc : 0 < c)
    {u : GridFn M (N + 1)}
    (hDyLo : ∀ i j, c ≤ -discDy hy u i j) (hDyHi : ∀ i j, -discDy hy u i j ≤ C)
    (hEL : ∀ i j, discEL ht hy u i j = 0) :
    ∃ a : Fin (M + 2) → Fin (N + 1) → ℝ,
      (∀ i j, Real.pi ^ 2 / C ^ 4 ≤ a i j ∧ a i j ≤ Real.pi ^ 2 / c ^ 4) ∧
      (∀ i j, discLinElliptic ht hy a (fun p q => discDy hy u p q) i j = 0) := by
  let u₀ : GridFn M N := fun i j => u i j.castSucc
  let u₁ : GridFn M N := fun i j => u i j.succ
  have hDy0 (i : Fin (M + 2)) (j : Fin (N + 1)) : discDy hy u₀ i j = discDy hy u i j.castSucc := by
    unfold discDy u₀
    have h1 : j.succ.castSucc = j.castSucc.succ := by ext; simp
    rw [h1]
  have hDy1 (i : Fin (M + 2)) (j : Fin (N + 1)) : discDy hy u₁ i j = discDy hy u i j.succ := by
    unfold discDy u₁
    have h1 : j.castSucc.succ = j.succ.castSucc := by ext; simp
    rw [h1]
  have hu0Dec (i : Fin (M + 2)) (j : Fin (N + 1)) : discDy hy u₀ i j < 0 := by
    rw [hDy0]; linarith only [hc, hDyLo i j.castSucc]
  have hu1Dec (i : Fin (M + 2)) (j : Fin (N + 1)) : discDy hy u₁ i j < 0 := by
    rw [hDy1]; linarith only [hc, hDyLo i j.succ]
  have hu0EL (i : Fin M) (j : Fin N) : discEL ht hy u₀ i j = 0 := by
    have hEq : discEL ht hy u₀ i j = discEL ht hy u i j.castSucc := by
      unfold discEL discDt discDy u₀
      have h1 : j.succ.castSucc.castSucc = j.castSucc.succ.castSucc := by ext; simp
      have h2 : j.succ.succ.castSucc = j.castSucc.succ.succ := by ext; simp
      have h3 : j.castSucc.succ.castSucc = j.castSucc.castSucc.succ := by ext; simp
      rw [h1, h2, h3]
    rw [hEq]; exact hEL i j.castSucc
  have hu1EL (i : Fin M) (j : Fin N) : discEL ht hy u₁ i j = 0 := by
    have hEq : discEL ht hy u₁ i j = discEL ht hy u i j.succ := by
      unfold discEL discDt discDy u₁
      have h1 : j.succ.castSucc.succ = j.succ.succ.castSucc := by ext; simp
      have h2 : j.castSucc.castSucc.succ = j.succ.castSucc.castSucc := by ext; simp
      have h3 : j.castSucc.succ.succ = j.succ.castSucc.succ := by ext; simp
      simp only [h1, h2, h3]
    rw [hEq]; exact hEL i j.succ
  let a : Fin (M + 2) → Fin (N + 1) → ℝ :=
    fun i j => inverseHeightSecant (discDy hy u₁ i j) (discDy hy u₀ i j)
  refine ⟨a, fun i j => ?_, fun i j => ?_⟩
  · exact inverseHeightSecant_bounds hc (by rw [hDy1]; exact hDyLo _ _) (by rw [hDy1]; exact hDyHi _ _)
      (by rw [hDy0]; exact hDyLo _ _) (by rw [hDy0]; exact hDyHi _ _)
  · have hSub := discEL_sub_solves_linElliptic hu1Dec hu0Dec hu1EL hu0EL i j
    have hFn : (fun p q => discDy hy u p q) = (fun p q => hy⁻¹ * (u₁ p q - u₀ p q)) := by
      funext p q; unfold discDy u₁ u₀; ring
    rw [hFn, discLinElliptic_smul]
    change hy⁻¹ * discLinElliptic ht hy a (fun p q => u₁ p q - u₀ p q) i j = 0
    rw [hSub, mul_zero]

private def boxCutoff2r {M N : ℕ} (i₀ j₀ r : ℕ) : GridFn M N := fun i j =>
  max 0 (min 1 (((2 * r : ℕ) - (gridLinfDist i₀ j₀ i.val j.val : ℝ)) / (r : ℝ)))

private lemma boxCutoff2r_props {M N : ℕ} {i₀ j₀ r : ℕ} (hr : 1 ≤ r)
    (hiLo : 2 * r < i₀) (hiHi : i₀ + 2 * r < M + 1)
    (hjLo : 2 * r < j₀) (hjHi : j₀ + 2 * r < N + 1) :
    (∀ i j, isGridBoundary i j → boxCutoff2r (M := M) (N := N) i₀ j₀ r i j = 0) ∧
    (∀ i j, gridLinfDist i₀ j₀ i.val j.val ≤ r → boxCutoff2r (M := M) (N := N) i₀ j₀ r i j = 1) ∧
    (∀ i j, 2 * r ≤ gridLinfDist i₀ j₀ i.val j.val → boxCutoff2r (M := M) (N := N) i₀ j₀ r i j = 0) ∧
    (∀ p q : Fin (M + 2) × Fin (N + 2),
      gridLinfDist i₀ j₀ p.1.val p.2.val ≤ gridLinfDist i₀ j₀ q.1.val q.2.val + 1 ∧
      gridLinfDist i₀ j₀ q.1.val q.2.val ≤ gridLinfDist i₀ j₀ p.1.val p.2.val + 1 →
      (boxCutoff2r (M := M) (N := N) i₀ j₀ r p.1 p.2 - boxCutoff2r i₀ j₀ r q.1 q.2) ^ 2 ≤ 1 / (r : ℝ) ^ 2) := by
  have hrPos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hb
    have hDist : 2 * r < gridLinfDist i₀ j₀ i.val j.val := by
      unfold gridLinfDist; rcases hb with h | h | h | h <;> omega
    have hDiv : (((2 * r : ℕ) : ℝ) - (gridLinfDist i₀ j₀ i.val j.val : ℝ)) / (r : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hDist.le)) hrPos.le
    unfold boxCutoff2r; rw [min_eq_right (hDiv.trans zero_le_one), max_eq_left hDiv]
  · intro i j hd
    have hGe1 : 1 ≤ (((2 * r : ℕ) : ℝ) - (gridLinfDist i₀ j₀ i.val j.val : ℝ)) / (r : ℝ) := by
      rw [one_le_div hrPos]
      have h1 : (gridLinfDist i₀ j₀ i.val j.val : ℝ) ≤ (r : ℝ) := by exact_mod_cast hd
      push_cast; linarith only [h1]
    unfold boxCutoff2r; rw [min_eq_left hGe1, max_eq_right zero_le_one]
  · intro i j hd
    have hDiv : (((2 * r : ℕ) : ℝ) - (gridLinfDist i₀ j₀ i.val j.val : ℝ)) / (r : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hd)) hrPos.le
    unfold boxCutoff2r; rw [min_eq_right (hDiv.trans zero_le_one), max_eq_left hDiv]
  · intro p q hd
    let u₁ := (((2 * r : ℕ) : ℝ) - (gridLinfDist i₀ j₀ p.1.val p.2.val : ℝ)) / (r : ℝ)
    let u₂ := (((2 * r : ℕ) : ℝ) - (gridLinfDist i₀ j₀ q.1.val q.2.val : ℝ)) / (r : ℝ)
    have hAbsU : |u₁ - u₂| ≤ 1 / (r : ℝ) := by
      have hSub : |u₁ - u₂| = |(gridLinfDist i₀ j₀ q.1.val q.2.val : ℝ) - (gridLinfDist i₀ j₀ p.1.val p.2.val : ℝ)| / (r : ℝ) := by
        dsimp only [u₁, u₂]; rw [← sub_div, abs_div, abs_of_pos hrPos]; congr 1; ring_nf
      rw [hSub]
      have hD1 : |(gridLinfDist i₀ j₀ q.1.val q.2.val : ℝ) - (gridLinfDist i₀ j₀ p.1.val p.2.val : ℝ)| ≤ 1 := by
        rw [abs_le]
        have h1 : (gridLinfDist i₀ j₀ p.1.val p.2.val : ℝ) ≤ (gridLinfDist i₀ j₀ q.1.val q.2.val : ℝ) + 1 := by exact_mod_cast hd.1
        have h2 : (gridLinfDist i₀ j₀ q.1.val q.2.val : ℝ) ≤ (gridLinfDist i₀ j₀ p.1.val p.2.val : ℝ) + 1 := by exact_mod_cast hd.2
        exact ⟨by linarith only [h1], by linarith only [h2]⟩
      exact div_le_div_of_nonneg_right hD1 hrPos.le
    have hAbsη : |boxCutoff2r (M := M) (N := N) i₀ j₀ r p.1 p.2 - boxCutoff2r i₀ j₀ r q.1 q.2| ≤ 1 / (r : ℝ) :=
      (abs_clamp01_sub_le u₁ u₂).trans hAbsU
    calc (boxCutoff2r (M := M) (N := N) i₀ j₀ r p.1 p.2 - boxCutoff2r i₀ j₀ r q.1 q.2) ^ 2
        = |boxCutoff2r (M := M) (N := N) i₀ j₀ r p.1 p.2 - boxCutoff2r i₀ j₀ r q.1 q.2| ^ 2 := (sq_abs _).symm
      _ ≤ (1 / (r : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hAbsη 2
      _ = 1 / (r : ℝ) ^ 2 := by ring

private lemma card_box_linf_le {M N : ℕ} {i₀ j₀ r : ℕ} (hr : 1 ≤ r)
    (hiLo : 2 * r < i₀) (hiHi : i₀ + 2 * r < M + 1)
    (hjLo : 2 * r < j₀) (hjHi : j₀ + 2 * r < N + 1) :
    (((Finset.univ : Finset (Fin (M + 2) × Fin (N + 2))).filter
      fun p => gridLinfDist i₀ j₀ p.1.val p.2.val ≤ 2 * r).card : ℝ) ≤ 25 * (r : ℝ) ^ 2 := by
  let B₂ : Finset (Fin (M + 2) × Fin (N + 2)) :=
    Finset.univ.filter fun p => gridLinfDist i₀ j₀ p.1.val p.2.val ≤ 2 * r
  have hInBox {p : Fin (M + 2) × Fin (N + 2)} (hp : p ∈ B₂) :
      i₀ - 2 * r ≤ p.1.val ∧ p.1.val ≤ i₀ + 2 * r ∧
        j₀ - 2 * r ≤ p.2.val ∧ p.2.val ≤ j₀ + 2 * r :=
    (gridLinfDist_le_iff hiLo.le hjLo.le).mp (Finset.mem_filter.mp hp).2
  have hEq := Finset.card_bij (s := B₂) (t := (Finset.univ : Finset (Fin (4 * r + 1) × Fin (4 * r + 1))))
    (fun p hp => (⟨p.1.val - (i₀ - 2 * r), by have := hInBox hp; omega⟩,
      ⟨p.2.val - (j₀ - 2 * r), by have := hInBox hp; omega⟩))
    (fun _ _ => Finset.mem_univ _)
    (fun p₁ hp₁ p₂ hp₂ hEq => by
      have hb₁ := hInBox hp₁
      have hb₂ := hInBox hp₂
      simp only [Prod.mk.injEq, Fin.ext_iff] at hEq
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    (fun ⟨a, b⟩ _ => ⟨(⟨i₀ - 2 * r + a.val, by omega⟩, ⟨j₀ - 2 * r + b.val, by omega⟩),
      by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, (gridLinfDist_le_iff hiLo.le hjLo.le).mpr ?_⟩
        dsimp only
        omega,
      Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))⟩)
  have hC : B₂.card = (4 * r + 1) * (4 * r + 1) := by
    simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using hEq
  change (B₂.card : ℝ) ≤ 25 * (r : ℝ) ^ 2
  rw [hC]; push_cast
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  nlinarith only [hr1]

/-- Scale-invariant interior discrete Dirichlet energy bound from an `L^∞` bound `|w| ≤ W`
on `box(i₀, j₀, 2 r)` (via Caccioppoli with linear radial cutoff):
`boxEnergy ht hy w i₀ j₀ r ≤ (400 * max 1 Lam * κ / min 1 lam) * W ^ 2`,
completely independent of `(M, N, ht, hy, r)`! -/
theorem discLinElliptic_boxEnergy_le_of_bound {M N : ℕ} {ht hy lam Lam κ W : ℝ}
    (hht : 0 < ht) (hhy : 0 < hy) (hlam : 0 < lam) (hW : 0 ≤ W)
    (hκ1 : 1 ≤ κ) (hκt : ht / hy ≤ κ) (hκy : hy / ht ≤ κ)
    {a : Fin (M + 2) → Fin (N + 1) → ℝ}
    (haLo : ∀ i j, lam ≤ a i j) (haHi : ∀ i j, a i j ≤ Lam)
    {w : GridFn M N} (hEL : ∀ i j, discLinElliptic ht hy a w i j = 0)
    {i₀ j₀ r : ℕ} (hr : 1 ≤ r)
    (hiLo : 2 * r < i₀) (hiHi : i₀ + 2 * r < M + 1)
    (hjLo : 2 * r < j₀) (hjHi : j₀ + 2 * r < N + 1)
    (hwBdd : ∀ i j, gridLinfDist i₀ j₀ i.val j.val ≤ 2 * r → |w i j| ≤ W) :
    boxEnergy ht hy w i₀ j₀ r ≤ (400 * max 1 Lam * κ / min 1 lam) * W ^ 2 := by
  have hMinPos : 0 < min 1 lam := lt_min zero_lt_one hlam
  have hMaxPos : 0 < max 1 Lam := lt_of_lt_of_le zero_lt_one (le_max_left 1 Lam)
  have hrPos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  let η : GridFn M N := boxCutoff2r i₀ j₀ r
  obtain ⟨hηBdry, hηOne, hηZero, hηLip⟩ := boxCutoff2r_props (M := M) (N := N) hr hiLo hiHi hjLo hjHi
  have hCacc := mul_le_mul_of_nonneg_left
    (discLinElliptic_caccioppoli (c := 0) hht hhy hlam haLo haHi hηBdry hEL) (mul_pos hht hhy).le
  simp only [sub_zero] at hCacc
  -- LHS ≥ (min 1 lam / 2) * boxEnergy ht hy w i₀ j₀ r:
  have hLHS : (min 1 lam / 2) * boxEnergy ht hy w i₀ j₀ r ≤
      (ht * hy) * ((min 1 lam / 4) *
        ((∑ i : Fin (M + 1), ∑ j : Fin (N + 2), ((η i.castSucc j) ^ 2 + (η i.succ j) ^ 2) * (discDt ht w i j) ^ 2) +
         (∑ i : Fin (M + 2), ∑ j : Fin (N + 1), ((η i j.castSucc) ^ 2 + (η i j.succ) ^ 2) * (discDy hy w i j) ^ 2))) := by
    have hT : (hy / ht) * (∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
        if i₀ - r ≤ i.val ∧ i.val + 1 ≤ i₀ + r ∧ j₀ - r ≤ j.val ∧ j.val ≤ j₀ + r
        then (w i.succ j - w i.castSucc j) ^ 2 else 0) ≤
      (1 / 2 : ℝ) * (ht * hy) * (∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
        ((η i.castSucc j) ^ 2 + (η i.succ j) ^ 2) * (discDt ht w i j) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]; simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with hIn
      · dsimp only [η]; rw [hηOne _ _ (by unfold gridLinfDist; simp; omega), hηOne _ _ (by unfold gridLinfDist; simp; omega)]
        unfold discDt; exact le_of_eq (by field_simp [hht.ne']; ring)
      · rw [mul_zero]; positivity
    have hY : (ht / hy) * (∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
        if i₀ - r ≤ i.val ∧ i.val ≤ i₀ + r ∧ j₀ - r ≤ j.val ∧ j.val + 1 ≤ j₀ + r
        then (w i j.succ - w i j.castSucc) ^ 2 else 0) ≤
      (1 / 2 : ℝ) * (ht * hy) * (∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
        ((η i j.castSucc) ^ 2 + (η i j.succ) ^ 2) * (discDy hy w i j) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]; simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with hIn
      · dsimp only [η]; rw [hηOne _ _ (by unfold gridLinfDist; simp; omega), hηOne _ _ (by unfold gridLinfDist; simp; omega)]
        unfold discDy; exact le_of_eq (by field_simp [hhy.ne']; ring)
      · rw [mul_zero]; positivity
    have hAdd := mul_le_mul_of_nonneg_left (add_le_add hT hY) (half_pos hMinPos).le
    unfold boxEnergy; linarith only [hAdd]
  let B₂ : Finset (Fin (M + 2) × Fin (N + 2)) :=
    Finset.univ.filter fun p => gridLinfDist i₀ j₀ p.1.val p.2.val ≤ 2 * r
  have hWsum : (∑ p ∈ B₂, (w p.1 p.2) ^ 2) ≤ 25 * (r : ℝ) ^ 2 * W ^ 2 := by
    have hPt : ∀ p ∈ B₂, (w p.1 p.2) ^ 2 ≤ W ^ 2 := fun p hp => by
      have h1 := hwBdd p.1 p.2 (Finset.mem_filter.mp hp).2
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hS := (Finset.sum_le_sum hPt).trans (by rw [Finset.sum_const, nsmul_eq_mul])
    exact hS.trans (mul_le_mul_of_nonneg_right (card_box_linf_le hr hiLo hiHi hjLo hjHi) (sq_nonneg W))
  have hRHS : (ht * hy) * (max 1 Lam *
      ((∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
          ((w i.castSucc j) ^ 2 + (w i.succ j) ^ 2) * (discDt ht η i j) ^ 2) +
       (∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
          ((w i j.castSucc) ^ 2 + (w i j.succ) ^ 2) * (discDy hy η i j) ^ 2))) ≤
      max 1 Lam * (4 * κ / (r : ℝ) ^ 2) * ∑ p ∈ B₂, (w p.1 p.2) ^ 2 := by
    have hAlgT (A B : ℝ) : (ht * hy) * (A * (B / ht) ^ 2) = (hy / ht) * A * B ^ 2 := by
      field_simp [hht.ne']
    have hAlgY (A B : ℝ) : (ht * hy) * (A * (B / hy) ^ 2) = (ht / hy) * A * B ^ 2 := by
      field_simp [hhy.ne']
    have hT_edge (i : Fin (M + 1)) (j : Fin (N + 2)) :
        (ht * hy) * (((w i.castSucc j) ^ 2 + (w i.succ j) ^ 2) * (discDt ht η i j) ^ 2) ≤
        (κ / (r : ℝ) ^ 2) * ((if (i.castSucc, j) ∈ B₂ then (w i.castSucc j) ^ 2 else 0) +
          (if (i.succ, j) ∈ B₂ then (w i.succ j) ^ 2 else 0)) := by
      by_cases hMem : (i.castSucc, j) ∈ B₂ ∧ (i.succ, j) ∈ B₂
      · rw [if_pos hMem.1, if_pos hMem.2]
        have hEq : (ht * hy) * (((w i.castSucc j) ^ 2 + (w i.succ j) ^ 2) * (discDt ht η i j) ^ 2) =
            (hy / ht) * ((w i.castSucc j) ^ 2 + (w i.succ j) ^ 2) * (η i.succ j - η i.castSucc j) ^ 2 := by
          unfold discDt; exact hAlgT _ _
        rw [hEq]
        have hL := hηLip (i.succ, j) (i.castSucc, j) (by
          simpa only [Fin.val_succ, Fin.coe_castSucc] using gridLinfDist_step_t i₀ j₀ i.val j.val)
        have h1 := mul_le_mul_of_nonneg_left hL (mul_nonneg (div_nonneg hhy.le hht.le)
          (add_nonneg (sq_nonneg (w i.castSucc j)) (sq_nonneg (w i.succ j))))
        have h2 := mul_le_mul_of_nonneg_right hκy
          (mul_nonneg (add_nonneg (sq_nonneg (w i.castSucc j)) (sq_nonneg (w i.succ j)))
            (div_nonneg zero_le_one (sq_nonneg (r : ℝ))))
        have h3 : (hy / ht) * ((w i.castSucc j) ^ 2 + (w i.succ j) ^ 2) * (1 / (r : ℝ) ^ 2) ≤
            (κ / (r : ℝ) ^ 2) * ((w i.castSucc j) ^ 2 + (w i.succ j) ^ 2) := by
          calc (hy / ht) * ((w i.castSucc j) ^ 2 + (w i.succ j) ^ 2) * (1 / (r : ℝ) ^ 2)
              = (hy / ht) * (((w i.castSucc j) ^ 2 + (w i.succ j) ^ 2) * (1 / (r : ℝ) ^ 2)) := by ring
            _ ≤ κ * (((w i.castSucc j) ^ 2 + (w i.succ j) ^ 2) * (1 / (r : ℝ) ^ 2)) := h2
            _ = (κ / (r : ℝ) ^ 2) * ((w i.castSucc j) ^ 2 + (w i.succ j) ^ 2) := by ring
        exact h1.trans h3
      · have hZero : η i.succ j = η i.castSucc j := by
          have hStep := gridLinfDist_step_t i₀ j₀ i.val j.val
          by_cases h1 : 2 * r ≤ gridLinfDist i₀ j₀ i.val j.val
          · by_cases h2 : 2 * r ≤ gridLinfDist i₀ j₀ (i.val + 1) j.val
            · dsimp only [η]; rw [hηZero i.succ j (by simp; omega), hηZero i.castSucc j (by simp; omega)]
            · exfalso; apply hMem; exact ⟨by simp only [B₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.coe_castSucc]; omega,
                by simp only [B₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega⟩
          · exfalso; apply hMem; exact ⟨by simp only [B₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.coe_castSucc]; omega,
              by simp only [B₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega⟩
        have hDt0 : discDt ht η i j = 0 := by unfold discDt; rw [hZero, sub_self, zero_div]
        rw [hDt0, zero_pow two_ne_zero, mul_zero, mul_zero]
        refine mul_nonneg (div_nonneg (zero_le_one.trans hκ1) (sq_nonneg _)) (add_nonneg ?_ ?_) <;> split_ifs <;> positivity
    have hY_edge (i : Fin (M + 2)) (j : Fin (N + 1)) :
        (ht * hy) * (((w i j.castSucc) ^ 2 + (w i j.succ) ^ 2) * (discDy hy η i j) ^ 2) ≤
        (κ / (r : ℝ) ^ 2) * ((if (i, j.castSucc) ∈ B₂ then (w i j.castSucc) ^ 2 else 0) +
          (if (i, j.succ) ∈ B₂ then (w i j.succ) ^ 2 else 0)) := by
      by_cases hMem : (i, j.castSucc) ∈ B₂ ∧ (i, j.succ) ∈ B₂
      · rw [if_pos hMem.1, if_pos hMem.2]
        have hEq : (ht * hy) * (((w i j.castSucc) ^ 2 + (w i j.succ) ^ 2) * (discDy hy η i j) ^ 2) =
            (ht / hy) * ((w i j.castSucc) ^ 2 + (w i j.succ) ^ 2) * (η i j.succ - η i j.castSucc) ^ 2 := by
          unfold discDy; exact hAlgY _ _
        rw [hEq]
        have hL := hηLip (i, j.succ) (i, j.castSucc) (by
          simpa only [Fin.val_succ, Fin.coe_castSucc] using gridLinfDist_step_y i₀ j₀ i.val j.val)
        have h1 := mul_le_mul_of_nonneg_left hL (mul_nonneg (div_nonneg hht.le hhy.le)
          (add_nonneg (sq_nonneg (w i j.castSucc)) (sq_nonneg (w i j.succ))))
        have h2 := mul_le_mul_of_nonneg_right hκt
          (mul_nonneg (add_nonneg (sq_nonneg (w i j.castSucc)) (sq_nonneg (w i j.succ)))
            (div_nonneg zero_le_one (sq_nonneg (r : ℝ))))
        have h3 : (ht / hy) * ((w i j.castSucc) ^ 2 + (w i j.succ) ^ 2) * (1 / (r : ℝ) ^ 2) ≤
            (κ / (r : ℝ) ^ 2) * ((w i j.castSucc) ^ 2 + (w i j.succ) ^ 2) := by
          calc (ht / hy) * ((w i j.castSucc) ^ 2 + (w i j.succ) ^ 2) * (1 / (r : ℝ) ^ 2)
              = (ht / hy) * (((w i j.castSucc) ^ 2 + (w i j.succ) ^ 2) * (1 / (r : ℝ) ^ 2)) := by ring
            _ ≤ κ * (((w i j.castSucc) ^ 2 + (w i j.succ) ^ 2) * (1 / (r : ℝ) ^ 2)) := h2
            _ = (κ / (r : ℝ) ^ 2) * ((w i j.castSucc) ^ 2 + (w i j.succ) ^ 2) := by ring
        exact h1.trans h3
      · have hZero : η i j.succ = η i j.castSucc := by
          have hStep := gridLinfDist_step_y i₀ j₀ i.val j.val
          by_cases h1 : 2 * r ≤ gridLinfDist i₀ j₀ i.val j.val
          · by_cases h2 : 2 * r ≤ gridLinfDist i₀ j₀ i.val (j.val + 1)
            · dsimp only [η]; rw [hηZero i j.succ (by simp; omega), hηZero i j.castSucc (by simp; omega)]
            · exfalso; apply hMem; exact ⟨by simp only [B₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.coe_castSucc]; omega,
                by simp only [B₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega⟩
          · exfalso; apply hMem; exact ⟨by simp only [B₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.coe_castSucc]; omega,
              by simp only [B₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega⟩
        have hDy0 : discDy hy η i j = 0 := by unfold discDy; rw [hZero, sub_self, zero_div]
        rw [hDy0, zero_pow two_ne_zero, mul_zero, mul_zero]
        refine mul_nonneg (div_nonneg (zero_le_one.trans hκ1) (sq_nonneg _)) (add_nonneg ?_ ?_) <;> split_ifs <;> positivity
    have hSumT : (ht * hy) * (∑ i : Fin (M + 1), ∑ j : Fin (N + 2),
        ((w i.castSucc j) ^ 2 + (w i.succ j) ^ 2) * (discDt ht η i j) ^ 2) ≤
        2 * (κ / (r : ℝ) ^ 2) * ∑ p ∈ B₂, (w p.1 p.2) ^ 2 := by
      rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hT_edge i j).trans ?_
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have hA := sum_grid_mem_le B₂ (fun p : Fin (M + 1) × Fin (N + 2) => (p.1.castSucc, p.2))
        (fun _ _ h => by dsimp only at h; exact Prod.ext (Fin.castSucc_injective _ (Prod.mk.inj h).1) (Prod.mk.inj h).2)
        (fun p => (w p.1 p.2) ^ 2) (fun _ => sq_nonneg _)
      have hB := sum_grid_mem_le B₂ (fun p : Fin (M + 1) × Fin (N + 2) => (p.1.succ, p.2))
        (fun _ _ h => by dsimp only at h; exact Prod.ext (Fin.succ_injective _ (Prod.mk.inj h).1) (Prod.mk.inj h).2)
        (fun p => (w p.1 p.2) ^ 2) (fun _ => sq_nonneg _)
      have hM := mul_le_mul_of_nonneg_left (add_le_add hA hB) (div_nonneg (zero_le_one.trans hκ1) (sq_nonneg (r : ℝ)))
      linarith only [hM]
    have hSumY : (ht * hy) * (∑ i : Fin (M + 2), ∑ j : Fin (N + 1),
        ((w i j.castSucc) ^ 2 + (w i j.succ) ^ 2) * (discDy hy η i j) ^ 2) ≤
        2 * (κ / (r : ℝ) ^ 2) * ∑ p ∈ B₂, (w p.1 p.2) ^ 2 := by
      rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hY_edge i j).trans ?_
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have hA := sum_grid_mem_le B₂ (fun p : Fin (M + 2) × Fin (N + 1) => (p.1, p.2.castSucc))
        (fun _ _ h => by dsimp only at h; exact Prod.ext (Prod.mk.inj h).1 (Fin.castSucc_injective _ (Prod.mk.inj h).2))
        (fun p => (w p.1 p.2) ^ 2) (fun _ => sq_nonneg _)
      have hB := sum_grid_mem_le B₂ (fun p : Fin (M + 2) × Fin (N + 1) => (p.1, p.2.succ))
        (fun _ _ h => by dsimp only at h; exact Prod.ext (Prod.mk.inj h).1 (Fin.succ_injective _ (Prod.mk.inj h).2))
        (fun p => (w p.1 p.2) ^ 2) (fun _ => sq_nonneg _)
      have hM := mul_le_mul_of_nonneg_left (add_le_add hA hB) (div_nonneg (zero_le_one.trans hκ1) (sq_nonneg (r : ℝ)))
      linarith only [hM]
    have hAdd := mul_le_mul_of_nonneg_left (add_le_add hSumT hSumY) hMaxPos.le
    have h4 : max 1 Lam * (2 * (κ / (r : ℝ) ^ 2) * ∑ p ∈ B₂, (w p.1 p.2) ^ 2 +
        2 * (κ / (r : ℝ) ^ 2) * ∑ p ∈ B₂, (w p.1 p.2) ^ 2) =
        max 1 Lam * (4 * κ / (r : ℝ) ^ 2) * ∑ p ∈ B₂, (w p.1 p.2) ^ 2 := by ring
    linarith only [hAdd, h4]
  have hStep := (hLHS.trans (hCacc.trans hRHS)).trans (mul_le_mul_of_nonneg_left hWsum (by positivity))
  have hCancel : max 1 Lam * (4 * κ / (r : ℝ) ^ 2) * (25 * (r : ℝ) ^ 2 * W ^ 2) =
      100 * max 1 Lam * κ * W ^ 2 := by field_simp [hrPos.ne']; ring
  rw [hCancel] at hStep
  have hFin : (min 1 lam / 2) * boxEnergy ht hy w i₀ j₀ r ≤
      (min 1 lam / 2) * ((400 * max 1 Lam * κ / min 1 lam) * W ^ 2) := by
    refine hStep.trans ?_
    have hEq : (min 1 lam / 2) * ((400 * max 1 Lam * κ / min 1 lam) * W ^ 2) =
        200 * max 1 Lam * κ * W ^ 2 := by field_simp [hMinPos.ne']; ring
    rw [hEq]
    have hNN : 0 ≤ max 1 Lam * κ * W ^ 2 := by positivity
    linarith only [hNN]
  exact le_of_mul_le_mul_left hFin (half_pos hMinPos)

end

end AggarwalHuang

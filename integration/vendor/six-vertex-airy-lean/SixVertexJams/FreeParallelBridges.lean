import SixVertexJams.MultiBridgeMarginal
import SixVertexJams.ScalarWallBridge

namespace SixVertexJams.RowBridge

open Set

noncomputable section

/-- Free bridges whose endpoint chords are parallel and (q) columns apart. -/
def parallelFreeData (m n B a d q : ℕ) (h : a + d + m * q < B) : Data m n B where
  start := fun j => ⟨a + (m - j.val) * q,
    lt_of_le_of_lt (Nat.add_le_add (Nat.le_add_right _ _) (Nat.mul_le_mul_right _ (Nat.sub_le _ _))) h⟩
  finish := fun j => ⟨a + d + (m - j.val) * q,
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _) h⟩
  lower := Wall.absent n
  upper := Wall.absent n

@[simp] theorem parallelFreeData_start_val (m n B a d q : ℕ) (h : a + d + m * q < B)
    (j : Fin (m + 1)) : ((parallelFreeData m n B a d q h).start j).val = a + (m - j.val) * q := rfl

@[simp] theorem parallelFreeData_finish_val (m n B a d q : ℕ) (h : a + d + m * q < B)
    (j : Fin (m + 1)) : ((parallelFreeData m n B a d q h).finish j).val = a + d + (m - j.val) * q := rfl

@[simp] theorem parallelFreeData_displacement (m n B a d q : ℕ) (h : a + d + m * q < B)
    (j : Fin (m + 1)) :
    ((parallelFreeData m n B a d q h).finish j).val - ((parallelFreeData m n B a d q h).start j).val = d := by
  simp only [parallelFreeData_start_val, parallelFreeData_finish_val]
  omega

private theorem parallelFreeData_start_le_finish (m n B a d q : ℕ) (h : a + d + m * q < B)
    (j : Fin (m + 1)) : (parallelFreeData m n B a d q h).start j ≤ (parallelFreeData m n B a d q h).finish j := by
  change a + (m - j.val) * q ≤ a + d + (m - j.val) * q
  omega

theorem parallelFreeData_adjacent_start_gap (m n B a d q : ℕ) (h : a + d + m * q < B)
    (j : Fin m) (o : ℤ) :
    (column o ((parallelFreeData m n B a d q h).start j.castSucc) : ℝ) -
      (column o ((parallelFreeData m n B a d q h).start j.succ) : ℝ) = q := by
  simp only [column, parallelFreeData_start_val, Fin.coe_castSucc, Fin.val_succ, Int.cast_add, Int.cast_natCast]
  have he : m - j.val = m - (j.val + 1) + 1 := by have := j.isLt; omega
  rw [he]
  push_cast
  ring

theorem parallelFreeData_fullInteraction_of_chords {m n B a d q : ℕ} (h : a + d + m * q < B)
    (W : Weights) (o : ℤ) (x : Array m n B) {v R : ℝ} (hv : 0 ≤ v)
    (hGap : 2 * R + v < q)
    (hTubes : ∀ j, scalarColumns o (rankPath x j) ∉
      absoluteChordEvent (column o ((parallelFreeData m n B a d q h).start j)) v R) :
    interactionWeight W o (parallelFreeData m n B a d q h) x = 1 := by
  let D := parallelFreeData m n B a d q h
  have hBox (j : Fin (m + 1)) (t : Fin (n + 1)) :
      |(column o (x (j, t)) : ℝ) - (column o (D.start j) : ℝ) - v * t.val| ≤ R := by
    apply le_of_not_gt
    intro hbad
    exact hTubes j ⟨t, hbad⟩
  apply interactionWeight_eq_one_of_free_gaps W o D x rfl rfl
  · intro j t
    have hU := (abs_le.mp (hBox j.castSucc t)).1
    have hL := (abs_le.mp (hBox j.succ t)).2
    have hh := parallelFreeData_adjacent_start_gap m n B a d q h j o
    have hCol : (column o (x (j.succ, t)) : ℝ) < (column o (x (j.castSucc, t)) : ℝ) := by
      dsimp only [D] at hU hL
      linarith only [hU, hL, hGap, hh, hv]
    simp only [column, Int.cast_add, Int.cast_natCast, add_lt_add_iff_left] at hCol
    exact_mod_cast hCol
  · intro j t
    have hU := (abs_le.mp (hBox j.castSucc t.castSucc)).1
    have hL := (abs_le.mp (hBox j.succ t.succ)).2
    have hh := parallelFreeData_adjacent_start_gap m n B a d q h j o
    have hCol : (column o (x (j.succ, t.succ)) : ℝ) < (column o (x (j.castSucc, t.castSucc)) : ℝ) := by
      simp only [Fin.val_succ, Fin.coe_castSucc, Nat.cast_add, Nat.cast_one, mul_add, mul_one, D] at hU hL
      linarith only [hU, hL, hGap, hh]
    simp only [column, Int.cast_add, Int.cast_natCast, add_lt_add_iff_left] at hCol
    exact_mod_cast hCol

set_option maxHeartbeats 850000 in
/-- For well-spaced parallel chords, the interaction law has uniform
Bernstein marginal tails. A product of scalar tubes bounds acceptance from below. -/
theorem exists_parallelFree_chordDeviation_tail (W : Weights) (hW : W.admissible)
    (m : ℕ) {α β : ℝ} (hα : 0 < α) :
    ∃ k ≥ 1, ∃ C > 0, ∃ c > 0, ∀ {n B a d q : ℕ} (hn : 0 < n) (h : a + d + m * q < B)
      (o : ℤ) (hv : (d : ℝ) / n ∈ Icc α β) (hQ : 2 * k * Real.sqrt n + β < q),
      let D := parallelFreeData m n B a d q h
      0 < partition W o D ∧ ∀ (j : Fin (m + 1)) (y : ℝ), 0 ≤ y →
        (by classical exact eventProbability W o D (fun x => scalarColumns o (rankPath x j) ∈
          absoluteChordEvent (column o (D.start j)) ((d : ℝ) / n) y)) ≤
            C * Real.exp (-c * min (y ^ 2 / n) y) := by
  obtain ⟨C, hC, c, hc, hTail⟩ := exists_freeScalarDeviation_tail W
    (isCompact_Icc (a := α) (b := β)) (fun _ hv => hα.trans_le hv.1)
  have hExp : Filter.Tendsto (fun k : ℝ => C * Real.exp (-c * k)) Filter.atTop (nhds 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc
    simpa only [Real.rpow_zero, one_mul, mul_zero] using tendsto_const_nhds.mul h
  obtain ⟨k, hk, hHalf⟩ := ((Filter.eventually_ge_atTop (1 : ℝ)).and
    ((tendsto_order.mp hExp).2 (1 / 2 : ℝ) (by norm_num))).exists
  refine ⟨k, hk, C / (1 / 2 : ℝ) ^ (m + 1), by positivity, c, hc, ?_⟩
  intro n B a d q hn h o hv hQ D
  let R := k * Real.sqrt n
  let v := (d : ℝ) / n
  let T (j : Fin (m + 1)) (x : Array 0 n B) : Prop :=
    scalarColumns o x ∉ absoluteChordEvent (column o (D.start j)) v R
  letI (j : Fin (m + 1)) : DecidablePred (T j) := Classical.decPred _
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hRoot : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hK₀ : 0 ≤ k := zero_le_one.trans hk
  have hR : 0 ≤ R := mul_nonneg hK₀ (Real.sqrt_nonneg _)
  have hR2 : R ^ 2 / n = k ^ 2 := by
    rw [show R = k * Real.sqrt n from rfl, mul_pow, Real.sq_sqrt hn₀.le, mul_div_cancel_right₀ _ hn₀.ne']
  have hMin : k ≤ min (R ^ 2 / n) R := by
    rw [hR2]
    apply le_min
    · nlinarith only [mul_le_mul_of_nonneg_left hk hK₀]
    · exact le_mul_of_one_le_right hK₀ hRoot
  have hExpR : C * Real.exp (-c * min (R ^ 2 / n) R) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hMin (neg_nonpos.mpr hc.le))) hC.le).trans hHalf.le
  have hEnd (j : Fin (m + 1)) : (D.rankBridge j).start 0 ≤ (D.rankBridge j).finish 0 :=
    parallelFreeData_start_le_finish m n B a d q h j
  have hScalar (j : Fin (m + 1)) : 0 < partition W o (D.rankBridge j) :=
    partition_withoutWalls_pos W o (D.rankBridge j) hn (hEnd j)
  have hTail' (j : Fin (m + 1)) (y : ℝ) (hy : 0 ≤ y) :
      scalarEventProbability W o (D.rankBridge j) (absoluteChordEvent (column o (D.start j)) v y) ≤
        C * Real.exp (-c * min (y ^ 2 / n) y) := by
    have hDisp : ((D.rankBridge j).finish 0).val - ((D.rankBridge j).start 0).val = d :=
      parallelFreeData_displacement m n B a d q h j
    have hh : (D.rankBridge j).withoutWalls = D.rankBridge j := rfl
    simpa only [hDisp, hh] using! hTail o (D.rankBridge j) hn (hEnd j) (by simpa only [hDisp] using hv) y hy
  have hTube (j : Fin (m + 1)) : 1 / 2 ≤ eventProbability W o (D.rankBridge j) (T j) := by
    change 1 / 2 ≤ scalarEventProbability W o (D.rankBridge j)
      (absoluteChordEvent (column o (D.start j)) v R)ᶜ
    rw [scalarEventProbability_compl W o (D.rankBridge j) (hScalar j)]
    have hh := (hTail' j R hR).trans hExpR
    linarith only [hh]
  have hTubeProd : (1 / 2 : ℝ) ^ (m + 1) ≤ ∏ j, eventProbability W o (D.rankBridge j) (T j) := by
    simpa using Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin (m + 1))))
      (fun _ _ => by norm_num : ∀ j ∈ Finset.univ, (0 : ℝ) ≤ 1 / 2)
      (fun j _ => hTube j)
  have hFull (x : Array m n B) (hx : ∀ j, T j (rankPath x j)) :
      interactionWeight W o D x = 1 :=
    parallelFreeData_fullInteraction_of_chords h W o x (hα.le.trans hv.1)
      (by dsimp only [R, v]; linarith only [hQ, hv.2]) hx
  have hκ : 0 < (1 / 2 : ℝ) ^ (m + 1) := by positivity
  refine ⟨(eventProbability_rank_le_of_fullInteraction W hW o D T hScalar hFull hκ hTubeProd 0
      (fun _ => True)).1, ?_⟩
  intro j y hy
  classical
  let E (x : Array 0 n B) := scalarColumns o x ∈ absoluteChordEvent (column o (D.start j)) v y
  have hMarg := (eventProbability_rank_le_of_fullInteraction W hW o D T hScalar hFull hκ hTubeProd j E).2
  exact hMarg.trans ((div_le_div_of_nonneg_right (hTail' j y hy) hκ.le).trans_eq (by ring))

end

end SixVertexJams.RowBridge

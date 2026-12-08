import SixVertexJams.RowBridgeCollars

namespace SixVertexJams.RowBridge

open Set

noncomputable section

private theorem contactPair_le_one {η : ℝ} (h : η ≤ 1) (x y : ℤ) : contactPair η x y ≤ 1 := by
  unfold contactPair
  split_ifs <;> linarith

theorem weight_le_free {m n B : ℕ} (W : Weights) (hW : W.admissible) (o : ℤ)
    (D : Data m n B) (x : Array m n B) : weight W o D x ≤ weight W o D.free x := by
  have hη : W.contactFactor ≤ 1 := (contactFactor_le_one_iff W).mpr hW.1
  unfold weight
  apply Finset.prod_le_prod (fun k _ => factorWeight_nonneg W o D k x)
  intro k _
  cases k with
  | start _ | finish _ | step _ _ | order _ _ | contact _ _ => exact le_rfl
  | lowerOrder t =>
    change factorWeight W o D (.lowerOrder t) x ≤ 1
    cases h : D.lower.orderAt t with
    | none => rw [factorWeight, h]; exact le_rfl
    | some y => simpa [factorWeight, h] using contactPair_le_one zero_le_one y (column o (x (Fin.last m, t)))
  | upperOrder t =>
    change factorWeight W o D (.upperOrder t) x ≤ 1
    cases h : D.upper.orderAt t with
    | none => rw [factorWeight, h]; exact le_rfl
    | some y => simpa [factorWeight, h] using contactPair_le_one zero_le_one (column o (x (0, t))) y
  | lowerContact t =>
    change factorWeight W o D (.lowerContact t) x ≤ 1
    cases h : D.lower.lowerContactAt t with
    | none => rw [factorWeight, h]; exact le_rfl
    | some y => simpa [factorWeight, h] using contactPair_le_one hη y (column o (x (Fin.last m, t.castSucc)))
  | upperContact t =>
    change factorWeight W o D (.upperContact t) x ≤ 1
    cases h : D.upper.upperContactAt t with
    | none => rw [factorWeight, h]; exact le_rfl
    | some y => simpa [factorWeight, h] using contactPair_le_one hη (column o (x (0, t.succ))) y

/-- Wall factors equal one when the path stays above the affine wall bound
with enough clearance to account for the staggered comparison. -/
theorem weight_eq_free_of_lower_affine_clearance {m n B : ℕ}
    (W : Weights) (o : ℤ) (D : Data m n B) (hUp : D.upper = Wall.absent n)
    (x : Array m n B) {a v gap : ℝ} (hgap : 0 ≤ gap) (hv : v ≤ gap)
    (hWall : ∀ t : Fin (n + 1), (D.lower.height t : ℝ) ≤ a + v * t.val)
    (hPath : ∀ t : Fin (n + 1), a + v * t.val + gap < (column o (x (Fin.last m, t)) : ℝ)) :
    weight W o D x = weight W o D.free x := by
  unfold weight
  apply Finset.prod_congr rfl
  intro k _
  cases k with
  | start _ | finish _ | step _ _ | order _ _ | contact _ _ => rfl
  | upperOrder t => simp [factorWeight, hUp, Data.free, Wall.orderAt, Wall.absent]
  | upperContact t => simp [factorWeight, hUp, Data.free, Wall.upperContactAt, Wall.absent]
  | lowerOrder t =>
    have h := hWall t
    have hlt : D.lower.height t < column o (x (Fin.last m, t)) := by
      exact_mod_cast (show (D.lower.height t : ℝ) < (column o (x (Fin.last m, t)) : ℝ) by
        linarith only [h, hPath t, hgap])
    change factorWeight W o D (.lowerOrder t) x = 1
    cases hAt : D.lower.orderActive t
    · simp only [factorWeight, Wall.orderAt, hAt, Bool.false_eq_true, if_false]
      rfl
    · simp only [factorWeight, Wall.orderAt, hAt, if_true]
      exact if_pos hlt
  | lowerContact t =>
    have h := hWall t.succ
    have h' := hPath t.castSucc
    change (D.lower.height t.succ : ℝ) ≤ a + v * (↑(t.val + 1) : ℝ) at h
    change a + v * t.val + gap < (column o (x (Fin.last m, t.castSucc)) : ℝ) at h'
    push_cast at h
    have hlt : D.lower.height t.succ < column o (x (Fin.last m, t.castSucc)) := by
      exact_mod_cast (show (D.lower.height t.succ : ℝ) < (column o (x (Fin.last m, t.castSucc)) : ℝ) by
        linarith only [h, h', hv])
    change factorWeight W o D (.lowerContact t) x = 1
    cases hAt : D.lower.contactActive t
    · simp only [factorWeight, Wall.lowerContactAt, hAt, Bool.false_eq_true, if_false]
      rfl
    · simp only [factorWeight, Wall.lowerContactAt, hAt, if_true]
      exact if_pos hlt

/-- Restriction to a lower wall amplifies the free bridge probability by
at most the reciprocal of any known free clearance probability. -/
theorem eventProbability_wall_le_free_div {m n B : ℕ} (W : Weights) (hW : W.admissible)
    (o : ℤ) (D : Data m n B) (hFree : 0 < partition W o D.free)
    (G E : Array m n B → Prop) [DecidablePred G] [DecidablePred E]
    {κ : ℝ} (hκ : 0 < κ)
    (hG : κ ≤ eventProbability W o D.free G)
    (hClear : ∀ x, G x → weight W o D x = weight W o D.free x) :
    eventProbability W o D E ≤ eventProbability W o D.free E / κ := by
  have hDen : κ * partition W o D.free ≤ partition W o D := by
    calc
      _ ≤ ∑ x ∈ Finset.univ.filter G, weight W o D.free x := (le_div_iff₀ hFree).mp hG
      _ = ∑ x ∈ Finset.univ.filter G, weight W o D x :=
        Finset.sum_congr rfl (fun x hx => (hClear x (Finset.mem_filter.mp hx).2).symm)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x _ _ => weight_nonneg W o D x)
  have hPart : 0 < partition W o D := (mul_pos hκ hFree).trans_le hDen
  have hNumer := Finset.sum_le_sum (s := Finset.univ.filter E)
    (fun x _ => weight_le_free W hW o D x)
  have hNum₀ : 0 ≤ ∑ x ∈ Finset.univ.filter E, weight W o D.free x :=
    Finset.sum_nonneg fun x _ => weight_nonneg W o D.free x
  unfold eventProbability
  calc
    _ ≤ (∑ x ∈ Finset.univ.filter E, weight W o D.free x) / partition W o D :=
      div_le_div_of_nonneg_right hNumer hPart.le
    _ ≤ (∑ x ∈ Finset.univ.filter E, weight W o D.free x) / (κ * partition W o D.free) :=
      div_le_div_of_nonneg_left hNum₀ (mul_pos hκ hFree) hDen
    _ = _ := by rw [div_div, mul_comm (partition W o D.free)]

end

end SixVertexJams.RowBridge

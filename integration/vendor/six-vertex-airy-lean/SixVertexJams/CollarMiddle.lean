import SixVertexJams.RowBridgeCollars
import SixVertexJams.ResamplingWeights

namespace SixVertexJams.RowBridge.CollarCut

open Set
open scoped BigOperators

noncomputable section

def middleLength {n : ℕ} (J : CollarCut n) : ℕ := J.right.val - J.left.val

def middleRow {n : ℕ} (J : CollarCut n) (t : Fin (J.middleLength + 1)) : Fin (n + 1) :=
  ⟨J.left.val + t.val, by
    have ht := t.isLt
    have hr := J.right.isLt
    have hj : J.left.val ≤ J.right.val := J.ordered
    unfold middleLength at ht
    omega⟩

def middleStep {n : ℕ} (J : CollarCut n) (t : Fin J.middleLength) : Fin n :=
  ⟨J.left.val + t.val, by
    have ht := t.isLt
    have hr := J.right.isLt
    unfold middleLength at ht
    omega⟩

@[simp] theorem middleRow_castSucc {n : ℕ} (J : CollarCut n) (t : Fin J.middleLength) :
    J.middleRow t.castSucc = (J.middleStep t).castSucc := rfl

@[simp] theorem middleRow_succ {n : ℕ} (J : CollarCut n) (t : Fin J.middleLength) :
    J.middleRow t.succ = (J.middleStep t).succ := by
  apply Fin.ext
  simp only [middleRow, middleStep, Fin.val_succ, Nat.add_assoc]

@[simp] theorem middleRow_zero {n : ℕ} (J : CollarCut n) : J.middleRow 0 = J.left :=
  Fin.ext (by simp [middleRow])

@[simp] theorem middleRow_last {n : ℕ} (J : CollarCut n) :
    J.middleRow (Fin.last J.middleLength) = J.right :=
  Fin.ext (Nat.add_sub_of_le J.ordered)

/-- The free conditional middle uses the inner endpoint values of the actual collars. -/
def middleData {m n B : ℕ} (J : CollarCut n) (x : Array m n B) : Data m J.middleLength B where
  start := fun j => x (j, J.left)
  finish := fun j => x (j, J.right)
  lower := Wall.absent _
  upper := Wall.absent _

def extractMiddle {m n B : ℕ} (J : CollarCut n) (x : Array m n B) : Array m J.middleLength B :=
  fun p => x (p.1, J.middleRow p.2)

def closedMiddle {n : ℕ} (J : CollarCut n) (t : Fin (n + 1)) : Prop :=
  J.left ≤ t ∧ t ≤ J.right

instance {n : ℕ} (J : CollarCut n) : DecidablePred J.closedMiddle :=
  fun t => inferInstanceAs (Decidable (J.left ≤ t ∧ t ≤ J.right))

def unshiftMiddleRow {n : ℕ} (J : CollarCut n) (t : Fin (n + 1)) (h : J.closedMiddle t) :
    Fin (J.middleLength + 1) :=
  ⟨t.val - J.left.val, by
    unfold middleLength
    have hf : t.val ≤ J.right.val := h.2
    omega⟩

@[simp] theorem middleRow_unshift {n : ℕ} (J : CollarCut n) (t : Fin (n + 1)) (h : J.closedMiddle t) :
    J.middleRow (J.unshiftMiddleRow t h) = t :=
  Fin.ext (Nat.add_sub_of_le h.1)

theorem closedMiddle_middleRow {n : ℕ} (J : CollarCut n) (t : Fin (J.middleLength + 1)) :
    J.closedMiddle (J.middleRow t) := by
  have ht := t.isLt
  have hj : J.left.val ≤ J.right.val := J.ordered
  unfold middleLength at ht
  change J.left.val ≤ J.left.val + t.val ∧ J.left.val + t.val ≤ J.right.val
  omega

@[simp] theorem unshift_middleRow {n : ℕ} (J : CollarCut n) (t : Fin (J.middleLength + 1)) :
    J.unshiftMiddleRow (J.middleRow t) (J.closedMiddle_middleRow t) = t := by
  apply Fin.ext
  exact Nat.add_sub_cancel_left _ _

/-- Replace the segment inside closed inner endpoints. Admissibility will fix
both endpoint coordinates to the observed ones. -/
def spliceMiddle {m n B : ℕ} (J : CollarCut n) (x : Array m n B) (y : Array m J.middleLength B) : Array m n B :=
  fun p => if h : J.closedMiddle p.2 then y (p.1, J.unshiftMiddleRow p.2 h) else x p

@[simp] theorem spliceMiddle_middleRow {m n B : ℕ} (J : CollarCut n) (x : Array m n B)
    (y : Array m J.middleLength B) (j : Fin (m + 1)) (t : Fin (J.middleLength + 1)) :
    J.spliceMiddle x y (j, J.middleRow t) = y (j, t) := by
  simp only [spliceMiddle, dif_pos (J.closedMiddle_middleRow t), unshift_middleRow]

private theorem spliceMiddle_eq_of_not_middleOrder {m n B : ℕ} (J : CollarCut n)
    (x : Array m n B) {y : Array m J.middleLength B} (hy : Allowed 0 (J.middleData x) y)
    (j : Fin (m + 1)) (t : Fin (n + 1)) (ht : ¬ J.middleOrder t) :
    J.spliceMiddle x y (j, t) = x (j, t) := by
  by_cases hc : J.closedMiddle t
  · rcases eq_or_lt_of_le hc.1 with hL | hL
    · subst t
      simpa only [← J.middleRow_zero, spliceMiddle_middleRow] using hy (.start j)
    · have hR : t = J.right := le_antisymm hc.2 (le_of_not_gt (fun h => ht ⟨hL, h⟩))
      subst t
      have hh := hy (.finish j)
      change y (j, Fin.last J.middleLength) = x (j, J.right) at hh
      conv_lhs => rw [← J.middleRow_last, spliceMiddle_middleRow]
      exact hh
  · exact dif_neg hc

theorem observe_spliceMiddle {m n B : ℕ} (J : CollarCut n) (x : Array m n B)
    {y : Array m J.middleLength B} (hy : Allowed 0 (J.middleData x) y) :
    J.observe (J.spliceMiddle x y) = J.observe x := by
  funext j t
  exact J.spliceMiddle_eq_of_not_middleOrder x hy j t t.property

theorem extractMiddle_spliceMiddle {m n B : ℕ} (J : CollarCut n) (x : Array m n B) (y : Array m J.middleLength B) :
    J.extractMiddle (J.spliceMiddle x y) = y := by
  funext p
  exact J.spliceMiddle_middleRow x y p.1 p.2

private theorem spliceMiddle_extractMiddle {m n B : ℕ} (J : CollarCut n) {x z : Array m n B}
    (h : J.observe z = J.observe x) : J.spliceMiddle x (J.extractMiddle z) = z := by
  funext p
  unfold spliceMiddle
  split_ifs with hp
  · simp only [extractMiddle, middleRow_unshift]
  · have hOut : ¬ J.middleOrder p.2 := fun hMid => hp ⟨hMid.1.le, hMid.2.le⟩
    exact (congrFun (congrFun h p.1) ⟨p.2, hOut⟩).symm

theorem extractMiddle_allowed {m n B : ℕ} (J : CollarCut n) {D : Data m n B}
    {x z : Array m n B} (hz : Allowed 0 D.free z) (hObs : J.observe z = J.observe x) :
    Allowed 0 (J.middleData x) (J.extractMiddle z) := by
  intro k
  cases k with
  | start j =>
    change z (j, J.middleRow 0) = x (j, J.left)
    rw [middleRow_zero]
    exact congrFun (congrFun hObs j) ⟨J.left, fun h => (lt_irrefl _) h.1⟩
  | finish j =>
    change z (j, J.middleRow (Fin.last J.middleLength)) = x (j, J.right)
    rw [middleRow_last]
    exact congrFun (congrFun hObs j) ⟨J.right, fun h => (lt_irrefl _) h.2⟩
  | step j t => simpa only [factorAllows, extractMiddle, middleRow_castSucc, middleRow_succ] using hz (.step j (J.middleStep t))
  | order j t => exact hz (.order j (J.middleRow t))
  | contact j t => simpa only [factorAllows, extractMiddle, middleRow_castSucc, middleRow_succ] using hz (.contact j (J.middleStep t))
  | lowerOrder t | lowerContact t | upperOrder t | upperContact t => intro y hy; cases hy

private theorem has_middleStep_iff {n : ℕ} (J : CollarCut n) (t : Fin n) :
    (∃ s, J.middleStep s = t) ↔ J.middleContact t := by
  constructor
  · rintro ⟨s, rfl⟩
    have hs := s.isLt
    have hJ : J.left.val ≤ J.right.val := J.ordered
    change J.left.val < J.left.val + s.val + 1 ∧ J.left.val + s.val + 1 ≤ J.right.val
    unfold middleLength at hs
    omega
  · intro h
    have hl : J.left.val ≤ t.val := by have hh : J.left.val < t.val + 1 := h.1; omega
    have hr : t.val < J.right.val := h.2
    let s : Fin J.middleLength := ⟨t.val - J.left.val, by unfold middleLength; omega⟩
    exact ⟨s, Fin.ext (Nat.add_sub_of_le hl)⟩

private theorem not_middleOrder_succ_of_not_middleContact {n : ℕ} (J : CollarCut n)
    (t : Fin n) (ht : ¬ J.middleContact t) : ¬ J.middleOrder t.succ :=
  fun h => ht ⟨h.1, h.2.le⟩

theorem spliceMiddle_allowed {m n B : ℕ} (J : CollarCut n) {D : Data m n B}
    {x : Array m n B} (hx : Allowed 0 D.free x) {y : Array m J.middleLength B}
    (hy : Allowed 0 (J.middleData x) y) : Allowed 0 D.free (J.spliceMiddle x y) := by
  have hOutside (j : Fin (m + 1)) (t : Fin (n + 1)) (h : ¬ J.middleOrder t) :
      J.spliceMiddle x y (j, t) = x (j, t) := J.spliceMiddle_eq_of_not_middleOrder x hy j t h
  intro k
  cases k with
  | start j =>
    change J.spliceMiddle x y (j, 0) = D.start j
    rw [hOutside j 0 (fun h => Nat.not_lt_zero _ h.1)]
    exact hx (.start j)
  | finish j =>
    change J.spliceMiddle x y (j, Fin.last n) = D.finish j
    rw [hOutside j (Fin.last n) (fun h => (not_lt_of_ge (Fin.le_last J.right)) h.2)]
    exact hx (.finish j)
  | order j t =>
    change J.spliceMiddle x y (j.succ, t) < J.spliceMiddle x y (j.castSucc, t)
    by_cases h : J.middleOrder t
    · have hC : J.closedMiddle t := ⟨h.1.le, h.2.le⟩
      rw [← J.middleRow_unshift t hC, J.spliceMiddle_middleRow, J.spliceMiddle_middleRow]
      exact hy (.order j _)
    · rw [hOutside _ _ h, hOutside _ _ h]
      exact hx (.order j t)
  | step j t =>
    change J.spliceMiddle x y (j, t.castSucc) ≤ J.spliceMiddle x y (j, t.succ)
    by_cases h : J.middleContact t
    · obtain ⟨s, hs⟩ := (J.has_middleStep_iff t).mpr h
      rw [← hs, ← J.middleRow_castSucc, ← J.middleRow_succ, J.spliceMiddle_middleRow, J.spliceMiddle_middleRow]
      exact hy (.step j s)
    · rw [hOutside _ _ (J.collarContact_on_collar t h), hOutside _ _ (J.not_middleOrder_succ_of_not_middleContact t h)]
      exact hx (.step j t)
  | contact j t =>
    change J.spliceMiddle x y (j.succ, t.succ) ≤ J.spliceMiddle x y (j.castSucc, t.castSucc)
    by_cases h : J.middleContact t
    · obtain ⟨s, hs⟩ := (J.has_middleStep_iff t).mpr h
      rw [← hs, ← J.middleRow_castSucc, ← J.middleRow_succ, J.spliceMiddle_middleRow, J.spliceMiddle_middleRow]
      exact hy (.contact j s)
    · rw [hOutside _ _ (J.not_middleOrder_succ_of_not_middleContact t h), hOutside _ _ (J.collarContact_on_collar t h)]
      exact hx (.contact j t)
  | lowerOrder t | lowerContact t | upperOrder t | upperContact t => intro y hy; cases hy

private theorem weight_free_eq_step_contact {m n B : ℕ} (W : Weights) {D : Data m n B} {x : Array m n B}
    (hL : D.lower = Wall.absent n) (hU : D.upper = Wall.absent n) (hx : Allowed 0 D x) :
    weight W 0 D x =
      (∏ p : Fin (m + 1) × Fin n, factorWeight W 0 D (.step p.1 p.2) x) *
      (∏ p : Fin m × Fin n, factorWeight W 0 D (.contact p.1 p.2) x) := by
  rw [weight_eq_products W D hx]
  have hLC (t : Fin n) : factorWeight W 0 D (.lowerContact t) x = 1 := by
    simp only [factorWeight, hL]
    rfl
  have hUC (t : Fin n) : factorWeight W 0 D (.upperContact t) x = 1 := by
    simp only [factorWeight, hU]
    rfl
  simp only [hLC, hUC, Finset.prod_const_one, mul_one]

private def middleStepEmbedding {n : ℕ} (J : CollarCut n) (r : ℕ) :
    (Fin r × Fin J.middleLength) ↪ (Fin r × Fin n) :=
  ⟨fun p => (p.1, J.middleStep p.2), fun p q h => by
    refine Prod.ext (congrArg (fun z : Fin r × Fin n => z.1) h) (Fin.ext ?_)
    exact Nat.add_left_cancel (congrArg (fun z : Fin r × Fin n => z.2.val) h)⟩

private theorem prod_split_middle {n : ℕ} (J : CollarCut n) {r : ℕ} (f : Fin r × Fin n → ℝ) :
    (by classical exact ∏ p : Fin r × Fin n, f p) =
      (∏ p : Fin r × Fin J.middleLength, f (p.1, J.middleStep p.2)) *
      (by classical exact ∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin n => ¬ J.middleContact p.2), f p) := by
  classical
  let P (p : Fin r × Fin n) := J.middleContact p.2
  have hMaps : Finset.univ.filter P = Finset.univ.map (J.middleStepEmbedding r) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hp
      obtain ⟨t, ht⟩ := (J.has_middleStep_iff p.2).mpr hp
      exact ⟨(p.1, t), Prod.ext rfl ht⟩
    · rintro ⟨q, hq⟩
      exact (J.has_middleStep_iff p.2).mp ⟨q.2, congrArg Prod.snd hq⟩
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ P f, hMaps, Finset.prod_map]
  rfl

private def exteriorFreeWeight {m n B : ℕ} (J : CollarCut n) (W : Weights) (D : Data m n B)
    (x : Array m n B) : ℝ := by
  classical
  exact (∏ p ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin n => ¬ J.middleContact p.2),
    factorWeight W 0 D.free (.step p.1 p.2) x) *
    (∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin n => ¬ J.middleContact p.2),
    factorWeight W 0 D.free (.contact p.1 p.2) x)

private theorem exteriorFreeWeight_pos {m n B : ℕ} (J : CollarCut n) (W : Weights) (D : Data m n B)
    {x : Array m n B} (hx : Allowed 0 D.free x) : 0 < J.exteriorFreeWeight W D x := by
  apply mul_pos
  · exact Finset.prod_pos fun p _ => (factorWeight_pos_iff _ _ _ _ _).mpr (hx (.step p.1 p.2))
  · exact Finset.prod_pos fun p _ => (factorWeight_pos_iff _ _ _ _ _).mpr (hx (.contact p.1 p.2))

private theorem weight_free_eq_middle_mul_exterior {m n B : ℕ} (J : CollarCut n)
    (W : Weights) (D : Data m n B) {x z : Array m n B} (hz : Allowed 0 D.free z) (hObs : J.observe z = J.observe x) :
    weight W 0 D.free z =
      J.exteriorFreeWeight W D x * weight W 0 (J.middleData x) (J.extractMiddle z) := by
  classical
  have h := J.extractMiddle_allowed hz hObs
  rw [weight_free_eq_step_contact W rfl rfl hz, weight_free_eq_step_contact W rfl rfl h,
    J.prod_split_middle (fun p : Fin (m + 1) × Fin n => factorWeight W 0 D.free (.step p.1 p.2) z),
    J.prod_split_middle (fun p : Fin m × Fin n => factorWeight W 0 D.free (.contact p.1 p.2) z)]
  have hOutside (j : Fin (m + 1)) (t : Fin (n + 1)) (ht : ¬ J.middleOrder t) : z (j, t) = x (j, t) :=
    congrFun (congrFun hObs j) ⟨t, ht⟩
  have hL (p : Fin (m + 1) × Fin J.middleLength) :
      factorWeight W 0 D.free (.step p.1 (J.middleStep p.2)) z =
      factorWeight W 0 (J.middleData x) (.step p.1 p.2) (J.extractMiddle z) := by
    simp only [factorWeight, extractMiddle, middleRow_castSucc, middleRow_succ]
  have hR (p : Fin m × Fin J.middleLength) :
      factorWeight W 0 D.free (.contact p.1 (J.middleStep p.2)) z =
      factorWeight W 0 (J.middleData x) (.contact p.1 p.2) (J.extractMiddle z) := by
    simp only [factorWeight, extractMiddle, middleRow_castSucc, middleRow_succ]
  have hOutL (p : Fin (m + 1) × Fin n) (hp : ¬ J.middleContact p.2) :
      factorWeight W 0 D.free (.step p.1 p.2) z = factorWeight W 0 D.free (.step p.1 p.2) x := by
    simp only [factorWeight, hOutside _ _ (J.collarContact_on_collar p.2 hp),
      hOutside _ _ (J.not_middleOrder_succ_of_not_middleContact p.2 hp)]
  have hOutR (p : Fin m × Fin n) (hp : ¬ J.middleContact p.2) :
      factorWeight W 0 D.free (.contact p.1 p.2) z = factorWeight W 0 D.free (.contact p.1 p.2) x := by
    simp only [factorWeight, hOutside _ _ (J.collarContact_on_collar p.2 hp),
      hOutside _ _ (J.not_middleOrder_succ_of_not_middleContact p.2 hp)]
  simp_rw [hL, hR]
  unfold exteriorFreeWeight
  rw [Finset.prod_congr rfl (fun p hp => hOutL p (Finset.mem_filter.mp hp).2),
    Finset.prod_congr rfl (fun p hp => hOutR p (Finset.mem_filter.mp hp).2)]
  ring

set_option maxHeartbeats 1200000 in
/-- The conditional free draw given the collars is exactly a free bridge
between their inner endpoints. -/
theorem conditional_free_eq_middle_eventProbability {m n B : ℕ} (J : CollarCut n)
    (W : Weights) (D : Data m n B) (x : Array m n B) (hx : Allowed 0 D.free x)
    (E : Array m J.middleLength B → Prop) [DecidablePred E] :
    @Gibbs.probabilityOn _ (@Gibbs.fiber _ _ _ (Classical.decEq _) J.observe (J.observe x))
      (weight W 0 D.free) (fun z => E (J.extractMiddle z)) _ =
      eventProbability W 0 (J.middleData x) E := by
  classical
  let outer := @Gibbs.fiber _ _ _ (Classical.decEq _) J.observe (J.observe x)
  letI : DecidablePred (Allowed 0 D.free) := Classical.decPred _
  let valid := outer.filter (Allowed 0 D.free)
  let mid := Gibbs.compatibleArrays 0 (J.middleData x)
  have hOut (z : ↥valid) : J.observe z.val = J.observe x :=
    (@Gibbs.mem_fiber _ _ _ (Classical.decEq _) J.observe _ _).mp (Finset.mem_filter.mp z.property).1
  have hAllow (z : ↥valid) : Allowed 0 D.free z.val := (Finset.mem_filter.mp z.property).2
  have hMid (y : ↥mid) : Allowed 0 (J.middleData x) y.val := ((Gibbs.mem_compatibleArrays 0 (J.middleData x) y.val).mp y.property)
  let e : ↥valid ≃ ↥mid :=
    { toFun := fun z => ⟨J.extractMiddle z.val, (Gibbs.mem_compatibleArrays 0 (J.middleData x) _).mpr (J.extractMiddle_allowed (hAllow z) (hOut z))⟩
      invFun := fun y => ⟨J.spliceMiddle x y.val, Finset.mem_filter.mpr
        ⟨(@Gibbs.mem_fiber _ _ _ (Classical.decEq _) J.observe _ _).mpr (J.observe_spliceMiddle x (hMid y)),
          J.spliceMiddle_allowed hx (hMid y)⟩⟩
      left_inv := fun z => Subtype.ext (J.spliceMiddle_extractMiddle (hOut z))
      right_inv := fun y => Subtype.ext (J.extractMiddle_spliceMiddle x y.val) }
  have hZero (z : Array m n B) (hz : z ∈ outer) (hNot : z ∉ valid) : weight W 0 D.free z = 0 := by
    apply le_antisymm _ (weight_nonneg W 0 D.free z)
    apply le_of_not_gt
    intro hW
    exact hNot (Finset.mem_filter.mpr ⟨hz, (weight_pos_iff _ _ _ _).mp hW⟩)
  rw [← Gibbs.probabilityOn_eq_of_support (Finset.filter_subset _ _) _ hZero]
  rw [← Gibbs.probabilityOn_compatibleArrays]
  exact Gibbs.probabilityOn_eq_of_factorization e _ _ (J.exteriorFreeWeight_pos W D hx)
    (fun z => J.weight_free_eq_middle_mul_exterior W D (hAllow z) (hOut z))
    _ _ (fun _ => Iff.rfl)

end

end SixVertexJams.RowBridge.CollarCut

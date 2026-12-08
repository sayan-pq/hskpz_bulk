import SixVertexJams.ScalarBridge
import SixVertexJams.Coupling
import SixVertexJams.SparseWall

/-!
# Scalar row bridges with walls
-/

open Set
open scoped BigOperators

namespace SixVertexJams.RowBridge

open Probe

noncomputable section

def Data.withoutWalls {n B : ℕ} (D : Data 0 n B) : Data 0 n B :=
  ⟨D.start, D.finish, Wall.absent n, Wall.absent n⟩

def ScalarEndpointSupport {n B : ℕ} (D : Data 0 n B) (x : Array 0 n B) : Prop :=
  x (0, 0) = D.start 0 ∧ x (0, Fin.last n) = D.finish 0 ∧ Monotone (fun t => x (0, t))

instance scalarEndpointSupportFintype {n B : ℕ} (D : Data 0 n B) :
    Fintype {x : Array 0 n B // ScalarEndpointSupport D x} := by
  classical
  infer_instance

private theorem scalar_rank_zero (j : Fin (0 + 1)) : j = 0 := by
  apply Fin.ext
  have h := j.isLt
  omega

theorem scalarEndpointSupport_of_allowed {n B : ℕ} (origin : ℤ) (D : Data 0 n B)
    {x : Array 0 n B} (hx : Allowed origin D x) : ScalarEndpointSupport D x :=
  ⟨hx (.start 0), hx (.finish 0), Fin.monotone_iff_le_succ.mpr (fun t => hx (.step 0 t))⟩

theorem allowed_withoutWalls_iff {n B : ℕ} (origin : ℤ) (D : Data 0 n B) (x : Array 0 n B) :
    Allowed origin D.withoutWalls x ↔ ScalarEndpointSupport D x := by
  constructor
  · exact scalarEndpointSupport_of_allowed origin D.withoutWalls
  · rintro ⟨h0, hn, hm⟩ k
    cases k with
    | start j => simpa only [scalar_rank_zero j] using! h0
    | finish j => simpa only [scalar_rank_zero j] using! hn
    | step j t =>
      have hj : j = 0 := scalar_rank_zero j
      subst j
      exact hm (Fin.castSucc_le_succ t)
    | order j _ | contact j _ => exact Fin.elim0 j
    | lowerOrder t | upperOrder t | lowerContact t | upperContact t =>
      intro y hy
      have h : (none : Option ℤ) = some y := hy
      cases h

private theorem partialDisplacement_zero {n : ℕ} (x : Fin n → ℕ) : partialDisplacement x 0 = 0 := by
  simp [partialDisplacement]

theorem partialDisplacement_succ {n : ℕ} (x : Fin n → ℕ) {t : ℕ} (ht : t < n) :
    partialDisplacement x (t + 1) = partialDisplacement x t + x ⟨t, ht⟩ := by
  unfold partialDisplacement
  rw [Finset.sum_range_succ, dif_pos ht]

private theorem partialDisplacement_monotone {n : ℕ} (x : Fin n → ℕ) : Monotone (partialDisplacement x) := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
  exact fun _ _ _ => Nat.zero_le _

private theorem partialDisplacement_end {n : ℕ} (x : Fin n → ℕ) :
    partialDisplacement x n = ∑ i, x i := by
  unfold partialDisplacement
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [dif_pos (Fin.isLt _)]

private theorem sum_steps_eq_sub {n : ℕ} (a : Fin (n + 1) → ℕ) (ha : Monotone a) :
    (∑ j : Fin n, (a j.succ - a j.castSucc)) = a (Fin.last n) - a 0 := by
  apply eq_tsub_of_add_eq
  have h : ∑ j : Fin n, (a j.succ - a j.castSucc : ℕ) + a 0 = a (Fin.last n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      let b := fun j : Fin (n + 1) => a j.castSucc
      have hb : Monotone b := fun _ _ h => ha h
      have hOld := ih b hb
      rw [Fin.sum_univ_castSucc]
      have hEnd := ha (Fin.castSucc_le_succ (Fin.last n))
      change a (Fin.last n).castSucc ≤ a (Fin.last (n + 1)) at hEnd
      have hRewrite : (∑ j : Fin n, (a j.castSucc.succ - a j.castSucc.castSucc)) =
          ∑ j : Fin n, (b j.succ - b j.castSucc) := by
        apply Finset.sum_congr rfl
        intro j _
        rfl
      rw [hRewrite]
      change _ + (a (Fin.last (n + 1)) - a (Fin.last n).castSucc) + a 0 = _
      change _ + a 0 = a (Fin.last n).castSucc at hOld
      omega
  exact h

/-- The increment vector and the monotone scalar path with its endpoints
determine each other. This converts free row bridges to conditional probe walks. -/
def scalarPathEquiv {n B : ℕ} (D : Data 0 n B) (hend : D.start 0 ≤ D.finish 0) :
    StepVector n ((D.finish 0).val - (D.start 0).val) ≃
      {x : Array 0 n B // ScalarEndpointSupport D x} := by
  let start := (D.start 0).val
  let finish := (D.finish 0).val
  have hsf : start ≤ finish := hend
  let fromSteps (x : StepVector n (finish - start)) (t : Fin (n + 1)) : Fin B :=
    ⟨start + partialDisplacement x.val t.val, by
      have h := (partialDisplacement_monotone x.val (Nat.le_of_lt_succ t.isLt)).trans_eq
        ((partialDisplacement_end x.val).trans x.prop)
      exact lt_of_le_of_lt (by omega : start + partialDisplacement x.val t.val ≤ finish) (D.finish 0).isLt⟩
  have hAtZero (x : StepVector n (finish - start)) : fromSteps x 0 = D.start 0 := by
    apply Fin.ext
    simp [fromSteps, start, partialDisplacement_zero]
  have hAtLast (x : StepVector n (finish - start)) : fromSteps x (Fin.last n) = D.finish 0 := by
    apply Fin.ext
    change start + partialDisplacement x.val n = finish
    rw [partialDisplacement_end, x.prop]
    omega
  have hMono (x : StepVector n (finish - start)) : Monotone (fromSteps x) :=
    fun t u htu => Nat.add_le_add_left (partialDisplacement_monotone x.val htu) start
  let toSteps (x : {x : Array 0 n B // ScalarEndpointSupport D x}) (t : Fin n) : ℕ :=
    (x.val (0, t.succ)).val - (x.val (0, t.castSucc)).val
  let e (x : {x : Array 0 n B // ScalarEndpointSupport D x}) : StepVector n (finish - start) :=
    ⟨toSteps x, by
      have h := sum_steps_eq_sub (fun t => (x.val (0, t)).val) (fun i j h => x.prop.2.2 h)
      change (∑ t, toSteps x t) = (x.val (0, Fin.last n)).val - (x.val (0, 0)).val at h
      rw [x.prop.1, x.prop.2.1] at h
      exact h⟩
  refine ⟨fun x => ⟨fun p => fromSteps x p.2, ⟨hAtZero x, hAtLast x, hMono x⟩⟩, e, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    funext t
    change start + partialDisplacement x.val (t.val + 1) - (start + partialDisplacement x.val t.val) = x.val t
    rw [partialDisplacement_succ x.val t.isLt]
    change start + (partialDisplacement x.val t.val + x.val t) - (start + partialDisplacement x.val t.val) = x.val t
    omega
  · intro x
    apply Subtype.ext
    funext p
    have hStep : ∀ t : Fin (n + 1), fromSteps (e x) t = x.val (0, t) := by
      intro t
      induction t using Fin.induction with
      | zero => exact (hAtZero _).trans x.prop.1.symm
      | succ t ih =>
        apply Fin.ext
        change start + partialDisplacement (toSteps x) (t.val + 1) = (x.val (0, t.succ)).val
        rw [partialDisplacement_succ _ t.isLt, ← Nat.add_assoc]
        have hp : start + partialDisplacement (toSteps x) t.val = (x.val (0, t.castSucc)).val := congrArg Fin.val ih
        rw [hp]
        have hle : (x.val (0, t.castSucc)).val ≤ (x.val (0, t.succ)).val := x.prop.2.2 (Fin.castSucc_le_succ t)
        exact Nat.add_sub_of_le hle
    rcases p with ⟨j, t⟩
    have hj := scalar_rank_zero j
    subst j
    exact hStep t

/-- Actual column coordinates of the scalar rank. -/
def scalarColumns {n B : ℕ} (origin : ℤ) (x : Array 0 n B) : Fin (n + 1) → ℤ :=
  fun t => column origin (x (0, t))

def scalarEventProbability {n B : ℕ} (W : Weights) (origin : ℤ) (D : Data 0 n B)
    (E : Set (Fin (n + 1) → ℤ)) : ℝ := by
  classical
  exact eventProbability W origin D (fun x => scalarColumns origin x ∈ E)

private def expandColumn {B B' : ℕ} (shift : ℕ) (hWidth : shift + B ≤ B') : Fin B ↪ Fin B' :=
  ⟨fun x => ⟨shift + x.val, by have hx := x.isLt; omega⟩,
    fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

private theorem column_expandColumn {B B' : ℕ} (origin : ℤ) (shift : ℕ) (hWidth : shift + B ≤ B')
    (x : Fin B) : column (origin - shift) (expandColumn shift hWidth x) = column origin x := by
  change origin - (shift : ℤ) + ((shift + x.val : ℕ) : ℤ) = origin + x.val
  rw [Nat.cast_add]
  ring

private def expandArray {n B B' : ℕ} (shift : ℕ) (hWidth : shift + B ≤ B') :
    Array 0 n B ↪ Array 0 n B' :=
  ⟨fun x p => expandColumn shift hWidth (x p), fun _ _ h => funext fun p =>
    (expandColumn shift hWidth).injective (congrFun h p)⟩

def Data.expand {n B B' : ℕ} (D : Data 0 n B) (shift : ℕ) (hWidth : shift + B ≤ B') : Data 0 n B' :=
  ⟨expandColumn shift hWidth ∘ D.start, expandColumn shift hWidth ∘ D.finish, D.lower, D.upper⟩

private theorem scalarColumns_expandArray {n B B' : ℕ} (origin : ℤ) (shift : ℕ)
    (hWidth : shift + B ≤ B') (x : Array 0 n B) :
    scalarColumns (origin - shift) (expandArray shift hWidth x) = scalarColumns origin x :=
  funext fun t => column_expandColumn origin shift hWidth (x (0, t))

private theorem weight_expandArray {n B B' : ℕ} (W : Weights) (origin : ℤ) (D : Data 0 n B)
    (shift : ℕ) (hWidth : shift + B ≤ B') (x : Array 0 n B) :
    weight W (origin - shift) (D.expand shift hWidth) (expandArray shift hWidth x) = weight W origin D x := by
  unfold weight
  apply Finset.prod_congr rfl
  intro k _
  have hExpand (p : Fin (0 + 1) × Fin (n + 1)) :
      expandArray shift hWidth x p = expandColumn shift hWidth (x p) := rfl
  have hColumn (p : Fin (0 + 1) × Fin (n + 1)) :
      column (origin - shift) (expandArray shift hWidth x p) = column origin (x p) := by
    rw [hExpand, column_expandColumn]
  cases k with
  | start j | finish j =>
    simp [factorWeight, Data.expand, hExpand, (expandColumn shift hWidth).injective.eq_iff]
  | step j t => simp [factorWeight, hColumn]
  | order j _ | contact j _ => exact Fin.elim0 j
  | lowerOrder t | upperOrder t | lowerContact t | upperContact t =>
    simp [factorWeight, Data.expand, hColumn]

private theorem in_expandArray_of_weight_pos {n B B' : ℕ} (W : Weights) (origin : ℤ) (D : Data 0 n B)
    (shift : ℕ) (hWidth : shift + B ≤ B') (x : Array 0 n B')
    (h : 0 < weight W (origin - shift) (D.expand shift hWidth) x) : ∃ y, expandArray shift hWidth y = x := by
  have hS := scalarEndpointSupport_of_allowed (origin - shift) (D.expand shift hWidth)
    ((weight_pos_iff _ _ _ _).mp h)
  have hBounds (p : Fin (0 + 1) × Fin (n + 1)) : shift ≤ (x p).val ∧ (x p).val < shift + B := by
    rcases p with ⟨j, t⟩
    have hj := scalar_rank_zero j
    subst j
    have hLeft : (D.expand shift hWidth).start 0 ≤ x (0, t) := hS.1 ▸ (hS.2.2 (Fin.zero_le t))
    have hRight : x (0, t) ≤ (D.expand shift hWidth).finish 0 := hS.2.1 ▸ (hS.2.2 (Fin.le_last t))
    change shift + (D.start 0).val ≤ (x (0, t)).val at hLeft
    change (x (0, t)).val ≤ shift + (D.finish 0).val at hRight
    have h := (D.finish 0).isLt
    exact ⟨by omega, by omega⟩
  let y : Array 0 n B := fun p => ⟨(x p).val - shift, by obtain ⟨_, _⟩ := hBounds p; omega⟩
  refine ⟨y, funext fun p => Fin.ext ?_⟩
  change shift + ((x p).val - shift) = (x p).val
  have h := (hBounds p).1
  omega

private theorem sum_expandArray {n B B' : ℕ} (shift : ℕ) (hWidth : shift + B ≤ B')
    (f : Array 0 n B' → ℝ) (h : ∀ x, (¬ ∃ y, expandArray shift hWidth y = x) → f x = 0) :
    ∑ x, f x = ∑ y, f (expandArray shift hWidth y) := by
  rw [← Finset.sum_map (f := f)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  exact h x (fun ⟨y, hy⟩ => hx (Finset.mem_map.mpr ⟨y, Finset.mem_univ _, hy⟩))

theorem partition_expand {n B B' : ℕ} (W : Weights) (origin : ℤ) (D : Data 0 n B)
    (shift : ℕ) (hWidth : shift + B ≤ B') :
    partition W (origin - shift) (D.expand shift hWidth) = partition W origin D := by
  unfold partition
  rw [sum_expandArray shift hWidth _ (fun x hx => le_antisymm
    (le_of_not_gt (fun h => hx (in_expandArray_of_weight_pos W origin D shift hWidth x h)))
    (weight_nonneg _ _ _ _))]
  exact Finset.sum_congr rfl fun x _ => weight_expandArray W origin D shift hWidth x

theorem scalarEventProbability_expand {n B B' : ℕ} (W : Weights) (origin : ℤ) (D : Data 0 n B)
    (shift : ℕ) (hWidth : shift + B ≤ B') (E : Set (Fin (n + 1) → ℤ)) :
    scalarEventProbability W (origin - shift) (D.expand shift hWidth) E = scalarEventProbability W origin D E := by
  classical
  simp only [scalarEventProbability, eventProbability, partition_expand, Finset.sum_filter]
  congr 1
  rw [sum_expandArray shift hWidth]
  · apply Finset.sum_congr rfl
    intro x _
    rw [scalarColumns_expandArray, weight_expandArray]
  · intro x hx
    have hz : weight W (origin - shift) (D.expand shift hWidth) x = 0 :=
      le_antisymm (le_of_not_gt (fun h => hx (in_expandArray_of_weight_pos W origin D shift hWidth x h)))
        (weight_nonneg _ _ _ _)
    simp [hz]

private theorem sum_scalarSupport {n B : ℕ} (D : Data 0 n B) (f : Array 0 n B → ℝ)
    (h : ∀ x, ¬ ScalarEndpointSupport D x → f x = 0) :
    ∑ x, f x = ∑ x : {x : Array 0 n B // ScalarEndpointSupport D x}, f x.val := by
  classical
  have hSub := Finset.sum_subtype (p := ScalarEndpointSupport D) (F := scalarEndpointSupportFintype D)
    (Finset.univ.filter (ScalarEndpointSupport D)) (by intro x; simp) f
  rw [← hSub]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x _ hx
  exact h x (fun hx' => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩))

/-- The scalar path formed from increments starting at the given integer column. -/
def columnsOfSteps (start : ℤ) {n : ℕ} (x : Fin n → ℕ) (t : Fin (n + 1)) : ℤ :=
  start + (partialDisplacement x t.val : ℤ)

private theorem scalarColumns_scalarPathEquiv {n B : ℕ} (origin : ℤ) (D : Data 0 n B)
    (hend : D.start 0 ≤ D.finish 0) (x : StepVector n ((D.finish 0).val - (D.start 0).val)) :
    scalarColumns origin (scalarPathEquiv D hend x).val = columnsOfSteps (column origin (D.start 0)) x.val := by
  funext t
  change origin + (((D.start 0).val + partialDisplacement x.val t.val : ℕ) : ℤ) = _
  rw [Nat.cast_add]
  exact (add_assoc _ _ _).symm

/-- The endpoint-conditioned probe law is exactly the free scalar row bridge. -/
theorem scalarEventProbability_withoutWalls_eq_probe {n B : ℕ} (W : Weights) {lam : ℝ}
    (hLam : 0 < lam) (origin : ℤ) (D : Data 0 n B) (hend : D.start 0 ≤ D.finish 0)
    (E : Set (Fin (n + 1) → ℤ)) :
    scalarEventProbability W origin D.withoutWalls E =
      scalarBridgeProbability W lam n ((D.finish 0).val - (D.start 0).val)
        {x | columnsOfSteps (column origin (D.start 0)) x ∈ E} := by
  classical
  let d := (D.finish 0).val - (D.start 0).val
  let G := columnsOfSteps (column origin (D.start 0)) (n := n)
  let c := tiltConstant W lam D.withoutWalls
  have hc : c ≠ 0 := (tiltConstant_pos W lam D.withoutWalls).ne'
  let e := scalarPathEquiv D hend
  have hW (x : StepVector n d) : weight W origin D.withoutWalls (e x).val =
      c * ∏ i, stepMass W lam (x.val i) := by
    have hx := (allowed_withoutWalls_iff origin D (e x).val).mpr (e x).prop
    rw [weight_eq_tiltedWeight W hLam, tiltedWeight_freeScalar _ _ _ _ rfl rfl _ hx]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    change (D.start 0).val + partialDisplacement x.val (i.val + 1) -
      ((D.start 0).val + partialDisplacement x.val i.val) = x.val i
    rw [partialDisplacement_succ _ i.isLt]
    change (D.start 0).val + (partialDisplacement x.val i.val + x.val i) -
      ((D.start 0).val + partialDisplacement x.val i.val) = x.val i
    omega
  have hOut (x : Array 0 n B) (hx : ¬ ScalarEndpointSupport D x) : weight W origin D.withoutWalls x = 0 :=
    le_antisymm (le_of_not_gt fun h => hx ((allowed_withoutWalls_iff origin D x).mp ((weight_pos_iff _ _ _ _).mp h)))
      (weight_nonneg _ _ _ _)
  have hSum (A : Set (Fin (n + 1) → ℤ)) :
      (∑ x : Array 0 n B, if scalarColumns origin x ∈ A then weight W origin D.withoutWalls x else 0) =
        c * endpointEventMass W lam n d {x | G x ∈ A} := by
    rw [sum_scalarSupport D _ (fun x hx => by simp [hOut x hx])]
    unfold endpointEventMass
    rw [Finset.mul_sum]
    apply Fintype.sum_equiv e.symm
    intro y
    let x := e.symm y
    have hy : e x = y := e.apply_symm_apply y
    have hCols := scalarColumns_scalarPathEquiv origin D hend x
    change scalarColumns origin (e x).val = G x.val at hCols
    change (if scalarColumns origin y.val ∈ A then weight W origin D.withoutWalls y.val else 0) =
      c * (if G x.val ∈ A then ∏ i, stepMass W lam (x.val i) else 0)
    rw [← hy, hCols, hW]
    split_ifs <;> simp
  have hDen : partition W origin D.withoutWalls = c * endpointMass W lam n d := by
    simpa [partition, endpointEventMass, endpointMass] using hSum Set.univ
  unfold scalarEventProbability eventProbability scalarBridgeProbability
  rw [Finset.sum_filter, hDen, hSum, mul_div_mul_left _ _ hc]

theorem partition_withoutWalls_pos {n B : ℕ} (W : Weights) (origin : ℤ) (D : Data 0 n B)
    (hn : 0 < n) (hend : D.start 0 ≤ D.finish 0) : 0 < partition W origin D.withoutWalls := by
  cases n with
  | zero => omega
  | succ n =>
    let x : StepVector (n + 1) ((D.finish 0).val - (D.start 0).val) :=
      ⟨Fin.cons ((D.finish 0).val - (D.start 0).val) (fun _ => 0), by rw [Fin.sum_univ_succ]; simp⟩
    let y := scalarPathEquiv D hend x
    exact partition_pos_iff_feasible.mpr ⟨y.val, (allowed_withoutWalls_iff origin D y.val).mpr y.prop⟩

/-- Strict separation at every row read by an order or contact factor. -/
def StrictlyAway {n : ℕ} (lower upper : Wall n) (x : Fin (n + 1) → ℤ) : Prop :=
  (∀ t y, lower.orderAt t = some y → y < x t) ∧
  (∀ t y, upper.orderAt t = some y → x t < y) ∧
  (∀ t y, lower.lowerContactAt t = some y → y < x t.castSucc) ∧
  (∀ t y, upper.upperContactAt t = some y → x t.succ < y)

private theorem contactPair_le_one {eta : ℝ} (h : eta ≤ 1) (a b : ℤ) : contactPair eta a b ≤ 1 := by
  unfold contactPair
  split_ifs <;> linarith

private theorem weight_le_withoutWalls {n B : ℕ} (W : Weights) (hW : W.admissible) (origin : ℤ)
    (D : Data 0 n B) (x : Array 0 n B) : weight W origin D x ≤ weight W origin D.withoutWalls x := by
  have hc : W.contactFactor ≤ 1 := (contactFactor_le_one_iff W).mpr hW.1
  unfold weight
  apply Finset.prod_le_prod₀ (fun k _ => factorWeight_nonneg W origin D k x)
  intro k _
  cases k with
  | start _ | finish _ | step _ _ => exact le_rfl
  | order j _ | contact j _ => exact Fin.elim0 j
  | lowerOrder t =>
    change factorWeight W origin D (.lowerOrder t) x ≤ 1
    simp only [factorWeight]
    cases h : D.lower.orderAt t with
    | none => exact le_rfl
    | some y => exact contactPair_le_one zero_le_one _ _
  | upperOrder t =>
    change factorWeight W origin D (.upperOrder t) x ≤ 1
    simp only [factorWeight]
    cases h : D.upper.orderAt t with
    | none => exact le_rfl
    | some y => exact contactPair_le_one zero_le_one _ _
  | lowerContact t =>
    change factorWeight W origin D (.lowerContact t) x ≤ 1
    simp only [factorWeight]
    cases h : D.lower.lowerContactAt t with
    | none => exact le_rfl
    | some y => exact contactPair_le_one hc _ _
  | upperContact t =>
    change factorWeight W origin D (.upperContact t) x ≤ 1
    simp only [factorWeight]
    cases h : D.upper.upperContactAt t with
    | none => exact le_rfl
    | some y => exact contactPair_le_one hc _ _

private theorem weight_eq_withoutWalls_of_away {n B : ℕ} (W : Weights) (origin : ℤ)
    (D : Data 0 n B) (x : Array 0 n B) (h : StrictlyAway D.lower D.upper (scalarColumns origin x)) :
    weight W origin D x = weight W origin D.withoutWalls x := by
  unfold weight
  apply Finset.prod_congr rfl
  intro k _
  cases k with
  | start _ | finish _ | step _ _ => rfl
  | order j _ | contact j _ => exact Fin.elim0 j
  | lowerOrder t =>
    change factorWeight W origin D (.lowerOrder t) x = 1
    simp only [factorWeight]
    cases hAt : D.lower.orderAt t with
    | none => rfl
    | some y => exact if_pos (h.1 t y hAt)
  | upperOrder t =>
    change factorWeight W origin D (.upperOrder t) x = 1
    simp only [factorWeight]
    cases hAt : D.upper.orderAt t with
    | none => rfl
    | some y => exact if_pos (h.2.1 t y hAt)
  | lowerContact t =>
    change factorWeight W origin D (.lowerContact t) x = 1
    simp only [factorWeight]
    cases hAt : D.lower.lowerContactAt t with
    | none => rfl
    | some y => exact if_pos (h.2.2.1 t y hAt)
  | upperContact t =>
    change factorWeight W origin D (.upperContact t) x = 1
    simp only [factorWeight]
    cases hAt : D.upper.upperContactAt t with
    | none => rfl
    | some y => exact if_pos (h.2.2.2 t y hAt)

/-- If a free bridge avoids all wall factors with probability at least one half,
the wall law exists and has density at most two relative to the free law. -/
theorem scalarEventProbability_wall_le_twice {n B : ℕ} (W : Weights) (hW : W.admissible)
    (origin : ℤ) (D : Data 0 n B) (hFree : 0 < partition W origin D.withoutWalls)
    (hGood : 1 / 2 ≤ scalarEventProbability W origin D.withoutWalls
      {x | StrictlyAway D.lower D.upper x}) :
    0 < partition W origin D ∧ ∀ E, scalarEventProbability W origin D E ≤
      2 * scalarEventProbability W origin D.withoutWalls E := by
  classical
  have hDen : partition W origin D.withoutWalls / 2 ≤ partition W origin D := by
    unfold scalarEventProbability eventProbability at hGood
    have h := (le_div_iff₀ hFree).mp hGood
    calc
      _ = (1 / 2 : ℝ) * partition W origin D.withoutWalls := by ring
      _ ≤ _ := h
      _ = ∑ x ∈ Finset.univ.filter (fun x => StrictlyAway D.lower D.upper (scalarColumns origin x)),
          weight W origin D x := by
        apply Finset.sum_congr rfl
        intro x hx
        exact (weight_eq_withoutWalls_of_away W origin D x (Finset.mem_filter.mp hx).2).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => weight_nonneg W origin D x)
  have hDen0 : 0 < partition W origin D := (half_pos hFree).trans_le hDen
  refine ⟨hDen0, ?_⟩
  intro E
  unfold scalarEventProbability eventProbability
  have hNum : (∑ x ∈ Finset.univ.filter (fun x => scalarColumns origin x ∈ E), weight W origin D x) ≤
      ∑ x ∈ Finset.univ.filter (fun x => scalarColumns origin x ∈ E), weight W origin D.withoutWalls x :=
    Finset.sum_le_sum fun x _ => weight_le_withoutWalls W hW origin D x
  calc
    _ ≤ (∑ x ∈ Finset.univ.filter (fun x => scalarColumns origin x ∈ E), weight W origin D.withoutWalls x) /
        partition W origin D := div_le_div_of_nonneg_right hNum hDen0.le
    _ ≤ (∑ x ∈ Finset.univ.filter (fun x => scalarColumns origin x ∈ E), weight W origin D.withoutWalls x) /
        (partition W origin D.withoutWalls / 2) :=
      div_le_div_of_nonneg_left (Finset.sum_nonneg fun x _ => weight_nonneg W origin D.withoutWalls x) (half_pos hFree) hDen
    _ = _ := by ring

theorem scalarEventProbability_mono_set {n B : ℕ} (W : Weights) (origin : ℤ) (D : Data 0 n B)
    {A E : Set (Fin (n + 1) → ℤ)} (hAE : A ⊆ E) :
    scalarEventProbability W origin D A ≤ scalarEventProbability W origin D E := by
  classical
  unfold scalarEventProbability eventProbability
  apply div_le_div_of_nonneg_right _ (partition_nonneg _ _ _)
  apply Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hAE (Finset.mem_filter.mp hx).2⟩)
  intro x _ _
  exact weight_nonneg _ _ _ _

theorem scalarEventProbability_le_one {n B : ℕ} (W : Weights) (origin : ℤ) (D : Data 0 n B)
    (hD : 0 < partition W origin D) (A : Set (Fin (n + 1) → ℤ)) : scalarEventProbability W origin D A ≤ 1 := by
  classical
  unfold scalarEventProbability eventProbability
  apply (div_le_one hD).mpr
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => weight_nonneg _ _ _ _)

theorem scalarEventProbability_compl {n B : ℕ} (W : Weights) (origin : ℤ) (D : Data 0 n B)
    (hD : 0 < partition W origin D) (A : Set (Fin (n + 1) → ℤ)) :
    scalarEventProbability W origin D Aᶜ = 1 - scalarEventProbability W origin D A := by
  classical
  have hSum := Finset.sum_filter_not_add_sum_filter Finset.univ (fun x => scalarColumns origin x ∈ A)
    (weight W origin D)
  unfold scalarEventProbability eventProbability
  simp only [mem_compl_iff]
  apply eq_sub_of_add_eq
  rw [← add_div, hSum]
  exact div_self hD.ne'

theorem scalarEventProbability_increasing_data {n B : ℕ} (W : Weights) (hW : W.admissible)
    (origin : ℤ) {D E : Data 0 n B} (hDE : D.Ordered E)
    (hD : 0 < partition W origin D) (hE : 0 < partition W origin E)
    (A : Set (Fin (n + 1) → ℤ)) (hA : ∀ ⦃x y⦄, x ≤ y → x ∈ A → y ∈ A) :
    scalarEventProbability W origin D A ≤ scalarEventProbability W origin E A := by
  classical
  apply stochasticDomination W hW origin hDE hD hE
  intro x y hXY hx
  apply hA _ hx
  intro t
  have h : (x (0, t)).val ≤ (y (0, t)).val := hXY (0, t)
  unfold scalarColumns column
  exact add_le_add_right (Int.ofNat_le.mpr h) _

theorem scalarEventProbability_decreasing_data {n B : ℕ} (W : Weights) (hW : W.admissible)
    (origin : ℤ) {D E : Data 0 n B} (hDE : D.Ordered E)
    (hD : 0 < partition W origin D) (hE : 0 < partition W origin E)
    (A : Set (Fin (n + 1) → ℤ)) (hA : ∀ ⦃x y⦄, x ≤ y → y ∈ A → x ∈ A) :
    scalarEventProbability W origin E A ≤ scalarEventProbability W origin D A := by
  have h := scalarEventProbability_increasing_data W hW origin hDE hD hE Aᶜ
    (fun _ _ hXY hx hy => hx (hA hXY hy))
  rw [scalarEventProbability_compl W origin D hD, scalarEventProbability_compl W origin E hE] at h
  linarith

def absoluteChordEvent {n : ℕ} (start slope u : ℝ) : Set (Fin (n + 1) → ℤ) :=
  {x | ∃ t, u < |(x t : ℝ) - start - slope * (t.val : ℝ)|}

/-- Lemma 5.5(i) stated on the actual column positions of a free scalar row bridge. -/
theorem exists_freeScalarDeviation_tail (W : Weights) {S : Set ℝ} (hS : IsCompact S) (hPos : S ⊆ Ioi 0) :
    ∃ C > 0, ∃ c > 0, ∀ {n B : ℕ} (origin : ℤ) (D : Data 0 n B) (_hn : 0 < n)
      (_hend : D.start 0 ≤ D.finish 0),
      let q := (((D.finish 0).val - (D.start 0).val : ℕ) : ℝ) / n
      q ∈ S → ∀ u : ℝ, 0 ≤ u →
      scalarEventProbability W origin D.withoutWalls (absoluteChordEvent (column origin (D.start 0)) q u) ≤
        C * Real.exp (-c * min (u ^ 2 / n) u) := by
  obtain ⟨C, hC, c, hc, hTail⟩ := exists_scalarBridge_chordDeviation_tail W hS hPos
  refine ⟨C, hC, c, hc, ?_⟩
  intro n B origin D hn hend q hq u hu
  rw [scalarEventProbability_withoutWalls_eq_probe W one_pos origin D hend]
  have hDom : {x : Fin n → ℕ | columnsOfSteps (column origin (D.start 0)) x ∈
      absoluteChordEvent (column origin (D.start 0)) q u} ⊆ chordDeviationEvent n q u := by
    rintro x ⟨t, ht⟩
    have htN := Nat.le_of_lt_succ t.isLt
    refine ⟨t.val, htN, ?_⟩
    rw [chordPrefix_eq_partialDisplacement q x htN]
    change u < |((column origin (D.start 0) + (partialDisplacement x t.val : ℤ) : ℤ) : ℝ) -
      (column origin (D.start 0) : ℝ) - q * (t.val : ℝ)| at ht
    push_cast at ht
    convert ht using 2
    congr 1 <;> ring
  exact (scalarBridgeProbability_mono W one_pos _ _ hDom).trans (hTail one_pos hn _ hq u hu)

end

end SixVertexJams.RowBridge

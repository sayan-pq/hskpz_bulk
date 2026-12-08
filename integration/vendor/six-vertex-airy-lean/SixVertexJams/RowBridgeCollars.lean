import SixVertexJams.CollarAcceptance
import SixVertexJams.Coupling

namespace SixVertexJams.RowBridge

open scoped BigOperators

noncomputable section

/-- Boundary rows of the middle of a resampling interval. -/
structure CollarCut (n : ℕ) where
  left : Fin (n + 1)
  right : Fin (n + 1)
  ordered : left ≤ right

namespace CollarCut

def middleOrder {n : ℕ} (J : CollarCut n) (t : Fin (n + 1)) : Prop :=
  J.left < t ∧ t < J.right

def middleContact {n : ℕ} (J : CollarCut n) (t : Fin n) : Prop :=
  J.left < t.succ ∧ t.succ ≤ J.right

private instance {n : ℕ} (J : CollarCut n) : DecidablePred J.middleOrder :=
  fun t => inferInstanceAs (Decidable (J.left < t ∧ t < J.right))

private instance {n : ℕ} (J : CollarCut n) : DecidablePred J.middleContact :=
  fun t => inferInstanceAs (Decidable (J.left < t.succ ∧ t.succ ≤ J.right))

theorem collarContact_on_collar {n : ℕ} (J : CollarCut n) (t : Fin n) (h : ¬J.middleContact t) :
    ¬J.middleOrder t.castSucc := by
  intro h'
  have hl : J.left.val < t.castSucc.val := h'.1
  have hr : t.castSucc.val < J.right.val := h'.2
  apply h
  constructor
  · change J.left.val < t.val + 1
    exact hl.trans (Nat.lt_succ_self _)
  · change t.val + 1 ≤ J.right.val
    exact Nat.succ_le_of_lt hr

/-- The array observed on the two collars, including their inner endpoints. -/
abbrev Observation {n : ℕ} (J : CollarCut n) (m B : ℕ) :=
  Fin (m + 1) → {t : Fin (n + 1) // ¬J.middleOrder t} → Fin B

def observe {m n B : ℕ} (J : CollarCut n) (x : Array m n B) : J.Observation m B :=
  fun j t => x (j, t.val)

/-- The lower wall restricted to factors in the two collars. -/
def lowerWall {n : ℕ} (J : CollarCut n) (w : Wall n) : Wall n :=
  { height := w.height
    orderActive := fun t => if J.middleOrder t then false else w.orderActive t
    contactActive := fun t => if J.middleContact t then false else w.contactActive t }

end CollarCut

namespace Data

/-- Remove the two exterior walls and keep the endpoint data. -/
def free {m n B : ℕ} (D : Data m n B) : Data m n B :=
  { D with lower := Wall.absent n, upper := Wall.absent n }

/-- Keep only the lower-wall factors in the two collars. -/
def collar {m n B : ℕ} (D : Data m n B) (J : CollarCut n) : Data m n B :=
  { D with lower := J.lowerWall D.lower, upper := Wall.absent n }

end Data

namespace CollarCut

private def observedLowerFactor (eta : ℝ) (wall : Option ℤ) (x : ℤ) : ℝ :=
  match wall with
  | none => 1
  | some y => contactPair eta y x

private theorem lowerOrder_formula {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B)
    (x : Array m n B) (t : Fin (n + 1)) :
    factorWeight W o D (.lowerOrder t) x =
      observedLowerFactor 0 (D.lower.orderAt t) (column o (x (Fin.last m, t))) := rfl

private theorem lowerContact_formula {m n B : ℕ} (W : Weights) (o : ℤ) (D : Data m n B)
    (x : Array m n B) (t : Fin n) :
    factorWeight W o D (.lowerContact t) x =
      observedLowerFactor W.contactFactor (D.lower.lowerContactAt t)
        (column o (x (Fin.last m, t.castSucc))) := rfl

/-- Each outer lower-wall factor depends only on collar observations. -/
def outerFactor {m n B : ℕ} (J : CollarCut n) (W : Weights) (origin : ℤ)
    (w : Wall n) (y : J.Observation m B) : Factor m n → ℝ
  | .lowerOrder t =>
      if ht : ¬J.middleOrder t then
        observedLowerFactor 0 (w.orderAt t) (column origin (y (Fin.last m) ⟨t, ht⟩))
      else 1
  | .lowerContact t =>
      if ht : ¬J.middleContact t then
        observedLowerFactor W.contactFactor (w.lowerContactAt t)
          (column origin (y (Fin.last m) ⟨t.castSucc, J.collarContact_on_collar t ht⟩))
      else 1
  | _ => 1

def outerWeight {m n B : ℕ} (J : CollarCut n) (W : Weights) (origin : ℤ)
    (w : Wall n) (y : J.Observation m B) : ℝ :=
  ∏ k : Factor m n, J.outerFactor W origin w y k

/-- Order factors at times in (l,r) and staggered contact factors ending
at times in (l,r] comprise the middle acceptance. -/
def middleFactor {m n B : ℕ} (J : CollarCut n) (W : Weights) (origin : ℤ)
    (D : Data m n B) (x : Array m n B) : Factor m n → ℝ
  | .lowerOrder t => if J.middleOrder t then factorWeight W origin D (.lowerOrder t) x else 1
  | .lowerContact t => if J.middleContact t then factorWeight W origin D (.lowerContact t) x else 1
  | _ => 1

def middleWeight {m n B : ℕ} (J : CollarCut n) (W : Weights) (origin : ℤ) (D : Data m n B)
    (x : Array m n B) : ℝ :=
  ∏ k : Factor m n, J.middleFactor W origin D x k

private theorem lowerWall_weight_nonneg {eta : ℝ} (h : 0 ≤ eta) (opt : Option ℤ) (z : ℤ) :
    0 ≤ observedLowerFactor eta opt z := by
  cases opt with
  | none => exact zero_le_one
  | some y => change 0 ≤ contactPair eta y z; unfold contactPair; split_ifs <;> positivity

private theorem lowerWall_weight_le_one {eta : ℝ} (h : eta ≤ 1) (opt : Option ℤ) (z : ℤ) :
    observedLowerFactor eta opt z ≤ 1 := by
  cases opt with
  | none => exact le_rfl
  | some y => change contactPair eta y z ≤ 1; unfold contactPair; split_ifs <;> linarith

theorem outerWeight_nonneg {m n B : ℕ} (J : CollarCut n) (W : Weights) (origin : ℤ)
    (w : Wall n) (y : J.Observation m B) : 0 ≤ J.outerWeight W origin w y := by
  unfold outerWeight
  apply Finset.prod_nonneg
  intro k _
  cases k with
  | lowerOrder t =>
      simp only [outerFactor]
      split
      · exact lowerWall_weight_nonneg le_rfl _ _
      · exact zero_le_one
  | lowerContact t =>
      simp only [outerFactor]
      split
      · exact lowerWall_weight_nonneg W.contactFactor_pos.le _ _
      · exact zero_le_one
  | _ => exact zero_le_one

theorem middleFactor_nonneg {m n B : ℕ} (J : CollarCut n) (W : Weights) (origin : ℤ)
    (D : Data m n B) (x : Array m n B) (k : Factor m n) : 0 ≤ J.middleFactor W origin D x k := by
  cases k with
  | lowerOrder t =>
      simp only [middleFactor]
      split
      · exact factorWeight_nonneg W origin D _ x
      · exact zero_le_one
  | lowerContact t =>
      simp only [middleFactor]
      split
      · exact factorWeight_nonneg W origin D _ x
      · exact zero_le_one
  | _ => exact zero_le_one

theorem middleWeight_nonneg {m n B : ℕ} (J : CollarCut n) (W : Weights) (origin : ℤ)
    (D : Data m n B) (x : Array m n B) : 0 ≤ J.middleWeight W origin D x :=
  Finset.prod_nonneg fun k _ => J.middleFactor_nonneg W origin D x k

theorem middleWeight_le_one {m n B : ℕ} (J : CollarCut n) (W : Weights) (hW : W.admissible)
    (origin : ℤ) (D : Data m n B) (x : Array m n B) : J.middleWeight W origin D x ≤ 1 := by
  unfold middleWeight
  rw [← Finset.prod_const_one (s := (Finset.univ : Finset (Factor m n)))]
  apply Finset.prod_le_prod₀ (fun k _ => J.middleFactor_nonneg W origin D x k)
  intro k _
  cases k with
  | lowerOrder t =>
      simp only [middleFactor]
      split
      · rw [lowerOrder_formula]
        exact lowerWall_weight_le_one zero_le_one _ _
      · exact le_rfl
  | lowerContact t =>
      simp only [middleFactor]
      split
      · rw [lowerContact_formula]
        exact lowerWall_weight_le_one ((contactFactor_le_one_iff W).mpr hW.1) _ _
      · exact le_rfl
  | _ => exact le_rfl

/-- The free-bridge weight times the collar weight gives the bridge with only
collar wall factors present. -/
theorem weight_collar_eq {m n B : ℕ} (J : CollarCut n) (W : Weights) (origin : ℤ)
    (D : Data m n B) (x : Array m n B) :
    weight W origin (D.collar J) x = weight W origin D.free x * J.outerWeight W origin D.lower (J.observe x) := by
  unfold weight outerWeight
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  cases k with
  | lowerOrder t =>
      by_cases h : J.middleOrder t <;>
        simp [lowerOrder_formula, Data.collar, Data.free, lowerWall, outerFactor, Wall.orderAt,
          Wall.absent, observedLowerFactor, observe, h]
  | lowerContact t =>
      by_cases h : J.middleContact t <;>
        simp [lowerContact_formula, Data.collar, Data.free, lowerWall, outerFactor, Wall.lowerContactAt,
          Wall.absent, observedLowerFactor, observe, h]
  | _ => simp [factorWeight, Data.collar, Data.free, outerFactor] <;> rfl

/-- Multiplying by the middle weight restores precisely the omitted factors. -/
theorem weight_eq_collar_mul_middle {m n B : ℕ} (J : CollarCut n) (W : Weights) (origin : ℤ)
    (D : Data m n B) (hUpper : D.upper = Wall.absent n) (x : Array m n B) :
    weight W origin D x = weight W origin (D.collar J) x * J.middleWeight W origin D x := by
  unfold weight middleWeight
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  cases k with
  | lowerOrder t =>
      by_cases h : J.middleOrder t <;>
        simp [lowerOrder_formula, Data.collar, lowerWall, middleFactor, Wall.orderAt,
          Wall.absent, observedLowerFactor, h]
  | lowerContact t =>
      by_cases h : J.middleContact t <;>
        simp [lowerContact_formula, Data.collar, lowerWall, middleFactor, Wall.lowerContactAt,
          Wall.absent, observedLowerFactor, h]
  | _ => simp [factorWeight, Data.collar, middleFactor, hUpper] <;> rfl

/-- The finite reweighting model for a row bridge with a lower wall. -/
def reweighting {m n B : ℕ} (J : CollarCut n) (W : Weights) (origin : ℤ)
    (D : Data m n B) : Gibbs.CollarWeights (Array m n B) (J.Observation m B) :=
  ⟨J.observe, weight W origin D.free, J.outerWeight W origin D.lower, J.middleWeight W origin D⟩

theorem reweighting_outerWeight_eq {m n B : ℕ} (J : CollarCut n) (W : Weights) (origin : ℤ)
    (D : Data m n B) (x : Array m n B) :
    (J.reweighting W origin D).outerWeight x = weight W origin (D.collar J) x :=
  (J.weight_collar_eq W origin D x).symm

theorem reweighting_fullWeight_eq {m n B : ℕ} (J : CollarCut n) (W : Weights) (origin : ℤ)
    (D : Data m n B) (hUpper : D.upper = Wall.absent n) (x : Array m n B) :
    (J.reweighting W origin D).fullWeight x = weight W origin D x := by
  unfold Gibbs.CollarWeights.fullWeight
  rw [J.reweighting_outerWeight_eq, J.weight_eq_collar_mul_middle W origin D hUpper]
  rfl

theorem reweighting_outerPartition_eq {m n B : ℕ} (J : CollarCut n) (W : Weights)
    (origin : ℤ) (D : Data m n B) :
    (J.reweighting W origin D).outerPartition = partition W origin (D.collar J) := by
  simp only [Gibbs.CollarWeights.outerPartition, partition, J.reweighting_outerWeight_eq]

theorem reweighting_fullPartition_eq {m n B : ℕ} (J : CollarCut n) (W : Weights)
    (origin : ℤ) (D : Data m n B) (hUpper : D.upper = Wall.absent n) :
    (J.reweighting W origin D).fullPartition = partition W origin D := by
  simp only [Gibbs.CollarWeights.fullPartition, partition, J.reweighting_fullWeight_eq W origin D hUpper]

/-- Conditional acceptance of the missing wall factors, given the collars of
the free row bridge. -/
def acceptance {m n B : ℕ} (J : CollarCut n) (W : Weights) (origin : ℤ) (D : Data m n B)
    (y : J.Observation m B) : ℝ := (J.reweighting W origin D).acceptance y

theorem reweighting_outerProbability_eq {m n B : ℕ} (J : CollarCut n) (W : Weights) (o : ℤ)
    (D : Data m n B) (E : Array m n B → Prop) :
    (J.reweighting W o D).outerProbability E =
      (by classical exact eventProbability W o (D.collar J) E) := by
  classical
  unfold Gibbs.CollarWeights.outerProbability Gibbs.probabilityOn eventProbability
  simp only [J.reweighting_outerWeight_eq, partition]

theorem reweighting_fullProbability_eq {m n B : ℕ} (J : CollarCut n) (W : Weights) (o : ℤ)
    (D : Data m n B) (hUpper : D.upper = Wall.absent n) (E : Array m n B → Prop) :
    (J.reweighting W o D).fullProbability E =
      (by classical exact eventProbability W o D E) := by
  classical
  unfold Gibbs.CollarWeights.fullProbability Gibbs.probabilityOn eventProbability
  simp only [J.reweighting_fullWeight_eq W o D hUpper, partition]

/-- The collar marginal in the full row bridge is the collar marginal with
the middle factors removed, reweighted by the conditional acceptance. -/
theorem eventProbability_collar_eq_acceptance {m n B : ℕ} (J : CollarCut n) (W : Weights) (o : ℤ)
    (D : Data m n B) (hUpper : D.upper = Wall.absent n) (hOut : 0 < partition W o (D.collar J))
    (E : J.Observation m B → Prop) :
    (by classical exact eventProbability W o D (fun x => E (J.observe x))) =
      (by classical exact (∑ x, if E (J.observe x) then
        J.acceptance W o D (J.observe x) * mass W o (D.collar J) x else 0) /
        (partition W o D / partition W o (D.collar J))) := by
  classical
  rw [← J.reweighting_fullProbability_eq W o D hUpper]
  have h := (J.reweighting W o D).fullProbability_observed_eq
    (weight_nonneg W o D.free) (by rwa [J.reweighting_outerPartition_eq]) E
  have hObs (x : Array m n B) : (J.reweighting W o D).observe x = J.observe x := rfl
  simpa only [hObs, Gibbs.CollarWeights.meanAcceptance, CollarCut.acceptance, mass,
    J.reweighting_outerWeight_eq, J.reweighting_outerPartition_eq, J.reweighting_fullPartition_eq W o D hUpper] using h

theorem eventProbability_small_acceptance_le {m n B : ℕ} (J : CollarCut n) (W : Weights) (o : ℤ)
    (D : Data m n B) (hUpper : D.upper = Wall.absent n) (hOut : 0 < partition W o (D.collar J))
    {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (hMean : κ ≤ partition W o D / partition W o (D.collar J)) :
    (by classical exact eventProbability W o D (fun x => J.acceptance W o D (J.observe x) ≤ δ)) ≤ δ / κ := by
  classical
  rw [← J.reweighting_fullProbability_eq W o D hUpper]
  apply (J.reweighting W o D).fullProbability_small_acceptance_le (weight_nonneg W o D.free)
    (J.outerWeight_nonneg W o D.lower) (by rwa [J.reweighting_outerPartition_eq]) hκ hδ
  simpa only [Gibbs.CollarWeights.meanAcceptance, J.reweighting_outerPartition_eq,
    J.reweighting_fullPartition_eq W o D hUpper] using hMean

/-- An affine lower margin for the bridge and an affine upper bound on the
wall ensure that every middle factor equals one. The margin covers the
one-row offset at staggered contacts. -/
theorem middleWeight_eq_one_of_affine_separation {m n B : ℕ} (J : CollarCut n) (W : Weights) (o : ℤ)
    (D : Data m n B) (x : Array m n B) {a v gap : ℝ} (hgap : 0 ≤ gap) (hv : v ≤ gap)
    (hWall : ∀ t : Fin (n + 1), (D.lower.height t : ℝ) ≤ a + v * t.val)
    (hPath : ∀ t : Fin (n + 1), J.left ≤ t → t ≤ J.right →
      a + v * t.val + gap < (column o (x (Fin.last m, t)) : ℝ)) :
    J.middleWeight W o D x = 1 := by
  unfold middleWeight
  apply Finset.prod_eq_one
  intro k _
  cases k with
  | lowerOrder t =>
    by_cases h : J.middleOrder t
    · simp only [middleFactor, if_pos h, lowerOrder_formula]
      cases hActive : D.lower.orderActive t
      · simp [Wall.orderAt, hActive, observedLowerFactor]
      · have hLt : D.lower.height t < column o (x (Fin.last m, t)) := by
          exact_mod_cast (show (D.lower.height t : ℝ) < (column o (x (Fin.last m, t)) : ℝ) by
            linarith only [hWall t, hPath t h.1.le h.2.le, hgap])
        simp [Wall.orderAt, hActive, observedLowerFactor, contactPair, hLt]
    · simp [middleFactor, h]
  | lowerContact t =>
    by_cases h : J.middleContact t
    · simp only [middleFactor, if_pos h, lowerContact_formula]
      cases hActive : D.lower.contactActive t
      · simp [Wall.lowerContactAt, hActive, observedLowerFactor]
      · have hLeft : J.left ≤ t.castSucc := by
          have hh : J.left.val < t.val + 1 := h.1
          change J.left.val ≤ t.val
          omega
        have hRight : t.castSucc ≤ J.right := by
          have hh : t.val + 1 ≤ J.right.val := h.2
          change t.val ≤ J.right.val
          omega
        have hWall' := hWall t.succ
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at hWall'
        have hP := hPath t.castSucc hLeft hRight
        change a + v * (t.val : ℝ) + gap <
          (column o (x (Fin.last m, t.castSucc)) : ℝ) at hP
        have hLt : D.lower.height t.succ < column o (x (Fin.last m, t.castSucc)) := by
          exact_mod_cast (show (D.lower.height t.succ : ℝ) <
            (column o (x (Fin.last m, t.castSucc)) : ℝ) by linarith only [hWall', hP, hv])
        simp [Wall.lowerContactAt, hActive, observedLowerFactor, contactPair, hLt]
    · simp [middleFactor, h]
  | _ => rfl

theorem free_ordered_collar {m n B : ℕ} (J : CollarCut n) (D F : Data m n B)
    (hLower : F.lower = Wall.absent n) (_hUpper : F.upper = Wall.absent n)
    (hStart : ∀ j, F.start j ≤ D.start j) (hFinish : ∀ j, F.finish j ≤ D.finish j) :
    F.Ordered (D.collar J) := by
  refine ⟨hStart, hFinish, ?_, ?_, ?_, ?_⟩
  · intro t a ha
    rw [hLower] at ha
    cases ha
  · intro t a ha
    cases (show (none : Option ℤ) = some a from ha)
  · intro t a ha
    rw [hLower] at ha
    cases ha
  · intro t a ha
    cases (show (none : Option ℤ) = some a from ha)

/-- A lower bound on the increasing clearance event in a free bridge with
lowered endpoints is a lower bound on collar acceptance. -/
theorem free_eventProbability_le_meanAcceptance {m n B : ℕ} (J : CollarCut n)
    (W : Weights) (hW : W.admissible) (o : ℤ) (D F : Data m n B)
    (hUpper : D.upper = Wall.absent n) (hOrd : F.Ordered (D.collar J))
    (hFree : 0 < partition W o F) (hOut : 0 < partition W o (D.collar J))
    (E : Array m n B → Prop) (hInc : ∀ ⦃x y⦄, x ≤ y → E x → E y)
    (hClear : ∀ x, E x → J.middleWeight W o D x = 1) :
    (by classical exact eventProbability W o F E) ≤ partition W o D / partition W o (D.collar J) := by
  classical
  have hEvent := stochasticDomination W hW o hOrd hFree hOut E hInc
  refine hEvent.trans ?_
  rw [← J.reweighting_outerProbability_eq]
  have h := (J.reweighting W o D).outerProbability_le_mean_of_inner_eq_one
    (weight_nonneg W o D.free) (J.outerWeight_nonneg W o D.lower) (J.middleWeight_nonneg W o D)
    (by rwa [J.reweighting_outerPartition_eq]) E hClear
  simpa only [Gibbs.CollarWeights.meanAcceptance, J.reweighting_outerPartition_eq,
    J.reweighting_fullPartition_eq W o D hUpper] using h

end CollarCut

end

end SixVertexJams.RowBridge

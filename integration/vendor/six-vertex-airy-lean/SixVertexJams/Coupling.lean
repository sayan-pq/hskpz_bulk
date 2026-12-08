import SixVertexJams.Bridge
import Mathlib.Topology.Instances.Real.Lemmas

open scoped BigOperators

namespace SixVertexJams.Coupling

noncomputable section

/-- Comparison of every increasing event for two finite weights. -/
def IncreasingEventOrder {α : Type*} [Preorder α] [Fintype α] (p q : α → ℝ) : Prop :=
  ∀ (E : α → Prop) [DecidablePred E], (∀ ⦃x y⦄, x ≤ y → E x → E y) →
    (∑ x ∈ Finset.univ.filter E, p x) ≤ ∑ x ∈ Finset.univ.filter E, q x

/-- A coupling with the given marginals, supported on ordered pairs. -/
structure IsOrderedCoupling {α : Type*} [Preorder α] [Fintype α]
    (p q : α → ℝ) (matrix : α → α → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ matrix x y
  left : ∀ x, ∑ y, matrix x y = p x
  right : ∀ y, ∑ x, matrix x y = q y
  support : ∀ x y, ¬x ≤ y → matrix x y = 0

/-- An increasing function on a finite set is a constant plus a nonnegative
linear combination of indicators of increasing threshold events. -/
theorem expectation_le_of_increasingEventOrder {α : Type*} [Preorder α] [Fintype α]
    {p q : α → ℝ} (hMass : ∑ x, p x = ∑ x, q x) (hEvent : IncreasingEventOrder p q)
    (f : α → ℝ) (hf : Monotone f) : (∑ x, p x * f x) ≤ ∑ x, q x * f x := by
  classical
  have hAux : ∀ s : Finset ℝ, ∀ f : α → ℝ, Monotone f → (∀ x, f x ∈ s) →
      (∑ x, p x * f x) ≤ ∑ x, q x * f x := by
    intro s
    induction s using Finset.induction_on_max with
    | empty =>
      intro g _ hVal
      apply le_of_eq
      exact Finset.sum_congr rfl fun x _ => (Finset.notMem_empty _ (hVal x)).elim
    | insert top s hTop ih =>
      intro g hMono hVal
      rcases s.eq_empty_or_nonempty with rfl | hS
      · have hConst (x : α) : g x = top := by simpa using hVal x
        simp_rw [hConst, ← Finset.sum_mul, hMass]
        exact le_rfl
      · let next := s.max' hS
        have hNext : next ∈ s := Finset.max'_mem s hS
        have hLt : next < top := hTop _ hNext
        let capped (x : α) := min (g x) next
        have hCappedVal (x : α) : capped x ∈ s := by
          rcases Finset.mem_insert.mp (hVal x) with hx | hx
          · simpa only [capped, hx, min_eq_right hLt.le] using hNext
          · have hLe : g x ≤ next := Finset.le_max' s _ hx
            simpa only [capped, min_eq_left hLe] using hx
        have hCapped : (∑ x, p x * capped x) ≤ ∑ x, q x * capped x :=
          ih capped (fun _ _ hxy => min_le_min (hMono hxy) le_rfl) hCappedVal
        let atTop (x : α) : Prop := top ≤ g x
        have hTail : (∑ x ∈ Finset.univ.filter atTop, p x) ≤
            ∑ x ∈ Finset.univ.filter atTop, q x :=
          hEvent atTop fun _ _ hxy hx => hx.trans (hMono hxy)
        have hStep : (∑ x, p x * (if atTop x then top - next else 0)) ≤
            ∑ x, q x * (if atTop x then top - next else 0) := by
          have h := mul_le_mul_of_nonneg_right hTail (sub_nonneg.mpr hLt.le)
          simpa only [Finset.sum_filter, Finset.sum_mul, ite_mul, mul_ite, mul_zero, zero_mul] using h
        have hSplit (x : α) : g x = capped x + (if atTop x then top - next else 0) := by
          rcases Finset.mem_insert.mp (hVal x) with hx | hx
          · simp only [atTop, capped, hx, le_rfl, if_true, min_eq_right hLt.le]
            ring
          · have hLe : g x ≤ next := Finset.le_max' s _ hx
            simp [atTop, capped, min_eq_left hLe, not_le_of_gt (hTop _ hx)]
        simpa only [← Finset.sum_add_distrib, ← mul_add, ← hSplit] using add_le_add hCapped hStep
  exact hAux (Finset.univ.image f) f hf fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)

private def leftCouplings {α : Type*} [Preorder α] [Fintype α] (p : α → ℝ) : Set (α → α → ℝ) :=
  { matrix | (∀ x y, 0 ≤ matrix x y) ∧ (∀ x, ∑ y, matrix x y = p x) ∧
    (∀ x y, ¬x ≤ y → matrix x y = 0) }

private def sendTo {α : Type*} (p : α → ℝ) (destination : α → α) (x y : α) : ℝ := by
  classical
  exact if y = destination x then p x else 0

private theorem sendTo_mem_leftCouplings {α : Type*} [Preorder α] [Fintype α]
    {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (destination : α → α) (hDestination : ∀ x, x ≤ destination x) :
    sendTo p destination ∈ leftCouplings p := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    unfold sendTo
    split_ifs <;> first | exact hp x | exact le_rfl
  · intro x
    simp [sendTo]
  · intro x y hxy
    have hNe : y ≠ destination x := fun h => hxy (h.symm ▸ hDestination x)
    simp [sendTo, hNe]

private theorem continuous_entry {α : Type*} (x y : α) :
    Continuous fun matrix : α → α → ℝ => matrix x y :=
  (continuous_apply y).comp (continuous_apply x)

private theorem isClosed_leftCouplings {α : Type*} [Preorder α] [Fintype α] (p : α → ℝ) :
    IsClosed (leftCouplings p) := by
  have hNonneg : IsClosed { matrix : α → α → ℝ | ∀ x y, 0 ≤ matrix x y } := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le continuous_const (continuous_entry x y)
  have hLeft : IsClosed { matrix : α → α → ℝ | ∀ x, ∑ y, matrix x y = p x } := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun x =>
      isClosed_eq (continuous_finsetSum _ fun y _ => continuous_entry x y) continuous_const
  have hSupport : IsClosed { matrix : α → α → ℝ | ∀ x y, ¬x ≤ y → matrix x y = 0 } := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ : ¬x ≤ y =>
      isClosed_eq (continuous_entry x y) continuous_const
  exact hNonneg.inter (hLeft.inter hSupport)

private theorem isCompact_leftCouplings {α : Type*} [Preorder α] [Fintype α] (p : α → ℝ) :
    IsCompact (leftCouplings p) := by
  classical
  refine (isCompact_Icc (a := (0 : α → α → ℝ)) (b := fun x _ => p x)).of_isClosed_subset
    (isClosed_leftCouplings p) ?_
  intro matrix h
  refine ⟨h.1, ?_⟩
  intro x y
  change matrix x y ≤ p x
  rw [← h.2.1 x]
  exact Finset.single_le_sum (fun z _ => h.1 x z) (Finset.mem_univ y)

private def rightMass {α : Type*} [Fintype α] (matrix : α → α → ℝ) (y : α) : ℝ :=
  ∑ x, matrix x y

private def squaredError {α : Type*} [Fintype α]
    (q : α → ℝ) (matrix : α → α → ℝ) : ℝ :=
  ∑ y, (q y - rightMass matrix y) ^ 2

private theorem continuous_squaredError {α : Type*} [Fintype α] (q : α → ℝ) :
    Continuous (squaredError q) := by
  unfold squaredError rightMass
  exact continuous_finsetSum _ fun y _ =>
    (continuous_const.sub (continuous_finsetSum _ fun x _ => continuous_entry x y)).pow 2

private def mix {α : Type*} (t : ℝ) (a b : α → α → ℝ) (x y : α) : ℝ :=
  (1 - t) * a x y + t * b x y

private theorem mix_mem_leftCouplings {α : Type*} [Preorder α] [Fintype α]
    {p : α → ℝ} {a b : α → α → ℝ} (ha : a ∈ leftCouplings p) (hb : b ∈ leftCouplings p)
    {t : ℝ} (ht : 0 ≤ t) (htOne : t ≤ 1) : mix t a b ∈ leftCouplings p := by
  refine ⟨?_, ?_, ?_⟩
  · exact fun x y => add_nonneg (mul_nonneg (sub_nonneg.mpr htOne) (ha.1 x y))
      (mul_nonneg ht (hb.1 x y))
  · intro x
    simp only [mix, Finset.sum_add_distrib, ← Finset.mul_sum, ha.2.1 x, hb.2.1 x]
    ring
  · intro x y hxy
    simp [mix, ha.2.2 x y hxy, hb.2.2 x y hxy]

private theorem rightMass_mix {α : Type*} [Fintype α] (t : ℝ) (a b : α → α → ℝ) (y : α) :
    rightMass (mix t a b) y = rightMass a y + t * (rightMass b y - rightMass a y) := by
  simp only [rightMass, mix, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem optimal_dot_le {α : Type*} [Preorder α] [Fintype α]
    {p q : α → ℝ} {a b : α → α → ℝ} (ha : a ∈ leftCouplings p) (hb : b ∈ leftCouplings p)
    (hMin : ∀ c ∈ leftCouplings p, squaredError q a ≤ squaredError q c) :
    (∑ y, (q y - rightMass a y) * (rightMass b y - rightMass a y)) ≤ 0 := by
  let score (y : α) := q y - rightMass a y
  let delta (y : α) := rightMass b y - rightMass a y
  let dot := ∑ y, score y * delta y
  let spread := ∑ y, delta y ^ 2
  change dot ≤ 0
  by_contra! hPos
  have hSpread : 0 ≤ spread := Finset.sum_nonneg fun y _ => sq_nonneg (delta y)
  have hDenom : 0 < dot + spread + 1 := by linarith
  let t := dot / (dot + spread + 1)
  have ht : 0 < t := div_pos hPos hDenom
  have htOne : t ≤ 1 := (div_le_iff₀ hDenom).mpr (by linarith)
  have hSmall : t * spread < dot := by
    dsimp only [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hDenom]
    nlinarith only [hPos, sq_nonneg dot]
  have hPolynomial : squaredError q (mix t a b) = squaredError q a - 2 * t * dot + t ^ 2 * spread := by
    calc
      _ = ∑ y, (score y ^ 2 - (2 * t) * (score y * delta y) + t ^ 2 * delta y ^ 2) := by
        unfold squaredError
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [rightMass_mix]
        dsimp [score, delta]
        ring
      _ = _ := by
        simp only [squaredError, dot, spread, score, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
  have hDrop : t * (t * spread - 2 * dot) < 0 :=
    mul_neg_of_pos_of_neg ht (by linarith only [hPos, hSmall])
  have h := hMin _ (mix_mem_leftCouplings ha hb ht.le htOne)
  rw [hPolynomial] at h
  nlinarith only [h, hDrop]

/-- Finite Strassen theorem. Increasing-event domination of equal-mass
nonnegative weights yields a coupling supported on `x ≤ y`. -/
theorem exists_orderedCoupling {α : Type*} [Preorder α] [Fintype α] {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y) (hMass : ∑ x, p x = ∑ y, q y)
    (hEvent : IncreasingEventOrder p q) :
    ∃ matrix : α → α → ℝ, IsOrderedCoupling p q matrix := by
  classical
  have hNonempty : (leftCouplings p).Nonempty :=
    ⟨sendTo p id, sendTo_mem_leftCouplings hp id (fun _ => le_rfl)⟩
  obtain ⟨matrix, hMatrix, hMin⟩ :=
    (isCompact_leftCouplings p).exists_isMinOn hNonempty (continuous_squaredError q).continuousOn
  let score (y : α) := q y - rightMass matrix y
  have hBest (x : α) : ∃ y, x ≤ y ∧ ∀ z, x ≤ z → score z ≤ score y := by
    let successors := Finset.univ.filter (fun y => x ≤ y)
    have hNonempty : successors.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_rfl⟩⟩
    obtain ⟨y, hy, hMax⟩ := successors.exists_max_image score hNonempty
    exact ⟨y, (Finset.mem_filter.mp hy).2, fun z hz => hMax z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)⟩
  let destination (x : α) := Classical.choose (hBest x)
  let bestScore (x : α) := score (destination x)
  have hDestination (x : α) : x ≤ destination x := (Classical.choose_spec (hBest x)).1
  have hMax (x z : α) (hxz : x ≤ z) : score z ≤ bestScore x :=
    (Classical.choose_spec (hBest x)).2 z hxz
  have hAnti : Antitone bestScore := fun _ y hxy => hMax _ (destination y) (hxy.trans (hDestination y))
  have hBestCompare : (∑ x, q x * bestScore x) ≤ ∑ x, p x * bestScore x := by
    have h := expectation_le_of_increasingEventOrder hMass hEvent (fun x => -bestScore x)
      (fun _ _ hxy => neg_le_neg (hAnti hxy))
    simpa only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] using h
  let candidate := sendTo p destination
  have hCandidate : candidate ∈ leftCouplings p := sendTo_mem_leftCouplings hp destination hDestination
  have hCandidateScore : (∑ x, p x * bestScore x) = ∑ y, rightMass candidate y * score y := by
    calc
      _ = ∑ x, ∑ y, candidate x y * score y := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [candidate, sendTo, bestScore, ite_mul]
      _ = ∑ y, ∑ x, candidate x y * score y := Finset.sum_comm
      _ = _ := by simp only [rightMass, Finset.sum_mul]
  have hTargetScore : (∑ y, q y * score y) ≤ ∑ y, rightMass candidate y * score y :=
    (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hMax y y le_rfl) (hq y)).trans
      (hBestCompare.trans_eq hCandidateScore)
  have hOptimalScore : (∑ y, rightMass candidate y * score y) ≤ ∑ y, rightMass matrix y * score y := by
    have h := optimal_dot_le hMatrix hCandidate (fun _ hc => hMin hc)
    change (∑ y, score y * (rightMass candidate y - rightMass matrix y)) ≤ 0 at h
    rw [show (∑ y, score y * (rightMass candidate y - rightMass matrix y)) =
        (∑ y, rightMass candidate y * score y) - (∑ y, rightMass matrix y * score y) by
          simp only [mul_comm (score _), sub_mul, Finset.sum_sub_distrib]] at h
    exact sub_nonpos.mp h
  have hError : (∑ y, score y ^ 2) ≤ 0 := by
    calc
      _ = (∑ y, q y * score y) - (∑ y, rightMass matrix y * score y) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp [score]
        ring
      _ ≤ 0 := sub_nonpos.mpr (hTargetScore.trans hOptimalScore)
  refine ⟨matrix, hMatrix.1, hMatrix.2.1, ?_, hMatrix.2.2⟩
  intro y
  have hSq : score y ^ 2 ≤ 0 :=
    (Finset.single_le_sum (fun z _ => sq_nonneg (score z)) (Finset.mem_univ y)).trans hError
  have hZero : score y = 0 := eq_zero_of_pow_eq_zero (le_antisymm hSq (sq_nonneg _))
  exact (sub_eq_zero.mp hZero).symm

/-- Concrete row bridges with ordered endpoints and walls have the coupling
asserted by Lemma 2.2. -/
theorem rowBridge_exists_orderedCoupling {m n B : ℕ} (W : Weights) (hW : W.admissible) (origin : ℤ)
    {low high : RowBridge.Data m n B} (h : low.Ordered high)
    (hLow : 0 < RowBridge.partition W origin low) (hHigh : 0 < RowBridge.partition W origin high) :
    ∃ matrix : RowBridge.Array m n B → RowBridge.Array m n B → ℝ,
      IsOrderedCoupling (RowBridge.mass W origin low) (RowBridge.mass W origin high) matrix := by
  apply exists_orderedCoupling (RowBridge.mass_nonneg W origin low) (RowBridge.mass_nonneg W origin high)
    ((RowBridge.sum_mass hLow).trans (RowBridge.sum_mass hHigh).symm)
  intro E _ hE
  simp only [← RowBridge.eventProbability_eq_sum_mass]
  exact RowBridge.stochasticDomination W hW origin h hLow hHigh E hE

end

end SixVertexJams.Coupling

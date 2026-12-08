import SixVertexJams.ProbeStepConcentration
import Mathlib.Data.Sym.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Transition masses of the zero-inflated geometric probe walk
-/

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace SixVertexJams.Probe

noncomputable section

/-- The probability that an uncapped probe increment is positive. -/
def activeStepProbability (W : Weights) (lam : ℝ) : ℝ :=
  1 - (stepNormalizer W lam)⁻¹

theorem activeStepProbability_pos (W : Weights) {lam : ℝ} (hLam : 0 < lam) :
    0 < activeStepProbability W lam := by
  unfold activeStepProbability
  exact sub_pos.mpr ((inv_lt_one₀ (stepNormalizer_pos W hLam)).mpr (stepNormalizer_gt_one W hLam))

theorem activeStepProbability_lt_one (W : Weights) {lam : ℝ} (hLam : 0 < lam) :
    activeStepProbability W lam < 1 := by
  exact sub_lt_self _ (inv_pos.mpr (stepNormalizer_pos W hLam))

theorem stepMass_zero_eq_one_sub_active (W : Weights) {lam : ℝ} (hLam : 0 < lam) :
    stepMass W lam 0 = 1 - activeStepProbability W lam := by
  unfold activeStepProbability
  rw [sub_sub_cancel, stepMass_zero W hLam, Real.exp_neg, rowFreeEnergy,
    Real.exp_log (stepNormalizer_pos W hLam)]

theorem activeStepProbability_mul_success (W : Weights) {lam : ℝ} (hLam : 0 < lam) :
    activeStepProbability W lam * (1 - Real.exp (-lam)) =
      (W.c / W.b) ^ 2 * Real.exp (-lam) / stepNormalizer W lam := by
  have hE := sub_pos.mpr (Real.one_lt_exp_iff.mpr hLam)
  have hNorm := (stepNormalizer_pos W hLam).ne'
  unfold activeStepProbability
  rw [Real.exp_neg]
  have hSum : stepNormalizer W lam - 1 = (W.c / W.b) ^ 2 / (Real.exp lam - 1) := by
    unfold stepNormalizer
    ring
  field_simp [hNorm, Real.exp_ne_zero lam]
  have hProd : (stepNormalizer W lam - 1) * (Real.exp lam - 1) = (W.c / W.b) ^ 2 := by
    rw [hSum, div_mul_cancel₀ _ hE.ne']
  simpa only [div_pow] using hProd

/-- Conditioning an increment to be positive gives a shifted geometric distribution. -/
theorem stepMass_succ_eq_active_mul_geometric (W : Weights) {lam : ℝ} (hLam : 0 < lam) (d : ℕ) :
    stepMass W lam (d + 1) = activeStepProbability W lam *
      ((1 - Real.exp (-lam)) * Real.exp (-lam) ^ d) := by
  change (if d + 1 = 0 then 1 else (W.c / W.b) ^ 2) * Real.exp (-lam * ((d + 1 : ℕ) : ℝ)) /
      stepNormalizer W lam = _
  rw [if_neg (Nat.succ_ne_zero d), ← mul_assoc, activeStepProbability_mul_success W hLam,
    Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add, mul_comm (-lam), Real.exp_nat_mul]
  ring

private theorem count_replicate_sum {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℕ) (i : α) : (∑ j, Multiset.replicate (f j) j).count i = f i := by
  rw [Multiset.count_sum']
  simp [Multiset.count_replicate]

private theorem card_replicate_sum {α : Type*} [Fintype α] (f : α → ℕ) :
    (∑ j, Multiset.replicate (f j) j).card = ∑ j, f j := by
  rw [Multiset.card_sum]
  simp

private theorem count_sym_sum {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} (s : Sym α m) :
    ∑ i, (s : Multiset α).count i = m := by
  rw [Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _), Sym.card_coe]

theorem stepMean_eq_active_div_success (W : Weights) {lam : ℝ} (hLam : 0 < lam) :
    stepMean W lam = activeStepProbability W lam / (1 - Real.exp (-lam)) := by
  have hX : 0 < Real.exp lam - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hLam)
  have hY : 0 < Real.exp lam - 1 + (W.c / W.b) ^ 2 := add_pos_of_pos_of_nonneg hX (sq_nonneg _)
  have hNorm : stepNormalizer W lam = (Real.exp lam - 1 + (W.c / W.b) ^ 2) / (Real.exp lam - 1) := by
    unfold stepNormalizer
    field_simp [hX.ne']
  unfold activeStepProbability stepMean
  rw [hNorm, inv_div, Real.exp_neg]
  field_simp [hX.ne', hY.ne', Real.exp_ne_zero lam]
  ring

/-- A finite increment vector with prescribed total displacement. -/
def StepVector (n d : ℕ) := {x : Fin n → ℕ // ∑ i, x i = d}

theorem StepVector.apply_le {n d : ℕ} (x : StepVector n d) (i : Fin n) : x.val i ≤ d := by
  exact (Finset.single_le_sum (fun j _ => Nat.zero_le (x.val j)) (Finset.mem_univ i)).trans_eq x.prop

instance stepVectorFintype (n d : ℕ) : Fintype (StepVector n d) :=
  Fintype.ofInjective (fun x i : _ => ⟨x.val i, Nat.lt_succ_of_le (x.apply_le i)⟩ :
    StepVector n d → Fin n → Fin (d + 1)) (by
      intro x y h
      apply Subtype.ext
      funext i
      exact congrArg Fin.val (congrFun h i))

/-- The endpoint mass of the uncapped product walk. -/
def endpointMass (W : Weights) (lam : ℝ) (n d : ℕ) : ℝ :=
  ∑ x : StepVector n d, ∏ i, stepMass W lam (x.val i)

/-- The set of active coordinates of a finite increment vector. -/
def activeSet {n d : ℕ} (x : StepVector n d) : Finset (Fin n) :=
  Finset.univ.filter fun i => 0 < x.val i

theorem sum_activeSet {n d : ℕ} (x : StepVector n d) : ∑ i ∈ activeSet x, x.val i = d := by
  calc
    _ = ∑ i, x.val i := Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
      Nat.eq_zero_of_not_pos (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    _ = d := x.prop

theorem activeSet_card_le {n d : ℕ} (x : StepVector n d) : (activeSet x).card ≤ d := by
  calc
    _ = ∑ _ ∈ activeSet x, (1 : ℕ) := by simp
    _ ≤ ∑ i ∈ activeSet x, x.val i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
    _ = _ := sum_activeSet x

theorem sum_activeSet_pred {n d : ℕ} (x : StepVector n d) :
    (∑ i ∈ activeSet x, (x.val i - 1)) = d - (activeSet x).card := by
  have hSum : (∑ i ∈ activeSet x, (x.val i - 1)) + (activeSet x).card = d := by
    calc
      _ = (∑ i ∈ activeSet x, (x.val i - 1)) + (∑ _ ∈ activeSet x, (1 : ℕ)) := by simp
      _ = ∑ i ∈ activeSet x, x.val i := by
        calc
          _ = ∑ i ∈ activeSet x, ((x.val i - 1) + 1) :=
            (Finset.sum_add_distrib (s := activeSet x) (f := fun i => x.val i - 1) (g := fun _ => 1)).symm
          _ = _ := Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (Finset.mem_filter.mp hi).2
      _ = _ := sum_activeSet x
  omega

/-- Product walk mass depends only on the total displacement and the number of
positive coordinates. -/
theorem stepVectorWeight_eq_activeCard (W : Weights) {lam : ℝ} (hLam : 0 < lam)
    {n d : ℕ} (x : StepVector n d) :
    (∏ i, stepMass W lam (x.val i)) =
      (1 - activeStepProbability W lam) ^ (n - (activeSet x).card) *
      activeStepProbability W lam ^ (activeSet x).card *
      (1 - Real.exp (-lam)) ^ (activeSet x).card * Real.exp (-lam) ^ (d - (activeSet x).card) := by
  have hAct (i : Fin n) (hi : i ∈ activeSet x) :
      stepMass W lam (x.val i) = activeStepProbability W lam *
        ((1 - Real.exp (-lam)) * Real.exp (-lam) ^ (x.val i - 1)) := by
    have h := (Finset.mem_filter.mp hi).2
    rw [← stepMass_succ_eq_active_mul_geometric W hLam, Nat.sub_add_cancel h]
  have hInact (i : Fin n) (hi : i ∈ (activeSet x)ᶜ) :
      stepMass W lam (x.val i) = 1 - activeStepProbability W lam := by
    have hN : ¬ 0 < x.val i := fun h => Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [Nat.eq_zero_of_not_pos hN, stepMass_zero_eq_one_sub_active W hLam]
  rw [← Finset.prod_mul_prod_compl (activeSet x)]
  rw [Finset.prod_congr rfl hAct, Finset.prod_congr rfl hInact]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_compl, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum]
  rw [sum_activeSet_pred x]
  ring

private def supportFiberToSym {n d : ℕ} (s : Finset (Fin n))
    (x : {x : StepVector n d // activeSet x = s}) : Sym s (d - s.card) :=
  ⟨∑ j : s, Multiset.replicate (x.val.val j - 1) j, by
    rw [card_replicate_sum, Finset.sum_coe_sort s (f := fun j => x.val.val j - 1)]
    have h := sum_activeSet_pred x.val
    rwa [x.prop] at h⟩

private def supportFiberFromSym {n d : ℕ} (s : Finset (Fin n)) (hs : s.card ≤ d)
    (m : Sym s (d - s.card)) : {x : StepVector n d // activeSet x = s} := by
  let x : Fin n → ℕ := fun j => if hj : j ∈ s then (m : Multiset s).count ⟨j, hj⟩ + 1 else 0
  have hSum : (∑ j, x j) = d := by
    have hD : (∑ j ∈ s.attach, ((m : Multiset s).count j + 1)) = ∑ j, x j :=
      Finset.sum_attach_eq_sum_dite s (fun j => (m : Multiset s).count j + 1)
    rw [← hD, ← Finset.univ_eq_attach, Finset.sum_add_distrib,
      count_sym_sum, Finset.sum_const, Finset.card_univ, Fintype.card_coe]
    simpa using Nat.sub_add_cancel hs
  refine ⟨⟨x, hSum⟩, ?_⟩
  ext j
  simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and, x]
  split_ifs <;> simp_all

private def supportFiberEquiv {n d : ℕ} (s : Finset (Fin n)) (hs : s.card ≤ d) :
    {x : StepVector n d // activeSet x = s} ≃ Sym s (d - s.card) where
  toFun := supportFiberToSym s
  invFun := supportFiberFromSym s hs
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    funext j
    change (if hj : j ∈ s then (∑ i : s, Multiset.replicate (x.val.val i - 1) i).count ⟨j, hj⟩ + 1 else 0) = x.val.val j
    by_cases hj : j ∈ s
    · rw [dif_pos hj, count_replicate_sum]
      apply Nat.sub_add_cancel
      have hjA : j ∈ activeSet x.val := x.prop.symm ▸ hj
      exact (Finset.mem_filter.mp hjA).2
    · rw [dif_neg hj]
      symm
      exact Nat.eq_zero_of_not_pos fun h => hj (x.prop ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  right_inv m := by
    apply Subtype.ext
    apply Multiset.ext'
    intro i
    change (∑ j : s, Multiset.replicate
      ((if hj : j.val ∈ s then (m : Multiset s).count ⟨j.val, hj⟩ + 1 else 0) - 1) j).count i = _
    rw [count_replicate_sum, dif_pos i.prop, Nat.add_sub_cancel]
    rfl

theorem card_stepVector_support {n d : ℕ} (s : Finset (Fin n)) (hs : s.card ≤ d) :
    Fintype.card {x : StepVector n d // activeSet x = s} = (d - 1).choose (d - s.card) := by
  classical
  rw [Fintype.card_congr (supportFiberEquiv s hs), Sym.card_sym_eq_choose, Fintype.card_coe,
    Nat.add_comm s.card, Nat.sub_add_cancel hs]

private def activeCardFiberEquiv (n d k : ℕ) :
    {x : StepVector n d // (activeSet x).card = k} ≃
      (s : {s : Finset (Fin n) // s.card = k}) × {x : StepVector n d // activeSet x = s.val} where
  toFun x := ⟨⟨activeSet x.val, x.prop⟩, ⟨x.val, rfl⟩⟩
  invFun z := ⟨z.2.val, (congrArg Finset.card z.2.prop).trans z.1.prop⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨s, hs⟩, ⟨x, hx⟩⟩
    change activeSet x = s at hx
    subst s
    rfl

theorem card_stepVector_activeCount (n d k : ℕ) (hk : k ≤ d) :
    Fintype.card {x : StepVector n d // (activeSet x).card = k} = n.choose k * (d - 1).choose (d - k) := by
  classical
  rw [Fintype.card_congr (activeCardFiberEquiv n d k), Fintype.card_sigma]
  have h (s : {s : Finset (Fin n) // s.card = k}) :
      Fintype.card {x : StepVector n d // activeSet x = s.val} = (d - 1).choose (d - k) := by
    have hs : s.val.card ≤ d := s.prop.trans_le hk
    rw [card_stepVector_support s.val hs, s.prop]
  simp [h]

/-- The value at `k` of the binomial law, extended by zero off its support. -/
def binomialMass (p : ℝ) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

theorem binomialMass_nonneg {p : ℝ} (hP : 0 ≤ p) (hP1 : p ≤ 1) (n k : ℕ) :
    0 ≤ binomialMass p n k := by
  unfold binomialMass
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hP _)) (pow_nonneg (sub_nonneg.mpr hP1) _)

theorem binomialMass_eq_zero_of_lt {p : ℝ} {n k : ℕ} (h : n < k) : binomialMass p n k = 0 := by
  simp [binomialMass, Nat.choose_eq_zero_of_lt h]

theorem sum_binomialMass (p : ℝ) (n : ℕ) : ∑ k ∈ Finset.range (n + 1), binomialMass p n k = 1 := by
  simpa only [binomialMass, mul_comm, mul_left_comm, mul_assoc, add_sub_cancel, one_pow] using
    (add_pow p (1 - p) n).symm

/-- Exact binomial overlap formula after selecting the active increments and
counting their positive compositions. -/
theorem endpointMass_succ_eq_binomialOverlap (W : Weights) {lam : ℝ} (hLam : 0 < lam)
    (n d : ℕ) :
    let p := activeStepProbability W lam
    let s := 1 - Real.exp (-lam)
    endpointMass W lam n (d + 1) = s *
      ∑ k ∈ Finset.Icc 1 (min n (d + 1)), binomialMass p n k * binomialMass s d (k - 1) := by
  classical
  dsimp only
  let p := activeStepProbability W lam
  let s := 1 - Real.exp (-lam)
  let r := Real.exp (-lam)
  have hMaps : ∀ x : StepVector n (d + 1), x ∈ Finset.univ →
      (activeSet x).card ∈ Finset.Icc 1 (min n (d + 1)) := by
    intro x _
    have hN : (activeSet x).card ≤ n := by
      simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card (Finset.subset_univ (activeSet x))
    refine Finset.mem_Icc.mpr ⟨?_, le_min hN (activeSet_card_le x)⟩
    by_contra h
    have hEmpty : activeSet x = ∅ := Finset.card_eq_zero.mp (by omega)
    have hZero := sum_activeSet x
    rw [hEmpty, Finset.sum_empty] at hZero
    omega
  unfold endpointMass
  rw [← Finset.sum_fiberwise_of_maps_to hMaps, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk1 := (Finset.mem_Icc.mp hk).1
  have hkd := ((Finset.mem_Icc.mp hk).2).trans (min_le_right _ _)
  have hkd' : k - 1 ≤ d := by omega
  have hFact (x : StepVector n (d + 1))
      (hx : x ∈ Finset.univ.filter (fun x => (activeSet x).card = k)) :
      (∏ i, stepMass W lam (x.val i)) = (1 - p) ^ (n - k) * p ^ k * s ^ k * r ^ (d + 1 - k) := by
    rw [stepVectorWeight_eq_activeCard W hLam, (Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hFact, Finset.sum_const, nsmul_eq_mul,
    ← Fintype.subtype_card (p := fun x : StepVector n (d + 1) => (activeSet x).card = k),
    card_stepVector_activeCount n (d + 1) k hkd]
  have hS : 1 - s = r := sub_sub_cancel _ _
  unfold binomialMass
  change _ = s * (((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) *
    ((d.choose (k - 1) : ℝ) * s ^ (k - 1) * (1 - s) ^ (d - (k - 1))))
  have hPow : s ^ k = s * s ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk1]
  rw [hS, Nat.add_sub_cancel, show d + 1 - k = d - (k - 1) by omega,
    Nat.choose_symm hkd', Nat.cast_mul, hPow]
  ring
  simp

theorem endpointMass_zero (W : Weights) {lam : ℝ} (hLam : 0 < lam) (n : ℕ) :
    endpointMass W lam n 0 = (1 - activeStepProbability W lam) ^ n := by
  let x₀ : StepVector n 0 := ⟨fun _ => 0, by simp⟩
  have hUniq (x : StepVector n 0) : x = x₀ := by
    apply Subtype.ext
    funext i
    exact Nat.eq_zero_of_le_zero (x.apply_le i)
  unfold endpointMass
  rw [Finset.sum_eq_single_of_mem x₀ (Finset.mem_univ _) (fun x _ hx => False.elim (hx (hUniq x)))]
  simp [x₀, stepMass_zero_eq_one_sub_active W hLam]

theorem endpointMass_pos (W : Weights) {lam : ℝ} (hLam : 0 < lam) {n : ℕ} (hn : 0 < n) (d : ℕ) :
    0 < endpointMass W lam n d := by
  cases n with
  | zero => omega
  | succ n =>
    let x₀ : StepVector (n + 1) d := ⟨Fin.cons d (fun _ => 0), by rw [Fin.sum_univ_succ]; simp⟩
    unfold endpointMass
    exact Finset.sum_pos (fun x _ => Finset.prod_pos fun i _ => stepMass_pos W hLam (x.val i))
      ⟨x₀, Finset.mem_univ _⟩

theorem continuousOn_stepNormalizer (W : Weights) : ContinuousOn (stepNormalizer W) (Ioi 0) := by
  unfold stepNormalizer
  exact continuousOn_const.add (continuousOn_const.div
    (Real.continuous_exp.sub continuous_const).continuousOn
    (fun _ h => (sub_pos.mpr (Real.one_lt_exp_iff.mpr h)).ne'))

theorem continuousOn_endpointMass (W : Weights) (n d : ℕ) :
    ContinuousOn (fun lam => endpointMass W lam n d) (Ioi 0) := by
  unfold endpointMass
  apply continuousOn_finsetSum
  intro x _
  apply continuousOn_finsetProd
  intro i _
  change ContinuousOn (fun lam : ℝ => ((if x.val i = 0 then 1 else (W.c / W.b) ^ 2) *
    Real.exp (-lam * (x.val i : ℝ))) / stepNormalizer W lam) (Ioi 0)
  apply ContinuousOn.div _ (continuousOn_stepNormalizer W)
    (fun _ h => (stepNormalizer_pos W h).ne')
  exact (continuous_const.mul (Real.continuous_exp.comp (continuous_neg.mul continuous_const))).continuousOn

theorem exists_compact_active_success_bounds (W : Weights) {Theta : Set ℝ}
    (hTheta : IsCompact Theta) (hPos : Theta ⊆ Ioi 0) :
    ∃ eps > 0, ∀ lam ∈ Theta, activeStepProbability W lam ∈ Icc eps (1 - eps) ∧
      1 - Real.exp (-lam) ∈ Icc eps (1 - eps) := by
  let s := fun lam => 1 - Real.exp (-lam)
  let f := activeStepProbability W
  have hSmeas : Continuous s := continuous_const.sub (Real.continuous_exp.comp continuous_neg)
  have hFcont : ContinuousOn f (Ioi 0) := by
    unfold f activeStepProbability
    exact continuousOn_const.sub ((continuousOn_stepNormalizer W).inv₀ (fun _ h => (stepNormalizer_pos W h).ne'))
  let K := (f '' Theta) ∪ (s '' Theta)
  have hK : IsCompact K := (hTheta.image_of_continuousOn (hFcont.mono hPos)).union (hTheta.image hSmeas)
  have hSub : K ⊆ Ioo 0 1 := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨activeStepProbability_pos W (hPos hx), activeStepProbability_lt_one W (hPos hx)⟩
    · exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hPos hx))), sub_lt_self _ (Real.exp_pos _)⟩
  by_cases hNE : Theta.Nonempty
  · have hKNE : K.Nonempty := (hNE.image f).mono Set.subset_union_left
    obtain ⟨lo, hLo⟩ := hK.exists_isLeast hKNE
    obtain ⟨hi, hHi⟩ := hK.exists_isGreatest hKNE
    let eps := min lo (1 - hi)
    refine ⟨eps, lt_min (hSub hLo.1).1 (sub_pos.mpr ((hSub hHi.1).2)), ?_⟩
    have hBounds (x : ℝ) (hx : x ∈ K) : x ∈ Icc eps (1 - eps) := by
      refine ⟨(min_le_left _ _).trans (hLo.2 hx), (hHi.2 hx).trans ?_⟩
      linarith [min_le_right lo (1 - hi)]
    intro lam hlam
    exact ⟨hBounds _ (Or.inl (mem_image_of_mem _ hlam)), hBounds _ (Or.inr (mem_image_of_mem _ hlam))⟩
  · exact ⟨1, one_pos, fun _ h => (hNE ⟨_, h⟩).elim⟩

/-- The actual independent product measure of `n` uncapped probe increments. -/
def probeProductMeasure (W : Weights) {lam : ℝ} (hLam : 0 < lam) (n : ℕ) : Measure (Fin n → ℕ) :=
  Measure.pi (fun _ : Fin n => (stepPMF W hLam).toMeasure)

instance probeProductMeasure_isProbability (W : Weights) {lam : ℝ} (hLam : 0 < lam) (n : ℕ) :
    IsProbabilityMeasure (probeProductMeasure W hLam n) := by
  unfold probeProductMeasure
  infer_instance

theorem probeProductMeasure_singleton (W : Weights) {lam : ℝ} (hLam : 0 < lam) {n : ℕ}
    (x : Fin n → ℕ) : (probeProductMeasure W hLam n).real {x} = ∏ i, stepMass W lam (x i) := by
  have hSet : ({x} : Set (Fin n → ℕ)) = Set.pi Set.univ (fun i => ({x i} : Set ℕ)) := by
    ext y
    simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, forall_const]
    exact ⟨fun h i => congrFun h i, funext⟩
  rw [Measure.real, hSet, probeProductMeasure, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), stepPMF_apply,
    ENNReal.toReal_ofReal (stepMass_pos W hLam _).le]

theorem probeProductMeasure_sum_eq_endpointMass (W : Weights) {lam : ℝ} (hLam : 0 < lam) (n d : ℕ) :
    (probeProductMeasure W hLam n).real {x | (∑ i, x i) = d} = endpointMass W lam n d := by
  have hSet : ({x | (∑ i, x i) = d} : Set (Fin n → ℕ)) = ⋃ x : StepVector n d, {x.val} := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨⟨y, h⟩, rfl⟩, fun ⟨x, h⟩ => h.symm ▸ x.prop⟩
  have hDisjoint : Pairwise (fun x y : StepVector n d =>
      Disjoint ({x.val} : Set (Fin n → ℕ)) {y.val}) := by
    intro x y h
    exact Set.disjoint_singleton.mpr (fun he => h (Subtype.ext he))
  rw [hSet, measureReal_iUnion_fintype hDisjoint (fun _ => measurableSet_singleton _)]
  exact Finset.sum_congr rfl fun i _ => probeProductMeasure_singleton W hLam i.val

end

end SixVertexJams.Probe

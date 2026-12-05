module

public import HalfSpaceKPZ.Polymer.KernelChainBounds
public import HalfSpaceKPZ.Polymer.RobinOverlapBounds
public import HalfSpaceKPZ.Polymer.BoundaryRenewalBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # Renewal bounds for common bulk and wall marks of two Robin walks -/

public section

open Real

namespace HalfSpaceKPZ.Polymer

/-- An internal mark is weighted by the variance of its coordinate. True labels the wall. -/
@[expose] def robinOverlapMarkWeight (b h : ℝ) (wall : Bool) (z : ℤ) : ℝ :=
  if wall = decide (z = 0) then (if wall then h else b) else 0

theorem robinOverlapMarkWeight_nonneg {b h : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h)
    (wall : Bool) (z : ℤ) : 0 ≤ robinOverlapMarkWeight b h wall z := by
  unfold robinOverlapMarkWeight
  split_ifs <;> first | assumption | exact le_rfl

/-- A zero gap has marginal mass at most one. For a positive gap, a bulk mark uses
the `d⁻¹/²` marginal bound and a wall mark uses the `d⁻¹` pointwise bound. -/
@[expose] noncomputable def robinOverlapGapMass (C b h : ℝ) (wall : Bool) (d : ℕ) : ℝ :=
  if d = 0 then (if wall then h else b)
  else if wall then h * (C / d) else b * (C / sqrt d)

theorem robinOverlapGapMass_nonneg {C b h : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (wall : Bool) (d : ℕ) : 0 ≤ robinOverlapGapMass C b h wall d := by
  unfold robinOverlapGapMass
  split_ifs <;> positivity

private theorem sum_mul_robinOverlapMarkWeight_le (s : Finset ℤ) (f : ℤ → ℝ) {b h P Q : ℝ}
    (hb : 0 ≤ b) (hh : 0 ≤ h) (hQ : 0 ≤ Q) (hf : ∀ j ∈ s, 0 ≤ f j)
    (hbulk : (∑ j ∈ s, f j) ≤ P) (hwall : 0 ∈ s → f 0 ≤ Q) (wall : Bool) :
    (∑ j ∈ s, f j * robinOverlapMarkWeight b h wall j) ≤ if wall then h * Q else b * P := by
  cases wall
  · simp only [Bool.false_eq_true, ite_false]
    calc
      _ ≤ ∑ j ∈ s, f j * b := by
        refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (hf j hj)
        by_cases hzero : j = 0 <;> simp [robinOverlapMarkWeight, hzero, hb]
      _ ≤ _ := by
        rw [← Finset.sum_mul, mul_comm b]
        exact mul_le_mul_of_nonneg_right hbulk hb
  · simp only [ite_true]
    by_cases hs : 0 ∈ s
    · rw [Finset.sum_eq_single_of_mem 0 hs]
      · simpa [robinOverlapMarkWeight, mul_comm] using mul_le_mul_of_nonneg_right (hwall hs) hh
      · intro j hj hn
        simp [robinOverlapMarkWeight, hn]
    · rw [Finset.sum_eq_zero]
      · exact mul_nonneg hh hQ
      · intro j hj
        have hn : j ≠ 0 := by rintro rfl; exact hs hj
        simp [robinOverlapMarkWeight, hn]

/-- One constant controls the squared transitions, the two marked marginals and their
zero-duration cases throughout a bounded diffusive window. -/
theorem robinOverlap_kernel_bounds (A : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ), 0 < N → 2 * |A| ≤ sqrt N →
      ∀ (d : ℕ), (d : ℝ) ≤ T * N →
      let m := sqrt N / (sqrt N + A)
      (∀ i j : ℤ, 0 ≤ i → 0 ≤ j → 0 ≤ reflectedTiltedTransition m d i j ^ 2) ∧
      (0 < d → ∀ i j : ℤ, 0 ≤ i → 0 ≤ j → reflectedTiltedTransition m d i j ^ 2 ≤ C / d) ∧
      (∀ (s : Finset ℤ) (i : ℤ), 0 ≤ i → (∀ j ∈ s, 0 ≤ j) →
        ∀ (b h : ℝ), 0 ≤ b → 0 ≤ h → ∀ wall : Bool,
        (∑ j ∈ s, reflectedTiltedTransition m d i j ^ 2 * robinOverlapMarkWeight b h wall j) ≤
            robinOverlapGapMass C b h wall d ∧
          (∑ j ∈ s, reflectedTiltedTransition m d j i ^ 2 * robinOverlapMarkWeight b h wall j) ≤
            robinOverlapGapMass C b h wall d) := by
  obtain ⟨G, hG, hGsum⟩ := reflectedTiltedTransition_sum_sq_le A hT
  obtain ⟨P, hP, hPpoint⟩ := reflectedTiltedTransition_sq_le_inv A hT
  let C : ℝ := 1 + G + P
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hGC : G ≤ C := by dsimp [C]; linarith
  have hPC : P ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro N hN hNA d hshort m
  have hpoint (hd : 0 < d) (i j : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) :
      reflectedTiltedTransition m d i j ^ 2 ≤ C / d :=
    (hPpoint N d hN hNA hd hshort i j hi hj).trans (div_le_div_of_nonneg_right hPC (Nat.cast_nonneg _))
  refine ⟨fun i j hi hj ↦ sq_nonneg _, hpoint, ?_⟩
  intro s i hi hs b h hb hh wall
  by_cases hd : d = 0
  · subst d
    obtain ⟨hrows, hcols⟩ := reflectedTiltedTransition_sum_sq_zero_le m s i hi
    have hrowPoint (hj : 0 ∈ s) : reflectedTiltedTransition m 0 i 0 ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (reflectedTiltedTransition m 0 i j)) hj).trans hrows
    have hcolPoint (hj : 0 ∈ s) : reflectedTiltedTransition m 0 0 i ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (reflectedTiltedTransition m 0 j i)) hj).trans hcols
    constructor
    · simpa only [robinOverlapGapMass, ite_true, mul_one] using
        sum_mul_robinOverlapMarkWeight_le s _ hb hh zero_le_one (fun j _ ↦ sq_nonneg _)
          hrows hrowPoint wall
    · simpa only [robinOverlapGapMass, ite_true, mul_one] using
        sum_mul_robinOverlapMarkWeight_le s _ hb hh zero_le_one (fun j _ ↦ sq_nonneg _)
          hcols hcolPoint wall
  · have hd' := Nat.pos_of_ne_zero hd
    obtain ⟨hrow, hcol⟩ := hGsum N d hN hNA hd' hshort s i hi hs
    have hGC' := div_le_div_of_nonneg_right hGC (sqrt_nonneg (d : ℝ))
    have hratio : 0 ≤ C / d := by positivity
    have hrow' := sum_mul_robinOverlapMarkWeight_le s _ hb hh hratio (fun j _ ↦ sq_nonneg _)
      (hrow.trans hGC') (fun _ ↦ hpoint hd' i 0 hi le_rfl) wall
    have hcol' := sum_mul_robinOverlapMarkWeight_le s _ hb hh hratio (fun j _ ↦ sq_nonneg _)
      (hcol.trans hGC') (fun _ ↦ hpoint hd' 0 i le_rfl hi) wall
    cases wall <;> simpa [robinOverlapGapMass, hd]
      using And.intro hrow' hcol'

/-- Repeat the same squared Robin kernel for both walks and attach one variance factor
per common mark. The gap and position coordinates have separate finite supports. -/
@[expose] noncomputable def robinOverlapChainSum {n ℓ : ℕ} (m b h : ℝ)
    (S : Finset {i : ℤ // 0 ≤ i}) (x y : {i : ℤ // 0 ≤ i})
    (D : Finset (Fin (n + 1) → Fin (ℓ + 1))) (wall : Fin n → Bool) : ℝ :=
  ∑ d ∈ D, ∑ z : Fin n → ↥S,
    markedKernelChain (fun e u v ↦ reflectedTiltedTransition m (d e) u.val v.val ^ 2)
      (fun i u ↦ robinOverlapMarkWeight b h (wall i) u.val) x y (fun i ↦ z i)

/-- At fixed order and duration, the Robin overlap sum is bounded by the product of
the discounted bulk and wall masses. Duration zero is allowed for an individual gap. -/
theorem robinOverlapChainSum_le (A : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N ℓ : ℕ), 0 < N → 2 * |A| ≤ sqrt N → 0 < ℓ → (ℓ : ℝ) ≤ T * N →
      ∀ (S : Finset {i : ℤ // 0 ≤ i}) (x y : {i : ℤ // 0 ≤ i}) (n : ℕ)
        (D : Finset (Fin (n + 1) → Fin (ℓ + 1))), (∀ d ∈ D, (∑ e, (d e : ℕ)) = ℓ) →
      ∀ (a b h : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ h → ∀ wall : Fin n → Bool,
      robinOverlapChainSum (sqrt N / (sqrt N + A)) b h S x y D wall ≤
        Real.exp (a * ℓ) * (C / ℓ * (n + 1 : ℝ) ^ 2) * ∏ i : Fin n,
          ∑ v : Fin (ℓ + 1), Real.exp (-(a * (v : ℕ))) * robinOverlapGapMass C b h (wall i) v := by
  obtain ⟨C, hC, hkernel⟩ := robinOverlap_kernel_bounds A hT
  refine ⟨C, hC, ?_⟩
  intro N ℓ hN hNA hℓ hshort S x y n D hD a b h ha hb hh wall
  let m := sqrt N / (sqrt N + A)
  let s := S.map (Function.Embedding.subtype fun i : ℤ ↦ 0 ≤ i)
  have hs (j : ℤ) (hj : j ∈ s) : 0 ≤ j := by
    obtain ⟨j', _, rfl⟩ := Finset.mem_map.mp hj
    exact j'.property
  have hv (v : Fin (ℓ + 1)) : ((v : ℕ) : ℝ) ≤ T * N :=
    (by exact_mod_cast Nat.lt_succ_iff.mp v.isLt : ((v : ℕ) : ℝ) ≤ ℓ).trans hshort
  have hC' : 0 ≤ C := zero_le_one.trans hC
  have hcap : 0 ≤ C * (n + 1 : ℝ) / ℓ := by positivity
  have hbound := sum_markedKernelChains_fixedLength_le S D
    (fun v u w ↦ reflectedTiltedTransition m v u.val w.val ^ 2)
    (fun i u ↦ robinOverlapMarkWeight b h (wall i) u.val)
    (fun i v ↦ robinOverlapGapMass C b h (wall i) v) hcap ha hD
    (fun _ _ _ ↦ sq_nonneg _) (fun i u ↦ robinOverlapMarkWeight_nonneg hb hh (wall i) u.val)
    (fun i v ↦ robinOverlapGapMass_nonneg hC' hb hh (wall i) v)
  have hsum (v : Fin (ℓ + 1)) (u : {i : ℤ // 0 ≤ i}) (i : Fin n) :=
    (hkernel N hN hNA v (hv v)).2.2 s u.val u.property hs b h hb hh (wall i)
  have hrow (i : Fin n) (v : Fin (ℓ + 1)) (u : {i : ℤ // 0 ≤ i}) :
      (∑ j : ↥S, reflectedTiltedTransition m v u.val (j : {i : ℤ // 0 ≤ i}).val ^ 2 *
        robinOverlapMarkWeight b h (wall i) (j : {i : ℤ // 0 ≤ i}).val) ≤
          robinOverlapGapMass C b h (wall i) v := by
    rw [Finset.sum_coe_sort S (fun j ↦ reflectedTiltedTransition m v u.val j.val ^ 2 *
      robinOverlapMarkWeight b h (wall i) j.val)]
    simpa only [s, Finset.sum_map, Function.Embedding.subtype_apply]
      using (hsum v u i).1
  have hcol (i : Fin n) (v : Fin (ℓ + 1)) (u : {i : ℤ // 0 ≤ i}) :
      (∑ j : ↥S, reflectedTiltedTransition m v (j : {i : ℤ // 0 ≤ i}).val u.val ^ 2 *
        robinOverlapMarkWeight b h (wall i) (j : {i : ℤ // 0 ≤ i}).val) ≤
          robinOverlapGapMass C b h (wall i) v := by
    rw [Finset.sum_coe_sort S (fun j ↦ reflectedTiltedTransition m v j.val u.val ^ 2 *
      robinOverlapMarkWeight b h (wall i) j.val)]
    simpa only [s, Finset.sum_map, Function.Embedding.subtype_apply]
      using (hsum v u i).2
  have hgap (d : Fin (n + 1) → Fin (ℓ + 1)) (hd : d ∈ D) (e : Fin (n + 1))
      (he : ∀ j, d j ≤ d e) (u v : {i : ℤ // 0 ≤ i}) :
      reflectedTiltedTransition m (d e) u.val v.val ^ 2 ≤ C * (n + 1 : ℝ) / ℓ := by
    have hlength : ℓ ≤ (n + 1) * (d e : ℕ) := by
      calc
        ℓ = ∑ j, (d j : ℕ) := (hD d hd).symm
        _ ≤ ∑ j : Fin (n + 1), (d e : ℕ) := Finset.sum_le_sum fun j _ ↦ he j
        _ = _ := by simp
    have hdpos : 0 < (d e : ℕ) := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hlength; omega
    have hcast : (ℓ : ℝ) ≤ (n + 1 : ℝ) * (d e : ℕ) := by exact_mod_cast hlength
    calc
      _ ≤ C / (d e : ℕ) := (hkernel N hN hNA (d e) (hv (d e))).2.1 hdpos u.val v.val u.property v.property
      _ ≤ C * (n + 1 : ℝ) / ℓ := by
        have hdpos' : 0 < ((d e : ℕ) : ℝ) := by exact_mod_cast hdpos
        have hℓ' : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ
        apply (div_le_div_iff₀ hdpos' hℓ').2
        nlinarith [mul_le_mul_of_nonneg_left hcast hC']
  calc
    _ ≤ _ := hbound hrow hcol hgap x y
    _ = _ := by ring

/-- The discarded exponential still leaves a harmonic bound for the wall gaps. The
discounted bulk gaps have mass of order `a⁻¹/²` at rate `a`. Both bounds include zero. -/
theorem sum_discounted_robinOverlapGapMass_le (ℓ : ℕ) {C a b h : ℝ}
    (hC : 0 ≤ C) (ha : 0 < a) (hb : 0 ≤ b) (hh : 0 ≤ h) (wall : Bool) :
    (∑ v : Fin (ℓ + 1), Real.exp (-(a * (v : ℕ))) * robinOverlapGapMass C b h wall v) ≤
      if wall then h * (1 + C * harmonicSum ℓ) else b * (1 + C * (1 + sqrt (π / a))) := by
  rw [Fin.sum_univ_succ]
  cases wall
  · simp only [Fin.val_zero, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, robinOverlapGapMass,
      ite_true, ite_false, one_mul, Fin.val_succ, Nat.succ_ne_zero]
    calc
      _ = b + (b * C) * ∑ v : Fin ℓ, Real.exp (-(a * ((v : ℕ) + 1 : ℕ))) / sqrt ((v : ℕ) + 1 : ℕ) := by
        rw [Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro v _
        simp only [Bool.false_eq_true, ite_false]
        ring
      _ ≤ b + (b * C) * (1 + sqrt (π / a)) := by
        apply add_le_add_right
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hb hC)
        rw [Fin.sum_univ_eq_sum_range
          (fun d : ℕ ↦ Real.exp (-(a * (d + 1 : ℕ))) / sqrt (d + 1 : ℕ)) ℓ]
        exact discounted_bulkSum_le ℓ ha
      _ = _ := by simp only [Bool.false_eq_true, ite_false]; ring
  · simp only [Fin.val_zero, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, robinOverlapGapMass,
      ite_true, one_mul, Fin.val_succ, Nat.succ_ne_zero, ite_false]
    calc
      _ ≤ h + ∑ v : Fin ℓ, h * (C / ((v : ℕ) + 1 : ℕ)) := by
        apply add_le_add_right
        apply Finset.sum_le_sum
        intro v _
        exact mul_le_of_le_one_left (by positivity)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le (Nat.cast_nonneg _))))
      _ = h * (1 + C * harmonicSum ℓ) := by
        rw [harmonicSum, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, mul_add, mul_one, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro v _
        push_cast
        ring

/-- The finite family of bulk/wall assignments, optionally restricted to those with a wall mark. -/
@[expose] def robinWallLabels (n : ℕ) (requireWall : Bool) : Finset (Fin n → Bool) :=
  if requireWall then Finset.univ.erase (fun _ ↦ false) else Finset.univ

theorem sum_robinWallLabels_product (n : ℕ) (requireWall : Bool) (B H : ℝ) :
    (∑ wall ∈ robinWallLabels n requireWall, ∏ i : Fin n, if wall i then H else B) =
      if requireWall then (B + H) ^ n - B ^ n else (B + H) ^ n := by
  cases requireWall
  · simp only [robinWallLabels, Bool.false_eq_true, ite_false]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (t : Bool) ↦ if t then H else B)]
    simp [add_comm]
  · simpa only [robinWallLabels, ite_true] using sum_bulk_wall_choices n B H

/-- The sum over mark types is a binomial power. Requiring a wall mark removes precisely
the all-bulk power. -/
theorem robinOverlapChainSum_labels_le (A : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N ℓ : ℕ), 0 < N → 2 * |A| ≤ sqrt N → 0 < ℓ → (ℓ : ℝ) ≤ T * N →
      ∀ (S : Finset {i : ℤ // 0 ≤ i}) (x y : {i : ℤ // 0 ≤ i}) (n : ℕ)
        (D : Finset (Fin (n + 1) → Fin (ℓ + 1))), (∀ d ∈ D, (∑ e, (d e : ℕ)) = ℓ) →
      ∀ (a b h : ℝ), 0 < a → 0 ≤ b → 0 ≤ h → ∀ requireWall : Bool,
      let B := b * (1 + C * (1 + sqrt (π / a)))
      let H := h * (1 + C * harmonicSum ℓ)
      (∑ wall ∈ robinWallLabels n requireWall,
        robinOverlapChainSum (sqrt N / (sqrt N + A)) b h S x y D wall) ≤
        Real.exp (a * ℓ) * (C / ℓ * (n + 1 : ℝ) ^ 2) *
          (if requireWall then (B + H) ^ n - B ^ n else (B + H) ^ n) := by
  obtain ⟨C, hC, hchain⟩ := robinOverlapChainSum_le A hT
  refine ⟨C, hC, ?_⟩
  intro N ℓ hN hNA hℓ hshort S x y n D hD a b h ha hb hh requireWall B H
  have hC' : 0 ≤ C := zero_le_one.trans hC
  let F := Real.exp (a * ℓ) * (C / ℓ * (n + 1 : ℝ) ^ 2)
  have hF : 0 ≤ F := by unfold F; positivity
  calc
    _ ≤ ∑ wall ∈ robinWallLabels n requireWall, F * (∏ i : Fin n, if wall i then H else B) := by
      refine Finset.sum_le_sum fun wall _ ↦ (hchain N ℓ hN hNA hℓ hshort S x y n D hD a b h
        ha.le hb hh wall).trans (mul_le_mul_of_nonneg_left ?_ hF)
      apply Finset.prod_le_prod₀
      · intro i _
        exact Finset.sum_nonneg fun v _ ↦ mul_nonneg (Real.exp_nonneg _)
          (robinOverlapGapMass_nonneg hC' hb hh (wall i) v)
      · intro i _
        exact sum_discounted_robinOverlapGapMass_le ℓ hC' ha hb hh (wall i)
    _ = _ := by rw [← Finset.mul_sum, sum_robinWallLabels_product]

/-- The Robin overlap renewal estimate is uniform in the cutoff on the number of marks.
Requiring a wall mark retains one factor of the discounted wall mass. -/
theorem robinOverlapChainSum_orders_le (A : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ C G : ℝ, 1 ≤ C ∧ 0 ≤ G ∧ ∀ (N ℓ : ℕ), 0 < N → 2 * |A| ≤ sqrt N →
      0 < ℓ → (ℓ : ℝ) ≤ T * N →
      ∀ (S : Finset {i : ℤ // 0 ≤ i}) (x y : {i : ℤ // 0 ≤ i}) (r : ℕ)
        (D : (n : ℕ) → Finset (Fin (n + 1) → Fin (ℓ + 1))),
      (∀ n d, d ∈ D n → (∑ e, (d e : ℕ)) = ℓ) →
      ∀ (a b h : ℝ), 0 < a → 0 ≤ b → 0 ≤ h → ∀ requireWall : Bool,
      let B := b * (1 + C * (1 + sqrt (π / a)))
      let H := h * (1 + C * harmonicSum ℓ)
      B + H ≤ 1 / 2 →
      (∑ n ∈ Finset.range r, ∑ wall ∈ robinWallLabels n requireWall,
        robinOverlapChainSum (sqrt N / (sqrt N + A)) b h S x y (D n) wall) ≤
        Real.exp (a * ℓ) * (C * G / ℓ) * (if requireWall then H else 1) := by
  obtain ⟨C, hC, hlabels⟩ := robinOverlapChainSum_labels_le A hT
  obtain ⟨G, hG, horders⟩ := renewal_order_sum_le
  refine ⟨C, G, hC, hG, ?_⟩
  intro N ℓ hN hNA hℓ hshort S x y r D hD a b h ha hb hh requireWall B H hsmall
  have hC' : 0 ≤ C := zero_le_one.trans hC
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hH : 0 ≤ H := by
    have hsum : 0 ≤ harmonicSum ℓ := Finset.sum_nonneg fun _ _ ↦ by positivity
    dsimp [H]
    positivity
  let F := Real.exp (a * ℓ) * (C / ℓ)
  have hF : 0 ≤ F := by unfold F; positivity
  calc
    _ ≤ ∑ n ∈ Finset.range r, F * ((n + 1 : ℝ) ^ 2 *
        (if requireWall then (B + H) ^ n - B ^ n else (B + H) ^ n)) := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      simpa only [F, mul_assoc] using hlabels N ℓ hN hNA hℓ hshort S x y n (D n) (hD n) a b h
        ha hb hh requireWall
    _ ≤ F * (G * (if requireWall then H else 1)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (horders B H hB hH hsmall r requireWall) hF
    _ = _ := by dsimp [F]; ring

end HalfSpaceKPZ.Polymer

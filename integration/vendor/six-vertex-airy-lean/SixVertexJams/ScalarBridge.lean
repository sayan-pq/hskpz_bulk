import SixVertexJams.ProbeTransitionBounds
import SixVertexJams.ProbeBernstein
import SixVertexJams.ProbeSlopeTilt

/-!
# Finite scalar probe bridges
-/

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace SixVertexJams.Probe

noncomputable section

/-- Product mass of an event on one displacement fiber. -/
def endpointEventMass (W : Weights) (lam : ℝ) (n d : ℕ) (A : Set (Fin n → ℕ)) : ℝ := by
  classical
  exact ∑ x : StepVector n d, if x.val ∈ A then ∏ i, stepMass W lam (x.val i) else 0

/-- Law of the free probe walk conditioned on a prescribed displacement. -/
def scalarBridgeProbability (W : Weights) (lam : ℝ) (n d : ℕ) (A : Set (Fin n → ℕ)) : ℝ :=
  endpointEventMass W lam n d A / endpointMass W lam n d

theorem endpointEventMass_nonneg (W : Weights) {lam : ℝ} (hLam : 0 < lam)
    (n d : ℕ) (A : Set (Fin n → ℕ)) : 0 ≤ endpointEventMass W lam n d A := by
  classical
  unfold endpointEventMass
  apply Finset.sum_nonneg
  intro x _
  split_ifs
  · exact Finset.prod_nonneg fun i _ => (stepMass_pos W hLam (x.val i)).le
  · exact le_rfl

/-- The actual product measure of an event intersected with an endpoint fiber. -/
theorem probeProductMeasure_endpointEventMass (W : Weights) {lam : ℝ} (hLam : 0 < lam)
    (n d : ℕ) (A : Set (Fin n → ℕ)) :
    (probeProductMeasure W hLam n).real (A ∩ {x | (∑ i, x i) = d}) = endpointEventMass W lam n d A := by
  classical
  let f := fun (x : StepVector n d) => if x.val ∈ A then ({x.val} : Set (Fin n → ℕ)) else ∅
  have hf : A ∩ {x : Fin n → ℕ | (∑ i, x i) = d} = ⋃ x, f x := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hy, hD⟩
      exact ⟨⟨y, hD⟩, by simp [f, hy]⟩
    · rintro ⟨x, hx⟩
      by_cases hA : x.val ∈ A
      · have hy : y = x.val := by simpa [f, hA] using hx
        rw [hy]
        exact ⟨hA, x.prop⟩
      · simp [f, hA] at hx
  have hd : Pairwise (fun x y => Disjoint (f x) (f y)) := by
    intro x y hxy
    by_cases hx : x.val ∈ A <;> by_cases hy : y.val ∈ A <;> simp [f, hx, hy]
    exact fun h => hxy (Subtype.ext h)
  have hm : ∀ x, MeasurableSet (f x) := by
    intro x
    by_cases hx : x.val ∈ A <;> simp [f, hx]
  rw [hf, measureReal_iUnion_fintype hd hm]
  unfold endpointEventMass
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x.val ∈ A
  · simp [f, hx, probeProductMeasure_singleton W hLam]
  · simp [f, hx]

private theorem splitSigma_ext {l m d : ℕ}
    {x y : (e : Fin (d + 1)) × StepVector l e.val × StepVector m (d - e.val)}
    (h₁ : x.1 = y.1) (h₂ : x.2.1.val = y.2.1.val) (h₃ : x.2.2.val = y.2.2.val) : x = y := by
  rcases x with ⟨i, u, v⟩
  rcases y with ⟨j, a, b⟩
  change i = j at h₁
  subst j
  exact congrArg (Sigma.mk i) (Prod.ext (Subtype.ext h₂) (Subtype.ext h₃))

private def stepVectorSplit (l m d : ℕ) :
    StepVector (l + m) d ≃ (e : Fin (d + 1)) × StepVector l e.val × StepVector m (d - e.val) where
  toFun x := by
    let left := fun i : Fin l => x.val (Fin.castAdd m i)
    let right := fun i : Fin m => x.val (Fin.natAdd l i)
    have hSum : (∑ i, left i) + (∑ i, right i) = d := by
      change (∑ i, x.val (Fin.castAdd m i)) + (∑ i, x.val (Fin.natAdd l i)) = d
      rw [← Fin.sum_univ_add]
      exact x.prop
    have hL : (∑ i, left i) ≤ d := by omega
    have hR : (∑ i, right i) = d - (∑ i, left i) := by omega
    exact ⟨⟨∑ i, left i, Nat.lt_succ_of_le hL⟩, ⟨⟨left, rfl⟩, ⟨right, hR⟩⟩⟩
  invFun x := ⟨Fin.append x.2.1.val x.2.2.val, by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, x.2.1.prop, x.2.2.prop, Nat.add_sub_of_le (Nat.le_of_lt_succ x.1.isLt)]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact Fin.append_left _ _ j
    · exact Fin.append_right _ _ j
  right_inv x := by
    rcases x with ⟨e, ⟨x, y⟩⟩
    have hL : (fun i : Fin l => Fin.append x.val y.val (Fin.castAdd m i)) = x.val :=
      funext (Fin.append_left _ _)
    have hR : (fun i : Fin m => Fin.append x.val y.val (Fin.natAdd l i)) = y.val :=
      funext (Fin.append_right _ _)
    apply splitSigma_ext
    · apply Fin.ext
      change (∑ i : Fin l, Fin.append x.val y.val (Fin.castAdd m i)) = e.val
      simpa only [Fin.append_left] using x.prop
    · exact hL
    · exact hR

/-- Splitting a scalar bridge at a deterministic time gives a finite convolution
over the intermediate displacement. -/
theorem endpointEventMass_prefix_eq_convolution (W : Weights) (lam : ℝ) (l m d : ℕ)
    (A : Set (Fin l → ℕ)) :
    endpointEventMass W lam (l + m) d {x | (fun j => x (Fin.castAdd m j)) ∈ A} =
      ∑ e : Fin (d + 1), endpointEventMass W lam l e.val A * endpointMass W lam m (d - e.val) := by
  classical
  unfold endpointEventMass endpointMass
  rw [Fintype.sum_equiv (stepVectorSplit l m d) _
    (fun z => if z.2.1.val ∈ A then (∏ i, stepMass W lam (z.2.1.val i)) *
      (∏ i, stepMass W lam (z.2.2.val i)) else 0)]
  · rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro e _
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : x.val ∈ A <;> simp [h]
  · intro x
    simp only [Set.mem_setOf_eq, stepVectorSplit, Equiv.coe_fn_mk]
    change (if (fun j => x.val (Fin.castAdd m j)) ∈ A then ∏ i, stepMass W lam (x.val i) else 0) =
      if (fun j => x.val (Fin.castAdd m j)) ∈ A then
        (∏ i, stepMass W lam (x.val (Fin.castAdd m i))) *
          (∏ i, stepMass W lam (x.val (Fin.natAdd l i))) else 0
    rw [Fin.prod_univ_add (fun i => stepMass W lam (x.val i))]

theorem sum_endpointEventMass_le_productMeasure (W : Weights) {lam : ℝ} (hLam : 0 < lam)
    (l d : ℕ) (A : Set (Fin l → ℕ)) :
    (∑ e : Fin (d + 1), endpointEventMass W lam l e.val A) ≤ (probeProductMeasure W hLam l).real A := by
  let f := fun (e : Fin (d + 1)) => A ∩ {x : Fin l → ℕ | (∑ i, x i) = e.val}
  have hd : Pairwise (fun e₁ e₂ => Disjoint (f e₁) (f e₂)) := by
    intro e₁ e₂ hDiff
    apply Set.disjoint_left.mpr
    rintro x ⟨_, h₁⟩ ⟨_, h₂⟩
    exact hDiff (Fin.ext (h₁.symm.trans h₂))
  have hm : ∀ e, MeasurableSet (f e) := fun e => MeasurableSet.of_discrete
  simp only [← probeProductMeasure_endpointEventMass W hLam]
  rw [← measureReal_iUnion_fintype hd hm]
  exact measureReal_mono (iUnion_subset fun _ => Set.inter_subset_left)

/-- The first part of a bridge is dominated by the unconditioned walk, with
the exact ratio of transition bounds as its density constant. -/
theorem scalarBridgeProbability_prefix_le (W : Weights) {lam : ℝ} (hLam : 0 < lam)
    (l m d : ℕ) (hn : 0 < l + m) {U : ℝ} (hU : 0 ≤ U)
    (hEndpoint : ∀ e, endpointMass W lam m e ≤ U) (A : Set (Fin l → ℕ)) :
    scalarBridgeProbability W lam (l + m) d {x | (fun j => x (Fin.castAdd m j)) ∈ A} ≤
      U / endpointMass W lam (l + m) d * (probeProductMeasure W hLam l).real A := by
  unfold scalarBridgeProbability
  rw [endpointEventMass_prefix_eq_convolution, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (endpointMass_pos W hLam hn d).le
  calc
    _ ≤ ∑ e : Fin (d + 1), endpointEventMass W lam l e.val A * U :=
      Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hEndpoint _) (endpointEventMass_nonneg W hLam _ _ _)
    _ = U * ∑ e : Fin (d + 1), endpointEventMass W lam l e.val A := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_endpointEventMass_le_productMeasure W hLam l d A) hU

theorem scalarBridgeProbability_mono (W : Weights) {lam : ℝ} (hLam : 0 < lam) (n d : ℕ)
    {A B : Set (Fin n → ℕ)} (hAB : A ⊆ B) :
    scalarBridgeProbability W lam n d A ≤ scalarBridgeProbability W lam n d B := by
  unfold scalarBridgeProbability
  simp only [← probeProductMeasure_endpointEventMass W hLam, ← probeProductMeasure_sum_eq_endpointMass W hLam]
  exact div_le_div_of_nonneg_right (measureReal_mono (Set.inter_subset_inter_left _ hAB)) measureReal_nonneg

theorem scalarBridgeProbability_union_le (W : Weights) {lam : ℝ} (hLam : 0 < lam) (n d : ℕ)
    (A B : Set (Fin n → ℕ)) :
    scalarBridgeProbability W lam n d (A ∪ B) ≤
      scalarBridgeProbability W lam n d A + scalarBridgeProbability W lam n d B := by
  unfold scalarBridgeProbability
  simp only [← probeProductMeasure_endpointEventMass W hLam, ← probeProductMeasure_sum_eq_endpointMass W hLam]
  rw [Set.union_inter_distrib_right, ← add_div]
  exact div_le_div_of_nonneg_right (measureReal_union_le _ _) measureReal_nonneg

/-- The vector of increments in reverse order. -/
def reverseSteps {n : ℕ} (x : Fin n → ℕ) : Fin n → ℕ := x ∘ Fin.revPerm

private theorem reverseSteps_involutive (n : ℕ) : Function.Involutive (reverseSteps (n := n)) := by
  intro x
  funext i
  exact congrArg x (Fin.rev_rev i)

private theorem sum_reverseSteps {n : ℕ} (x : Fin n → ℕ) : (∑ i, reverseSteps x i) = ∑ i, x i :=
  Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)

private def stepVectorReverse (n d : ℕ) : StepVector n d ≃ StepVector n d :=
  Function.Involutive.toPerm (fun x : StepVector n d => ⟨reverseSteps x.val, (sum_reverseSteps x.val).trans x.prop⟩)
    (fun x => Subtype.ext (reverseSteps_involutive n x.val))

/-- The scalar bridge has the same law when its increments are reversed. -/
theorem scalarBridgeProbability_reverse (W : Weights) (lam : ℝ) (n d : ℕ) (A : Set (Fin n → ℕ)) :
    scalarBridgeProbability W lam n d {x | reverseSteps x ∈ A} = scalarBridgeProbability W lam n d A := by
  classical
  unfold scalarBridgeProbability endpointEventMass
  congr 1
  apply Fintype.sum_equiv (stepVectorReverse n d)
  intro x
  change (if reverseSteps x.val ∈ A then ∏ i, stepMass W lam (x.val i) else 0) =
    if reverseSteps x.val ∈ A then ∏ i, stepMass W lam (reverseSteps x.val i) else 0
  split_ifs
  · symm
    exact Fintype.prod_equiv Fin.revPerm _ _ (fun _ => rfl)
  · rfl

private theorem stepMass_tilt (W : Weights) {lam lam' : ℝ} (hLam : 0 < lam) (hLam' : 0 < lam')
    (d : ℕ) : stepMass W lam d = stepMass W lam' d * (stepNormalizer W lam' / stepNormalizer W lam) *
      Real.exp ((lam' - lam) * (d : ℝ)) := by
  change (if d = 0 then 1 else (W.c / W.b) ^ 2) * Real.exp (-lam * (d : ℝ)) / stepNormalizer W lam =
    ((if d = 0 then 1 else (W.c / W.b) ^ 2) * Real.exp (-lam' * (d : ℝ)) / stepNormalizer W lam') *
      (stepNormalizer W lam' / stepNormalizer W lam) * Real.exp ((lam' - lam) * (d : ℝ))
  have hE : Real.exp (-lam' * (d : ℝ)) * Real.exp ((lam' - lam) * (d : ℝ)) = Real.exp (-lam * (d : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← hE]
  field_simp [(stepNormalizer_pos W hLam).ne', (stepNormalizer_pos W hLam').ne']

private theorem product_stepMass_tilt (W : Weights) {lam lam' : ℝ} (hLam : 0 < lam) (hLam' : 0 < lam')
    {n d : ℕ} (x : StepVector n d) :
    (∏ i, stepMass W lam (x.val i)) =
      (∏ i, stepMass W lam' (x.val i)) * (stepNormalizer W lam' / stepNormalizer W lam) ^ n *
        Real.exp ((lam' - lam) * (d : ℝ)) := by
  simp only [stepMass_tilt W hLam hLam', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum, ← Finset.mul_sum, ← Nat.cast_sum, x.prop]

/-- Exponential tilting cancels on a displacement fiber. -/
theorem scalarBridgeProbability_tilt (W : Weights) {lam lam' : ℝ} (hLam : 0 < lam) (hLam' : 0 < lam')
    (n d : ℕ) (A : Set (Fin n → ℕ)) :
    scalarBridgeProbability W lam n d A = scalarBridgeProbability W lam' n d A := by
  classical
  let c := (stepNormalizer W lam' / stepNormalizer W lam) ^ n * Real.exp ((lam' - lam) * (d : ℝ))
  have hc : c ≠ 0 := (mul_pos (pow_pos (div_pos (stepNormalizer_pos W hLam') (stepNormalizer_pos W hLam)) _)
    (Real.exp_pos _)).ne'
  have hW (x : StepVector n d) : (∏ i, stepMass W lam (x.val i)) =
      (∏ i, stepMass W lam' (x.val i)) * c := by rw [product_stepMass_tilt W hLam hLam', ← mul_assoc]
  have hEvt : endpointEventMass W lam n d A = endpointEventMass W lam' n d A * c := by
    unfold endpointEventMass
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : x.val ∈ A <;> simp [h, hW]
  have hEnd : endpointMass W lam n d = endpointMass W lam' n d * c := by
    unfold endpointMass
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => hW x
  rw [scalarBridgeProbability, hEvt, hEnd, mul_div_mul_right _ _ hc]
  rfl

theorem scalarBridgeProbability_mono_on_fiber (W : Weights) {lam : ℝ} (hLam : 0 < lam) (n d : ℕ)
    {A B : Set (Fin n → ℕ)} (hAB : ∀ x : StepVector n d, x.val ∈ A → x.val ∈ B) :
    scalarBridgeProbability W lam n d A ≤ scalarBridgeProbability W lam n d B := by
  unfold scalarBridgeProbability
  simp only [← probeProductMeasure_endpointEventMass W hLam, ← probeProductMeasure_sum_eq_endpointMass W hLam]
  apply div_le_div_of_nonneg_right _ measureReal_nonneg
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro x ⟨hx, hD⟩
  exact ⟨hAB ⟨x, hD⟩ hx, hD⟩

/-- The difference between the partial displacement and the chord of slope `v`. -/
def chordPrefix {n : ℕ} (v : ℝ) (x : Fin n → ℕ) (r : ℕ) : ℝ :=
  centeredPrefix (zeroPadded (fun i (y : Fin n → ℕ) => (y i : ℝ) - v)) r x

/-- Uncentered partial displacement of a finite vector of increments. -/
def partialDisplacement {n : ℕ} (x : Fin n → ℕ) (r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range r, if hj : j < n then x ⟨j, hj⟩ else 0

theorem chordPrefix_eq_partialDisplacement {n : ℕ} (v : ℝ) (x : Fin n → ℕ) {r : ℕ}
    (hr : r ≤ n) : chordPrefix v x r = (partialDisplacement x r : ℝ) - (r : ℝ) * v := by
  unfold chordPrefix centeredPrefix partialDisplacement
  have hV : (∑ _ ∈ Finset.range r, v) = (r : ℝ) * v := by simp [nsmul_eq_mul]
  rw [Nat.cast_sum, ← hV, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < n := (Finset.mem_range.mp hj).trans_le hr
  simp only [zeroPadded, dif_pos hj']

def chordDeviationEvent (n : ℕ) (v u : ℝ) : Set (Fin n → ℕ) :=
  {x | ∃ r ≤ n, u < |chordPrefix v x r|}

private theorem chordPrefix_first {l m : ℕ} (v : ℝ) (x : Fin (l + m) → ℕ) {r : ℕ} (hr : r ≤ l) :
    chordPrefix v x r = chordPrefix v (fun j => x (Fin.castAdd m j)) r := by
  unfold chordPrefix centeredPrefix
  apply Finset.sum_congr rfl
  intro i hi
  have h₁ : i < l := (Finset.mem_range.mp hi).trans_le hr
  have h₂ : i < l + m := h₁.trans_le (Nat.le_add_right _ _)
  simp only [zeroPadded, dif_pos h₁, dif_pos h₂]
  rfl

private theorem chordPrefix_end {n d : ℕ} {v : ℝ} (x : StepVector n d) (hv : (d : ℝ) = (n : ℝ) * v) :
    chordPrefix v x.val n = 0 := by
  unfold chordPrefix centeredPrefix
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [zeroPadded, dif_pos (Fin.isLt _), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_sum, x.prop, hv, sub_self]

theorem chordPrefix_reverse {n : ℕ} (v : ℝ) (x : Fin n → ℕ) {r : ℕ} (hr : r ≤ n) :
    chordPrefix v (reverseSteps x) (n - r) = chordPrefix v x n - chordPrefix v x r := by
  cases n with
  | zero =>
    have hr0 : r = 0 := by omega
    simp [hr0, chordPrefix, centeredPrefix]
  | succ n =>
    let F := fun i : ℕ => zeroPadded (fun j (y : Fin (n + 1) → ℕ) => (y j : ℝ) - v) i x
    have hE : chordPrefix v (reverseSteps x) (n + 1 - r) = ∑ i ∈ Finset.range (n + 1 - r), F (n - i) := by
      unfold chordPrefix centeredPrefix
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < n + 1 := (Finset.mem_range.mp hi).trans_le (Nat.sub_le _ _)
      have hj' : n - i < n + 1 := Nat.lt_succ_of_le (Nat.sub_le _ _)
      simp only [F, zeroPadded, dif_pos hi', dif_pos hj', reverseSteps, Function.comp_apply]
      congr 2
      apply congrArg x
      apply Fin.ext
      simp [Fin.val_rev]
    rw [hE, ← Nat.Ico_zero_eq_range, Finset.sum_Ico_reflect F 0 (Nat.sub_le (n + 1) r), Nat.sub_zero,
      show n + 1 - (n + 1 - r) = r by omega]
    change _ = (∑ i ∈ Finset.range (n + 1), F i) - ∑ i ∈ Finset.range r, F i
    rw [← Finset.sum_range_add_sum_Ico F hr, add_sub_cancel_left]

theorem exists_productMeasure_chordDeviation_tail (W : Weights) {Theta : Set ℝ}
    (hTheta : IsCompact Theta) (hPos : Theta ⊆ Ioi 0) :
    ∃ c > 0, ∀ lam (hLamTheta : lam ∈ Theta) {n : ℕ}, 0 < n → ∀ u : ℝ, 0 ≤ u →
      (probeProductMeasure W (hPos hLamTheta) n).real (chordDeviationEvent n (stepMean W lam) u) ≤
        2 * Real.exp (-c * min (u ^ 2 / n) u) := by
  obtain ⟨C, hC, z0, hz0, hBounds⟩ := exists_stepCenteredLogMGF_bound_compact W hTheta hPos
  let c := min (1 / (4 * C)) (z0 / 2)
  refine ⟨c, lt_min (by positivity) (by positivity), ?_⟩
  intro lam hLamTheta n hn u hu
  cases n with
  | zero => omega
  | succ n =>
    let X := fun (j : Fin (n + 1)) (x : Fin (n + 1) → ℕ) => x j
    let μ := probeProductMeasure W (hPos hLamTheta) (n + 1)
    let Y := finiteCenteredSteps W (fun _ => lam) X
    have hInd : iIndepFun X μ := by
      exact iIndepFun_pi (X := fun _ : Fin (n + 1) => (id : ℕ → ℕ))
        (fun _ => measurable_id.aemeasurable)
    have hM : ∀ j, Measurable (X j) := fun _ => measurable_pi_apply _
    have hIndY : iIndepFun Y μ := iIndepFun_finiteCenteredSteps W _ X hInd
    have hMY : ∀ j, Measurable (Y j) := measurable_finiteCenteredSteps W _ X hM
    have hLaw (j : Fin (n + 1)) : IdentDistrib (X j) id μ (stepPMF W (hPos hLamTheta)).toMeasure := by
      refine ⟨(hM j).aemeasurable, measurable_id.aemeasurable, ?_⟩
      rw [Measure.map_id]
      exact (measurePreserving_eval (fun _ : Fin (n + 1) => (stepPMF W (hPos hLamTheta)).toMeasure) j).map_eq
    have hMoment := finiteCenteredSteps_mgf_bound W hPos hC.le hBounds
      (fun _ : Fin (n + 1) => lam) (fun _ => hLamTheta) X (by infer_instance) hLaw
    have hDom : chordDeviationEvent (n + 1) (stepMean W lam) u ⊆
        {x | ∃ j ≤ n, u ≤ |centeredPrefix Y (j + 1) x|} := by
      rintro x ⟨r, hr, hR⟩
      cases r with
      | zero =>
        have hU : u < 0 := by simpa [chordPrefix, centeredPrefix] using hR
        exact (not_lt_of_ge hu hU).elim
      | succ r => exact ⟨r, by omega, hR.le⟩
    rw [Nat.cast_succ]
    exact (measureReal_mono (μ := μ) hDom).trans (measure_max_centeredPrefix_abs_ge_le_bernstein
      Y hIndY hMY n hC hz0 hu (fun j z hz => (hMoment j z hz).1) (fun j z hz => (hMoment j z hz).2))

private theorem chordDeviation_on_fiber_subset {l m d : ℕ} {v u : ℝ} (hml : m ≤ l)
    (hv : (d : ℝ) = ((l + m : ℕ) : ℝ) * v) (x : StepVector (l + m) d)
    (hx : x.val ∈ chordDeviationEvent (l + m) v u) :
    x.val ∈ {y | (fun j => y (Fin.castAdd m j)) ∈ chordDeviationEvent l v u} ∪
      {y | (fun j => reverseSteps y (Fin.castAdd m j)) ∈ chordDeviationEvent l v u} := by
  obtain ⟨r, hr, hR⟩ := hx
  by_cases hl : r ≤ l
  · exact Or.inl ⟨r, hl, by rwa [← chordPrefix_first v x.val hl]⟩
  · have hRl : l + m - r ≤ l := by omega
    refine Or.inr ⟨l + m - r, hRl, ?_⟩
    rw [← chordPrefix_first v (reverseSteps x.val) hRl, chordPrefix_reverse v x.val hr,
      chordPrefix_end x hv, zero_sub, abs_neg]
    exact hR

private theorem scalarBridge_tail_bound_of_split (W : Weights) {lam : ℝ} (hLam : 0 < lam)
    {U L c u : ℝ} (hU : 0 < U) (hL : 0 < L) (hc : 0 < c)
    (l m d : ℕ) (hl : 0 < l) (hm : 0 < m) (hml : m ≤ l) (hlm : l ≤ m + 1)
    (hCenter : (d : ℝ) = ((l + m : ℕ) : ℝ) * stepMean W lam)
    (hUpper : ∀ e, Real.sqrt m * endpointMass W lam m e ≤ U)
    (hLower : L ≤ Real.sqrt ((l + m : ℕ) : ℝ) * endpointMass W lam (l + m) d)
    (hWalk : (probeProductMeasure W hLam l).real (chordDeviationEvent l (stepMean W lam) u) ≤
      2 * Real.exp (-c * min (u ^ 2 / l) u)) :
    scalarBridgeProbability W lam (l + m) d (chordDeviationEvent (l + m) (stepMean W lam) u) ≤
      (4 * (U * Real.sqrt 3 / L)) * Real.exp (-c * min (u ^ 2 / ((l + m : ℕ) : ℝ)) u) := by
  let v := stepMean W lam
  let A := chordDeviationEvent l v u
  let B : Set (Fin (l + m) → ℕ) := {x | (fun j => x (Fin.castAdd m j)) ∈ A}
  let R : Set (Fin (l + m) → ℕ) := {x | reverseSteps x ∈ B}
  have hn : 0 < l + m := by omega
  have hSqrtM : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have hSqrtN : 0 < Real.sqrt ((l + m : ℕ) : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hEnd : 0 < endpointMass W lam (l + m) d := endpointMass_pos W hLam hn d
  have hD : U / Real.sqrt m / endpointMass W lam (l + m) d ≤ U * Real.sqrt 3 / L := by
    have hN : ((l + m : ℕ) : ℝ) ≤ 3 * m := by exact_mod_cast (show l + m ≤ 3 * m by omega)
    have hScale := (Real.sqrt_le_sqrt hN).trans_eq (Real.sqrt_mul (by norm_num : 0 ≤ (3 : ℝ)) (m : ℝ))
    have hL' : L ≤ Real.sqrt 3 * Real.sqrt m * endpointMass W lam (l + m) d :=
      hLower.trans (mul_le_mul_of_nonneg_right hScale hEnd.le)
    have hFrac : U * L ≤ U * Real.sqrt 3 * (Real.sqrt m * endpointMass W lam (l + m) d) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hL' hU.le
    rw [div_div]
    exact (div_le_div_iff₀ (mul_pos hSqrtM hEnd) hL).mpr hFrac
  have hB : scalarBridgeProbability W lam (l + m) d B ≤ (U * Real.sqrt 3 / L) *
      (2 * Real.exp (-c * min (u ^ 2 / ((l + m : ℕ) : ℝ)) u)) := by
    have hFirst := scalarBridgeProbability_prefix_le W hLam l m d hn (div_nonneg hU.le hSqrtM.le)
      (fun e => (le_div_iff₀' hSqrtM).mpr (hUpper e)) A
    have hExp : Real.exp (-c * min (u ^ 2 / l) u) ≤
        Real.exp (-c * min (u ^ 2 / ((l + m : ℕ) : ℝ)) u) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hc.le)
      exact min_le_min_right _ (div_le_div_of_nonneg_left (sq_nonneg _)
        (by exact_mod_cast hl) (by exact_mod_cast (Nat.le_add_right l m)))
    exact hFirst.trans (mul_le_mul hD (hWalk.trans (mul_le_mul_of_nonneg_left hExp (by norm_num)))
      measureReal_nonneg (by positivity))
  have hMono := scalarBridgeProbability_mono_on_fiber W hLam (l + m) d
    (B := B ∪ R) (chordDeviation_on_fiber_subset hml hCenter)
  refine hMono.trans ((scalarBridgeProbability_union_le W hLam _ _ B R).trans ?_)
  rw [show scalarBridgeProbability W lam (l + m) d R = scalarBridgeProbability W lam (l + m) d B from
    scalarBridgeProbability_reverse W lam (l + m) d B]
  exact (add_le_add hB hB).trans_eq (by ring)

/-- Lemma 5.5(i), with constants uniform in the bridge size, endpoints and
original exponential tilt, for slopes in a fixed compact positive set. -/
theorem exists_scalarBridge_chordDeviation_tail (W : Weights) {S : Set ℝ} (hS : IsCompact S)
    (hPos : S ⊆ Ioi 0) :
    ∃ C > 0, ∃ c > 0, ∀ {lam : ℝ}, 0 < lam → ∀ {n : ℕ}, 0 < n → ∀ d : ℕ,
      (d : ℝ) / n ∈ S → ∀ u : ℝ, 0 ≤ u →
      scalarBridgeProbability W lam n d (chordDeviationEvent n ((d : ℝ) / n) u) ≤
        C * Real.exp (-c * min (u ^ 2 / n) u) := by
  let Theta := tiltForSlope W '' S
  have hTheta : IsCompact Theta := hS.image_of_continuousOn ((continuousOn_tiltForSlope W).mono hPos)
  have hThetaPos : Theta ⊆ Ioi 0 := by
    rintro _ ⟨v, hv, rfl⟩
    exact tiltForSlope_pos W (hPos hv)
  obtain ⟨U, hU, hUpper⟩ := exists_endpointMass_upper W hTheta hThetaPos
  obtain ⟨L, hL, hLower⟩ := exists_endpointMass_diag_lower W hTheta hThetaPos
  obtain ⟨c, hc, hWalk⟩ := exists_productMeasure_chordDeviation_tail W hTheta hThetaPos
  let C := 4 * (U * Real.sqrt 3 / L)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, c, hc, ?_⟩
  intro lam hLam n hn d hSlope u hu
  let v := (d : ℝ) / n
  let lam' := tiltForSlope W v
  have hCen : stepMean W lam' = v := stepMean_tiltForSlope W (hPos hSlope)
  have hLamTheta : lam' ∈ Theta := mem_image_of_mem _ hSlope
  have hLam' : 0 < lam' := hThetaPos hLamTheta
  have hd : (d : ℝ) = (n : ℝ) * stepMean W lam' := by
    rw [hCen]
    change (d : ℝ) = (n : ℝ) * ((d : ℝ) / n)
    rw [mul_comm, div_mul_cancel₀ _ (by exact_mod_cast hn.ne')]
  rw [scalarBridgeProbability_tilt W hLam hLam']
  change scalarBridgeProbability W lam' n d (chordDeviationEvent n v u) ≤ _
  rw [← hCen]
  by_cases hOne : n = 1
  · have hZero : scalarBridgeProbability W lam' n d (chordDeviationEvent n (stepMean W lam') u) ≤
        scalarBridgeProbability W lam' n d ∅ := by
      apply scalarBridgeProbability_mono_on_fiber W hLam' n d
      rintro x ⟨r, hr, hR⟩
      rcases (show r = 0 ∨ r = n by omega) with rfl | rfl
      · have hB : u < 0 := by simpa [chordPrefix, centeredPrefix] using hR
        exact (not_lt_of_ge hu hB).elim
      · rw [chordPrefix_end x hd, abs_zero] at hR
        exact (not_lt_of_ge hu hR).elim
    have hEmpty : scalarBridgeProbability W lam' n d ∅ = 0 := by
      classical
      simp [scalarBridgeProbability, endpointEventMass]
    rw [hEmpty] at hZero
    exact hZero.trans (by positivity)
  · let l := (n + 1) / 2
    let m := n - l
    have hEq : l + m = n := by dsimp [l, m]; omega
    have hl : 0 < l := by dsimp [l]; omega
    have hm : 0 < m := by dsimp [l, m]; omega
    have hml : m ≤ l := by dsimp [l, m]; omega
    have hlm : l ≤ m + 1 := by dsimp [l, m]; omega
    have hCen' : (d : ℝ) = ((l + m : ℕ) : ℝ) * stepMean W lam' := by simpa only [hEq] using hd
    have hL' : L ≤ Real.sqrt ((l + m : ℕ) : ℝ) * endpointMass W lam' (l + m) d := by
      simpa only [hEq] using hLower lam' hLamTheta hn hd
    have hTail := scalarBridge_tail_bound_of_split W hLam' hU hL hc l m d hl hm hml hlm hCen'
      (hUpper lam' hLamTheta m) hL' (hWalk lam' hLamTheta hl u hu)
    let P (k : ℕ) : Prop :=
      scalarBridgeProbability W lam' k d (chordDeviationEvent k (stepMean W lam') u) ≤
        C * Real.exp (-c * min (u ^ 2 / k) u)
    change P n
    exact Eq.mp (congrArg P hEq) hTail

end

end SixVertexJams.Probe

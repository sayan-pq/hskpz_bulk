module

public import HalfSpaceKPZ.Polymer.WalkKernelCells
import HalfSpaceKPZ.Polymer.RobinOverlapBounds
import HalfSpaceKPZ.Polymer.RobinRenewal
import HalfSpaceKPZ.Polymer.GammaTailFactor

/-! # Uniform transition bounds for all three walk kernels -/

public section

open Real

namespace HalfSpaceKPZ.Polymer

theorem reflectedTiltedTransition_eq_zero_of_negative (m : ℝ) (n : ℕ) (i j : ℤ)
    (h : i < 0 ∨ j < 0) : reflectedTiltedTransition m n i j = 0 := by
  rw [reflectedTiltedTransition]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  split
  · rename_i hend
    let p : Site := (i, 0)
    have hp : position p = i := by simp [p, position]
    have hpj : position (endpoint p (List.ofFn w)) = j := by
      rw [← walkEnd_eq_position_endpoint, hp, hend]
    have hm : wordMass .reflected (position p) (List.ofFn w) = 0 := by
      rcases h with hi | hj
      · exact wordMass_eq_zero_of_visits_inadmissible (start_mem_vertices p _)
          (by simpa [hp, admissiblePosition] using not_le.mpr hi)
      · exact wordMass_eq_zero_of_visits_inadmissible (endpoint_mem_vertices p _)
          (by simpa [hpj, admissiblePosition] using not_le.mpr hj)
    rw [hp] at hm
    rw [hm, zero_mul]
  · rfl

theorem walkModelTransition_nonneg {m : ℝ} (hm : 0 ≤ m) (kind : WalkKind)
    (d : ℕ) (i j : ℤ) : 0 ≤ walkModelTransition kind m d i j := by
  cases kind with
  | reflected => exact reflectedTiltedTransition_nonneg hm d i j
  | full =>
    rw [walkModelTransition, walkTransitionMass_full]
    exact simpleWalkMass_nonneg _ _
  | killed =>
    rw [walkModelTransition, walkTransitionMass]
    refine Finset.sum_nonneg (fun w _ ↦ ?_)
    split
    · exact wordMass_nonneg ..
    · rfl

/-- A common Gaussian envelope for full-space, killed, and Robin transitions. -/
theorem walkModelTransition_le_gaussian (A : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ G : ℝ, 0 < G ∧ ∀ (N d : ℕ), 0 < N → 2 * |A| ≤ sqrt N → 0 < d →
      (d : ℝ) ≤ T * N → ∀ (kind : WalkKind) (i j : ℤ),
      walkModelTransition kind (sqrt N / (sqrt N + A)) d i j ≤
        G / sqrt d * exp (-((j - i : ℤ) : ℝ) ^ 2 / (4 * d)) := by
  obtain ⟨G₀, hG₀, hfull⟩ := simpleWalkMass_le_gaussian
  obtain ⟨G₁, hG₁, hreflected⟩ := reflectedTiltedTransition_le_gaussian A hT
  refine ⟨max G₀ G₁, hG₀.trans_le (le_max_left ..), fun N d hN hA hd hdT kind i j ↦ ?_⟩
  have hwiden (G : ℝ) (h : G ≤ max G₀ G₁) :
      G / sqrt d * exp (-((j - i : ℤ) : ℝ) ^ 2 / (4 * d)) ≤
        max G₀ G₁ / sqrt d * exp (-((j - i : ℤ) : ℝ) ^ 2 / (4 * d)) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h (sqrt_nonneg _)) (exp_nonneg _)
  cases kind with
  | full =>
    rw [walkModelTransition, walkTransitionMass_full]
    exact (hfull d hd _).trans (hwiden _ (le_max_left ..))
  | killed =>
    rw [walkModelTransition]
    by_cases hi : i ≤ 0
    · rw [walkTransitionMass_killed_eq_zero_of_start_nonpos hi]
      positivity
    by_cases hj : j ≤ 0
    · rw [walkTransitionMass_killed_eq_zero_of_end_nonpos _ hj]
      positivity
    rw [walkTransitionMass_killed_nonneg (le_of_lt (not_le.mp hi)) (le_of_lt (not_le.mp hj))]
    exact (sub_le_self _ (simpleWalkMass_nonneg ..)).trans
      ((hfull d hd _).trans (hwiden _ (le_max_left ..)))
  | reflected =>
    rw [walkModelTransition]
    by_cases hi : 0 ≤ i
    · by_cases hj : 0 ≤ j
      · exact (hreflected N d hN hA hd hdT i j hi hj).trans (hwiden _ (le_max_right ..))
      · rw [reflectedTiltedTransition_eq_zero_of_negative _ _ _ _ (Or.inr (not_le.mp hj))]
        positivity
    · rw [reflectedTiltedTransition_eq_zero_of_negative _ _ _ _ (Or.inl (not_le.mp hi))]
      positivity

private theorem walkModelTransition_sq_zero_le (kind : WalkKind) (m : ℝ) (i j : ℤ) :
    walkModelTransition kind m 0 i j ^ 2 ≤ if i = j then 1 else 0 := by
  cases kind with
  | reflected =>
    rw [walkModelTransition, reflectedTiltedTransition_zero]
    by_cases h : i = j <;> by_cases hj : 0 ≤ j <;> simp [h, hj]
  | full => rw [walkModelTransition, walkTransitionMass_zero]; simp [terminalMass, apply_ite₂]
  | killed =>
    rw [walkModelTransition, walkTransitionMass_zero]
    by_cases h : 0 < i <;> simp [terminalMass, h, apply_ite₂]; split_ifs <;> norm_num

/-- The squared transitions have an inverse-duration point bound and two
inverse-square-root marginal bounds. The marginals also cover zero-duration gaps. -/
theorem walkModelTransition_sq_bounds (A : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N d : ℕ), 0 < N → 2 * |A| ≤ sqrt N → (d : ℝ) ≤ T * N →
      ∀ (kind : WalkKind),
      let K := walkModelTransition kind (sqrt N / (sqrt N + A)) d
      (∀ i j, 0 < d → K i j ^ 2 ≤ C / d) ∧
      ∀ (S : Finset ℤ) (i : ℤ),
        (∑ j ∈ S, K i j ^ 2) ≤ (if d = 0 then 1 else C / sqrt d) ∧
        (∑ j ∈ S, K j i ^ 2) ≤ (if d = 0 then 1 else C / sqrt d) := by
  obtain ⟨G, hG, hbound⟩ := walkModelTransition_le_gaussian A hT
  let C := max 1 (G ^ 2 * (1 + sqrt (2 * π)))
  have hC : 1 ≤ C := le_max_left ..
  have hG₂ : G ^ 2 ≤ C := by
    have h := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (a := (1 : ℝ)) (sqrt_nonneg (2 * π))) (sq_nonneg G)
    exact (by simpa only [mul_one] using h : G ^ 2 ≤ G ^ 2 * (1 + sqrt (2 * π))).trans (le_max_right ..)
  refine ⟨C, hC, ?_⟩
  intro N d hN hA hdT kind K
  have hN₀ : 0 < sqrt (N : ℝ) := sqrt_pos.2 (by exact_mod_cast hN)
  have hm : 0 ≤ sqrt N / (sqrt N + A) := div_nonneg hN₀.le (by linarith [neg_abs_le A])
  have hpos (i j : ℤ) : 0 ≤ K i j := walkModelTransition_nonneg hm kind d i j
  constructor
  · intro i j hd
    have h : K i j ≤ G / sqrt d := (hbound N d hN hA hd hdT kind i j).trans
      (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
    calc
      _ ≤ (G / sqrt d) ^ 2 := pow_le_pow_left₀ (hpos i j) h _
      _ = G ^ 2 / d := by rw [div_pow, sq_sqrt (Nat.cast_nonneg d)]
      _ ≤ _ := div_le_div_of_nonneg_right hG₂ (Nat.cast_nonneg _)
  · intro S i
    by_cases hd : d = 0
    · subst d
      simp only [ite_true]
      have hrow (j : ℤ) : K i j ^ 2 ≤ if j = i then 1 else 0 := by
        simpa only [eq_comm] using walkModelTransition_sq_zero_le kind (sqrt N / (sqrt N + A)) i j
      have hcol (j : ℤ) : K j i ^ 2 ≤ if j = i then 1 else 0 :=
        walkModelTransition_sq_zero_le kind (sqrt N / (sqrt N + A)) j i
      have hs : (∑ j ∈ S, if j = i then (1 : ℝ) else 0) ≤ 1 := by
        classical
        rw [Finset.sum_ite_eq']
        split_ifs <;> norm_num
      exact ⟨(Finset.sum_le_sum fun j _ ↦ hrow j).trans hs,
        (Finset.sum_le_sum fun j _ ↦ hcol j).trans hs⟩
    · simp only [ite_eq_right hd]
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero hd
      have hw : G ^ 2 * (1 + sqrt (2 * π)) / sqrt d ≤ C / sqrt d :=
        div_le_div_of_nonneg_right (le_max_right ..) (sqrt_nonneg _)
      refine ⟨(sum_sq_le_of_gaussian S i hd1 _ (fun j _ ↦ hpos i j) ?_).trans hw,
        (sum_sq_le_of_gaussian S i hd1 _ (fun j _ ↦ hpos j i) ?_).trans hw⟩
      · exact fun j _ ↦ hbound N d hN hA (Nat.pos_of_ne_zero hd) hdT kind i j
      · intro j _
        have hsym : ((i - j : ℤ) : ℝ) ^ 2 = ((j - i : ℤ) : ℝ) ^ 2 := by push_cast; ring
        simpa only [hsym] using hbound N d hN hA (Nat.pos_of_ne_zero hd) hdT kind j i

private theorem walkModelEndpointFactor_sq_le (N : ℕ) (kind : WalkKind) (q : Site) :
    walkModelEndpointFactor N kind q ^ 2 ≤ N := by
  rw [walkModelEndpointFactor]
  split
  · rw [sq_sqrt (Nat.cast_nonneg N)]
  · rw [div_pow, sq_sqrt (Nat.cast_nonneg N)]
    linarith [Nat.cast_nonneg (α := ℝ) N]

/-- Reindex any chosen set of walk cells by gaps and positions. The set of
admissible gaps can retain additional restrictions on the chosen cells. -/
theorem sum_normalizedWalkLegProduct_sq_le_markedKernelChains {N k : ℕ} (hN : 0 < N)
    (kind : WalkKind) (K : ℕ → ℤ → ℤ → ℝ) (terminalFactor : ℝ)
    (hFactor : terminalFactor ^ 2 ≤ N) {p q : Site} (hpq : time p ≤ time q)
    (V : Finset (Fin k → Site)) (hV : V ⊆ walkKernelTuples kind p q k)
    (D : Finset (Fin (k + 1) → Fin (stepCount p q + 1)))
    (hD : ∀ v ∈ V, ∀ d : Fin (k + 1) → Fin (stepCount p q + 1),
      (∀ e, (d e : ℕ) = markGap (time p) (time q) v e) → d ∈ D) :
    let S := (robinDepartureUniverse p q).image position
    let b := bulkWalkNoiseCoefficient N ^ 2
    let G (v : Fin k → Site) :=
      let marks := List.ofFn v
      normalizedWalkLegProduct N terminalFactor K
        (time q - marks.foldl (fun _ u ↦ time u) (time p)).toNat
        (position p) (position q) (relativeMarks (time p) marks)
    (∑ v ∈ V, ((noiseCellCoefficient N) ^ k * G v) ^ 2) ≤
      N * ∑ d ∈ D, ∑ z : Fin k → ↥S,
        markedKernelChain (fun e x y ↦ K (d e) x y ^ 2) (fun _ _ ↦ b)
          (position p) (position q) (fun e ↦ (z e).val) := by
  classical
  intro S b G
  let g (t : (Fin (k + 1) → Fin (stepCount p q + 1)) × (Fin k → ↥S)) :=
    markedKernelChain (fun e x y ↦ K (t.1 e) x y ^ 2) (fun _ _ ↦ b)
      (position p) (position q) (fun e ↦ (t.2 e).val)
  have hwindow (v : ↥V) (j : Fin k) : time p ≤ time (v.val j) ∧ time (v.val j) < time q :=
    let h := (mem_walkKernelTuples.1 (hV v.property)).2.2 j
    ⟨h.1, h.2.1⟩
  have horder (v : ↥V) : StrictMono (fun j ↦ time (v.val j)) :=
    (mem_walkKernelTuples.1 (hV v.property)).2.1
  have hsum (v : ↥V) : (∑ e, markGap (time p) (time q) v.val e) = stepCount p q :=
    sum_markGap hpq (horder v) (hwindow v)
  let d (v : ↥V) (e : Fin (k + 1)) : Fin (stepCount p q + 1) :=
    ⟨markGap (time p) (time q) v.val e, Nat.lt_succ_of_le ((Finset.single_le_sum
      (f := markGap (time p) (time q) v.val) (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ e)).trans_eq (hsum v))⟩
  let z (v : ↥V) (j : Fin k) : ↥S :=
    ⟨position (v.val j), Finset.mem_image_of_mem _ ((mem_walkKernelTuples.1 (hV v.property)).1 j)⟩
  let enc (v : ↥V) := (d v, z v)
  have hinj : Function.Injective enc := by
    intro v w h
    apply Subtype.ext
    funext e
    have ht := markTimes_eq_of_markGap_eq
      (markTimes_mono_adjacent hpq (horder v) (hwindow v))
      (markTimes_mono_adjacent hpq (horder w) (hwindow w))
      (fun j ↦ congrArg (fun t ↦ (t.1 j : ℕ)) h)
    have htime : time (v.val e) = time (w.val e) := by
      simpa only [markTimes, Fin.cons_succ, Fin.snoc_castSucc] using congrFun ht e.castSucc.succ
    have hpos : position (v.val e) = position (w.val e) :=
      congrArg (fun t ↦ (t.2 e : ℤ)) h
    rw [← time_position_coordinates (v.val e), htime, hpos, time_position_coordinates]
  have henc (v : ↥V) : enc v ∈ D ×ˢ Finset.univ :=
    Finset.mem_product.mpr ⟨hD v.val v.property (d v) (fun _ ↦ rfl), Finset.mem_univ _⟩
  have hg (t) : 0 ≤ g t := by
    unfold g markedKernelChain
    exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
  have hterm (v : ↥V) :
      ((noiseCellCoefficient N) ^ k * G v.val) ^ 2 ≤ N * g (enc v) := by
    have hs := scaled_normalizedWalkLegProduct_eq_noise_coefficients hN terminalFactor
      K (time q - (List.ofFn v.val).foldl (fun _ u ↦ time u) (time p)).toNat
      (position p) (position q) (relativeMarks (time p) (List.ofFn v.val))
    change ((noiseCellCoefficient N) ^ k * normalizedWalkLegProduct N _ K _ _ _ _) ^ 2 ≤ _
    rw [show (relativeMarks (time p) (List.ofFn v.val)).length = k by
      rw [relativeMarks_ofFn (time p) (time q), List.length_ofFn]] at hs
    rw [hs, mul_pow, mul_pow, pow_right_comm (bulkWalkNoiseCoefficient N) k 2,
      ← last_markGap, relativeMarks_ofFn (time p) (time q), walkLegProduct_sq_eq_prod]
    have heq : g (enc v) = b ^ k *
        ∏ e : Fin (k + 1), K (markGap (time p) (time q) v.val e)
          (Fin.cons (α := fun _ ↦ ℤ) (position p) (Fin.snoc (α := fun _ ↦ ℤ) (fun j ↦ position (v.val j))
            (position q)) e.castSucc)
          (Fin.cons (α := fun _ ↦ ℤ) (position p) (Fin.snoc (α := fun _ ↦ ℤ) (fun j ↦ position (v.val j))
            (position q)) e.succ) ^ 2 := by
      simp only [g, enc, markedKernelChain, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_comm _ _
    rw [mul_assoc, ← heq]
    exact mul_le_mul_of_nonneg_right hFactor (hg _)
  calc
    _ = ∑ v : ↥V, ((noiseCellCoefficient N) ^ k * G v.val) ^ 2 :=
      (Finset.sum_coe_sort _ _).symm
    _ ≤ ∑ t ∈ D ×ˢ Finset.univ, N * g t := by
      apply Finset.sum_le_sum_of_injOn enc hinj.injOn _ (fun v _ ↦ hterm v)
        (fun t _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hg t))
      intro t ht
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ht
      exact henc v
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_product]

/-- The reindexing estimate for the original three polymer walk models. -/
theorem sum_walkTupleKernel_sq_le_markedKernelChains {N k : ℕ} (hN : 0 < N)
    (kind : WalkKind) (m : ℝ) {p q : Site} (hpq : time p ≤ time q)
    (V : Finset (Fin k → Site)) (hV : V ⊆ walkKernelTuples kind p q k)
    (D : Finset (Fin (k + 1) → Fin (stepCount p q + 1)))
    (hD : ∀ v ∈ V, ∀ d : Fin (k + 1) → Fin (stepCount p q + 1),
      (∀ e, (d e : ℕ) = markGap (time p) (time q) v e) → d ∈ D) :
    let S := (robinDepartureUniverse p q).image position
    let K := walkModelTransition kind m
    let b := bulkWalkNoiseCoefficient N ^ 2
    (∑ v ∈ V, ((noiseCellCoefficient N) ^ k * walkTupleKernel N kind m p q v) ^ 2) ≤
      N * ∑ d ∈ D, ∑ z : Fin k → ↥S,
        markedKernelChain (fun e x y ↦ K (d e) x y ^ 2) (fun _ _ ↦ b)
          (position p) (position q) (fun e ↦ (z e).val) :=
  sum_normalizedWalkLegProduct_sq_le_markedKernelChains hN kind (walkModelTransition kind m)
    (walkModelEndpointFactor N kind q) (walkModelEndpointFactor_sq_le N kind q) hpq V hV D hD

theorem walkBulkGapMass_le {C T : ℝ} (hC : 0 ≤ C) (hT : 0 < T)
    {N k : ℕ} (hN : 0 < N) (hk : (k : ℝ) ≤ T * N) :
    (bulkWalkNoiseCoefficient N ^ 2) * (1 + C * (1 + sqrt (π / (((k : ℝ) + 1) / N)))) ≤
      (((1 + C) * sqrt (T + 1) + C * sqrt π) / 2) / sqrt ((k : ℝ) + 1) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hsn : 0 < sqrt (N : ℝ) := sqrt_pos.2 hn
  have hs : 0 < sqrt ((k : ℝ) + 1) := sqrt_pos.2 (by positivity)
  have hk' : (k : ℝ) + 1 ≤ (T + 1) * N := by
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hsmall : sqrt ((k : ℝ) + 1) ≤ sqrt (T + 1) * sqrt N := by
    rw [← sqrt_mul (by positivity : 0 ≤ T + 1)]
    exact sqrt_le_sqrt hk'
  have hroot : sqrt (π / (((k : ℝ) + 1) / N)) = sqrt π * sqrt N / sqrt ((k : ℝ) + 1) := by
    rw [div_div_eq_mul_div, sqrt_div (by positivity), sqrt_mul pi_pos.le]
  have hb : bulkWalkNoiseCoefficient N ^ 2 = 1 / (2 * sqrt N) := by
    rw [bulkWalkNoiseCoefficient, inv_pow, sq_sqrt (by positivity), one_div]
  rw [hb, hroot]
  calc
    _ = (1 + C) / (2 * sqrt N) + (C * sqrt π / 2) / sqrt ((k : ℝ) + 1) := by
      field_simp [hs.ne', hsn.ne']
      ring
    _ ≤ ((1 + C) * sqrt (T + 1) / 2) / sqrt ((k : ℝ) + 1) +
        (C * sqrt π / 2) / sqrt ((k : ℝ) + 1) := by
      apply add_le_add_left
      apply (div_le_div_iff₀ (by positivity) hs).2
      nlinarith [mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 1 + C by positivity)]
    _ = _ := by ring

private theorem walkBulkChainBounds {ℓ k : ℕ} {C b : ℝ} (hCpos : 0 < C) (hℓ : 0 < (ℓ : ℝ))
    (hb : 0 ≤ b) (S : Finset ℤ) (K : ℕ → ℤ → ℤ → ℝ) (w : Fin (ℓ + 1) → ℝ)
    (hbound : ∀ d : Fin (ℓ + 1),
      (∀ i j, 0 < (d : ℕ) → K d i j ^ 2 ≤ C / (d : ℕ)) ∧
      ∀ (S' : Finset ℤ) (i : ℤ),
        (∑ j ∈ S', K d i j ^ 2) ≤ (if (d : ℕ) = 0 then 1 else C / sqrt (d : ℕ)) ∧
        (∑ j ∈ S', K d j i ^ 2) ≤ (if (d : ℕ) = 0 then 1 else C / sqrt (d : ℕ)))
    (hw : ∀ d, w d = robinOverlapGapMass C b 0 false d)
    (D : Finset (Fin (k + 1) → Fin (ℓ + 1)))
    (hD : ∀ d ∈ D, ∑ e, (d e : ℕ) = ℓ) :
    (∀ (d : Fin (ℓ + 1)) (i : ℤ),
      (∑ j : ↥S, K d i j.val ^ 2 * b) ≤ w d ∧
      (∑ j : ↥S, K d j.val i ^ 2 * b) ≤ w d) ∧
    (∀ d ∈ D, ∀ e, (∀ j, d j ≤ d e) → ∀ i j, K (d e) i j ^ 2 ≤ C * ((k : ℝ) + 1) / ℓ) := by
  have hrows (d : Fin (ℓ + 1)) (i : ℤ) :
      (∑ j : ↥S, K d i j.val ^ 2 * b) ≤ w d ∧
      (∑ j : ↥S, K d j.val i ^ 2 * b) ≤ w d := by
    rw [Finset.sum_coe_sort S (fun j ↦ K d i j ^ 2 * b),
      Finset.sum_coe_sort S (fun j ↦ K d j i ^ 2 * b), ← Finset.sum_mul, ← Finset.sum_mul]
    have h := (hbound d).2 S i
    have hw' : (if (d : ℕ) = 0 then 1 else C / sqrt (d : ℕ)) * b = w d := by
      rw [hw, robinOverlapGapMass]
      split <;> simp [mul_comm]
    exact ⟨(mul_le_mul_of_nonneg_right h.1 hb).trans_eq hw',
      (mul_le_mul_of_nonneg_right h.2 hb).trans_eq hw'⟩
  have hgap (d : Fin (k + 1) → Fin (ℓ + 1)) (hd : d ∈ D) (e : Fin (k + 1))
      (he : ∀ j, d j ≤ d e) (i j : ℤ) : K (d e) i j ^ 2 ≤ C * ((k : ℝ) + 1) / ℓ := by
    have hlength : ℓ ≤ (k + 1) * (d e : ℕ) := by
      calc
        ℓ = ∑ j, (d j : ℕ) := (hD _ hd).symm
        _ ≤ ∑ j : Fin (k + 1), (d e : ℕ) := Finset.sum_le_sum fun j _ ↦ he j
        _ = _ := by simp
    have hℓnat : 0 < ℓ := by exact_mod_cast hℓ
    have hdpos : 0 < (d e : ℕ) := by
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz, hℓnat.ne'] at hlength
    have hdpos' : 0 < ((d e : ℕ) : ℝ) := by exact_mod_cast hdpos
    have hcast : (ℓ : ℝ) ≤ ((k : ℝ) + 1) * (d e : ℕ) := by exact_mod_cast hlength
    refine ((hbound (d e)).1 i j hdpos).trans ?_
    exact (div_le_div_iff₀ hdpos' hℓ).2 (by nlinarith [mul_le_mul_of_nonneg_left hcast hCpos.le])
  exact ⟨hrows, hgap⟩

/-- The squared bulk chaos coefficients are summable uniformly in order
whenever the transition squares obey the point and marginal bounds. -/
theorem sum_normalizedWalkLegProduct_sq_le_gamma_of_transition_bounds {C t T : ℝ}
    (hCpos : 0 < C) (ht : 0 < t) (hT : 0 < T) :
    ∃ B : ℝ, 0 < B ∧ ∀ (N : ℕ), 0 < N →
      ∀ (kind : WalkKind) (p q : Site), time p ≤ time q →
        t * N ≤ (stepCount p q : ℝ) → (stepCount p q : ℝ) ≤ T * N →
        ∀ (K : ℕ → ℤ → ℤ → ℝ) (terminalFactor : ℝ), terminalFactor ^ 2 ≤ N →
        (∀ d : Fin (stepCount p q + 1),
          (∀ i j, 0 < (d : ℕ) → K d i j ^ 2 ≤ C / (d : ℕ)) ∧
          ∀ (S : Finset ℤ) (i : ℤ),
            (∑ j ∈ S, K d i j ^ 2) ≤ (if (d : ℕ) = 0 then 1 else C / sqrt (d : ℕ)) ∧
            (∑ j ∈ S, K d j i ^ 2) ≤ (if (d : ℕ) = 0 then 1 else C / sqrt (d : ℕ))) →
        ∀ k : ℕ,
        (∑ v ∈ walkKernelTuples kind p q k,
          let marks := List.ofFn v
          ((noiseCellCoefficient N) ^ k * normalizedWalkLegProduct N terminalFactor K
            (time q - marks.foldl (fun _ u ↦ time u) (time p)).toNat
            (position p) (position q) (relativeMarks (time p) marks)) ^ 2) ≤
          B ^ (k + 1) / Gamma (((k : ℝ) + 1) / 2) := by
  let E := exp T
  let D₀ := ((1 + C) * sqrt (T + 1) + C * sqrt π) / 2
  obtain ⟨B, hB, hgamma⟩ := exists_gamma_denominator_bound
    (C := E * C / t) (D := D₀) (E := E) (by positivity) (by positivity) (by positivity)
  refine ⟨B, hB, fun N hN kind p q hpq htℓ hTℓ K terminalFactor hFactor hbound k ↦ ?_⟩
  by_cases hlarge : stepCount p q < k
  · rw [walkKernelTuples_eq_empty_of_stepCount_lt hlarge, Finset.sum_empty]
    exact div_nonneg (by positivity) (Gamma_pos_of_pos (by positivity)).le
  let ℓ := stepCount p q
  let S := (robinDepartureUniverse p q).image position
  let b := bulkWalkNoiseCoefficient N ^ 2
  let a := ((k : ℝ) + 1) / N
  let D := robinFixedLengthGaps k ℓ
  let w (d : Fin (ℓ + 1)) := robinOverlapGapMass C b 0 false d
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast hN
  have hℓ : 0 < (ℓ : ℝ) := (mul_pos ht hN₀).trans_le htℓ
  have ha : 0 < a := by positivity
  have hb : 0 ≤ b := sq_nonneg _
  have hD (d : Fin (k + 1) → Fin (ℓ + 1)) (hd : d ∈ D) :
      ∑ e, (d e : ℕ) = ℓ := (Finset.mem_filter.mp hd).2
  have hD' (v : Fin k → Site) (hv : v ∈ walkKernelTuples kind p q k)
      (d : Fin (k + 1) → Fin (ℓ + 1)) (hd : ∀ e, (d e : ℕ) = markGap (time p) (time q) v e) :
      d ∈ D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp_rw [hd]
    exact sum_markGap hpq (mem_walkKernelTuples.1 hv).2.1
      (fun j ↦ ⟨((mem_walkKernelTuples.1 hv).2.2 j).1, ((mem_walkKernelTuples.1 hv).2.2 j).2.1⟩)
  obtain ⟨hrows, hgap⟩ := walkBulkChainBounds hCpos hℓ hb S K w hbound (fun _ ↦ rfl) D hD
  have hmass := sum_markedKernelChains_fixedLength_le S D (fun d i j ↦ K d i j ^ 2)
    (fun _ _ ↦ b) (fun _ ↦ w) (C := C * ((k : ℝ) + 1) / ℓ) (a := a)
    (by positivity) ha.le hD (fun _ _ _ ↦ sq_nonneg _) (fun _ _ ↦ hb)
    (fun _ d ↦ robinOverlapGapMass_nonneg hCpos.le hb le_rfl false d)
    (fun _ d i ↦ (hrows d i).1) (fun _ d i ↦ (hrows d i).2) hgap (position p) (position q)
  have hwSum : (∑ d : Fin (ℓ + 1), exp (-(a * (d : ℕ))) * w d) ≤ D₀ / sqrt ((k : ℝ) + 1) := by
    have hk : (k : ℝ) ≤ T * N :=
      (by exact_mod_cast le_of_not_gt hlarge : (k : ℝ) ≤ ℓ).trans hTℓ
    exact (sum_discounted_robinOverlapGapMass_le ℓ hCpos.le ha hb le_rfl false).trans
      (walkBulkGapMass_le hCpos.le hT hN hk)
  have hw₀ : 0 ≤ (∑ d : Fin (ℓ + 1), exp (-(a * (d : ℕ))) * w d) :=
    Finset.sum_nonneg fun d _ ↦ mul_nonneg (exp_nonneg _) (robinOverlapGapMass_nonneg hCpos.le hb le_rfl false d)
  have hexp : exp (a * ℓ) ≤ E ^ k * E := by
    rw [show E ^ k * E = exp (T * ((k : ℝ) + 1)) by
      rw [show E ^ k = exp (T * k) by rw [mul_comm, Real.exp_natCast_mul], show E = exp T from rfl, ← exp_add]
      congr 1
      ring]
    apply exp_le_exp.mpr
    have hscaled : (ℓ : ℝ) / N ≤ T := (div_le_iff₀ hN₀).2 hTℓ
    calc
      _ = ((k : ℝ) + 1) * (ℓ / (N : ℝ)) := by unfold a; ring
      _ ≤ _ := by rw [mul_comm T]; exact mul_le_mul_of_nonneg_left hscaled (by positivity)
  have htime : (N : ℝ) / ℓ ≤ 1 / t := by
    exact (div_le_div_iff₀ hℓ ht).2 (by simpa [mul_comm] using htℓ)
  calc
    _ ≤ N * ∑ d ∈ D, ∑ z : Fin k → ↥S,
        markedKernelChain (fun e x y ↦ K (d e) x y ^ 2) (fun _ _ ↦ b)
          (position p) (position q) (fun e ↦ (z e).val) :=
      sum_normalizedWalkLegProduct_sq_le_markedKernelChains hN kind K terminalFactor hFactor
        hpq _ (fun _ h ↦ h) D hD'
    _ ≤ N * (exp (a * ℓ) * (((k : ℝ) + 1) * (C * ((k : ℝ) + 1) / ℓ) *
        (∑ d : Fin (ℓ + 1), exp (-(a * (d : ℕ))) * w d) ^ k)) := by
      apply mul_le_mul_of_nonneg_left _ hN₀.le
      simpa only [Nat.cast_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hmass
    _ = exp (a * ℓ) * (N / (ℓ : ℝ) * C) * ((k : ℝ) + 1) ^ 2 *
        (∑ d : Fin (ℓ + 1), exp (-(a * (d : ℕ))) * w d) ^ k := by ring
    _ ≤ (E ^ k * E) * (1 / t * C) * ((k : ℝ) + 1) ^ 2 *
        (D₀ / sqrt ((k : ℝ) + 1)) ^ k := by
      gcongr
    _ = E ^ k * (E * C / t) * ((k : ℝ) + 1) ^ 2 * (D₀ / sqrt ((k : ℝ) + 1)) ^ k := by ring
    _ ≤ _ := hgamma k

/-- The uniform-in-order estimate in (2.19) for all three models. The discrete
duration ranges over a compact positive interval after macroscopic rescaling. -/
theorem walkOrderedWienerKernel_sq_le_gamma (A : ℝ) {t T : ℝ} (ht : 0 < t) (hT : 0 < T) :
    ∃ B : ℝ, 0 < B ∧ ∀ (N : ℕ), 0 < N → 2 * |A| ≤ sqrt N →
      ∀ (kind : WalkKind) (p q : Site), time p ≤ time q →
        t * N ≤ (stepCount p q : ℝ) → (stepCount p q : ℝ) ≤ T * N → ∀ k : ℕ,
        ‖walkOrderedWienerKernel N kind (sqrt N / (sqrt N + A)) p q k‖ ^ 2 ≤
          B ^ (k + 1) / Gamma (((k : ℝ) + 1) / 2) := by
  obtain ⟨C, hC, hbound⟩ := walkModelTransition_sq_bounds A hT
  obtain ⟨B,hB,hGamma⟩ := sum_normalizedWalkLegProduct_sq_le_gamma_of_transition_bounds
    (zero_lt_one.trans_le hC) ht hT
  refine ⟨B,hB,fun N hN hA kind p q hpq htℓ hTℓ k ↦ ?_⟩
  rw [sq_norm_walkOrderedWienerKernel_eq_sum hN]
  refine hGamma N hN kind p q hpq htℓ hTℓ _ _ (walkModelEndpointFactor_sq_le N kind q) (fun d ↦ ?_) k
  have hdT : ((d : ℕ) : ℝ) ≤ T * N :=
    (by exact_mod_cast Nat.lt_succ_iff.mp d.isLt : ((d : ℕ) : ℝ) ≤ stepCount p q).trans hTℓ
  exact hbound N d hN hA hdT kind

private theorem sum_inv_sqrt_nat_succ_le (r : ℕ) :
    (∑ d ∈ Finset.range r, (sqrt (d + 1 : ℕ))⁻¹) ≤ 2 * sqrt r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    have hs : 0 < sqrt (r + 1 : ℕ) := sqrt_pos.2 (by positivity)
    have hstep : (sqrt (r + 1 : ℕ))⁻¹ ≤ 2 * (sqrt (r + 1 : ℕ) - sqrt (r : ℝ)) := by
      rw [← one_div]
      apply (div_le_iff₀ hs).2
      have h₁ := sq_sqrt (Nat.cast_nonneg (α := ℝ) (r + 1))
      have h₂ := sq_sqrt (Nat.cast_nonneg (α := ℝ) r)
      have h₃ := sq_nonneg (sqrt (r + 1 : ℕ) - sqrt (r : ℝ))
      push_cast at h₁ h₃ ⊢
      nlinarith only [h₁, h₂, h₃]
    linarith

theorem sum_bulkGapMass_short_le (ℓ r : ℕ) {C b : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b) :
    (∑ d : Fin (ℓ + 1), if (d : ℕ) ≤ r then robinOverlapGapMass C b 0 false d else 0) ≤
      b * (1 + 2 * C * sqrt r) := by
  classical
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.zero_le, ite_true, robinOverlapGapMass, Fin.val_succ,
    Nat.succ_ne_zero, Bool.false_eq_true, ite_false]
  have hsum :
      (∑ d : Fin ℓ, if (d : ℕ) + 1 ≤ r then b * (C / sqrt ((d : ℕ) + 1 : ℕ)) else 0) ≤
        (b * C) * ∑ d ∈ Finset.range r, (sqrt (d + 1 : ℕ))⁻¹ := by
    rw [← Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_le_sum_of_injOn Fin.val (fun _ _ _ _ h ↦ Fin.ext h) _ _ _
    · intro d hd
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_range.2 (Nat.lt_of_succ_le (Finset.mem_filter.mp hv).2)
    · intro d _
      rw [div_eq_mul_inv, mul_assoc]
    · exact fun _ _ _ ↦ mul_nonneg (mul_nonneg hb hC) (inv_nonneg.mpr (sqrt_nonneg _))
  calc
    _ ≤ b + (b * C) * (2 * sqrt r) := add_le_add_right
      (hsum.trans (mul_le_mul_of_nonneg_left (sum_inv_sqrt_nat_succ_le r) (mul_nonneg hb hC))) b
    _ = _ := by ring

/-- A modified leg uses the original mass at short durations and an improved
bound at long durations. The discount is kept on the long durations. -/
theorem sum_discounted_modified_bulkGapMass_le (ℓ r : ℕ) {C a b ε M : ℝ}
    (hC : 0 ≤ C) (ha : 0 < a) (hb : 0 ≤ b) (hε : 0 ≤ ε) (hM : 0 ≤ M) (f : Fin (ℓ+1) → ℝ)
    (hshort : ∀ d : Fin (ℓ+1), (d:ℕ) ≤ r → f d ≤ M*robinOverlapGapMass C b 0 false d)
    (hlong : ∀ d : Fin (ℓ+1), r < (d:ℕ) → f d ≤ ε*robinOverlapGapMass C b 0 false d) :
    (∑ d : Fin (ℓ+1), exp (-(a*(d:ℕ)))*f d) ≤
      M*(b*(1+2*C*sqrt r))+ε*(b*(1+C*(1+sqrt (π/a)))) := by
  classical
  let w (d : Fin (ℓ+1)) := robinOverlapGapMass C b 0 false d
  have hw (d : Fin (ℓ+1)) : 0 ≤ w d := robinOverlapGapMass_nonneg hC hb le_rfl false d
  have hFull : (∑ d : Fin (ℓ+1), exp (-(a*(d:ℕ)))*w d) ≤ b*(1+C*(1+sqrt (π/a))) := by
    simpa only [Bool.false_eq_true,ite_false,w] using
      sum_discounted_robinOverlapGapMass_le ℓ hC ha hb le_rfl false
  calc
    _ ≤ ∑ d : Fin (ℓ+1), (M*(if (d:ℕ) ≤ r then w d else 0)+ε*(exp (-(a*(d:ℕ)))*w d)) := by
      refine Finset.sum_le_sum fun d _ ↦ ?_
      by_cases hd : (d:ℕ) ≤ r
      · rw [ite_eq_left hd]
        exact (((mul_le_mul_of_nonneg_left (hshort d hd) (exp_nonneg _)).trans
          (mul_le_of_le_one_left (mul_nonneg hM (hw d)) (exp_le_one_iff.mpr (neg_nonpos.mpr
            (mul_nonneg ha.le (Nat.cast_nonneg _)))))).trans (le_add_of_nonneg_right (by positivity [hw d])))
      · rw [ite_eq_right hd,mul_zero,zero_add]
        exact (mul_le_mul_of_nonneg_left (hlong d (lt_of_not_ge hd)) (exp_nonneg _)).trans_eq (by ring)
    _ = M*(∑ d : Fin (ℓ+1), if (d:ℕ) ≤ r then w d else 0)+
        ε*(∑ d : Fin (ℓ+1), exp (-(a*(d:ℕ)))*w d) := by
      rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (sum_bulkGapMass_short_le ℓ r hC hb) hM)
      (mul_le_mul_of_nonneg_left hFull hε)

/-- At fixed positive order the squared mass of cells with one designated gap
at most r is at most a constant times the sum of N⁻¹/² and √(r/N). -/
theorem sum_walkTupleKernel_sq_shortGap_le (A : ℝ) {t T : ℝ} (ht : 0 < t) (hT : 0 < T)
    {k : ℕ} (hk : 0 < k) :
    ∃ B : ℝ, 0 < B ∧ ∀ (N : ℕ), 0 < N → 2 * |A| ≤ sqrt N →
      ∀ (kind : WalkKind) (p q : Site), time p ≤ time q →
        t * N ≤ (stepCount p q : ℝ) → (stepCount p q : ℝ) ≤ T * N →
      ∀ (e₀ : Fin (k + 1)) (r : ℕ), (k + 1) * r < stepCount p q →
      (∑ v ∈ (walkKernelTuples kind p q k).filter (fun v ↦ markGap (time p) (time q) v e₀ ≤ r),
        ((noiseCellCoefficient N) ^ k * walkTupleKernel N kind (sqrt N / (sqrt N + A)) p q v) ^ 2) ≤
        B * ((sqrt (N : ℝ))⁻¹ + sqrt ((r : ℝ) / N)) := by
  obtain ⟨C, hC, hbound⟩ := walkModelTransition_sq_bounds A hT
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  let M := 1 / 2 + C * sqrt T
  let B := (k + 1 : ℝ) * (C * (k + 1 : ℝ)) / t * (C + 1) * M ^ (k - 1)
  refine ⟨B, by positivity, fun N hN hA kind p q hpq htℓ hTℓ e₀ r hr ↦ ?_⟩
  let ℓ := stepCount p q
  let S := (robinDepartureUniverse p q).image position
  let K := walkModelTransition kind (sqrt N / (sqrt N + A))
  let b := bulkWalkNoiseCoefficient N ^ 2
  let V := (walkKernelTuples kind p q k).filter (fun v ↦ markGap (time p) (time q) v e₀ ≤ r)
  let D := (robinFixedLengthGaps k ℓ).filter (fun d ↦ (d e₀ : ℕ) ≤ r)
  let w (d : Fin (ℓ + 1)) := robinOverlapGapMass C b 0 false d
  let w' (e : Fin (k + 1)) (i : Fin k) (d : Fin (ℓ + 1)) :=
    if e = e₀ then 0 else if e.succAbove i = e₀ ∧ r < (d : ℕ) then 0 else w d
  let m := b * (1 + 2 * C * sqrt r)
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast hN
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsN : 0 < sqrt (N : ℝ) := sqrt_pos.2 hN₀
  have hℓ : 0 < (ℓ : ℝ) := (mul_pos ht hN₀).trans_le htℓ
  have hb : 0 ≤ b := sq_nonneg _
  have hb' : b = 1 / (2 * sqrt N) := by
    change bulkWalkNoiseCoefficient N ^ 2 = _
    rw [bulkWalkNoiseCoefficient, inv_pow, sq_sqrt (by positivity), one_div]
  have hD (d : Fin (k + 1) → Fin (ℓ + 1)) (hd : d ∈ D) :
      ∑ e, (d e : ℕ) = ℓ := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
  have hD' (v : Fin k → Site) (hv : v ∈ V)
      (d : Fin (k + 1) → Fin (ℓ + 1)) (hd : ∀ e, (d e : ℕ) = markGap (time p) (time q) v e) :
      d ∈ D := by
    have hv' := mem_walkKernelTuples.1 (Finset.mem_filter.mp hv).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simp_rw [hd]
      exact sum_markGap hpq hv'.2.1 (fun j ↦ ⟨(hv'.2.2 j).1, (hv'.2.2 j).2.1⟩)
    · rw [hd]
      exact (Finset.mem_filter.mp hv).2
  have hlong (d : Fin (k + 1) → Fin (ℓ + 1)) (hd : d ∈ D) (e : Fin (k + 1))
      (he : ∀ j, d j ≤ d e) : e ≠ e₀ := by
    intro he₀
    subst e
    have hlarge : ℓ ≤ (k + 1) * r := by
      calc
        ℓ = ∑ j, (d j : ℕ) := (hD _ hd).symm
        _ ≤ ∑ _j : Fin (k + 1), r := Finset.sum_le_sum fun j _ ↦
          (show (d j : ℕ) ≤ (d e₀ : ℕ) from he j).trans ((Finset.mem_filter.mp hd).2)
        _ = _ := by simp
    exact (not_le.mpr hr) hlarge
  have hw' (d : Fin (k + 1) → Fin (ℓ + 1)) (hd : d ∈ D) (e : Fin (k + 1))
      (he : ∀ j, d j ≤ d e) (i : Fin k) : w' e i (d (e.succAbove i)) = w (d (e.succAbove i)) := by
    unfold w'
    rw [ite_eq_right (hlong d hd e he)]
    apply ite_eq_right
    rintro ⟨hi, hlarge⟩
    rw [hi] at hlarge
    exact (not_lt_of_ge ((Finset.mem_filter.mp hd).2)) hlarge
  have hdT (d : Fin (ℓ + 1)) : ((d : ℕ) : ℝ) ≤ T * N :=
    (by exact_mod_cast Nat.lt_succ_iff.mp d.isLt : ((d : ℕ) : ℝ) ≤ ℓ).trans hTℓ
  obtain ⟨hrows, hgap⟩ := walkBulkChainBounds hCpos hℓ hb S K w
    (fun d ↦ hbound N d hN hA (hdT d) kind) (fun _ ↦ rfl) D hD
  have hw₀ (d : Fin (ℓ + 1)) : 0 ≤ w d := robinOverlapGapMass_nonneg hCpos.le hb le_rfl false d
  have hmass := sum_markedKernelChains_fixedLength_le_with_caps S D (fun d i j ↦ K d i j ^ 2)
    (fun _ _ ↦ b) w' (C := C * ((k : ℝ) + 1) / ℓ) (by positivity) hD
    (fun _ _ _ ↦ sq_nonneg _) (fun _ _ ↦ hb) (fun e i d ↦ by unfold w'; split_ifs <;> simp [hw₀])
    (fun d hd e he i x ↦ (hrows (d (e.succAbove i)) x).1.trans_eq (hw' d hd e he i).symm)
    (fun d hd e he i y ↦ (hrows (d (e.succAbove i)) y).2.trans_eq (hw' d hd e he i).symm)
    hgap (position p) (position q)
  have hfull : (∑ d : Fin (ℓ + 1), w d) ≤ M := by
    have hs : sqrt (ℓ : ℝ) ≤ sqrt T * sqrt N := by
      rw [← sqrt_mul hT.le]
      exact sqrt_le_sqrt hTℓ
    have hs1 : 1 ≤ sqrt (N : ℝ) := by simpa using sqrt_le_sqrt hN₁
    calc
      _ = ∑ d : Fin (ℓ + 1), if (d : ℕ) ≤ ℓ then w d else 0 := by
        exact Finset.sum_congr rfl fun d _ ↦ (ite_eq_left (Nat.lt_succ_iff.mp d.isLt)).symm
      _ ≤ b * (1 + 2 * C * sqrt ℓ) := sum_bulkGapMass_short_le ℓ ℓ hCpos.le hb
      _ ≤ b * (1 + 2 * C * (sqrt T * sqrt N)) := by gcongr
      _ ≤ M := by
        unfold M
        rw [hb', one_div_mul_eq_div]
        apply (div_le_iff₀ (by positivity)).2
        nlinarith
  have hprod (e : Fin (k + 1)) : (∏ i : Fin k, ∑ d, w' e i d) ≤ m * M ^ (k - 1) := by
    by_cases he : e = e₀
    · simp [w', he, hk.ne', show 0 ≤ m * M ^ (k - 1) by positivity]
    obtain ⟨i₀, hi₀⟩ := Fin.exists_succAbove_eq (Ne.symm he)
    have hshort : ∑ d, w' e i₀ d ≤ m := by
      have heq (d : Fin (ℓ + 1)) : w' e i₀ d = if (d : ℕ) ≤ r then w d else 0 := by
        by_cases hd : (d : ℕ) ≤ r <;> simp [w', he, hi₀, hd, not_lt_of_ge, lt_of_not_ge]
      simp_rw [heq]
      exact sum_bulkGapMass_short_le ℓ r hCpos.le hb
    have hrest (i : Fin k) (hi : i ≠ i₀) : (∑ d, w' e i d) = ∑ d : Fin (ℓ + 1), w d := by
      have hs : e.succAbove i ≠ e₀ := fun h ↦ hi (e.succAbove_right_injective (h.trans hi₀.symm))
      simp [w', he, hs]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    apply mul_le_mul hshort _ _ (by positivity)
    · calc
        _ = ∏ i ∈ (Finset.univ : Finset (Fin k)).erase i₀, (∑ d : Fin (ℓ + 1), w d) :=
          Finset.prod_congr rfl fun i hi ↦ hrest i (Finset.mem_erase.mp hi).1
        _ = (∑ d : Fin (ℓ + 1), w d) ^ (k - 1) := by simp [Finset.card_erase_of_mem]
        _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun d _ ↦ hw₀ d) hfull _
    · apply Finset.prod_nonneg
      intro i hi
      rw [hrest i (Finset.mem_erase.mp hi).1]
      exact Finset.sum_nonneg fun d _ ↦ hw₀ d
  have hm : m ≤ (C + 1) * ((sqrt (N : ℝ))⁻¹ + sqrt ((r : ℝ) / N)) := by
    unfold m
    rw [hb', sqrt_div (Nat.cast_nonneg r)]
    field_simp [hsN.ne']
    nlinarith [sqrt_nonneg (r : ℝ)]
  have htime : (N : ℝ) / ℓ ≤ 1 / t :=
    (div_le_div_iff₀ hℓ ht).2 (by simpa [mul_comm] using htℓ)
  calc
    _ ≤ N * ∑ d ∈ D, ∑ z : Fin k → ↥S,
        markedKernelChain (fun e x y ↦ K (d e) x y ^ 2) (fun _ _ ↦ b)
          (position p) (position q) (fun e ↦ (z e).val) :=
      sum_walkTupleKernel_sq_le_markedKernelChains hN kind _ hpq V (Finset.filter_subset _ _) D hD'
    _ ≤ N * ∑ e : Fin (k + 1), (C * ((k : ℝ) + 1) / ℓ) * ∏ i : Fin k, ∑ d, w' e i d :=
      mul_le_mul_of_nonneg_left hmass hN₀.le
    _ ≤ N * ∑ _e : Fin (k + 1), (C * ((k : ℝ) + 1) / ℓ) * (m * M ^ (k - 1)) := by
      gcongr with e
      exact hprod e
    _ = (N / (ℓ : ℝ)) * ((k : ℝ) + 1) * (C * ((k : ℝ) + 1)) * (m * M ^ (k - 1)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
      ring
    _ ≤ (1 / t) * ((k : ℝ) + 1) * (C * ((k : ℝ) + 1)) *
        (((C + 1) * ((sqrt (N : ℝ))⁻¹ + sqrt ((r : ℝ) / N))) * M ^ (k - 1)) := by gcongr
    _ = _ := by unfold B; ring

end HalfSpaceKPZ.Polymer

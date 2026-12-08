import SixVertexJams.BrownianContinuous
import Mathlib.Tactic.FinCases

/-!
# Dyadic approximation of deterministic targets

A dyadic increment vector can be prescribed by the midpoint coordinates.
Its interpolant agrees with the ordinary piecewise-linear interpolation
and approximates Lipschitz targets uniformly at the mesh scale.
-/

namespace SixVertexJams.Brownian

open Set Filter
open scoped Topology NNReal

noncomputable section

theorem exists_dyadicIncrement_eq (n : ℕ) (d : Fin (2 ^ n) → ℝ) :
    ∃ ω : NoiseSpace, ∀ k, dyadicIncrement n k ω = d k := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => d 0, fun k => ?_⟩
    have hk : k = 0 := by
      apply Fin.ext
      have ht : (k : ℕ) < 1 := by simpa only [pow_zero] using k.isLt
      exact Nat.lt_one_iff.mp ht
    rw [hk]
    rfl
  | succ n hn =>
    let L : Fin (2 ^ n) → ℝ := fun k => d (dyadicChildren n (k, 0))
    let R : Fin (2 ^ n) → ℝ := fun k => d (dyadicChildren n (k, 1))
    obtain ⟨ω, hω⟩ := hn (fun k => L k + R k)
    let η : NoiseSpace := fun i => if hi : ∃ k : Fin (2 ^ n), freshIndex n k = i then
      (L hi.choose - R hi.choose) / splitAmplitude n else ω i
    have hhist : ∀ i ∈ noiseHistory n, η i = ω i := by
      intro i hi
      have hni : ¬∃ k : Fin (2 ^ n), freshIndex n k = i := by
        rintro ⟨k, rfl⟩
        exact Nat.not_succ_le_self n (noiseDepth_le_of_mem_history hi)
      exact dif_neg hni
    have hfresh (k : Fin (2 ^ n)) : η (freshIndex n k) = (L k - R k) / splitAmplitude n := by
      have h : ∃ j : Fin (2 ^ n), freshIndex n j = freshIndex n k := ⟨k, rfl⟩
      have he : h.choose = k := (freshIndex n).injective h.choose_spec
      dsimp only [η]
      rw [dif_pos h, he]
    have hamp : 0 < splitAmplitude n := Real.sqrt_pos.2 (by unfold dyadicVariance; positivity)
    refine ⟨η, fun k => ?_⟩
    rw [← Equiv.apply_symm_apply (dyadicChildren n) k]
    obtain ⟨j, a⟩ := (dyadicChildren n).symm k
    rw [dyadicIncrement_child, dyadicIncrement_history_congr n j hhist, hω, hfresh]
    fin_cases a
    · change (L j + R j + (if (0 : Fin 2) = 0 then (1 : ℝ) else -1) *
        splitAmplitude n * ((L j - R j) / splitAmplitude n)) / 2 = L j
      simp only [eq_self, if_true, one_mul]
      field_simp [hamp.ne']
      ring
    · change (L j + R j + (if (1 : Fin 2) = 0 then (1 : ℝ) else -1) *
        splitAmplitude n * ((L j - R j) / splitAmplitude n)) / 2 = R j
      rw [if_neg (by decide : (1 : Fin 2) ≠ 0)]
      field_simp [hamp.ne']
      ring

private def gridPoint (m k : ℕ) : UnitTime :=
  ⟨clipUnit ((k : ℝ) / m), clipUnit_nonneg _, clipUnit_le_one _⟩

private theorem gridPoint_val {m k : ℕ} (hk : k ≤ m) :
    (gridPoint m k : ℝ) = (k : ℝ) / m := by
  change clipUnit ((k : ℝ) / m) = (k : ℝ) / m
  apply clipUnit_of_unit (by positivity)
  by_cases hm : m = 0
  · simp [hm]
  · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hm)).2 (by exact_mod_cast hk)

private def gridAffineCoefficient (x : ℝ) : ℕ → ℝ
  | 0 => 1 - clipUnit x
  | k + 1 => clipUnit (x - (k : ℝ)) - clipUnit (x - ((k + 1 : ℕ) : ℝ))

private theorem gridAffineCoefficient_nonneg (x : ℝ) (k : ℕ) :
    0 ≤ gridAffineCoefficient x k := by
  cases k with
  | zero => exact sub_nonneg.mpr (clipUnit_le_one _)
  | succ k =>
    apply sub_nonneg.mpr
    apply clipUnit_mono
    push_cast
    linarith

private theorem gridAffineCoefficient_sum (m : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (m + 1), gridAffineCoefficient x k = 1 - clipUnit (x - (m : ℝ)) := by
  induction m with
  | zero => simp [gridAffineCoefficient]
  | succ m hm =>
    rw [Finset.sum_range_succ, hm, gridAffineCoefficient]
    ring

private theorem gridAffineCoefficient_support {x : ℝ} (hx : 0 ≤ x) {k : ℕ}
    (hk : gridAffineCoefficient x k ≠ 0) : |x - (k : ℝ)| ≤ 1 := by
  cases k with
  | zero =>
    have h : x < 1 := by
      by_contra! hn
      exact hk (by simp [gridAffineCoefficient, clipUnit_of_one_le hn])
    simpa only [Nat.cast_zero, sub_zero, abs_of_nonneg hx] using h.le
  | succ k =>
    have h0 : 0 < x - (k : ℝ) := by
      by_contra! hn
      have hm : x - ((k + 1 : ℕ) : ℝ) ≤ 0 := by push_cast; linarith
      apply hk
      change clipUnit (x - (k : ℝ)) - clipUnit (x - ((k + 1 : ℕ) : ℝ)) = 0
      rw [clipUnit_of_nonpos hn, clipUnit_of_nonpos hm, sub_self]
    have h2 : x - ((k + 1 : ℕ) : ℝ) < 1 := by
      by_contra! hn
      have hm : 1 ≤ x - (k : ℝ) := by push_cast at hn; linarith
      apply hk
      change clipUnit (x - (k : ℝ)) - clipUnit (x - ((k + 1 : ℕ) : ℝ)) = 0
      rw [clipUnit_of_one_le hn, clipUnit_of_one_le hm, sub_self]
    apply abs_le.mpr
    push_cast at *
    exact ⟨by linarith, h2.le⟩

private theorem clipped_increment_sum_eq_affine (m : ℕ) (x : ℝ) (F : ℕ → ℝ) :
    F 0 + (∑ k ∈ Finset.range m, clipUnit (x - (k : ℝ)) * (F (k + 1) - F k)) =
      (∑ k ∈ Finset.range (m + 1), gridAffineCoefficient x k * F k) +
        clipUnit (x - (m : ℝ)) * F m := by
  induction m with
  | zero => simp [gridAffineCoefficient]; ring
  | succ m hm =>
    conv_lhs => rw [Finset.sum_range_succ, ← add_assoc, hm]
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [gridAffineCoefficient]
    ring

/-- Dyadic interpolation controls the error by a modulus of continuity at the mesh size. -/
theorem exists_brownianApprox_near_of_modulus (n : ℕ) (f : UnitPath) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hf : ∀ u v : UnitTime, dist u v ≤ 1 / (2 : ℝ) ^ n → dist (f u) (f v) ≤ ε)
    (h0 : f unitTimeZero = 0) :
    ∃ ω : NoiseSpace, ‖brownianApprox n ω - f‖ ≤ ε := by
  let m : ℕ := 2 ^ n
  let M := (m : ℝ)
  let F := fun k => f (gridPoint m k)
  have hM : 0 < M := by dsimp [M, m]; positivity
  have hM' : M = (2 : ℝ) ^ n := by dsimp [M, m]; push_cast; rfl
  obtain ⟨ω, hω⟩ := exists_dyadicIncrement_eq n (fun k => F ((k : ℕ) + 1) - F (k : ℕ))
  refine ⟨ω, ?_⟩
  apply (ContinuousMap.norm_le _ hε).2
  intro t
  let x := M * (t : ℝ)
  have hx : 0 ≤ x := mul_nonneg hM.le t.property.1
  have hxm : x ≤ M := mul_le_of_le_one_right hM.le t.property.2
  have h0' : F 0 = 0 := by
    have he : gridPoint m 0 = unitTimeZero := by
      apply Subtype.ext
      rw [gridPoint_val (Nat.zero_le m), Nat.cast_zero, zero_div]
      rfl
    unfold F
    rw [he, h0]
  have hclip : clipUnit (x - (m : ℝ)) = 0 := clipUnit_of_nonpos (sub_nonpos.mpr hxm)
  have hW : brownianApprox n ω t = ∑ k ∈ Finset.range (m + 1), gridAffineCoefficient x k * F k := by
    have he := clipped_increment_sum_eq_affine m x F
    rw [h0', zero_add, hclip, zero_mul, add_zero] at he
    rw [brownianApprox_apply, incrementCombination]
    simp only [hω, interpolationWeight]
    rw [← hM', ← he]
    exact Fin.sum_univ_eq_sum_range (fun k : ℕ => clipUnit (x - (k : ℝ)) * (F (k + 1) - F k)) _
  have hsum : ∑ k ∈ Finset.range (m + 1), gridAffineCoefficient x k = 1 := by
    rw [gridAffineCoefficient_sum, hclip, sub_zero]
  have hErr : brownianApprox n ω t - f t =
      ∑ k ∈ Finset.range (m + 1), gridAffineCoefficient x k * (F k - f t) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, hW]
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs, hErr]
  calc
    _ ≤ ∑ k ∈ Finset.range (m + 1), |gridAffineCoefficient x k * (F k - f t)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (m + 1), gridAffineCoefficient x k * ε := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul, abs_of_nonneg (gridAffineCoefficient_nonneg _ _)]
      by_cases hk' : gridAffineCoefficient x k = 0
      · rw [hk', zero_mul, zero_mul]
      have hkM : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hd : dist (gridPoint m k) t ≤ 1 / M := by
        change |(gridPoint m k : ℝ) - (t : ℝ)| ≤ _
        rw [gridPoint_val hkM, abs_sub_comm]
        have he : (t : ℝ) - (k : ℝ) / m = (x - (k : ℝ)) / M := by
          dsimp only [x, M]
          have hm0 : (m : ℝ) ≠ 0 := hM.ne'
          field_simp [hm0]
        rw [he, abs_div, abs_of_pos hM]
        exact div_le_div_of_nonneg_right (gridAffineCoefficient_support hx hk') hM.le
      apply mul_le_mul_of_nonneg_left _ (gridAffineCoefficient_nonneg _ _)
      rw [hM'] at hd
      exact hf (gridPoint m k) t hd
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Any Lipschitz target starting at zero admits an interpolation
reconstruction with error at most its Lipschitz constant times the mesh. -/
theorem exists_brownianApprox_near_lipschitz (n : ℕ) (f : UnitPath) {L : ℝ≥0}
    (hf : LipschitzWith L f) (h0 : f unitTimeZero = 0) :
    ∃ ω : NoiseSpace, ‖brownianApprox n ω - f‖ ≤ (L : ℝ) / (2 : ℝ) ^ n := by
  refine exists_brownianApprox_near_of_modulus n f (by positivity) (fun u v h => ?_) h0
  calc
    dist (f u) (f v) ≤ (L : ℝ) * dist u v := hf.dist_le_mul _ _
    _ ≤ (L : ℝ) * (1 / (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left h L.property
    _ = _ := by ring


private theorem splitAmplitude_le_one (n : ℕ) : splitAmplitude n ≤ 1 := by
  unfold splitAmplitude dyadicVariance
  apply (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1)).2
  rw [one_pow]
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem abs_dyadicIncrement_sub_le (n : ℕ) (k : Fin (2 ^ n)) (ω η : NoiseSpace)
    {δ : ℝ} (h : ∀ i ∈ noiseHistory n, |ω i - η i| ≤ δ) :
    |dyadicIncrement n k ω - dyadicIncrement n k η| ≤ δ := by
  induction n with
  | zero => exact h none (Finset.mem_singleton_self _)
  | succ n ih =>
    rw [← Equiv.apply_symm_apply (dyadicChildren n) k]
    obtain ⟨j, a⟩ := (dyadicChildren n).symm k
    rw [dyadicIncrement_child, dyadicIncrement_child]
    let s : ℝ := if a = 0 then 1 else -1
    have hs : |s| = 1 := by
      dsimp [s]
      split_ifs
      · simp
      · simp
    change |(dyadicIncrement n j ω + s * splitAmplitude n * ω (freshIndex n j)) / 2 -
      (dyadicIncrement n j η + s * splitAmplitude n * η (freshIndex n j)) / 2| ≤ δ
    have heq :
        (dyadicIncrement n j ω + s * splitAmplitude n * ω (freshIndex n j)) / 2 -
        (dyadicIncrement n j η + s * splitAmplitude n * η (freshIndex n j)) / 2 =
        ((dyadicIncrement n j ω - dyadicIncrement n j η) +
          s * splitAmplitude n * (ω (freshIndex n j) - η (freshIndex n j))) / 2 := by ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, hs, abs_of_nonneg (show 0 ≤ splitAmplitude n from Real.sqrt_nonneg _), one_mul]
    have hP := ih j (fun i hi => h i (Finset.mem_union_left _ hi))
    have hN := h (freshIndex n j) (Finset.mem_union_right _ (freshIndex_mem_layer n j))
    have hM : splitAmplitude n * |ω (freshIndex n j) - η (freshIndex n j)| ≤ δ := by
      calc
        _ ≤ 1 * |ω (freshIndex n j) - η (freshIndex n j)| :=
          mul_le_mul_of_nonneg_right (splitAmplitude_le_one _) (abs_nonneg _)
        _ ≤ _ := by simpa only [one_mul] using hN
    linarith only [hP, hM]

/-- The interpolation is uniformly continuous in its finite noise history,
with a direct bound by the number of mesh increments. -/
theorem norm_brownianApprox_sub_le_of_history (n : ℕ) (ω η : NoiseSpace)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ i ∈ noiseHistory n, |ω i - η i| ≤ δ) :
    ‖brownianApprox n ω - brownianApprox n η‖ ≤ (2 : ℝ) ^ n * δ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (by positivity) hδ)).2
  intro t
  rw [ContinuousMap.sub_apply, brownianApprox_apply, brownianApprox_apply, Real.norm_eq_abs]
  unfold incrementCombination
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ : Fin (2 ^ n) => δ) (fun j _ => ?_)).trans_eq ?_
  · unfold interpolationWeight
    rw [abs_mul, abs_of_nonneg (clipUnit_nonneg _)]
    calc
      _ ≤ 1 * |dyadicIncrement n j ω - dyadicIncrement n j η| :=
        mul_le_mul_of_nonneg_right (clipUnit_le_one _) (abs_nonneg _)
      _ ≤ δ := by simpa only [one_mul] using abs_dyadicIncrement_sub_le n j ω η h
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

end

end SixVertexJams.Brownian

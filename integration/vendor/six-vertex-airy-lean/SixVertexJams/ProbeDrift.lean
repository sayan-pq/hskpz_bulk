import SixVertexJams.NormalizedProbe
import SixVertexJams.ProbeEnvelope

/-!
# The mean drift of the anchored tilted probe
-/

namespace SixVertexJams.Probe

open Set
open scoped BigOperators

noncomputable section

/-- The exact mean correction on the increments before the anchor. -/
theorem sum_stepMean_anchorRowTilt (W : Weights) {N : ℕ} (a j : Fin N) (u k : ℝ) :
    (∑ i ∈ Finset.Iio j, stepMean W (anchorRowTilt a u k i)) =
      (j.val : ℝ) * stepMean W u + (min (j.val : ℝ) (a.val : ℝ)) *
        (stepMean W (u + k) - stepMean W u) := by
  let v := stepMean W u
  let D := stepMean W (u + k) - v
  have h (i : Fin N) : stepMean W (anchorRowTilt a u k i) =
      v + (if i < a then D else 0) := by by_cases h : i < a <;> simp [anchorRowTilt, h, v, D]
  have hI : (Finset.Iio j).filter (fun i => i < a) = Finset.Iio (min j a) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Iio, lt_min_iff]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Fin.card_Iio,
    ← Finset.sum_filter, hI, Finset.sum_const, nsmul_eq_mul, Fin.card_Iio]
  by_cases h : j ≤ a
  · rw [min_eq_left h, min_eq_left (by exact_mod_cast Fin.le_iff_val_le_val.mp h)]
  · have h' : a ≤ j := le_of_not_ge h
    rw [min_eq_right h', min_eq_right (by exact_mod_cast Fin.le_iff_val_le_val.mp h')]

theorem centeredPrefix_probe_eq (W : Weights) {N : ℕ} (lam : Fin N → ℝ)
    (j : Fin N) (x : Fin N → ℕ) :
    centeredPrefix (finiteCenteredSteps W lam (fun i (x : Fin N → ℕ) => x i)) j.val x =
      ((Walk.ofSteps x).displacement j.castSucc : ℝ) - ∑ i ∈ Finset.Iio j, stepMean W (lam i) := by
  let e : Fin j.val ↪ Fin N := ⟨fun i => ⟨i, i.isLt.trans j.isLt⟩,
    fun _ _ h => Fin.ext (congrArg (fun k : Fin N => k.val) h)⟩
  have hI : Finset.Iio j = Finset.univ.map e := by
    ext i
    simp only [Finset.mem_Iio, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨⟨i.val, h⟩, Fin.ext rfl⟩
    · rintro ⟨l, hl⟩
      subst i
      exact l.isLt
  rw [Walk.ofSteps_castSucc]
  push_cast
  rw [← Finset.sum_sub_distrib, hI, Finset.sum_map]
  unfold centeredPrefix
  symm
  let f (i : ℕ) : ℝ := finiteCenteredSteps W lam (fun i (x : Fin N → ℕ) => x i) i x
  rw [← Fin.sum_univ_eq_sum_range f j.val]
  apply Finset.sum_congr rfl
  intro i _
  simp only [f, finiteCenteredSteps, zeroPadded, dif_pos (i.isLt.trans j.isLt)]
  rfl

theorem probeScaledIncrement_eq_centered (W : Weights) {n : ℕ} (u k Q : ℝ)
    (a j : Fin (n + 1)) (x : Fin (n + 1) → ℕ) :
    let X := finiteCenteredSteps W (anchorRowTilt a u k) (fun i (x : Fin (n + 1) → ℕ) => x i)
    probeScaledIncrement W u Q a x j =
      (centeredPrefix X j.val x - centeredPrefix X a.val x) / Q +
      (min (j.val : ℝ) (a.val : ℝ) - (a.val : ℝ)) * (stepMean W (u + k) - stepMean W u) / Q := by
  dsimp only
  rw [probeScaledIncrement, centeredPrefix_probe_eq, centeredPrefix_probe_eq,
    sum_stepMean_anchorRowTilt, sum_stepMean_anchorRowTilt, min_self, ← add_div]
  congr 1
  ring

theorem exists_stepMean_compact_lipschitz (W : Weights) {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v, u ∈ Icc a b → v ∈ Icc a b →
      |stepMean W u - stepMean W v| ≤ C * |u - v| := by
  let V := rowVariance ((W.c / W.b) ^ 2)
  have hCont : ContinuousOn (fun t => |V t|) (Icc a b) := by
    intro t ht
    have h := differentiableAt_rowVariance (pow_pos (div_pos W.c_pos W.b_pos) 2) (ha.trans_le ht.1)
    exact h.continuousAt.abs.continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hCont
  let K := |C| + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  have hBound (u : ℝ) (hu : u ∈ Icc a b) : ‖-V u‖ ≤ K := by
    rw [norm_neg, Real.norm_eq_abs]
    exact (hC (mem_image_of_mem _ hu)).trans (by dsimp only [K]; linarith [le_abs_self C])
  refine ⟨K, hK, fun u v hu hv => ?_⟩
  simpa only [Real.norm_eq_abs] using
    (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t (ht : t ∈ Icc a b) => (hasDerivAt_stepMean W (ha.trans_le ht.1)).hasDerivWithinAt) hBound hv hu

theorem probeScaledIncrement_lower_of_envelope (W : Weights) {n : ℕ}
    {u k Q M b L m : ℝ} (hQ : 1 ≤ Q) (hM : 0 ≤ M) (hb : 0 < b)
    (hLsq : L ^ 2 ≤ b / 32) (hSmall : b / 2 ≤ M / 64)
    (a : Fin (n + 1)) (ha₀ : 0 ≤ m - a.val) (ha₁ : m - a.val ≤ 1)
    (hTilt : |stepMean W (u + k) - stepMean W u| ≤ L * Real.sqrt M / Q)
    (x : Fin (n + 1) → ℕ)
    (hx : x ∉ anchoredDeviationEvent
      (finiteCenteredSteps W (anchorRowTilt a u k) (fun i (ω : Fin (n + 1) → ℕ) => ω i))
      (n + 1) a.val (b / 8) Q (M / 64)) (j : Fin (n + 1)) :
    -probeScaledIncrement W u Q a x j ≤ 3 * M / 32 + b * (((j.val : ℝ) - m) / Q ^ 2) ^ 2 / 2 := by
  let X := finiteCenteredSteps W (anchorRowTilt a u k) (fun i (ω : Fin (n + 1) → ℕ) => ω i)
  let Z := centeredPrefix X j.val x - centeredPrefix X a.val x
  let s := ((j.val : ℝ) - a.val) / Q ^ 2
  let t := ((j.val : ℝ) - m) / Q ^ 2
  let d := (m - a.val) / Q ^ 2
  let v := stepMean W (u + k) - stepMean W u
  have hQp : 0 < Q := zero_lt_one.trans_le hQ
  have hQ2 : 0 < Q ^ 2 := by positivity
  have hZS : |Z| / Q ≤ M / 64 + (b / 8) * s ^ 2 := by
    have h := show |Z| / Q - b / 8 * ((j.val : ℝ) - a.val) ^ 2 / Q ^ 4 ≤ M / 64 from
      le_of_not_gt (fun h => hx ⟨j.val, j.isLt.le, h⟩)
    have he : b / 8 * ((j.val : ℝ) - a.val) ^ 2 / Q ^ 4 = (b / 8) * s ^ 2 := by
      dsimp [s]
      rw [div_pow, ← pow_mul, mul_div_assoc]
    linarith only [h, he]
  have hmin : |min (j.val : ℝ) (a.val : ℝ) - (a.val : ℝ)| ≤ |(j.val : ℝ) - a.val| := by
    rcases le_total (j.val : ℝ) (a.val : ℝ) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, sub_self, abs_zero]; exact abs_nonneg _
  have hDrift : -((min (j.val : ℝ) (a.val : ℝ) - (a.val : ℝ)) * v / Q) ≤
      L * Real.sqrt M * |s| := by
    calc
      _ ≤ |(min (j.val : ℝ) (a.val : ℝ) - (a.val : ℝ)) * v / Q| := by
        rw [← abs_neg ((min (j.val : ℝ) (a.val : ℝ) - (a.val : ℝ)) * v / Q)]
        exact le_abs_self _
      _ = |min (j.val : ℝ) (a.val : ℝ) - (a.val : ℝ)| * |v| / Q := by
        rw [abs_div, abs_mul, abs_of_pos hQp]
      _ ≤ |(j.val : ℝ) - a.val| * (L * Real.sqrt M / Q) / Q :=
        div_le_div_of_nonneg_right (mul_le_mul hmin hTilt (abs_nonneg _) (abs_nonneg _)) hQp.le
      _ = _ := by
        dsimp [s]
        rw [abs_div, abs_of_pos hQ2]
        ring
  have hYoung : L * Real.sqrt M * |s| ≤ b * s ^ 2 / 8 + M / 16 := by
    have h1 := sq_nonneg (b * |s| - 4 * L * Real.sqrt M)
    have h2 := mul_le_mul_of_nonneg_right hLsq hM
    have h3 : |s| ^ 2 = s ^ 2 := sq_abs _
    have h4 : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM
    apply le_of_mul_le_mul_left _ hb
    nlinarith only [h1, h2, h3, h4, mul_nonneg (sq_nonneg b) (sq_nonneg s),
      mul_nonneg hM hb.le]
  have hd : 0 ≤ d ∧ d ≤ 1 :=
    ⟨div_nonneg ha₀ hQ2.le, (div_le_one hQ2).mpr (ha₁.trans (one_le_pow₀ hQ))⟩
  have hShift : s ^ 2 ≤ 2 * t ^ 2 + 2 := by
    have hEq : s = t + d := by dsimp [s, t, d]; ring
    rw [hEq]
    have hd2 := (sq_le_sq₀ hd.1 zero_le_one).mpr hd.2
    nlinarith only [sq_nonneg (t - d), hd2]
  have hU := probeScaledIncrement_eq_centered W u k Q a j x
  change probeScaledIncrement W u Q a x j = Z / Q +
    (min (j.val : ℝ) (a.val : ℝ) - (a.val : ℝ)) * v / Q at hU
  rw [hU, neg_add_rev]
  have hZ' : -(Z / Q) ≤ |Z| / Q := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right ((le_abs_self (-Z)).trans_eq (abs_neg Z)) hQp.le
  have hHS := mul_le_mul_of_nonneg_left hShift (show 0 ≤ b / 4 by positivity)
  change -((min (j.val : ℝ) (a.val : ℝ) - (a.val : ℝ)) * v / Q) + -(Z / Q) ≤ 3 * M / 32 + b * t ^ 2 / 2
  nlinarith only [hZS, hDrift, hYoung, hZ', hHS, hSmall]

end

end SixVertexJams.Probe

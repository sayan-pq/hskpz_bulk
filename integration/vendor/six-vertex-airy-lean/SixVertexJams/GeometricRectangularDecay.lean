import SixVertexJams.GeometricRectangleUpper

/-! # Quadratic decay away from the characteristic diagonal -/

namespace SixVertexJams.GeometricLPP

open Set MeasureTheory
open scoped ENNReal Topology

noncomputable section

private theorem contDiffAt_geometricMean {q a : ℝ} (ha : q * Real.exp a < 1) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (geometricMean q) a := by
  have h : ContDiffAt ℝ n (fun s => q * Real.exp s) a := by fun_prop
  exact h.div ((contDiffAt_const (c := (1 : ℝ))).sub h) (sub_ne_zero.mpr ha.ne')

private theorem contDiffAt_geometricLog {q a : ℝ} (ha : q * Real.exp a < 1) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (geometricLogNormalizer q) a := by
  have h : ContDiffAt ℝ n (fun s => 1 - q * Real.exp s) a := by fun_prop
  exact ((Real.contDiffAt_log.mpr (sub_ne_zero.mpr ha.ne')).comp a h).neg

private theorem iteratedDeriv_geometricLog_one {q a : ℝ} (ha : q * Real.exp a < 1) :
    iteratedDeriv 1 (geometricLogNormalizer q) a = geometricMean q a := by
  rw [iteratedDeriv_one]
  have h := (Real.hasDerivAt_exp a).const_mul q
  have hden := (hasDerivAt_const a (1 : ℝ)).sub h
  simpa only [geometricLogNormalizer, geometricMean, zero_sub, neg_div, neg_neg] using
    ((hden.log (sub_ne_zero.mpr ha.ne')).neg).deriv

private theorem iteratedDeriv_geometricMean_one_zero {q : ℝ} (hq : q < 1) :
    iteratedDeriv 1 (geometricMean q) 0 = q / (1 - q) ^ 2 := by
  rw [iteratedDeriv_one]
  have h := (Real.hasDerivAt_exp (0 : ℝ)).const_mul q
  have hden := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h
  have hne : 1 - q ≠ 0 := (sub_pos.mpr hq).ne'
  have hd : 1 - q * Real.exp 0 ≠ 0 := by simpa using hne
  apply (h.div hden hd).deriv.trans
  simp only [Real.exp_zero, mul_one, Pi.sub_apply, zero_sub]
  congr 1
  ring

private theorem uniform_rectangle_taylor {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    ∃ R B C : ℝ, 0 < R ∧ 0 ≤ B ∧ 0 ≤ C ∧
      (∀ s ∈ Icc (-R) R, q * Real.exp s < 1) ∧
      (∀ a ∈ Icc (-R) R,
        |geometricMean q a - geometricMean q 0 - (q / (1 - q)^2) * a| ≤ B * a^2) ∧
      (∀ a t : ℝ, 0 ≤ t → a ∈ Icc (-R) R → a + t / 2 ∈ Icc (-R) R →
        a - t / 2 ∈ Icc (-R) R →
        |geometricLogNormalizer q (a + t / 2) - geometricLogNormalizer q (a - t / 2) -
          t * geometricMean q a| ≤ C * t^3) := by
  let R := -(Real.log q) / 2
  have hlog : Real.log q < 0 := Real.log_neg hq hq₁
  have hR : 0 < R := by dsimp only [R]; linarith only [hlog]
  have hInt : -R < R := by linarith
  have h0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR.le⟩
  have hf (s : ℝ) (hs : s ∈ Icc (-R) R) : q * Real.exp s < 1 := by
    rw [← Real.exp_log hq, ← Real.exp_add, ← Real.exp_zero, Real.exp_lt_exp]
    linarith only [hs.2, hlog, show R = -(Real.log q) / 2 from rfl]
  have hMean (n : WithTop ℕ∞) (s : ℝ) (hs : s ∈ Icc (-R) R) :=
    contDiffAt_geometricMean (hf s hs) n
  have hLog (n : WithTop ℕ∞) (s : ℝ) (hs : s ∈ Icc (-R) R) :=
    contDiffAt_geometricLog (hf s hs) n
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image
    (continuousOn_iteratedDeriv_on_Icc hInt 2 (hMean _)).abs
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
    (continuousOn_iteratedDeriv_on_Icc hInt 3 (hLog _)).abs
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB (mem_image_of_mem (fun z =>
    |iteratedDeriv 2 (geometricMean q) z|) h0))
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC (mem_image_of_mem (fun z =>
    |iteratedDeriv 3 (geometricLogNormalizer q) z|) h0))
  refine ⟨R, B, C, hR, hB₀, hC₀, hf, ?_, ?_⟩
  · intro a ha
    have h := abs_taylor_remainder_Icc (n := 1) hInt h0 ha (hMean _)
      (fun s hs => hB (mem_image_of_mem (fun z => |iteratedDeriv 2 (geometricMean q) z|) hs))
    norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_geometricMean_one_zero hq₁,
      Nat.factorial, sq_abs] at h
    convert h using 1 <;> ring
  · intro a t ht ha hp hm
    let F := geometricLogNormalizer q
    let μ := geometricMean q a
    let d := iteratedDeriv 2 F a
    let P (w : ℝ) := F a + μ * (w - a) + d * (w - a)^2 / 2
    have hP (w : ℝ) (hw : w ∈ Icc (-R) R) : |F w - P w| ≤ C * |w - a|^3 := by
      have h := abs_taylor_remainder_Icc (n := 2) hInt ha hw (hLog _)
        (fun s hs => hC (mem_image_of_mem (fun z => |iteratedDeriv 3 F z|) hs))
      norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_geometricLog_one (hf a ha),
        Nat.factorial] at h
      convert h using 1
      dsimp [P, F, μ, d]
      ring
    change |F (a + t / 2) - F (a - t / 2) - t * μ| ≤ _
    rw [show F (a + t / 2) - F (a - t / 2) - t * μ =
      (F (a + t / 2) - P (a + t / 2)) - (F (a - t / 2) - P (a - t / 2)) by
        dsimp only [P]
        ring]
    refine (abs_sub _ _).trans ((add_le_add (hP _ hp) (hP _ hm)).trans ?_)
    have htp : a + t / 2 - a = t / 2 := by ring
    have htm : a - t / 2 - a = -(t / 2) := by ring
    rw [htp, htm, abs_neg, abs_of_nonneg (by positivity)]
    nlinarith only [mul_nonneg hC₀ (pow_nonneg ht 3)]

/-- A positive symmetric tilt gives a uniform cubic cost and a strictly
negative quadratic gain in the displacement from the diagonal. -/
theorem exists_rectangularExponent_parabolic_bound {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    ∃ C c δ : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 < δ ∧
      ∀ (m n : ℕ) (t : ℝ), 0 ≤ t → t ≤ δ →
        ∃ a : ℝ, q * Real.exp (a + t / 2) < 1 ∧ q * Real.exp (-a + t / 2) < 1 ∧
          rectangularExponent q a t m n ≤
            C * ((m : ℝ) + n) * t^3 - c * ((n : ℝ) - m)^2 * t / ((m : ℝ) + n + 1) := by
  obtain ⟨R, B, C, hR, hB, hC, hExp, hMean, hLog⟩ := uniform_rectangle_taylor hq hq₁
  let b := q / (1 - q)^2
  have hb : 0 < b := div_pos hq (sq_pos_of_pos (sub_pos.mpr hq₁))
  let κ := min (R / 2) (b / (2 * (B + 1)))
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hκR : κ ≤ R / 2 := min_le_left _ _
  have hκB : B * κ ≤ b / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * (B+1) by positivity)).mp
      (show κ ≤ b / (2 * (B+1)) from min_le_right _ _)
    nlinarith only [h, hκ.le]
  refine ⟨C, b * κ / 2, R, hC, by positivity, hR, ?_⟩
  intro m n t ht htR
  let S : ℝ := (m : ℝ) + n
  let d : ℝ := (n : ℝ) - m
  let a := κ * d / (S + 1)
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hS1 : 0 < S + 1 := by positivity
  have hd : |d| ≤ S := by
    apply abs_le.mpr
    dsimp only [d, S]
    constructor <;> linarith only [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
  have ha : |a| ≤ κ := by
    rw [abs_div, abs_of_pos hS1, abs_mul, abs_of_pos hκ, div_le_iff₀ hS1]
    exact mul_le_mul_of_nonneg_left (hd.trans (by linarith)) hκ.le
  have hD (z : ℝ) (hz : |z| ≤ κ) : z ∈ Icc (-R) R ∧
      z + t/2 ∈ Icc (-R) R ∧ z - t/2 ∈ Icc (-R) R := by
    obtain ⟨hl, hr⟩ := abs_le.mp hz
    simp only [mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩
  have hp := hD a ha
  have hm := hD (-a) (by simpa only [abs_neg] using ha)
  refine ⟨a, hExp _ hp.2.1, hExp _ hm.2.1, ?_⟩
  have hLP := (abs_le.mp (hLog a t ht hp.1 hp.2.1 hp.2.2)).2
  have hLM := (abs_le.mp (hLog (-a) t ht hm.1 hm.2.1 hm.2.2)).2
  have hMP : geometricMean q a ≤ geometricMean q 0 + b * a + B * a^2 := by
    have h := (abs_le.mp (hMean a hp.1)).2
    dsimp only [b]
    linarith only [h]
  have hMM : geometricMean q (-a) ≤ geometricMean q 0 - b * a + B * a^2 := by
    have h := (abs_le.mp (hMean (-a) hm.1)).2
    simp only [neg_sq] at h
    dsimp only [b]
    linarith only [h]
  have hMain : rectangularExponent q a t m n ≤
      C * S * t^3 - b * d * a * t + B * S * a^2 * t := by
    have h1 := mul_le_mul_of_nonneg_left hLP (Nat.cast_nonneg (α := ℝ) m)
    have h2 := mul_le_mul_of_nonneg_left hLM (Nat.cast_nonneg (α := ℝ) n)
    have h3 := mul_le_mul_of_nonneg_left hMP (mul_nonneg (Nat.cast_nonneg m) ht)
    have h4 := mul_le_mul_of_nonneg_left hMM (mul_nonneg (Nat.cast_nonneg n) ht)
    dsimp only [rectangularExponent, S, d]
    nlinarith only [h1, h2, h3, h4]
  have hCoeff : B * S * κ / (S + 1) ≤ b / 2 := by
    apply (div_le_iff₀ hS1).mpr
    calc
      _ = (B * κ) * S := by ring
      _ ≤ (b / 2) * S := mul_le_mul_of_nonneg_right hκB hS
      _ ≤ _ := by nlinarith only [hb.le]
  have hdA : 0 ≤ d * a := by
    rw [show d * a = κ * d^2 / (S + 1) by dsimp only [a]; ring]
    positivity
  have hErr := mul_le_mul_of_nonneg_right hCoeff (mul_nonneg hdA ht)
  have hAlgebra : B * S * κ / (S + 1) * (d * a * t) = B * S * a^2 * t := by
    dsimp only [a]
    ring
  rw [hAlgebra] at hErr
  refine hMain.trans ?_
  have hReduction : b * d * a * t - b / 2 * (d * a * t) =
      b * κ / 2 * d^2 * t / (S + 1) := by
    dsimp only [a]
    ring
  linarith only [hErr, hReduction]

theorem exists_homogeneousRectangle_upper_parabolic_bound {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    ∃ C c δ : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 < δ ∧
      ∀ (m n : ℕ) (t z : ℝ), 0 ≤ t → t ≤ δ →
        (rectangleLaw m n 0 0 (ENNReal.ofReal q * ENNReal.ofReal q))
          {x | z ≤ (lastPassage m n x : ℝ) - ((m : ℝ) + n) * geometricMean q 0} ≤
          ENNReal.ofReal (Real.exp
            (C * ((m : ℝ) + n) * t^3 - c * ((n : ℝ) - m)^2 * t / ((m : ℝ) + n + 1) - t * z)) := by
  obtain ⟨C, c, δ, hC, hc, hδ, h⟩ := exists_rectangularExponent_parabolic_bound hq hq₁
  refine ⟨C, c, δ, hC, hc, hδ, fun m n t z ht hδt => ?_⟩
  obtain ⟨a, ha, hb, he⟩ := h m n t ht hδt
  exact (homogeneousRectangle_upper_of_exponent m n hq hq₁ ht ha hb).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (sub_le_sub_right he _)))

end

end SixVertexJams.GeometricLPP

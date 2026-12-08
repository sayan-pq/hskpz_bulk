import AggarwalHuang.EllipticCampanatoHarmonic
import AggarwalHuang.EllipticDiscreteContinuumLimit

/-!
# Giaquinta Campanato Freezing and Interior Schauder Regularity (`C^{1, α/2}_{loc}`)

This module turns the sharp constant-coefficient Campanato decays of
`EllipticCampanatoHarmonic` (`exists_ellipticHarmonic_split`) into quantitative
interior `C^{1, α/2}` Schauder regularity for 2D divergence-form elliptic equations
`div(diag(1, a) ∇w) = div(f₁, f₂)` with Hölder coefficients `a, f₁, f₂ ∈ C^{0, α}`:

1. **Giaquinta Campanato Iteration (`campanato_iteration`)**:
   Elementary 30-line geometric iteration converting
   `φ(ρ) ≤ A ((ρ/R)^γ + ε) φ(R) + B R^β` (`0 < β < γ`, `ε ≤ ε₀(A, β, γ)`)
   into `φ(ρ) ≤ C₁ (ρ/R)^β φ(R) + C₂ B ρ^β`.
2. **Campanato-to-`C^{0, α/2}` Embedding (`campanato_holder_embedding`)**:
   Dyadic ball-average telescoping + Fubini symmetry `∫ g h_r = ∫ g_r h` (zero
   Lebesgue Differentiation Theorem boilerplate!) giving a `C^{0, α/2}` representative
   `g_rep =ᵐ g` with quantitative Hölder seminorm and sup bound.
3. **Giaquinta Freezing Two-Pass Schauder Theorem (`schauder_interior_holder_of_weakDivElliptic`)**:
   - Pass 1 (Morrey growth exponent `2 - α`)
   - Pass 2 (Campanato mean-oscillation exponent `2 + α`)
   - Embedding ⇒ `(g_t, g_y) ∈ C^{0, α/2}_{loc}` and `w ∈ C^{1, α/2}_{loc}` (`ContDiffOn ℝ 1 w`)
     with explicit quantitative Schauder norm bounds!
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open scoped BigOperators Topology Real ENNReal InnerProductSpace Convolution

noncomputable section

/-! ### Part 1: Giaquinta Campanato Iteration Lemma -/

/-- **Giaquinta Campanato Iteration Lemma**:
if `φ : ℝ → ℝ` is nonnegative and nondecreasing on `(0, R₀]` and satisfies
`φ ρ ≤ A * ((ρ / R) ^ γ + ε) * φ R + B * R ^ β` for all `0 < ρ ≤ R ≤ R₀`
with `0 < A`, `0 ≤ B`, `0 < β < γ`, and `ε ≤ τ ^ γ` where
`τ := (4 * A + 4) ^ (-(2 / (γ - β)))`, then for all `0 < ρ ≤ R ≤ R₀`:
`φ ρ ≤ τ ^ (-β) * (ρ / R) ^ β * φ R + (τ ^ (-β) / (τ ^ β - τ ^ ((β + γ) / 2))) * B * ρ ^ β`. -/
theorem campanato_iteration {φ : ℝ → ℝ} {R₀ A B β γ ε : ℝ}
    (_hR₀ : 0 < R₀) (hA : 0 < A) (hB : 0 ≤ B) (hβ : 0 < β) (hβγ : β < γ)
    (hφNN : ∀ r, 0 < r → r ≤ R₀ → 0 ≤ φ r)
    (hφMono : ∀ r₁ r₂, 0 < r₁ → r₁ ≤ r₂ → r₂ ≤ R₀ → φ r₁ ≤ φ r₂)
    (hStep : ∀ ρ R, 0 < ρ → ρ ≤ R → R ≤ R₀ →
      φ ρ ≤ A * ((ρ / R) ^ γ + ε) * φ R + B * R ^ β)
    (hε : ε ≤ ((4 * A + 4) ^ (-(2 / (γ - β)))) ^ γ) :
    let τ : ℝ := (4 * A + 4) ^ (-(2 / (γ - β)))
    let σ : ℝ := (β + γ) / 2
    let C₁ : ℝ := τ ^ (-β)
    let C₂ : ℝ := τ ^ (-β) / (τ ^ β - τ ^ σ)
    0 < C₁ ∧ 0 < C₂ ∧
    ∀ ρ R, 0 < ρ → ρ ≤ R → R ≤ R₀ →
      φ ρ ≤ C₁ * (ρ / R) ^ β * φ R + C₂ * B * ρ ^ β := by
  intro τ σ C₁ C₂
  have hBase : 1 < 4 * A + 4 := by linarith only [hA]
  have hBasePos : 0 < 4 * A + 4 := by linarith only [hA]
  have hDiffPos : 0 < γ - β := sub_pos.mpr hβγ
  have hExpNeg : -(2 / (γ - β)) < 0 := neg_lt_zero.mpr (div_pos two_pos hDiffPos)
  have hτPos : 0 < τ := Real.rpow_pos_of_pos hBasePos _
  have hτLt1 : τ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hBase hExpNeg
  have hβσ : β < σ := by dsimp only [σ]; linarith only [hβγ]
  have hσγ : σ < γ := by dsimp only [σ]; linarith only [hβγ]
  have hτPowLt : τ ^ σ < τ ^ β := Real.rpow_lt_rpow_of_exponent_gt hτPos hτLt1 hβσ
  have hDenPos : 0 < τ ^ β - τ ^ σ := sub_pos.mpr hτPowLt
  have hC₁Pos : 0 < C₁ := Real.rpow_pos_of_pos hτPos _
  have hC₂Pos : 0 < C₂ := div_pos hC₁Pos hDenPos
  refine ⟨hC₁Pos, hC₂Pos, fun ρ R hρ hρR hRR₀ => ?_⟩
  have hRPos : 0 < R := hρ.trans_le hρR
  -- Key contraction constant: `2 * A * τ ^ (γ - σ) ≤ 1`!
  have hContr : 2 * A * τ ^ (γ - σ) ≤ 1 := by
    have hExpEq : -(2 / (γ - β)) * (γ - σ) = -1 := by
      dsimp only [σ]; field_simp [hDiffPos.ne']; ring
    have hPowEq : τ ^ (γ - σ) = (4 * A + 4)⁻¹ := by
      dsimp only [τ]
      rw [← Real.rpow_mul hBasePos.le, hExpEq, Real.rpow_neg_one]
    rw [hPowEq, ← div_eq_mul_inv, div_le_one hBasePos]
    linarith only [hA]
  -- One-step inequality: for any `0 < r ≤ R₀`, `φ (τ * r) ≤ τ ^ σ * φ r + B * r ^ β`!
  have hOneStep (r : ℝ) (hr : 0 < r) (hrR₀ : r ≤ R₀) :
      φ (τ * r) ≤ τ ^ σ * φ r + B * r ^ β := by
    have hτrPos : 0 < τ * r := mul_pos hτPos hr
    have hτrLe : τ * r ≤ r := mul_le_of_le_one_left hr.le hτLt1.le
    have hS := hStep (τ * r) r hτrPos hτrLe hrR₀
    rw [mul_div_cancel_right₀ τ hr.ne'] at hS
    have hφrNN : 0 ≤ φ r := hφNN r hr hrR₀
    have h1 : A * (τ ^ γ + ε) ≤ 2 * A * τ ^ γ := by nlinarith only [hA, hε]
    have h2 : 2 * A * τ ^ γ ≤ τ ^ σ := by
      have hSplit : τ ^ γ = τ ^ (γ - σ) * τ ^ σ := by
        rw [← Real.rpow_add hτPos, sub_add_cancel]
      rw [hSplit, ← mul_assoc]
      exact mul_le_of_le_one_left (Real.rpow_pos_of_pos hτPos _).le hContr
    have h3 : A * (τ ^ γ + ε) * φ r ≤ τ ^ σ * φ r :=
      mul_le_mul_of_nonneg_right (h1.trans h2) hφrNN
    linarith only [hS, h3]
  -- Exact induction on `k : ℕ`: `φ (τ ^ k * R) ≤ τ ^ (k * σ) * φ R + (τ ^ β - τ ^ σ)⁻¹ * B * (τ ^ k * R) ^ β`!
  let C := (τ ^ β - τ ^ σ)⁻¹
  have hCPos : 0 < C := inv_pos.mpr hDenPos
  have hInd (k : ℕ) :
      φ (τ ^ k * R) ≤ τ ^ ((k : ℝ) * σ) * φ R + C * B * (τ ^ k * R) ^ β := by
    induction k with
    | zero =>
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, Real.rpow_zero]
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hCPos.le hB) (Real.rpow_nonneg hRPos.le _))
    | succ k ih =>
      have htkPos : 0 < τ ^ k * R := mul_pos (pow_pos hτPos k) hRPos
      have htkLeR : τ ^ k * R ≤ R := mul_le_of_le_one_left hRPos.le (pow_le_one₀ hτPos.le hτLt1.le)
      have hStepK := hOneStep (τ ^ k * R) htkPos (htkLeR.trans hRR₀)
      rw [show τ * (τ ^ k * R) = τ ^ (k + 1) * R by rw [pow_succ']; ring] at hStepK
      have h1 := hStepK.trans (add_le_add_left (mul_le_mul_of_nonneg_left ih (Real.rpow_pos_of_pos hτPos _).le) _)
      have hExp1 : τ ^ σ * τ ^ ((k : ℝ) * σ) = τ ^ (((k + 1 : ℕ) : ℝ) * σ) := by
        rw [← Real.rpow_add hτPos]; congr 1; push_cast; ring
      have hAlgC : τ ^ σ * C + 1 = C * τ ^ β := by
        dsimp only [C]; field_simp [hDenPos.ne']; ring
      have hExp2 : (τ ^ (k + 1) * R) ^ β = τ ^ β * (τ ^ k * R) ^ β := by
        rw [pow_succ', mul_assoc, Real.mul_rpow hτPos.le htkPos.le]
      calc φ (τ ^ (k + 1) * R)
          ≤ τ ^ σ * (τ ^ ((k : ℝ) * σ) * φ R + C * B * (τ ^ k * R) ^ β) + B * (τ ^ k * R) ^ β := h1
        _ = (τ ^ σ * τ ^ ((k : ℝ) * σ)) * φ R + (τ ^ σ * C + 1) * B * (τ ^ k * R) ^ β := by ring
        _ = τ ^ (((k + 1 : ℕ) : ℝ) * σ) * φ R + (C * τ ^ β) * B * (τ ^ k * R) ^ β := by rw [hExp1, hAlgC]
        _ = τ ^ (((k + 1 : ℕ) : ℝ) * σ) * φ R + C * B * (τ ^ β * (τ ^ k * R) ^ β) := by ring
        _ = τ ^ (((k + 1 : ℕ) : ℝ) * σ) * φ R + C * B * (τ ^ (k + 1) * R) ^ β := by rw [hExp2]
  -- Pick `k : ℕ` with `τ ^ (k + 1) * R < ρ ≤ τ ^ k * R`!
  have hExK : ∃ k : ℕ, τ ^ (k + 1) * R < ρ := by
    have hLim : Tendsto (fun k : ℕ => τ ^ (k + 1) * R) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hτPos.le hτLt1).comp (tendsto_add_atTop_nat 1)).mul_const R
    exact (hLim.eventually (Iio_mem_nhds hρ)).exists
  classical
  let k := Nat.find hExK
  have hkLo : τ ^ (k + 1) * R < ρ := Nat.find_spec hExK
  have hkHi : ρ ≤ τ ^ k * R := by
    cases hk0 : k with
    | zero => simpa only [pow_zero, one_mul] using hρR
    | succ k' =>
      have hNot : ¬(τ ^ (k' + 1) * R < ρ) := Nat.find_min hExK (by omega : k' < k)
      exact le_of_not_gt hNot
  have htkLeR : τ ^ k * R ≤ R := mul_le_of_le_one_left hRPos.le (pow_le_one₀ hτPos.le hτLt1.le)
  have hMono := (hφMono ρ (τ ^ k * R) hρ hkHi (htkLeR.trans hRR₀)).trans (hInd k)
  -- Bound `τ ^ k ≤ τ⁻¹ * (ρ / R)` ⇒ `(τ ^ k) ^ β ≤ C₁ * (ρ / R) ^ β` and `(τ ^ k * R) ^ β ≤ C₁ * ρ ^ β`!
  have htkBound : τ ^ k ≤ τ⁻¹ * (ρ / R) := by
    have h1 : τ * (τ ^ k * R) < ρ := by rw [← mul_assoc, ← pow_succ']; exact hkLo
    have h2 : τ ^ k * R < τ⁻¹ * ρ := by
      calc τ ^ k * R = τ⁻¹ * (τ * (τ ^ k * R)) := by rw [← mul_assoc, inv_mul_cancel₀ hτPos.ne', one_mul]
        _ < τ⁻¹ * ρ := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hτPos)
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hRPos).mpr h2.le
  have hTerm1 : τ ^ ((k : ℝ) * σ) ≤ C₁ * (ρ / R) ^ β := by
    have hLeBeta : τ ^ ((k : ℝ) * σ) ≤ τ ^ ((k : ℝ) * β) :=
      Real.rpow_le_rpow_of_exponent_ge hτPos hτLt1.le (mul_le_mul_of_nonneg_left hβσ.le (Nat.cast_nonneg k))
    have hPowEq : τ ^ ((k : ℝ) * β) = (τ ^ k) ^ β := by
      rw [← Real.rpow_natCast τ k, ← Real.rpow_mul hτPos.le]
    have hRpow := Real.rpow_le_rpow (pow_nonneg hτPos.le k) htkBound hβ.le
    rw [Real.mul_rpow (inv_nonneg.mpr hτPos.le) (div_nonneg hρ.le hRPos.le),
      ← Real.rpow_neg_one τ, ← Real.rpow_mul hτPos.le, neg_one_mul] at hRpow
    exact (hLeBeta.trans_eq hPowEq).trans hRpow
  have hTerm2 : (τ ^ k * R) ^ β ≤ C₁ * ρ ^ β := by
    have hBound : τ ^ k * R ≤ τ⁻¹ * ρ := by
      have h1 := mul_le_mul_of_nonneg_right htkBound hRPos.le
      rwa [mul_assoc, div_mul_cancel₀ ρ hRPos.ne'] at h1
    have hRpow := Real.rpow_le_rpow (mul_nonneg (pow_nonneg hτPos.le k) hRPos.le) hBound hβ.le
    rw [Real.mul_rpow (inv_nonneg.mpr hτPos.le) hρ.le,
      ← Real.rpow_neg_one τ, ← Real.rpow_mul hτPos.le, neg_one_mul] at hRpow
    exact hRpow
  have hC₂Eq : C * C₁ = C₂ := by dsimp only [C, C₁, C₂]; ring
  have h1 := mul_le_mul_of_nonneg_right hTerm1 (hφNN R hRPos hRR₀)
  have h2 := mul_le_mul_of_nonneg_left hTerm2 (mul_nonneg hCPos.le hB)
  calc φ ρ ≤ τ ^ ((k : ℝ) * σ) * φ R + C * B * (τ ^ k * R) ^ β := hMono
    _ ≤ C₁ * (ρ / R) ^ β * φ R + C * B * (C₁ * ρ ^ β) := add_le_add h1 h2
    _ = C₁ * (ρ / R) ^ β * φ R + (C * C₁) * B * ρ ^ β := by ring
    _ = C₁ * (ρ / R) ^ β * φ R + C₂ * B * ρ ^ β := by rw [hC₂Eq]

/-! ### Part 2: Campanato-to-`C^{0, α/2}` Embedding on Open Sets in `ℝ × ℝ` -/

/-- Exact volume of a square box `Ioo (p.1 - r) (p.1 + r) ×ˢ Ioo (p.2 - r) (p.2 + r)` (`r > 0`) equals `4 r²`. -/
lemma volume_real_sqBall (p : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball p r) = 4 * r ^ 2 := by
  have hEq : Metric.ball p r = Ioo (p.1 - r) (p.1 + r) ×ˢ Ioo (p.2 - r) (p.2 + r) := by
    ext q
    simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt,
      Set.mem_prod, Set.mem_Ioo]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [hEq, Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith only [hr]), ENNReal.toReal_ofReal (by linarith only [hr])]
  ring

/-- Box average of `g : ℝ × ℝ → ℝ` on the `L^∞`-ball `Metric.ball p r`. -/
def sqBallAvg (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (r : ℝ) : ℝ :=
  (4 * r ^ 2)⁻¹ * ∫ q in Metric.ball p r, g q

set_option maxHeartbeats 600000 in
/-- **Campanato-to-`C^{0, α/2}` Embedding** (zero Lebesgue Differentiation Theorem boilerplate!):
if `U ⊆ ℝ × ℝ` is open, `g ∈ L²(U')` on a neighborhood `U' ⊇ ⋃_{p ∈ U} Metric.ball p R₁`,
and for every `p ∈ U` and `0 < r ≤ R₁`:
`∫ q in Metric.ball p r, (g q - sqBallAvg g p r) ^ 2 ≤ K * r ^ (2 + α)` (`0 < α`, `0 ≤ K`),
then there exists `g_rep : ℝ × ℝ → ℝ` such that:
1. `(Mean approximation)` `∀ p ∈ U, ∀ r ∈ Ioc 0 R₁, |g_rep p - sqBallAvg g p r| ≤ (2 / (1 - 2 ^ (-(α / 2)))) * √K * r ^ (α / 2)`
2. `(Quantitative Hölder)` `∀ p ∈ U, ∀ q ∈ U, dist p q ≤ R₁ / 2 → |g_rep p - g_rep q| ≤ (8 / (1 - 2 ^ (-(α / 2)))) * √K * dist p q ^ (α / 2)`
3. `(A.e. identification)` `g =ᵐ[volume.restrict U] g_rep`. -/
theorem campanato_holder_embedding {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {R₁ α K : ℝ} (hR₁ : 0 < R₁) (hα : 0 < α) (hK : 0 ≤ K)
    {g : ℝ × ℝ → ℝ}
    (hgLp : ∀ p ∈ U, MemLp g 2 (volume.restrict (Metric.ball p R₁)))
    (hCamp : ∀ p ∈ U, ∀ r : ℝ, 0 < r → r ≤ R₁ →
      (∫ q in Metric.ball p r, (g q - sqBallAvg g p r) ^ 2) ≤ K * r ^ (2 + α)) :
    let q_r : ℝ := 2 ^ (-(α / 2))
    ∃ g_rep : ℝ × ℝ → ℝ,
      ContinuousOn g_rep U ∧
      (∀ p ∈ U, ∀ r : ℝ, 0 < r → r ≤ R₁ →
        |g_rep p - sqBallAvg g p r| ≤ (2 / (1 - q_r)) * Real.sqrt K * r ^ (α / 2)) ∧
      (∀ p ∈ U, ∀ q ∈ U, dist p q ≤ R₁ / 2 →
        |g_rep p - g_rep q| ≤ ((6 * (2 : ℝ) ^ (α / 2)) / (1 - q_r)) * Real.sqrt K * dist p q ^ (α / 2)) ∧
      (g =ᵐ[volume.restrict U] g_rep) := by
  intro q_r
  have hqrPos : 0 < q_r := Real.rpow_pos_of_pos two_pos _
  have hqrLt1 : q_r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith only [hα])
  have h1mqPos : 0 < 1 - q_r := sub_pos.mpr hqrLt1
  have h2αPos : 0 < (2 : ℝ) ^ (α / 2) := Real.rpow_pos_of_pos two_pos _
  -- Step 1: Comparing averages on two overlapping balls `Metric.ball p₁ r₁` and `Metric.ball p₂ r₂`
  -- containing a common ball `Metric.ball p₀ s` (`s > 0`):
  have hAvgDiff {p₁ p₂ p₀ : ℝ × ℝ} {r₁ r₂ s : ℝ} (hp₁ : p₁ ∈ U) (hp₂ : p₂ ∈ U)
      (hr₁ : 0 < r₁) (hr₁Le : r₁ ≤ R₁) (hr₂ : 0 < r₂) (hr₂Le : r₂ ≤ R₁) (hs : 0 < s)
      (hSub1 : Metric.ball p₀ s ⊆ Metric.ball p₁ r₁)
      (hSub2 : Metric.ball p₀ s ⊆ Metric.ball p₂ r₂) :
      |sqBallAvg g p₁ r₁ - sqBallAvg g p₂ r₂| ≤
        Real.sqrt ((K * r₁ ^ (2 + α) + K * r₂ ^ (2 + α)) / (2 * s ^ 2)) := by
    haveI : IsFiniteMeasure (volume.restrict (Metric.ball p₁ R₁)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
    haveI : IsFiniteMeasure (volume.restrict (Metric.ball p₂ R₁)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
    haveI : IsFiniteMeasure (volume.restrict (Metric.ball p₁ r₁)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
    haveI : IsFiniteMeasure (volume.restrict (Metric.ball p₂ r₂)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
    haveI : IsFiniteMeasure (volume.restrict (Metric.ball p₀ s)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
    have hg1 : MemLp g 2 (volume.restrict (Metric.ball p₁ r₁)) :=
      (hgLp p₁ hp₁).mono_measure (Measure.restrict_mono (Metric.ball_subset_ball hr₁Le) le_rfl)
    have hg2 : MemLp g 2 (volume.restrict (Metric.ball p₂ r₂)) :=
      (hgLp p₂ hp₂).mono_measure (Measure.restrict_mono (Metric.ball_subset_ball hr₂Le) le_rfl)
    have hI1 : IntegrableOn (fun q => (g q - sqBallAvg g p₁ r₁) ^ 2) (Metric.ball p₁ r₁) :=
      (hg1.sub (memLp_const _)).integrable_sq
    have hI2 : IntegrableOn (fun q => (g q - sqBallAvg g p₂ r₂) ^ 2) (Metric.ball p₂ r₂) :=
      (hg2.sub (memLp_const _)).integrable_sq
    have hPt (q : ℝ × ℝ) : (sqBallAvg g p₁ r₁ - sqBallAvg g p₂ r₂) ^ 2 ≤
        2 * (g q - sqBallAvg g p₁ r₁) ^ 2 + 2 * (g q - sqBallAvg g p₂ r₂) ^ 2 := by
      nlinarith only [sq_nonneg ((g q - sqBallAvg g p₁ r₁) + (g q - sqBallAvg g p₂ r₂))]
    have hIntLe : (∫ _q in Metric.ball p₀ s, (sqBallAvg g p₁ r₁ - sqBallAvg g p₂ r₂) ^ 2) ≤
        2 * (∫ q in Metric.ball p₀ s, (g q - sqBallAvg g p₁ r₁) ^ 2) +
        2 * (∫ q in Metric.ball p₀ s, (g q - sqBallAvg g p₂ r₂) ^ 2) := by
      have hIntL : IntegrableOn (fun _ : ℝ × ℝ => (sqBallAvg g p₁ r₁ - sqBallAvg g p₂ r₂) ^ 2) (Metric.ball p₀ s) :=
        integrableOn_const MeasureTheory.measure_ball_lt_top.ne
      have hIntR1 : IntegrableOn (fun q => (g q - sqBallAvg g p₁ r₁) ^ 2) (Metric.ball p₀ s) := hI1.mono_set hSub1
      have hIntR2 : IntegrableOn (fun q => (g q - sqBallAvg g p₂ r₂) ^ 2) (Metric.ball p₀ s) := hI2.mono_set hSub2
      have hIntR : IntegrableOn (fun q => 2 * (g q - sqBallAvg g p₁ r₁) ^ 2 + 2 * (g q - sqBallAvg g p₂ r₂) ^ 2) (Metric.ball p₀ s) :=
        (hIntR1.const_mul 2).add (hIntR2.const_mul 2)
      refine (setIntegral_mono_on hIntL hIntR measurableSet_ball fun q _ => hPt q).trans_eq ?_
      rw [integral_add (hIntR1.const_mul 2) (hIntR2.const_mul 2), integral_const_mul, integral_const_mul]
    rw [setIntegral_const, smul_eq_mul, volume_real_sqBall p₀ hs] at hIntLe
    have hM1 : (∫ q in Metric.ball p₀ s, (g q - sqBallAvg g p₁ r₁) ^ 2) ≤ K * r₁ ^ (2 + α) :=
      (setIntegral_mono_set hI1 (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall fun _ h => hSub1 h)).trans (hCamp p₁ hp₁ r₁ hr₁ hr₁Le)
    have hM2 : (∫ q in Metric.ball p₀ s, (g q - sqBallAvg g p₂ r₂) ^ 2) ≤ K * r₂ ^ (2 + α) :=
      (setIntegral_mono_set hI2 (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall fun _ h => hSub2 h)).trans (hCamp p₂ hp₂ r₂ hr₂ hr₂Le)
    have hSq : (sqBallAvg g p₁ r₁ - sqBallAvg g p₂ r₂) ^ 2 ≤
        (K * r₁ ^ (2 + α) + K * r₂ ^ (2 + α)) / (2 * s ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hIntLe, hM1, hM2]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hSq
  -- Step 2: Consecutive dyadic difference `|sqBallAvg g p (r / 2) - sqBallAvg g p r| ≤ 2 * √K * r ^ (α / 2)`!
  have hStepDyadic {p : ℝ × ℝ} (hp : p ∈ U) {r : ℝ} (hr : 0 < r) (hrLe : r ≤ R₁) :
      |sqBallAvg g p (r / 2) - sqBallAvg g p r| ≤ 2 * Real.sqrt K * r ^ (α / 2) := by
    have h1 := hAvgDiff hp hp (half_pos hr) (by linarith only [hr, hrLe]) hr hrLe (half_pos hr)
      Subset.rfl (Metric.ball_subset_ball (by linarith only [hr]))
    refine h1.trans ?_
    have hLe : (K * (r / 2) ^ (2 + α) + K * r ^ (2 + α)) / (2 * (r / 2) ^ 2) ≤ 4 * K * r ^ α := by
      have hr2 : (r / 2) ^ (2 + α) ≤ r ^ (2 + α) :=
        Real.rpow_le_rpow (half_pos hr).le (by linarith only [hr]) (by positivity)
      have hNum : K * (r / 2) ^ (2 + α) + K * r ^ (2 + α) ≤ 2 * K * r ^ (2 + α) := by
        have := mul_le_mul_of_nonneg_left hr2 hK; linarith only [this]
      have hDen : 2 * (r / 2) ^ 2 = r ^ 2 / 2 := by ring
      rw [hDen, div_le_iff₀ (by positivity)]
      have hSplit : r ^ (2 + α) = r ^ 2 * r ^ α := by
        rw [Real.rpow_add hr, Real.rpow_two]
      rw [hSplit] at hNum ⊢
      linarith only [hNum]
    calc Real.sqrt ((K * (r / 2) ^ (2 + α) + K * r ^ (2 + α)) / (2 * (r / 2) ^ 2))
        ≤ Real.sqrt (4 * K * r ^ α) := Real.sqrt_le_sqrt hLe
      _ = Real.sqrt 4 * Real.sqrt K * Real.sqrt (r ^ α) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
      _ = 2 * Real.sqrt K * r ^ (α / 2) := by
          have hS4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
          have hSr : Real.sqrt (r ^ α) = r ^ (α / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]; congr 1; ring
          rw [hS4, hSr]
  -- Step 3: Dyadic telescoping from `r` down to `r / 2 ^ k`:
  have hDyadicSum {p : ℝ × ℝ} (hp : p ∈ U) {r : ℝ} (hr : 0 < r) (hrLe : r ≤ R₁) (k : ℕ) :
      |sqBallAvg g p (r / 2 ^ k) - sqBallAvg g p r| ≤
        (2 / (1 - q_r)) * Real.sqrt K * r ^ (α / 2) * (1 - q_r ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hrkPos : 0 < r / 2 ^ k := div_pos hr (pow_pos two_pos k)
      have hrkLe : r / 2 ^ k ≤ R₁ := (div_le_self hr.le (one_le_pow₀ one_le_two)).trans hrLe
      have hStep := hStepDyadic hp hrkPos hrkLe
      have hDivEq : (r / 2 ^ k) / 2 = r / 2 ^ (k + 1) := by rw [pow_succ]; ring
      rw [hDivEq] at hStep
      have hPowEq : (r / 2 ^ k) ^ (α / 2) = r ^ (α / 2) * q_r ^ k := by
        rw [Real.div_rpow hr.le (pow_nonneg zero_le_two k), div_eq_mul_inv,
          ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two]
        congr 1
        dsimp only [q_r]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(α / 2))) k, ← Real.rpow_mul zero_le_two]
        congr 1; ring
      rw [hPowEq] at hStep
      have hTri := abs_sub_le (sqBallAvg g p (r / 2 ^ (k + 1))) (sqBallAvg g p (r / 2 ^ k)) (sqBallAvg g p r)
      have hAlg : (2 / (1 - q_r)) * Real.sqrt K * r ^ (α / 2) * (1 - q_r ^ k) +
          2 * Real.sqrt K * (r ^ (α / 2) * q_r ^ k) =
          (2 / (1 - q_r)) * Real.sqrt K * r ^ (α / 2) * (1 - q_r ^ (k + 1)) := by
        rw [pow_succ]; field_simp [h1mqPos.ne']; ring
      linarith only [hTri, ih, hStep, hAlg]
  -- Step 4: For EVERY `p ∈ U`, `k ↦ sqBallAvg g p (R₁ / 2 ^ k)` is Cauchy, defining `g_rep p`!
  have hCauchy (p : ℝ × ℝ) (hp : p ∈ U) : CauchySeq (fun k : ℕ => sqBallAvg g p (R₁ / 2 ^ k)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hLim : Tendsto (fun k : ℕ => (2 / (1 - q_r)) * Real.sqrt K * (R₁ / 2 ^ k) ^ (α / 2)) atTop (𝓝 0) := by
      have hPow : Tendsto (fun k : ℕ => q_r ^ k) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hqrPos.le hqrLt1
      have hEq (k : ℕ) : (2 / (1 - q_r)) * Real.sqrt K * (R₁ / 2 ^ k) ^ (α / 2) =
          ((2 / (1 - q_r)) * Real.sqrt K * R₁ ^ (α / 2)) * q_r ^ k := by
        rw [Real.div_rpow hR₁.le (pow_nonneg zero_le_two k), div_eq_mul_inv (R₁ ^ (α / 2)),
          ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two]
        have hQ : (2 : ℝ) ^ (-((k : ℝ) * (α / 2))) = q_r ^ k := by
          dsimp only [q_r]; rw [← Real.rpow_natCast _ k, ← Real.rpow_mul zero_le_two]; congr 1; ring
        rw [hQ]; ring
      simp_rw [hEq]
      simpa only [mul_zero] using hPow.const_mul _
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hLim) ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hrmPos : 0 < R₁ / 2 ^ m := div_pos hR₁ (pow_pos two_pos m)
    have hrmLe : R₁ / 2 ^ m ≤ R₁ := div_le_self hR₁.le (one_le_pow₀ one_le_two)
    have hD := hDyadicSum hp hrmPos hrmLe d
    rw [show (R₁ / 2 ^ m) / 2 ^ d = R₁ / 2 ^ (m + d) by rw [pow_add]; ring] at hD
    rw [Real.dist_eq, abs_sub_comm]
    have h1 : 1 - q_r ^ d ≤ 1 := by linarith only [pow_nonneg hqrPos.le d]
    have h2 : (2 / (1 - q_r)) * Real.sqrt K * (R₁ / 2 ^ m) ^ (α / 2) * (1 - q_r ^ d) ≤
        (2 / (1 - q_r)) * Real.sqrt K * (R₁ / 2 ^ m) ^ (α / 2) :=
      mul_le_of_le_one_right (by positivity) h1
    have h3 := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h3
    exact (hD.trans h2).trans_lt h3
  classical
  let g_rep (p : ℝ × ℝ) : ℝ := if hp : p ∈ U then (cauchySeq_tendsto_of_complete (hCauchy p hp)).choose else 0
  have hRepLim (p : ℝ × ℝ) (hp : p ∈ U) :
      Tendsto (fun k : ℕ => sqBallAvg g p (R₁ / 2 ^ k)) atTop (𝓝 (g_rep p)) := by
    simpa only [g_rep, dif_pos hp] using (cauchySeq_tendsto_of_complete (hCauchy p hp)).choose_spec
  -- Step 5: For EVERY `p ∈ U` and EVERY `0 < r ≤ R₁`, `|g_rep p - sqBallAvg g p r| ≤ (2 / (1 - q_r)) * √K * r ^ (α / 2)`!
  -- First show `sqBallAvg g p (r / 2 ^ k) → g_rep p` too (comparing `r / 2 ^ k` with `R₁ / 2 ^ j` at same scale)!
  have hRepAvgBound (p : ℝ × ℝ) (hp : p ∈ U) (r : ℝ) (hr : 0 < r) (hrLe : r ≤ R₁) :
      |g_rep p - sqBallAvg g p r| ≤ (2 / (1 - q_r)) * Real.sqrt K * r ^ (α / 2) := by
    have hLimR : Tendsto (fun k : ℕ => sqBallAvg g p (r / 2 ^ k)) atTop (𝓝 (g_rep p)) := by
      -- Since `r ≤ R₁`, pick `m` with `R₁ / 2 ^ (m + 1) < r ≤ R₁ / 2 ^ m`, then for every `k`,
      -- `r / 2 ^ k` and `R₁ / 2 ^ (m + k)` lie within factor 2 of each other!
      have hExM : ∃ m : ℕ, R₁ / 2 ^ (m + 1) < r := by
        have hLim : Tendsto (fun m : ℕ => R₁ / 2 ^ (m + 1)) atTop (𝓝 0) := by
          simpa only [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num)).comp (tendsto_add_atTop_nat 1)).const_mul R₁ |>.congr fun m => by
            simp only [Function.comp_apply, inv_pow, div_eq_mul_inv, one_mul]
        exact (hLim.eventually (Iio_mem_nhds hr)).exists
      let m := Nat.find hExM
      have hmLo : R₁ / 2 ^ (m + 1) < r := Nat.find_spec hExM
      have hmHi : r ≤ R₁ / 2 ^ m := by
        cases hm0 : m with
        | zero => simpa only [pow_zero, div_one] using hrLe
        | succ m' => exact le_of_not_gt (Nat.find_min hExM (by omega : m' < m))
      have hDiffZero : Tendsto (fun k : ℕ => sqBallAvg g p (r / 2 ^ k) - sqBallAvg g p (R₁ / 2 ^ (m + k))) atTop (𝓝 0) := by
        have hBd (k : ℕ) : |sqBallAvg g p (r / 2 ^ k) - sqBallAvg g p (R₁ / 2 ^ (m + k))| ≤
            Real.sqrt (4 * K * (R₁ / 2 ^ (m + k)) ^ α) := by
          have hrkPos : 0 < r / 2 ^ k := div_pos hr (pow_pos two_pos k)
          have hRkPos : 0 < R₁ / 2 ^ (m + k) := div_pos hR₁ (pow_pos two_pos (m + k))
          have hrkLeRk : r / 2 ^ k ≤ R₁ / 2 ^ (m + k) := by
            rw [pow_add, ← div_div]; exact div_le_div_of_nonneg_right hmHi (pow_nonneg zero_le_two k)
          have hRkHalf : (R₁ / 2 ^ (m + k)) / 2 < r / 2 ^ k := by
            rw [div_div, ← pow_succ, show m + k + 1 = m + 1 + k by omega, pow_add, ← div_div]
            exact div_lt_div_of_pos_right hmLo (pow_pos two_pos k)
          have h1 := hAvgDiff hp hp hrkPos (hrkLeRk.trans (div_le_self hR₁.le (one_le_pow₀ one_le_two)))
            hRkPos (div_le_self hR₁.le (one_le_pow₀ one_le_two)) hrkPos Subset.rfl (Metric.ball_subset_ball hrkLeRk)
          refine h1.trans (Real.sqrt_le_sqrt ?_)
          have hNum : K * (r / 2 ^ k) ^ (2 + α) + K * (R₁ / 2 ^ (m + k)) ^ (2 + α) ≤
              2 * K * (R₁ / 2 ^ (m + k)) ^ (2 + α) := by
            have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hrkPos.le hrkLeRk (z := 2 + α) (by positivity)) hK
            linarith only [this]
          have hDen : (R₁ / 2 ^ (m + k)) ^ 2 / 2 ≤ 2 * (r / 2 ^ k) ^ 2 := by nlinarith only [hRkHalf, hRkPos]
          calc (K * (r / 2 ^ k) ^ (2 + α) + K * (R₁ / 2 ^ (m + k)) ^ (2 + α)) / (2 * (r / 2 ^ k) ^ 2)
              ≤ (2 * K * (R₁ / 2 ^ (m + k)) ^ (2 + α)) / ((R₁ / 2 ^ (m + k)) ^ 2 / 2) :=
                div_le_div₀ (by positivity) hNum (by positivity) hDen
            _ = 4 * K * (R₁ / 2 ^ (m + k)) ^ α := by
                rw [Real.rpow_add hRkPos, Real.rpow_two]; field_simp [hRkPos.ne']; ring
        have hLimB : Tendsto (fun k : ℕ => Real.sqrt (4 * K * (R₁ / 2 ^ (m + k)) ^ α)) atTop (𝓝 0) := by
          have h0 : Tendsto (fun k : ℕ => R₁ / 2 ^ (m + k)) atTop (𝓝 0) := by
            simpa only [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num)).comp (tendsto_add_atTop_nat m)).const_mul R₁ |>.congr fun k => by
              simp only [Function.comp_apply, inv_pow, div_eq_mul_inv, one_mul, add_comm]
          have h1 : Tendsto (fun k : ℕ => 4 * K * (R₁ / 2 ^ (m + k)) ^ α) atTop (𝓝 0) := by
            simpa only [Function.comp_def, Real.zero_rpow hα.ne', mul_zero] using ((Real.continuous_rpow_const hα.le).tendsto 0 |>.comp h0).const_mul (4 * K)
          simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h1
        rw [Metric.tendsto_atTop] at hLimB ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hLimB ε hε
        refine ⟨N, fun k hk => ?_⟩
        rw [Real.dist_eq, sub_zero]
        have h1 := hN k hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
        exact (hBd k).trans_lt h1
      have hShiftLim : Tendsto (fun k : ℕ => sqBallAvg g p (R₁ / 2 ^ (m + k))) atTop (𝓝 (g_rep p)) :=
        (hRepLim p hp).comp (tendsto_add_atTop_nat m) |>.congr fun k => by simp [add_comm]
      simpa only [sub_add_cancel, zero_add] using hDiffZero.add hShiftLim
    have hLimAbs : Tendsto (fun k : ℕ => |sqBallAvg g p (r / 2 ^ k) - sqBallAvg g p r|) atTop
        (𝓝 |g_rep p - sqBallAvg g p r|) := (hLimR.sub tendsto_const_nhds).abs
    refine le_of_tendsto hLimAbs (Eventually.of_forall fun k => ?_)
    refine (hDyadicSum hp hr hrLe k).trans ?_
    exact mul_le_of_le_one_right (by positivity) (by linarith only [pow_nonneg hqrPos.le k])
  -- Step 6: Quantitative Hölder continuity on `U`!
  have hHolder (p : ℝ × ℝ) (hp : p ∈ U) (q : ℝ × ℝ) (hq : q ∈ U) (hd : dist p q ≤ R₁ / 2) :
      |g_rep p - g_rep q| ≤ ((6 * (2 : ℝ) ^ (α / 2)) / (1 - q_r)) * Real.sqrt K * dist p q ^ (α / 2) := by
    by_cases hpq : p = q
    · subst hpq; simp; positivity
    · have hdPos : 0 < dist p q := dist_pos.mpr hpq
      let r := 2 * dist p q
      have hrPos : 0 < r := mul_pos two_pos hdPos
      have hrLe : r ≤ R₁ := by dsimp only [r]; linarith only [hd]
      have hB1 := hRepAvgBound p hp r hrPos hrLe
      have hB2 := hRepAvgBound q hq r hrPos hrLe
      have hSubQ : Metric.ball p (dist p q) ⊆ Metric.ball q r := by
        intro x hx
        rw [Metric.mem_ball] at hx ⊢
        calc dist x q ≤ dist x p + dist p q := dist_triangle x p q
          _ < dist p q + dist p q := add_lt_add_left hx _
          _ = r := by dsimp only [r]; ring
      have hMid := hAvgDiff hp hq hrPos hrLe hrPos hrLe hdPos (Metric.ball_subset_ball (by dsimp only [r]; linarith only [hdPos])) hSubQ
      have hMidLe : Real.sqrt ((K * r ^ (2 + α) + K * r ^ (2 + α)) / (2 * dist p q ^ 2)) ≤
          2 * Real.sqrt K * r ^ (α / 2) := by
        have hEq : (K * r ^ (2 + α) + K * r ^ (2 + α)) / (2 * dist p q ^ 2) = 4 * K * r ^ α := by
          dsimp only [r]
          rw [Real.rpow_add hrPos, Real.rpow_two]
          field_simp [hdPos.ne']; ring
        rw [hEq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
          Real.sqrt_eq_rpow (r ^ α), ← Real.rpow_mul hrPos.le, show α * (1 / 2 : ℝ) = α / 2 by ring]
      have hTri1 := abs_sub_le (g_rep p) (sqBallAvg g p r) (g_rep q)
      have hTri2 := abs_sub_le (sqBallAvg g p r) (sqBallAvg g q r) (g_rep q)
      rw [abs_sub_comm (sqBallAvg g q r) (g_rep q)] at hTri2
      have hTot : |g_rep p - g_rep q| ≤ (6 / (1 - q_r)) * Real.sqrt K * r ^ (α / 2) := by
        have h6 : 2 * Real.sqrt K * r ^ (α / 2) ≤ (2 / (1 - q_r)) * Real.sqrt K * r ^ (α / 2) := by
          have h1 : (2 : ℝ) ≤ 2 / (1 - q_r) := by
            rw [le_div_iff₀ h1mqPos]; linarith only [hqrPos]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg K)) (Real.rpow_nonneg hrPos.le _)
        have hSum6 : (2 / (1 - q_r)) * Real.sqrt K * r ^ (α / 2) +
            (2 / (1 - q_r)) * Real.sqrt K * r ^ (α / 2) +
            (2 / (1 - q_r)) * Real.sqrt K * r ^ (α / 2) =
            (6 / (1 - q_r)) * Real.sqrt K * r ^ (α / 2) := by ring
        linarith only [hTri1, hTri2, hB1, hB2, hMid, hMidLe, h6, hSum6]
      refine hTot.trans_eq ?_
      dsimp only [r]
      rw [Real.mul_rpow zero_le_two hdPos.le]
      ring
  -- Step 7: Continuity of `g_rep` on `U` follows directly from `hHolder`!
  have hContRep : ContinuousOn g_rep U := by
    intro p hp
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let C_H := ((6 * (2 : ℝ) ^ (α / 2)) / (1 - q_r)) * Real.sqrt K + 1
    have hCHPos : 0 < C_H := by dsimp only [C_H]; positivity
    let δ := min (R₁ / 2) ((ε / C_H) ^ (2 / α))
    have hδPos : 0 < δ := lt_min (half_pos hR₁) (Real.rpow_pos_of_pos (div_pos hε hCHPos) _)
    refine ⟨δ, hδPos, fun q hq hDist => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hD' : dist p q < δ := by rwa [dist_comm]
    have hDLe1 : dist p q ≤ R₁ / 2 := hD'.le.trans (min_le_left _ _)
    have hDLe2 : dist p q < (ε / C_H) ^ (2 / α) := hD'.trans_le (min_le_right _ _)
    have hPowLt : dist p q ^ (α / 2) < ε / C_H := by
      have h1 := Real.rpow_lt_rpow dist_nonneg hDLe2 (half_pos hα)
      rwa [← Real.rpow_mul (div_pos hε hCHPos).le,
        show (2 / α) * (α / 2) = 1 by field_simp [hα.ne'], Real.rpow_one] at h1
    have hH := hHolder p hp q hq hDLe1
    have hBound : ((6 * (2 : ℝ) ^ (α / 2)) / (1 - q_r)) * Real.sqrt K * dist p q ^ (α / 2) ≤
        C_H * dist p q ^ (α / 2) :=
      mul_le_mul_of_nonneg_right (by dsimp only [C_H]; linarith) (Real.rpow_nonneg dist_nonneg _)
    calc |g_rep p - g_rep q| ≤ C_H * dist p q ^ (α / 2) := hH.trans hBound
      _ < C_H * (ε / C_H) := mul_lt_mul_of_pos_left hPowLt hCHPos
      _ = ε := mul_div_cancel₀ ε hCHPos.ne'
  -- Step 8: A.e. identification `g =ᵐ[volume.restrict U] g_rep` via Fubini symmetry `∫ g h_r = ∫ g_r h`!
  -- First prove `g =ᵐ[volume.restrict (Metric.ball c (δ / 2))] g_rep` on EVERY ball `Metric.closedBall c (2 * δ) ⊆ U` with `0 < δ ≤ R₁ / 2`:
  have hAEBall (c : ℝ × ℝ) (δ : ℝ) (hδPos : 0 < δ) (h2δR : 2 * δ ≤ R₁)
      (hSubU : Metric.closedBall c (2 * δ) ⊆ U) :
      g =ᵐ[volume.restrict (Metric.ball c (δ / 2))] g_rep := by
    have hcU : c ∈ U := hSubU (Metric.mem_closedBall_self (by positivity))
    have hBall2Sub : Metric.ball c (2 * δ) ⊆ Metric.ball c R₁ := Metric.ball_subset_ball h2δR
    have hBallSub2 : Metric.ball c δ ⊆ Metric.ball c (2 * δ) := Metric.ball_subset_ball (by linarith only [hδPos])
    have hg2 : MemLp g 2 (volume.restrict (Metric.ball c (2 * δ))) :=
      (hgLp c hcU).mono_measure (Measure.restrict_mono hBall2Sub le_rfl)
    have hg1 : MemLp g 2 (volume.restrict (Metric.ball c δ)) :=
      hg2.mono_measure (Measure.restrict_mono hBallSub2 le_rfl)
    have hRepCont2 : ContinuousOn g_rep (Metric.closedBall c (2 * δ)) := hContRep.mono hSubU
    have hRepLp1 : MemLp g_rep 2 (volume.restrict (Metric.ball c δ)) := by
      haveI : IsFiniteMeasure (volume.restrict (Metric.ball c δ)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
      obtain ⟨M, hM⟩ := ((isCompact_closedBall c (2 * δ)).image_of_continuousOn hRepCont2.norm).bddAbove
      refine MemLp.of_bound (hRepCont2.aestronglyMeasurable measurableSet_closedBall |>.mono_measure
        (Measure.restrict_mono (hBallSub2.trans Metric.ball_subset_closedBall) le_rfl)) (max M 0) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
      exact (hM ⟨p, Metric.ball_subset_closedBall (hBallSub2 hp), rfl⟩).trans (le_max_left M 0)
    -- Step 8a: For EVERY continuous `η : ℝ × ℝ → ℝ` with `tsupport η ⊆ Metric.ball c δ`,
    -- `∫ p in Metric.ball c δ, (g p - g_rep p) * η p = 0`!
    have hTestZero (η : ℝ × ℝ → ℝ) (hηCont : Continuous η) (hηSupp : HasCompactSupport η)
        (hηSub : tsupport η ⊆ Metric.ball c δ) :
        (∫ p in Metric.ball c δ, (g p - g_rep p) * η p) = 0 := by
      let g₀ : ℝ × ℝ → ℝ := (Metric.ball c (2 * δ)).indicator g
      have hg₀Lp : MemLp g₀ 2 volume := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hg2
      haveI : IsFiniteMeasure (volume.restrict (Metric.ball c (2 * δ))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
      have hg₀Int : Integrable g₀ volume :=
        (integrable_indicator_iff measurableSet_ball).mpr (hg2.integrable one_le_two)
      obtain ⟨Mη, hMη⟩ := (hηSupp.isCompact.image hηCont.norm).bddAbove
      let Bη := max Mη 0
      have hBηNN : 0 ≤ Bη := le_max_right Mη 0
      have hηBd (p : ℝ × ℝ) : |η p| ≤ Bη := by
        by_cases hp : p ∈ tsupport η
        · simpa only [Real.norm_eq_abs] using (hMη ⟨p, hp, rfl⟩).trans (le_max_left Mη 0)
        · rw [image_eq_zero_of_notMem_tsupport hp, abs_zero]; exact hBηNN
      -- Exact Fubini symmetry identity for EVERY `0 < r ≤ δ`:
      -- `∫ p in ball c δ, sqBallAvg g p r * η p = ∫ q in ball c (2 * δ), g q * sqBallAvg η q r`!
      have hFubini (r : ℝ) (hrPos : 0 < r) (hrδ : r ≤ δ) :
          (∫ p in Metric.ball c δ, sqBallAvg g p r * η p) =
          ∫ q in Metric.ball c (2 * δ), g q * sqBallAvg η q r := by
        have hLHS : (∫ p in Metric.ball c δ, sqBallAvg g p r * η p) =
            (4 * r ^ 2)⁻¹ * ∫ p : ℝ × ℝ, ∫ v in Metric.ball (0 : ℝ × ℝ) r, g₀ (p + v) * η p := by
          rw [← integral_const_mul,
            ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := Metric.ball c δ)
              (f := fun p => (4 * r ^ 2)⁻¹ * ∫ v in Metric.ball (0 : ℝ × ℝ) r, g₀ (p + v) * η p)
              fun p hp => by
                have hη0 : η p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (hηSub h)
                simp [hη0]]
          refine setIntegral_congr_fun measurableSet_ball fun p hp => ?_
          rw [integral_mul_const]
          have hSubBall : Metric.ball p r ⊆ Metric.ball c (2 * δ) := by
            intro q hq
            rw [Metric.mem_ball] at hp hq ⊢
            calc dist q c ≤ dist q p + dist p c := dist_triangle q p c
              _ < r + δ := add_lt_add hq hp
              _ ≤ 2 * δ := by linarith only [hrδ]
          have hAvgEq : sqBallAvg g p r = (4 * r ^ 2)⁻¹ * ∫ v in Metric.ball (0 : ℝ × ℝ) r, g₀ (p + v) := by
            unfold sqBallAvg
            congr 1
            have hInd : (∫ q in Metric.ball p r, g q) = ∫ q in Metric.ball p r, g₀ q :=
              setIntegral_congr_fun measurableSet_ball fun q hq => by
                dsimp only [g₀]; rw [Set.indicator_of_mem (hSubBall hq)]
            rw [hInd]
            have hPre : (fun v : ℝ × ℝ => p + v) ⁻¹' Metric.ball p r = Metric.ball (0 : ℝ × ℝ) r := by
              ext v; simp [Metric.mem_ball, dist_eq_norm]
            rw [← hPre, ← (measurePreserving_add_left volume p).setIntegral_preimage_emb
              (MeasurableEquiv.addLeft p).measurableEmbedding g₀ (Metric.ball p r)]
          rw [hAvgEq]; ring
        have hRHS : (∫ q in Metric.ball c (2 * δ), g q * sqBallAvg η q r) =
            (4 * r ^ 2)⁻¹ * ∫ v in Metric.ball (0 : ℝ × ℝ) r, ∫ q : ℝ × ℝ, g₀ q * η (q - v) := by
          have hIntProd : Integrable (fun pv : (ℝ × ℝ) × (ℝ × ℝ) => g₀ pv.1 * η (pv.1 - pv.2))
              (volume.prod (volume.restrict (Metric.ball (0 : ℝ × ℝ) r))) := by
            have hMeas : AEStronglyMeasurable (fun pv : (ℝ × ℝ) × (ℝ × ℝ) => g₀ pv.1 * η (pv.1 - pv.2))
                (volume.prod (volume.restrict (Metric.ball (0 : ℝ × ℝ) r))) :=
              (hg₀Int.aestronglyMeasurable.comp_fst).mul
                ((hηCont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable)
            rw [integrable_prod_iff hMeas]
            haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℝ × ℝ) r)) :=
              ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
            refine ⟨Eventually.of_forall fun q => ?_, ?_⟩
            · exact (hηCont.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
                (isCompact_closedBall (0 : ℝ × ℝ) r) |>.mono_set Metric.ball_subset_closedBall |>.const_mul (g₀ q)
            · refine Integrable.mono' (hg₀Int.norm.const_mul (volume.real (Metric.ball (0 : ℝ × ℝ) r) * Bη)) ?_ ?_
              · exact hMeas.norm.integral_prod_right'
              · refine Eventually.of_forall fun q => ?_
                rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_ball fun _ _ => norm_nonneg _)]
                have hPt (v : ℝ × ℝ) : ‖g₀ q * η (q - v)‖ ≤ ‖g₀ q‖ * Bη := by
                  rw [norm_mul, Real.norm_eq_abs (η _)]
                  exact mul_le_mul_of_nonneg_left (hηBd _) (norm_nonneg _)
                have hIntL : IntegrableOn (fun v : ℝ × ℝ => ‖g₀ q * η (q - v)‖) (Metric.ball (0 : ℝ × ℝ) r) :=
                  ((hηCont.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
                    (isCompact_closedBall (0 : ℝ × ℝ) r) |>.mono_set Metric.ball_subset_closedBall |>.const_mul (g₀ q)).norm
                refine (setIntegral_mono_on hIntL (integrableOn_const MeasureTheory.measure_ball_lt_top.ne)
                  measurableSet_ball fun v _ => hPt v).trans_eq ?_
                rw [setIntegral_const, smul_eq_mul]; ring
          rw [← MeasureTheory.integral_prod_symm _ hIntProd, MeasureTheory.integral_prod _ hIntProd]
          rw [← integral_const_mul, ← integral_indicator measurableSet_ball]
          refine integral_congr_ae (Eventually.of_forall fun q => ?_)
          by_cases hq : q ∈ Metric.ball c (2 * δ)
          · rw [Set.indicator_of_mem hq]
            dsimp only [g₀]; rw [Set.indicator_of_mem hq, integral_const_mul]
            have hAvgη : sqBallAvg η q r = (4 * r ^ 2)⁻¹ * ∫ v in Metric.ball (0 : ℝ × ℝ) r, η (q - v) := by
              unfold sqBallAvg; congr 1
              have hPre : (fun v : ℝ × ℝ => q - v) ⁻¹' Metric.ball q r = Metric.ball (0 : ℝ × ℝ) r := by
                ext v; simp [Metric.mem_ball, dist_eq_norm]
              rw [← hPre, ← (Measure.measurePreserving_sub_left volume q).setIntegral_preimage_emb
                (MeasurableEquiv.subLeft q).measurableEmbedding η (Metric.ball q r)]
            rw [hAvgη]; ring
          · rw [Set.indicator_of_notMem hq]; dsimp only [g₀]; rw [Set.indicator_of_notMem hq]; simp
        have hIntProdL : Integrable (fun pv : (ℝ × ℝ) × (ℝ × ℝ) => g₀ (pv.1 + pv.2) * η pv.1)
            (volume.prod (volume.restrict (Metric.ball (0 : ℝ × ℝ) r))) := by
          have hMeas : AEStronglyMeasurable (fun pv : (ℝ × ℝ) × (ℝ × ℝ) => g₀ (pv.1 + pv.2) * η pv.1)
              (volume.prod (volume.restrict (Metric.ball (0 : ℝ × ℝ) r))) := by
            have hQmpAdd : Measure.QuasiMeasurePreserving (fun pv : (ℝ × ℝ) × (ℝ × ℝ) => pv.1 + pv.2)
                (volume.prod (volume.restrict (Metric.ball (0 : ℝ × ℝ) r))) volume := by
              have hAdd : Measurable (fun pv : (ℝ × ℝ) × (ℝ × ℝ) => pv.1 + pv.2) :=
                (continuous_fst.add continuous_snd).measurable
              refine ⟨hAdd.aemeasurable, Measure.AbsolutelyContinuous.mk fun S hSm hS => ?_⟩
              rw [Measure.map_apply hAdd hSm, Measure.prod_apply_symm (hAdd hSm)]
              rw [lintegral_eq_zero_iff (measurable_measure_prodMk_right (hAdd hSm))]
              refine Eventually.of_forall fun v => ?_
              have hPre : (fun p : ℝ × ℝ => (p, v)) ⁻¹' ((fun pv : (ℝ × ℝ) × (ℝ × ℝ) => pv.1 + pv.2) ⁻¹' S) =
                  (fun p : ℝ × ℝ => p + v) ⁻¹' S := rfl
              dsimp only; rw [hPre, Pi.zero_apply]
              have hMp : MeasurePreserving (fun p : ℝ × ℝ => p + v) volume volume :=
                measurePreserving_add_right volume v
              rw [hMp.measure_preimage hSm.nullMeasurableSet, hS]
            exact (hg₀Int.aestronglyMeasurable.comp_quasiMeasurePreserving hQmpAdd).mul
              (hηCont.comp continuous_fst).aestronglyMeasurable
          rw [integrable_prod_iff' hMeas]
          refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
          · have hSh : Integrable (fun p : ℝ × ℝ => g₀ (p + v)) volume :=
              (measurePreserving_add_right volume v).integrable_comp_emb
                (MeasurableEquiv.addRight v).measurableEmbedding |>.mpr hg₀Int
            refine Integrable.mono' (hSh.norm.const_mul Bη)
              (hSh.aestronglyMeasurable.mul hηCont.aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
            rw [norm_mul, Real.norm_eq_abs (η p), mul_comm Bη]
            exact mul_le_mul_of_nonneg_left (hηBd p) (norm_nonneg _)
          · refine Integrable.mono' (integrableOn_const (C := (∫ q : ℝ × ℝ, ‖g₀ q‖) * Bη) MeasureTheory.measure_ball_lt_top.ne) ?_ ?_
            · exact (hMeas.norm.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right'
            · refine Eventually.of_forall fun v => ?_
              rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
              have hSh : Integrable (fun p : ℝ × ℝ => ‖g₀ (p + v)‖) volume :=
                (measurePreserving_add_right volume v).integrable_comp_emb
                  (MeasurableEquiv.addRight v).measurableEmbedding |>.mpr hg₀Int.norm
              have hShMul : Integrable (fun p : ℝ × ℝ => ‖g₀ (p + v) * η p‖) volume := by
                refine Integrable.mono' (hSh.const_mul Bη)
                  (((measurePreserving_add_right volume v).integrable_comp_emb
                    (MeasurableEquiv.addRight v).measurableEmbedding |>.mpr hg₀Int).aestronglyMeasurable.mul
                    hηCont.aestronglyMeasurable).norm (Eventually.of_forall fun p => ?_)
                rw [norm_norm, norm_mul, Real.norm_eq_abs (η p), mul_comm Bη]
                exact mul_le_mul_of_nonneg_left (hηBd p) (norm_nonneg _)
              refine (integral_mono hShMul (hSh.const_mul Bη) fun p => by
                rw [norm_mul, Real.norm_eq_abs (η p), mul_comm Bη]
                exact mul_le_mul_of_nonneg_left (hηBd p) (norm_nonneg _)).trans_eq ?_
              rw [integral_const_mul, MeasureTheory.integral_add_right_eq_self (fun q => ‖g₀ q‖) v, mul_comm]
        rw [hLHS, hRHS]
        congr 1
        rw [← MeasureTheory.integral_prod _ hIntProdL, MeasureTheory.integral_prod_symm _ hIntProdL]
        refine setIntegral_congr_fun measurableSet_ball fun v _ => ?_
        have hShift := MeasureTheory.integral_add_right_eq_self (μ := volume) (fun q : ℝ × ℝ => g₀ q * η (q - v)) v
        simpa only [add_sub_cancel_right] using hShift
      -- Pass `r_n = δ / (n + 1) → 0⁺` in `hFubini`!
      let rn (n : ℕ) : ℝ := δ / ((n + 1 : ℕ) : ℝ)
      have hrnPos (n : ℕ) : 0 < rn n := div_pos hδPos (by positivity)
      have hrnLe (n : ℕ) : rn n ≤ δ := div_le_self hδPos.le (by exact_mod_cast (show 1 ≤ n + 1 by omega))
      have hrnZero : Tendsto rn atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
        simpa only [mul_zero] using (tendsto_inv_atTop_zero.comp h1).const_mul δ |>.congr fun n => by
          dsimp only [rn, Function.comp_apply]; ring
      have hLimLHS : Tendsto (fun n => ∫ p in Metric.ball c δ, sqBallAvg g p (rn n) * η p) atTop
          (𝓝 (∫ p in Metric.ball c δ, g_rep p * η p)) := by
        haveI : IsFiniteMeasure (volume.restrict (Metric.ball c δ)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
        have hDiff (n : ℕ) : |((∫ p in Metric.ball c δ, sqBallAvg g p (rn n) * η p) -
            (∫ p in Metric.ball c δ, g_rep p * η p))| ≤
            volume.real (Metric.ball c δ) * (((2 / (1 - q_r)) * Real.sqrt K * (rn n) ^ (α / 2)) * Bη) := by
          have hIntRep : IntegrableOn (fun p => g_rep p * η p) (Metric.ball c δ) :=
            hRepLp1.integrable_mul ((show MemLp η 2 volume from hηCont.memLp_of_hasCompactSupport hηSupp).restrict _)
          have hIntAvg : IntegrableOn (fun p => sqBallAvg g p (rn n) * η p) (Metric.ball c δ) := by
            have hMeasAvg : AEStronglyMeasurable (fun p => sqBallAvg g p (rn n)) (volume.restrict (Metric.ball c δ)) := by
              -- `p ↦ sqBallAvg g p (rn n)` is bounded and measurable (even continuous! Wait: `|sqBallAvg - g_rep| ≤ const` + `g_rep` continuous, wait: continuity of `sqBallAvg g · r`!):
              have hEqCont : EqOn (fun p => sqBallAvg g p (rn n))
                  (fun p => (4 * (rn n) ^ 2)⁻¹ * ∫ q : ℝ × ℝ, (Metric.ball (0 : ℝ × ℝ) (rn n)).indicator (fun _ => (1 : ℝ)) (q - p) * g₀ q)
                  (Metric.ball c δ) := by
                intro p hp
                have hSubBall : Metric.ball p (rn n) ⊆ Metric.ball c (2 * δ) := by
                  intro q hq; rw [Metric.mem_ball] at hp hq ⊢
                  calc dist q c ≤ dist q p + dist p c := dist_triangle q p c
                    _ < rn n + δ := add_lt_add hq hp
                    _ ≤ 2 * δ := by linarith only [hrnLe n]
                dsimp only; unfold sqBallAvg; congr 1
                rw [← integral_indicator measurableSet_ball]
                refine integral_congr_ae (Eventually.of_forall fun q => ?_)
                dsimp only
                by_cases hq : q ∈ Metric.ball p (rn n)
                · have hq0 : q - p ∈ Metric.ball (0 : ℝ × ℝ) (rn n) := by
                    simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hq
                  rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq0, one_mul]
                  dsimp only [g₀]; rw [Set.indicator_of_mem (hSubBall hq)]
                · have hq0 : q - p ∉ Metric.ball (0 : ℝ × ℝ) (rn n) := by
                    simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hq
                  rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq0, zero_mul]
              have hMeasInd : AEStronglyMeasurable (fun p => (4 * (rn n) ^ 2)⁻¹ *
                  ∫ q : ℝ × ℝ, (Metric.ball (0 : ℝ × ℝ) (rn n)).indicator (fun _ => (1 : ℝ)) (q - p) * g₀ q) volume := by
                have hM2 : StronglyMeasurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
                    (Metric.ball (0 : ℝ × ℝ) (rn n)).indicator (fun _ => (1 : ℝ)) (pq.2 - pq.1)) :=
                  (stronglyMeasurable_const.indicator measurableSet_ball).comp_measurable
                    (measurable_snd.sub measurable_fst)
                have hProdMeas : AEStronglyMeasurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
                    (Metric.ball (0 : ℝ × ℝ) (rn n)).indicator (fun _ => (1 : ℝ)) (pq.2 - pq.1) * g₀ pq.2)
                    (volume.prod volume) :=
                  hM2.aestronglyMeasurable.mul hg₀Int.aestronglyMeasurable.comp_snd
                exact (hProdMeas.integral_prod_right').const_mul _
              exact (hMeasInd.restrict).congr (ae_restrict_of_forall_mem measurableSet_ball fun p hp => (hEqCont hp).symm)
            refine Integrable.mono' (hIntRep.norm.add (integrableOn_const
                (C := ((2 / (1 - q_r)) * Real.sqrt K * (rn n) ^ (α / 2)) * Bη) MeasureTheory.measure_ball_lt_top.ne))
              (hMeasAvg.mul hηCont.aestronglyMeasurable.restrict) ?_
            filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
            have hpU : p ∈ U := hSubU (Metric.ball_subset_closedBall (hBallSub2 hp))
            have hB := hRepAvgBound p hpU (rn n) (hrnPos n) ((hrnLe n).trans (by linarith only [hδPos, h2δR]))
            rw [Real.norm_eq_abs]
            have hSplit : sqBallAvg g p (rn n) * η p = g_rep p * η p + (sqBallAvg g p (rn n) - g_rep p) * η p := by ring
            rw [hSplit]
            refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
            rw [abs_mul, abs_sub_comm]
            exact mul_le_mul hB (hηBd p) (abs_nonneg _) (by positivity)
          rw [← integral_sub hIntAvg hIntRep]
          have h1 : |∫ p in Metric.ball c δ, (sqBallAvg g p (rn n) * η p - g_rep p * η p)| ≤
              ∫ p in Metric.ball c δ, |sqBallAvg g p (rn n) * η p - g_rep p * η p| :=
            abs_integral_le_integral_abs
          refine h1.trans ?_
          refine (setIntegral_mono_on (hIntAvg.sub hIntRep).abs
            (integrableOn_const (C := ((2 / (1 - q_r)) * Real.sqrt K * (rn n) ^ (α / 2)) * Bη) MeasureTheory.measure_ball_lt_top.ne)
            measurableSet_ball fun p hp => ?_).trans_eq ?_
          · have hpU : p ∈ U := hSubU (Metric.ball_subset_closedBall (hBallSub2 hp))
            have hB := hRepAvgBound p hpU (rn n) (hrnPos n) ((hrnLe n).trans (by linarith only [hδPos, h2δR]))
            dsimp only [Pi.sub_apply]
            rw [← sub_mul, abs_mul, abs_sub_comm]
            exact mul_le_mul hB (hηBd p) (abs_nonneg _) (by positivity)
          · rw [setIntegral_const, smul_eq_mul]
        have hLim0 : Tendsto (fun n => volume.real (Metric.ball c δ) * (((2 / (1 - q_r)) * Real.sqrt K * (rn n) ^ (α / 2)) * Bη))
            atTop (𝓝 0) := by
          have hPow : Tendsto (fun n => (rn n) ^ (α / 2)) atTop (𝓝 0) := by
            simpa only [Function.comp_def, Real.zero_rpow (half_pos hα).ne'] using ((Real.continuous_rpow_const (half_pos hα).le).tendsto 0).comp hrnZero
          simpa only [mul_zero, zero_mul] using ((hPow.const_mul ((2 / (1 - q_r)) * Real.sqrt K)).mul_const Bη).const_mul (volume.real (Metric.ball c δ))
        rw [Metric.tendsto_atTop] at hLim0 ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hLim0 ε hε
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq]
        have h1 := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
        exact (hDiff n).trans_lt h1
      have hLimRHS : Tendsto (fun n => ∫ q in Metric.ball c (2 * δ), g q * sqBallAvg η q (rn n)) atTop
          (𝓝 (∫ q in Metric.ball c δ, g q * η q)) := by
        have hEqTarget : (∫ q in Metric.ball c δ, g q * η q) = ∫ q in Metric.ball c (2 * δ), g q * η q := by
          rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
          congr 1; funext q
          by_cases hq : q ∈ Metric.ball c δ
          · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (hBallSub2 hq)]
          · rw [Set.indicator_of_notMem hq]
            have h0 : η q = 0 := image_eq_zero_of_notMem_tsupport fun h => hq (hηSub h)
            by_cases hq2 : q ∈ Metric.ball c (2 * δ) <;> simp [hq2, h0]
        rw [hEqTarget]
        have hUC := Metric.uniformContinuous_iff.mp (hηSupp.uniformContinuous_of_continuous hηCont)
        have hIntG : IntegrableOn (fun q => |g q|) (Metric.ball c (2 * δ)) := (hg2.integrable one_le_two).abs
        let G1 := (∫ q in Metric.ball c (2 * δ), |g q|) + 1
        have hG1Pos : 0 < G1 := by
          have hNN : 0 ≤ ∫ q in Metric.ball c (2 * δ), |g q| :=
            setIntegral_nonneg measurableSet_ball fun q _ => abs_nonneg (g q)
          dsimp only [G1]; linarith only [hNN]
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨ρ, hρPos, hρ⟩ := hUC (ε / G1) (div_pos hε hG1Pos)
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hrnZero) ρ hρPos
        refine ⟨N, fun n hn => ?_⟩
        have hrnLt : rn n < ρ := by
          have h1 := hN n hn
          rw [Real.dist_eq, sub_zero, abs_of_pos (hrnPos n)] at h1; exact h1
        have hAvgDiffη (q : ℝ × ℝ) : |sqBallAvg η q (rn n) - η q| ≤ ε / G1 := by
          unfold sqBallAvg
          have hEq : (4 * (rn n) ^ 2)⁻¹ * (∫ x in Metric.ball q (rn n), η x) - η q =
              (4 * (rn n) ^ 2)⁻¹ * ∫ x in Metric.ball q (rn n), (η x - η q) := by
            have hI : IntegrableOn η (Metric.ball q (rn n)) :=
              (hηCont.continuousOn.integrableOn_compact (isCompact_closedBall q (rn n))).mono_set Metric.ball_subset_closedBall
            rw [integral_sub hI (integrableOn_const MeasureTheory.measure_ball_lt_top.ne),
              setIntegral_const, smul_eq_mul, volume_real_sqBall q (hrnPos n)]
            field_simp [(hrnPos n).ne']
          rw [hEq, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 4 * (rn n) ^ 2))]
          have hI : IntegrableOn (fun x => η x - η q) (Metric.ball q (rn n)) :=
            ((hηCont.sub continuous_const).continuousOn.integrableOn_compact (isCompact_closedBall q (rn n))).mono_set
              Metric.ball_subset_closedBall
          have h1 : |∫ x in Metric.ball q (rn n), (η x - η q)| ≤
              ∫ x in Metric.ball q (rn n), |η x - η q| := abs_integral_le_integral_abs
          have h2 : (∫ x in Metric.ball q (rn n), |η x - η q|) ≤ (4 * (rn n) ^ 2) * (ε / G1) := by
            refine (setIntegral_mono_on hI.abs (integrableOn_const (C := ε / G1) MeasureTheory.measure_ball_lt_top.ne)
              measurableSet_ball fun x hx => ?_).trans_eq ?_
            · have hxLt : dist x q < ρ := (Metric.mem_ball.mp hx).trans hrnLt
              have hη := hρ hxLt
              rw [Real.dist_eq] at hη; exact hη.le
            · rw [setIntegral_const, smul_eq_mul, volume_real_sqBall q (hrnPos n)]
          calc (4 * (rn n) ^ 2)⁻¹ * |∫ x in Metric.ball q (rn n), (η x - η q)|
              ≤ (4 * (rn n) ^ 2)⁻¹ * ((4 * (rn n) ^ 2) * (ε / G1)) :=
                mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
            _ = ε / G1 := inv_mul_cancel_left₀ (by positivity) _
        have hInt1 : IntegrableOn (fun q => g q * sqBallAvg η q (rn n)) (Metric.ball c (2 * δ)) := by
          have hContAvg : Continuous (fun q => sqBallAvg η q (rn n)) := by
            have hEq (q : ℝ × ℝ) : sqBallAvg η q (rn n) =
                (4 * (rn n) ^ 2)⁻¹ * ∫ v in Metric.ball (0 : ℝ × ℝ) (rn n), η (q + v) := by
              unfold sqBallAvg; congr 1
              have hPre : (fun v : ℝ × ℝ => q + v) ⁻¹' Metric.ball q (rn n) = Metric.ball (0 : ℝ × ℝ) (rn n) := by
                ext v; simp [Metric.mem_ball, dist_eq_norm]
              rw [← hPre, ← (measurePreserving_add_left volume q).setIntegral_preimage_emb
                (MeasurableEquiv.addLeft q).measurableEmbedding η (Metric.ball q (rn n))]
            simp_rw [hEq]
            refine continuous_const.mul (MeasureTheory.continuous_of_dominated
              (bound := fun _ => Bη)
              (fun q => (hηCont.comp (continuous_const.add continuous_id)).aestronglyMeasurable.restrict)
              (fun q => Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact hηBd _)
              (integrableOn_const MeasureTheory.measure_ball_lt_top.ne)
              (Eventually.of_forall fun v => hηCont.comp (continuous_id.add continuous_const)))
          exact hg2.integrable_mul (show MemLp (fun q => sqBallAvg η q (rn n)) 2 (volume.restrict (Metric.ball c (2 * δ))) from by
            refine MemLp.of_bound hContAvg.aestronglyMeasurable.restrict (Bη + ε / G1) ?_
            refine Eventually.of_forall fun q => ?_
            rw [Real.norm_eq_abs]
            have hSplit : sqBallAvg η q (rn n) = η q + (sqBallAvg η q (rn n) - η q) := by ring
            rw [hSplit]; exact (abs_add_le _ _).trans (add_le_add (hηBd q) (hAvgDiffη q)))
        have hInt2 : IntegrableOn (fun q => g q * η q) (Metric.ball c (2 * δ)) :=
          hg2.integrable_mul ((show MemLp η 2 volume from hηCont.memLp_of_hasCompactSupport hηSupp).restrict _)
        rw [Real.dist_eq, ← integral_sub hInt1 hInt2]
        have h1 : |∫ q in Metric.ball c (2 * δ), (g q * sqBallAvg η q (rn n) - g q * η q)| ≤
            ∫ q in Metric.ball c (2 * δ), |g q| * (ε / G1) := by
          refine abs_integral_le_integral_abs.trans ?_
          refine setIntegral_mono_on (hInt1.sub hInt2).abs (hIntG.mul_const _) measurableSet_ball fun q _ => ?_
          rw [← mul_sub, abs_mul]
          exact mul_le_mul_of_nonneg_left (hAvgDiffη q) (abs_nonneg _)
        rw [integral_mul_const] at h1
        have h2 : (∫ q in Metric.ball c (2 * δ), |g q|) * (ε / G1) < G1 * (ε / G1) :=
          mul_lt_mul_of_pos_right (by dsimp only [G1]; linarith) (div_pos hε hG1Pos)
        rw [mul_div_cancel₀ ε hG1Pos.ne'] at h2
        exact h1.trans_lt h2
      have hEqLim : (∫ p in Metric.ball c δ, g_rep p * η p) = ∫ p in Metric.ball c δ, g p * η p :=
        tendsto_nhds_unique hLimLHS (hLimRHS.congr fun n => (hFubini (rn n) (hrnPos n) (hrnLe n)).symm)
      have hI1 : IntegrableOn (fun p => g p * η p) (Metric.ball c δ) :=
        hg1.integrable_mul ((show MemLp η 2 volume from hηCont.memLp_of_hasCompactSupport hηSupp).restrict _)
      have hI2 : IntegrableOn (fun p => g_rep p * η p) (Metric.ball c δ) :=
        hRepLp1.integrable_mul ((show MemLp η 2 volume from hηCont.memLp_of_hasCompactSupport hηSupp).restrict _)
      have hSub : (∫ p in Metric.ball c δ, (g p - g_rep p) * η p) =
          (∫ p in Metric.ball c δ, g p * η p) - (∫ p in Metric.ball c δ, g_rep p * η p) := by
        rw [← integral_sub hI1 hI2]
        refine setIntegral_congr_fun measurableSet_ball fun p _ => by ring
      rw [hSub, hEqLim, sub_self]
    -- Step 8b: Multiply `C_c(ℝ × ℝ)` approximants to `(ball c δ).indicator (g - g_rep)` by a bump `χ`
    -- supported in `ball c δ` and equal to `1` on `ball c (δ / 2)`!
    let χ : ContDiffBump c :=
      { rIn := δ / 2
        rOut := 3 * δ / 4
        rIn_pos := half_pos hδPos
        rIn_lt_rOut := by linarith only [hδPos] }
    have hχSub : tsupport χ ⊆ Metric.ball c δ := by
      rw [χ.tsupport_eq]; exact Metric.closedBall_subset_ball (by dsimp only [χ]; linarith only [hδPos])
    let f₀ : ℝ × ℝ → ℝ := (Metric.ball c δ).indicator (fun p => g p - g_rep p)
    have hf₀Lp : MemLp f₀ 2 volume := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr (hg1.sub hRepLp1)
    have hχf₀Lp : MemLp (fun p => χ p * f₀ p) 2 volume := by
      refine hf₀Lp.mono (χ.continuous.aestronglyMeasurable.mul hf₀Lp.aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
      rw [norm_mul, Real.norm_eq_abs (χ p), abs_of_nonneg χ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    have hIntχSq : (∫ p : ℝ × ℝ, χ p * (f₀ p) ^ 2) = 0 := by
      have hNN : 0 ≤ ∫ p : ℝ × ℝ, χ p * (f₀ p) ^ 2 :=
        integral_nonneg fun p => mul_nonneg χ.nonneg (sq_nonneg _)
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) hNN
      rw [zero_add]
      let Mf := ‖hχf₀Lp.toLp (fun p => χ p * f₀ p)‖ + 1
      have hMfPos : 0 < Mf := by dsimp only [Mf]; linarith only [norm_nonneg (hχf₀Lp.toLp (fun p => χ p * f₀ p))]
      let δ_lp : ℝ≥0∞ := ENNReal.ofReal (ε / Mf)
      have hδNe : δ_lp ≠ 0 := by
        simp only [δ_lp, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact div_pos hε hMfPos
      obtain ⟨h, hhSupp, hhDiff, hhCont, hhLp⟩ := hf₀Lp.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hδNe
      -- `η := χ * h` is continuous with `tsupport η ⊆ ball c δ`, so `∫ (χ * f₀) * h = 0`!
      have hηZero : (∫ p : ℝ × ℝ, (χ p * f₀ p) * h p) = 0 := by
        have h1 := hTestZero (fun p => χ p * h p) (χ.continuous.mul hhCont) (χ.hasCompactSupport.mul_right)
          ((tsupport_mul_subset_left (f := χ) (g := h)).trans hχSub)
        rw [← h1, ← integral_indicator measurableSet_ball]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        by_cases hp : p ∈ Metric.ball c δ
        · rw [Set.indicator_of_mem hp]; dsimp only [f₀]; rw [Set.indicator_of_mem hp]; ring
        · rw [Set.indicator_of_notMem hp]; dsimp only [f₀]; rw [Set.indicator_of_notMem hp]; ring
      have hEqSub : (∫ p : ℝ × ℝ, χ p * (f₀ p) ^ 2) = ∫ p : ℝ × ℝ, (χ p * f₀ p) * (f₀ p - h p) := by
        have hI1 : Integrable (fun p : ℝ × ℝ => (χ p * f₀ p) * f₀ p) volume := hχf₀Lp.integrable_mul hf₀Lp
        have hI2 : Integrable (fun p : ℝ × ℝ => (χ p * f₀ p) * h p) volume := hχf₀Lp.integrable_mul hhLp
        have h3 : (∫ p : ℝ × ℝ, (χ p * f₀ p) * (f₀ p - h p)) =
            (∫ p : ℝ × ℝ, (χ p * f₀ p) * f₀ p) - ∫ p : ℝ × ℝ, (χ p * f₀ p) * h p := by
          rw [← integral_sub hI1 hI2]; refine integral_congr_ae (Eventually.of_forall fun p => by ring)
        rw [h3, hηZero, sub_zero]
        refine integral_congr_ae (Eventually.of_forall fun p => by ring)
      rw [hEqSub]
      have hSubLp : MemLp (f₀ - h) 2 volume := hf₀Lp.sub hhLp
      have hInn : (∫ p : ℝ × ℝ, (χ p * f₀ p) * (f₀ p - h p)) =
          ⟪hχf₀Lp.toLp (fun p => χ p * f₀ p), hSubLp.toLp (f₀ - h)⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hχf₀Lp.coeFn_toLp, hSubLp.coeFn_toLp] with p h1 h2
        rw [RCLike.inner_apply, conj_trivial, h1, h2, Pi.sub_apply]; ring
      rw [hInn]
      have hNormSub : ‖hSubLp.toLp (f₀ - h)‖ ≤ ε / Mf := by
        rw [Lp.norm_toLp]
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhDiff
        simpa only [δ_lp, ENNReal.toReal_ofReal (div_pos hε hMfPos).le] using h1
      calc ⟪hχf₀Lp.toLp (fun p => χ p * f₀ p), hSubLp.toLp (f₀ - h)⟫_ℝ
          ≤ ‖hχf₀Lp.toLp (fun p => χ p * f₀ p)‖ * ‖hSubLp.toLp (f₀ - h)‖ := real_inner_le_norm _ _
        _ ≤ Mf * (ε / Mf) := mul_le_mul (by dsimp only [Mf]; linarith) hNormSub (norm_nonneg _) hMfPos.le
        _ = ε := mul_div_cancel₀ ε hMfPos.ne'
    have hIntHalf0 : (∫ p in Metric.ball c (δ / 2), (g p - g_rep p) ^ 2) = 0 := by
      have hSubHalf : Metric.ball c (δ / 2) ⊆ Metric.ball c δ := Metric.ball_subset_ball (by linarith only [hδPos])
      have h1 : (∫ p in Metric.ball c (δ / 2), (g p - g_rep p) ^ 2) =
          ∫ p in Metric.ball c (δ / 2), χ p * (f₀ p) ^ 2 := by
        refine setIntegral_congr_fun measurableSet_ball fun p hp => ?_
        have hOne : χ p = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hp)
        dsimp only [f₀]; rw [hOne, one_mul, Set.indicator_of_mem (hSubHalf hp)]
      have hIntAll : Integrable (fun p : ℝ × ℝ => χ p * (f₀ p) ^ 2) volume := by
        have hEq : (fun p : ℝ × ℝ => χ p * (f₀ p) ^ 2) = fun p => (χ p * f₀ p) * f₀ p := funext fun p => by ring
        rw [hEq]; exact hχf₀Lp.integrable_mul hf₀Lp
      have hLe : (∫ p in Metric.ball c (δ / 2), χ p * (f₀ p) ^ 2) ≤ ∫ p : ℝ × ℝ, χ p * (f₀ p) ^ 2 :=
        setIntegral_le_integral hIntAll (Eventually.of_forall fun p => mul_nonneg χ.nonneg (sq_nonneg _))
      have hGe : 0 ≤ ∫ p in Metric.ball c (δ / 2), (g p - g_rep p) ^ 2 :=
        setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
      linarith only [h1, hLe, hGe, hIntχSq]
    have hSqIntHalf : IntegrableOn (fun p => (g p - g_rep p) ^ 2) (Metric.ball c (δ / 2)) :=
      ((hg1.sub hRepLp1).mono_measure (Measure.restrict_mono (Metric.ball_subset_ball (by linarith only [hδPos])) le_rfl)).integrable_sq
    have hAE0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hSqIntHalf).mp hIntHalf0
    filter_upwards [hAE0] with p hp
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hp)
  -- Step 8c: Cover `U` by countably many rational balls `Metric.ball (q₁, q₂) (1 / (2 * (m + 1)))`!
  have hAEU : g =ᵐ[volume.restrict U] g_rep := by
    let idx := {t : ℚ × ℚ × ℕ //
      2 * ((1 : ℝ) / ((t.2.2 + 1 : ℕ) : ℝ)) ≤ R₁ ∧
      Metric.closedBall ((t.1 : ℝ), (t.2.1 : ℝ)) (2 * ((1 : ℝ) / ((t.2.2 + 1 : ℕ) : ℝ))) ⊆ U}
    have hCover : U ⊆ ⋃ t : idx, Metric.ball ((t.1.1 : ℝ), (t.1.2.1 : ℝ)) (((1 : ℝ) / ((t.1.2.2 + 1 : ℕ) : ℝ)) / 2) := by
      intro p hp
      obtain ⟨r, hrPos, hrSub⟩ := Metric.isOpen_iff.mp hU p hp
      let s := min r R₁
      have hsPos : 0 < s := lt_min hrPos hR₁
      obtain ⟨m, hm⟩ := exists_nat_gt (4 / s)
      have hmPos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hδLt : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) < s / 4 := by
        rw [div_lt_div_iff₀ hmPos (by norm_num : (0 : ℝ) < 4), one_mul]
        have h1 : 4 < (m : ℝ) * s := (div_lt_iff₀ hsPos).mp hm
        have h2 : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
        nlinarith only [h1, h2, hsPos]
      let δ : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
      have hδPos : 0 < δ := by positivity
      obtain ⟨q₁, hq₁Lo, hq₁Hi⟩ := exists_rat_btwn (show p.1 - δ / 2 < p.1 + δ / 2 by linarith only [hδPos])
      obtain ⟨q₂, hq₂Lo, hq₂Hi⟩ := exists_rat_btwn (show p.2 - δ / 2 < p.2 + δ / 2 by linarith only [hδPos])
      have hDistPQ : dist p ((q₁ : ℝ), (q₂ : ℝ)) < δ / 2 := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt (abs_lt.mpr ⟨by linarith only [hq₁Hi], by linarith only [hq₁Lo]⟩)
          (abs_lt.mpr ⟨by linarith only [hq₂Hi], by linarith only [hq₂Lo]⟩)
      have h2δR : 2 * δ ≤ R₁ := by
        have : s ≤ R₁ := min_le_right r R₁
        linarith only [hδLt, this, hsPos]
      have hClosedSub : Metric.closedBall ((q₁ : ℝ), (q₂ : ℝ)) (2 * δ) ⊆ U := by
        intro x hx
        refine hrSub ?_
        rw [Metric.mem_ball]
        rw [Metric.mem_closedBall] at hx
        have hsR : s ≤ r := min_le_left r R₁
        calc dist x p ≤ dist x ((q₁ : ℝ), (q₂ : ℝ)) + dist ((q₁ : ℝ), (q₂ : ℝ)) p := dist_triangle _ _ _
          _ < 2 * δ + δ / 2 := add_lt_add_of_le_of_lt hx (by rw [dist_comm]; exact hDistPQ)
          _ < s := by dsimp only [δ]; linarith only [hδLt, hsPos]
          _ ≤ r := hsR
      refine Set.mem_iUnion.mpr ⟨⟨(q₁, q₂, m), h2δR, hClosedSub⟩, ?_⟩
      simpa only [Metric.mem_ball] using hDistPQ
    change ∀ᵐ p ∂volume.restrict U, g p = g_rep p
    rw [ae_iff, Measure.restrict_apply' hU.measurableSet]
    have hSubNull : {p | ¬g p = g_rep p} ∩ U ⊆
        ⋃ t : idx, {p | ¬g p = g_rep p} ∩ Metric.ball ((t.1.1 : ℝ), (t.1.2.1 : ℝ)) (((1 : ℝ) / ((t.1.2.2 + 1 : ℕ) : ℝ)) / 2) := by
      intro p ⟨hpNe, hpU⟩
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hCover hpU)
      exact Set.mem_iUnion.mpr ⟨t, hpNe, ht⟩
    refine measure_mono_null hSubNull (measure_iUnion_null fun t => ?_)
    have hBallAE : ∀ᵐ p ∂volume.restrict (Metric.ball ((t.1.1 : ℝ), (t.1.2.1 : ℝ)) (((1 : ℝ) / ((t.1.2.2 + 1 : ℕ) : ℝ)) / 2)),
        g p = g_rep p :=
      hAEBall ((t.1.1 : ℝ), (t.1.2.1 : ℝ)) ((1 : ℝ) / ((t.1.2.2 + 1 : ℕ) : ℝ)) (by positivity) t.2.1 t.2.2
    rw [ae_iff, Measure.restrict_apply' measurableSet_ball] at hBallAE
    exact hBallAE
  exact ⟨g_rep, hContRep, hRepAvgBound, hHolder, hAEU⟩

/-! ### Part 3: Giaquinta Freezing Two-Pass Schauder Regularity (`C^{1, α/2}_{loc}`) -/

/-- Weak divergence-form elliptic equation with inhomogeneous right-hand side
`div(diag(1, a) ∇w) = div(f₁, f₂)` on an open set `Ω ⊆ ℝ × ℝ`. -/
structure IsWeakDivEllipticRHS (Ω : Set (ℝ × ℝ)) (a f₁ f₂ w g_t g_y : ℝ × ℝ → ℝ) : Prop where
  w_memLp : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ω → MemLp w 2 (volume.restrict K)
  gt_memLp : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ω → MemLp g_t 2 (volume.restrict K)
  gy_memLp : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ω → MemLp g_y 2 (volume.restrict K)
  weak_dt : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
    (∫ p : ℝ × ℝ, g_t p * ψ p) = -(∫ p : ℝ × ℝ, w p * fderiv ℝ ψ p (1, 0))
  weak_dy : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
    (∫ p : ℝ × ℝ, g_y p * ψ p) = -(∫ p : ℝ × ℝ, w p * fderiv ℝ ψ p (0, 1))
  weak_pde : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
    (∫ p : ℝ × ℝ, (g_t p * fderiv ℝ ψ p (1, 0) + a p * g_y p * fderiv ℝ ψ p (0, 1))) =
    (∫ p : ℝ × ℝ, (f₁ p * fderiv ℝ ψ p (1, 0) + f₂ p * fderiv ℝ ψ p (0, 1)))

/-- Helper: partial derivatives along the two axes equal directional Fréchet derivatives. -/
lemma deriv_fst_eq_fderiv {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (p : ℝ × ℝ) :
    deriv (fun t => ψ (t, p.2)) p.1 = fderiv ℝ ψ p (1, 0) := by
  rcases p with ⟨x, y⟩
  have hProdX : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : ℝ)) x := by
    exact (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact ((hψ.differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt x hProdX).deriv

lemma deriv_snd_eq_fderiv {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (p : ℝ × ℝ) :
    deriv (fun s => ψ (p.1, s)) p.2 = fderiv ℝ ψ p (0, 1) := by
  rcases p with ⟨x, y⟩
  have hProdY : HasDerivAt (fun s : ℝ => (x, s)) ((0 : ℝ), (1 : ℝ)) y := by
    exact (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact ((hψ.differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt y hProdY).deriv

/-- Any homogeneous weak solution `IsWeakDivElliptic` is a solution of `IsWeakDivEllipticRHS`
with `f₁ = f₂ = 0`. -/
lemma IsWeakDivElliptic.toRHS {Ω : Set (ℝ × ℝ)} {a w g_t g_y : ℝ × ℝ → ℝ}
    (h : IsWeakDivElliptic Ω a w g_t g_y) :
    IsWeakDivEllipticRHS Ω a (fun _ => 0) (fun _ => 0) w g_t g_y where
  w_memLp := h.w_memLp
  gt_memLp := h.gt_memLp
  gy_memLp := h.gy_memLp
  weak_dt := fun ψ hψ hS hSub => by
    have h1 := h.weak_dt ψ (hψ.of_le (by simp)) hS hSub
    simpa only [deriv_fst_eq_fderiv (hψ.of_le (by simp))] using h1
  weak_dy := fun ψ hψ hS hSub => by
    have h1 := h.weak_dy ψ (hψ.of_le (by simp)) hS hSub
    simpa only [deriv_snd_eq_fderiv (hψ.of_le (by simp))] using h1
  weak_pde := fun ψ hψ hS hSub => by
    have h1 := h.weak_pde ψ (hψ.of_le (by simp)) hS hSub
    simp only [zero_mul, add_zero, integral_zero]
    simpa only [deriv_fst_eq_fderiv (hψ.of_le (by simp)), deriv_snd_eq_fderiv (hψ.of_le (by simp))] using h1

/-- Weak partial derivatives `(g_t, g_y)` of a function `w` are automatically weakly curl-free
on `Ω`: `∫ (g_t * ∂_y ψ - g_y * ∂_t ψ) = 0` for all `ψ ∈ C^∞_c(Ω)`. -/
lemma weak_curl_eq_zero_of_weak_partials {Ω : Set (ℝ × ℝ)} {a f₁ f₂ w g_t g_y : ℝ × ℝ → ℝ}
    (hPDE : IsWeakDivEllipticRHS Ω a f₁ f₂ w g_t g_y)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hSupp : HasCompactSupport ψ) (hSub : tsupport ψ ⊆ Ω) :
    (∫ p : ℝ × ℝ, (g_t p * fderiv ℝ ψ p (0, 1) - g_y p * fderiv ℝ ψ p (1, 0))) = 0 := by
  let η₁ (p : ℝ × ℝ) : ℝ := fderiv ℝ ψ p (0, 1)
  let η₂ (p : ℝ × ℝ) : ℝ := fderiv ℝ ψ p (1, 0)
  have hFDeriv : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ψ) := hψ.fderiv_right (by simp)
  have hη₁Smooth : ContDiff ℝ (⊤ : ℕ∞) η₁ := hFDeriv.clm_apply contDiff_const
  have hη₂Smooth : ContDiff ℝ (⊤ : ℕ∞) η₂ := hFDeriv.clm_apply contDiff_const
  have hη₁Sub : tsupport η₁ ⊆ tsupport ψ :=
    closure_minimal (fun p hp => by
      by_contra hNot; apply hp
      have h0 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hNot (tsupport_fderiv_subset ℝ h)
      simp [η₁, h0]) (isClosed_tsupport ψ)
  have hη₂Sub : tsupport η₂ ⊆ tsupport ψ :=
    closure_minimal (fun p hp => by
      by_contra hNot; apply hp
      have h0 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hNot (tsupport_fderiv_subset ℝ h)
      simp [η₂, h0]) (isClosed_tsupport ψ)
  have hη₁Supp : HasCompactSupport η₁ := HasCompactSupport.of_support_subset_isCompact hSupp.isCompact ((subset_tsupport η₁).trans hη₁Sub)
  have hη₂Supp : HasCompactSupport η₂ := HasCompactSupport.of_support_subset_isCompact hSupp.isCompact ((subset_tsupport η₂).trans hη₂Sub)
  have hInt1 : Integrable (fun p : ℝ × ℝ => g_t p * η₁ p) volume := by
    have hgtK := hPDE.gt_memLp (tsupport ψ) hSupp.isCompact hSub
    have hgtInd : MemLp ((tsupport ψ).indicator g_t) 2 volume :=
      (memLp_indicator_iff_restrict (isClosed_tsupport ψ).measurableSet.nullMeasurableSet).mpr hgtK
    have hI := hgtInd.integrable_mul (show MemLp _ 2 volume from hη₁Smooth.continuous.memLp_of_hasCompactSupport hη₁Supp)
    refine hI.congr (Eventually.of_forall fun p => ?_)
    dsimp only [Pi.mul_apply]
    by_cases hp : p ∈ tsupport ψ
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp, zero_mul,
        image_eq_zero_of_notMem_tsupport (fun h => hp (hη₁Sub h)), mul_zero]
  have hInt2 : Integrable (fun p : ℝ × ℝ => g_y p * η₂ p) volume := by
    have hgyK := hPDE.gy_memLp (tsupport ψ) hSupp.isCompact hSub
    have hgyInd : MemLp ((tsupport ψ).indicator g_y) 2 volume :=
      (memLp_indicator_iff_restrict (isClosed_tsupport ψ).measurableSet.nullMeasurableSet).mpr hgyK
    have hI := hgyInd.integrable_mul (show MemLp _ 2 volume from hη₂Smooth.continuous.memLp_of_hasCompactSupport hη₂Supp)
    refine hI.congr (Eventually.of_forall fun p => ?_)
    dsimp only [Pi.mul_apply]
    by_cases hp : p ∈ tsupport ψ
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp, zero_mul,
        image_eq_zero_of_notMem_tsupport (fun h => hp (hη₂Sub h)), mul_zero]
  rw [integral_sub hInt1 hInt2,
    hPDE.weak_dt η₁ hη₁Smooth hη₁Supp (hη₁Sub.trans hSub),
    hPDE.weak_dy η₂ hη₂Smooth hη₂Supp (hη₂Sub.trans hSub)]
  have hClairaut (p : ℝ × ℝ) : fderiv ℝ η₁ p (1, 0) = fderiv ℝ η₂ p (0, 1) := by
    have h1 : fderiv ℝ η₁ p (1, 0) = fderiv ℝ (fderiv ℝ ψ) p (1, 0) (0, 1) := by
      have hEval := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt (x := fderiv ℝ ψ p)).comp p
        (hFDeriv.differentiable (by simp) p).hasFDerivAt
      simpa only [η₁, η₂, Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using!
        congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L ((1 : ℝ), (0 : ℝ))) hEval.fderiv
    have h2 : fderiv ℝ η₂ p (0, 1) = fderiv ℝ (fderiv ℝ ψ) p (0, 1) (1, 0) := by
      have hEval := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt (x := fderiv ℝ ψ p)).comp p
        (hFDeriv.differentiable (by simp) p).hasFDerivAt
      simpa only [η₁, η₂, Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using!
        congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L ((0 : ℝ), (1 : ℝ))) hEval.fderiv
    rw [h1, h2]
    exact (hψ.contDiffAt (x := p)).isSymmSndFDerivAt
      (by simp) (1, 0) (0, 1)
  simp_rw [hClairaut]; ring

/-- 2D compactly supported `C¹` function has zero integral of its partial derivatives. -/
lemma integral_fderiv_axis_eq_zero {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hSupp : HasCompactSupport ψ) :
    (∫ p : ℝ × ℝ, fderiv ℝ ψ p (1, 0)) = 0 ∧ (∫ p : ℝ × ℝ, fderiv ℝ ψ p (0, 1)) = 0 := by
  have hInt1 : Integrable (fun p : ℝ × ℝ => fderiv ℝ ψ p (1, 0)) volume := by
    have hC : Continuous (fun p : ℝ × ℝ => fderiv ℝ ψ p (1, 0)) := (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hS : HasCompactSupport (fun p : ℝ × ℝ => fderiv ℝ ψ p (1, 0)) :=
      HasCompactSupport.of_support_subset_isCompact hSupp.isCompact fun p hp => by
        by_contra hNot; apply hp
        have h0 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hNot (tsupport_fderiv_subset ℝ h)
        simp [h0]
    exact hC.integrable_of_hasCompactSupport hS
  have hInt2 : Integrable (fun p : ℝ × ℝ => fderiv ℝ ψ p (0, 1)) volume := by
    have hC : Continuous (fun p : ℝ × ℝ => fderiv ℝ ψ p (0, 1)) := (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hS : HasCompactSupport (fun p : ℝ × ℝ => fderiv ℝ ψ p (0, 1)) :=
      HasCompactSupport.of_support_subset_isCompact hSupp.isCompact fun p hp => by
        by_contra hNot; apply hp
        have h0 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hNot (tsupport_fderiv_subset ℝ h)
        simp [h0]
    exact hC.integrable_of_hasCompactSupport hS
  obtain ⟨M, hM⟩ := hSupp.isCompact.isBounded.subset_ball (0 : ℝ × ℝ)
  constructor
  · rw [Measure.volume_eq_prod ℝ ℝ] at hInt1 ⊢
    rw [MeasureTheory.integral_prod_symm _ hInt1]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    have hEq (x : ℝ) : fderiv ℝ ψ (x, y) (1, 0) = deriv (fun t => ψ (t, y)) x * (1 : ℝ) := by
      rw [mul_one, ← deriv_fst_eq_fderiv hψ (x, y)]
    simp_rw [hEq]
    have hSX : HasCompactSupport (fun t => ψ (t, y)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) fun t ht => by
        have h1 : dist (t, y) (0, 0) < M := hM (subset_tsupport ψ ht)
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at h1
        exact abs_le.mp ((le_max_left _ _).trans h1.le)
    have hCDX : ContDiff ℝ 1 (fun t : ℝ => ψ (t, y)) := hψ.comp (contDiff_id.prodMk contDiff_const)
    rw [integral_deriv_mul_eq_neg_real hCDX (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (1 : ℝ))) hSX]
    simp
  · rw [Measure.volume_eq_prod ℝ ℝ] at hInt2 ⊢
    rw [MeasureTheory.integral_prod _ hInt2]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    have hEq (y : ℝ) : fderiv ℝ ψ (x, y) (0, 1) = deriv (fun s => ψ (x, s)) y * (1 : ℝ) := by
      rw [mul_one, ← deriv_snd_eq_fderiv hψ (x, y)]
    simp_rw [hEq]
    have hSY : HasCompactSupport (fun s => ψ (x, s)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) fun s hs => by
        have h1 : dist (x, s) (0, 0) < M := hM (subset_tsupport ψ hs)
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at h1
        exact abs_le.mp ((le_max_right _ _).trans h1.le)
    have hCDY : ContDiff ℝ 1 (fun s : ℝ => ψ (x, s)) := hψ.comp (contDiff_const.prodMk contDiff_id)
    rw [integral_deriv_mul_eq_neg_real hCDY (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (1 : ℝ))) hSY]
    simp

set_option maxHeartbeats 600000 in
/-- **Giaquinta Freezing Energy Bound on `E_R := ellipticDisk p₀ a₀ R`**:
for a weak solution of `div(diag(1, a) ∇w) = div(f₁, f₂)` with `0 < lam ≤ a₀ := a p₀`,
`|a p - a₀| ≤ H_a * R ^ α`, and `|fᵢ p - fᵢ p₀| ≤ H_f * R ^ α` on `E_R`, the `V₀`-projection
`(z_t, z_y)` from `exists_ellipticHarmonic_split` satisfies:
`∫_{E_R} (z_t² + a₀ z_y²) ≤ 2 * (H_a / lam)² * R^(2α) * ∫_{E_R} (g_t² + a₀ g_y²) + 2 * (1 + lam⁻¹) * H_f² * |E_R| * R^(2α)`. -/
lemma elliptic_freezing_z_energy_bound {Ω : Set (ℝ × ℝ)} {a f₁ f₂ w g_t g_y : ℝ × ℝ → ℝ}
    (hPDE : IsWeakDivEllipticRHS Ω a f₁ f₂ w g_t g_y)
    {p₀ : ℝ × ℝ} {lam R α H_a H_f : ℝ}
    (hlam : 0 < lam) (hR : 0 < R) (hHa : 0 ≤ H_a) (hHf : 0 ≤ H_f)
    (ha₀Ge : lam ≤ a p₀)
    (hClosSub : closure (ellipticDisk p₀ (a p₀) R) ⊆ Ω)
    (haMeas : AEStronglyMeasurable a (volume.restrict (ellipticDisk p₀ (a p₀) R)))
    (hf₁Meas : AEStronglyMeasurable f₁ (volume.restrict (ellipticDisk p₀ (a p₀) R)))
    (hf₂Meas : AEStronglyMeasurable f₂ (volume.restrict (ellipticDisk p₀ (a p₀) R)))
    (haOsc : ∀ p ∈ ellipticDisk p₀ (a p₀) R, |a p - a p₀| ≤ H_a * R ^ α)
    (hf₁Osc : ∀ p ∈ ellipticDisk p₀ (a p₀) R, |f₁ p - f₁ p₀| ≤ H_f * R ^ α)
    (hf₂Osc : ∀ p ∈ ellipticDisk p₀ (a p₀) R, |f₂ p - f₂ p₀| ≤ H_f * R ^ α)
    {v_t v_y z_t z_y : ℝ × ℝ → ℝ}
    (hv_t : MemLp v_t 2 (volume.restrict (ellipticDisk p₀ (a p₀) R)))
    (hv_y : MemLp v_y 2 (volume.restrict (ellipticDisk p₀ (a p₀) R)))
    (hz_t : MemLp z_t 2 (volume.restrict (ellipticDisk p₀ (a p₀) R)))
    (hz_y : MemLp z_y 2 (volume.restrict (ellipticDisk p₀ (a p₀) R)))
    (hSp1 : g_t =ᵐ[volume.restrict (ellipticDisk p₀ (a p₀) R)] fun p => v_t p + z_t p)
    (hSp2 : g_y =ᵐ[volume.restrict (ellipticDisk p₀ (a p₀) R)] fun p => v_y p + z_y p)
    (hOrth : (∫ p in ellipticDisk p₀ (a p₀) R, (v_t p * z_t p + a p₀ * v_y p * z_y p)) = 0)
    (hApprox : ∀ ε > 0, ∃ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ ellipticDisk p₀ (a p₀) R ∧
      (∫ p in ellipticDisk p₀ (a p₀) R,
        ((fderiv ℝ ψ p (1, 0) - z_t p) ^ 2 + a p₀ * (fderiv ℝ ψ p (0, 1) - z_y p) ^ 2)) < ε) :
    (∫ p in ellipticDisk p₀ (a p₀) R, ((z_t p) ^ 2 + a p₀ * (z_y p) ^ 2)) ≤
      2 * (H_a / lam) ^ 2 * R ^ (2 * α) *
        (∫ p in ellipticDisk p₀ (a p₀) R, ((g_t p) ^ 2 + a p₀ * (g_y p) ^ 2)) +
      2 * (1 + lam⁻¹) * H_f ^ 2 * volume.real (ellipticDisk p₀ (a p₀) R) * R ^ (2 * α) := by
  let a₀ := a p₀
  let E := ellipticDisk p₀ a₀ R
  have ha₀Pos : 0 < a₀ := hlam.trans_le ha₀Ge
  have hsPos : 0 < Real.sqrt a₀ := Real.sqrt_pos.mpr ha₀Pos
  have hEClosComp : IsCompact (closure E) := by
    have hBdd : E ⊆ Metric.ball p₀ (R * max 1 (Real.sqrt a₀) + 1) := by
      intro p hp
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [E, ellipticDisk, Set.mem_setOf_eq] at hp
      have h1 : (p.1 - p₀.1) ^ 2 < R ^ 2 := by nlinarith only [hp, inv_nonneg.mpr ha₀Pos.le, sq_nonneg (p.2 - p₀.2)]
      have h2 : (p.2 - p₀.2) ^ 2 < (R * Real.sqrt a₀) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ha₀Pos.le]
        have h3 : a₀⁻¹ * (p.2 - p₀.2) ^ 2 < R ^ 2 := by nlinarith only [hp, sq_nonneg (p.1 - p₀.1)]
        have := mul_lt_mul_of_pos_left h3 ha₀Pos
        rwa [← mul_assoc, mul_inv_cancel₀ ha₀Pos.ne', one_mul, mul_comm a₀] at this
      have ha1 : |p.1 - p₀.1| < R := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
      have ha2 : |p.2 - p₀.2| < R * Real.sqrt a₀ := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_pos hR hsPos).le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) h2
      exact max_lt (by nlinarith only [ha1, hR, le_max_left 1 (Real.sqrt a₀)])
        (by nlinarith only [ha2, hR, le_max_right 1 (Real.sqrt a₀)])
    exact (isCompact_closedBall p₀ (R * max 1 (Real.sqrt a₀) + 1)).of_isClosed_subset isClosed_closure
      (closure_minimal (hBdd.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall)
  have hEVolFin : volume E < ⊤ :=
    (measure_mono subset_closure).trans_lt hEClosComp.measure_lt_top
  haveI : IsFiniteMeasure (volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hEVolFin⟩
  have hgtE : MemLp g_t 2 (volume.restrict E) :=
    (hPDE.gt_memLp (closure E) hEClosComp hClosSub).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have hgyE : MemLp g_y 2 (volume.restrict E) :=
    (hPDE.gy_memLp (closure E) hEClosComp hClosSub).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  let Z := ∫ p in E, ((z_t p) ^ 2 + a₀ * (z_y p) ^ 2)
  let G := ∫ p in E, ((g_t p) ^ 2 + a₀ * (g_y p) ^ 2)
  have hZNN : 0 ≤ Z := setIntegral_nonneg (measurableSet_ellipticDisk p₀ a₀ R) fun _ _ => by positivity
  have hGNN : 0 ≤ G := setIntegral_nonneg (measurableSet_ellipticDisk p₀ a₀ R) fun _ _ => by positivity
  -- Helper: `L²(E)` inner product bound via Cauchy–Schwarz:
  -- `(∫_E |u * w|) ≤ √(∫_E u²) * √(∫_E w²)`!
  have hCS {u₁ u₂ : ℝ × ℝ → ℝ} (hu₁ : MemLp u₁ 2 (volume.restrict E)) (hu₂ : MemLp u₂ 2 (volume.restrict E)) :
      |∫ p in E, u₁ p * u₂ p| ≤ Real.sqrt (∫ p in E, (u₁ p) ^ 2) * Real.sqrt (∫ p in E, (u₂ p) ^ 2) := by
    have hEq : (∫ p in E, u₁ p * u₂ p) = ⟪hu₁.toLp u₁, hu₂.toLp u₂⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hu₁.coeFn_toLp, hu₂.coeFn_toLp] with p h1 h2
      rw [RCLike.inner_apply, conj_trivial, h1, h2]; ring
    have hN1 : ‖hu₁.toLp u₁‖ = Real.sqrt (∫ p in E, (u₁ p) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [hu₁.coeFn_toLp] with p h1; rw [RCLike.inner_apply, conj_trivial, h1, sq]
    have hN2 : ‖hu₂.toLp u₂‖ = Real.sqrt (∫ p in E, (u₂ p) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [hu₂.coeFn_toLp] with p h2; rw [RCLike.inner_apply, conj_trivial, h2, sq]
    rw [hEq, ← hN1, ← hN2]
    exact abs_real_inner_le_norm _ _
  -- Step 1: Verify `Z = ∫_E (g_t * z_t + a₀ * g_y * z_y)`!
  have hZeqG : Z = ∫ p in E, (g_t p * z_t p + a₀ * g_y p * z_y p) := by
    have hI1 : Integrable (fun p => v_t p * z_t p + a₀ * v_y p * z_y p) (volume.restrict E) :=
      (hv_t.integrable_mul hz_t).add ((hv_y.const_mul a₀).integrable_mul hz_y)
    have hI2 : Integrable (fun p => (z_t p) ^ 2 + a₀ * (z_y p) ^ 2) (volume.restrict E) :=
      hz_t.integrable_sq.add (hz_y.integrable_sq.const_mul a₀)
    have hEqInt : (∫ p in E, (g_t p * z_t p + a₀ * g_y p * z_y p)) =
        ∫ p in E, ((v_t p * z_t p + a₀ * v_y p * z_y p) + ((z_t p) ^ 2 + a₀ * (z_y p) ^ 2)) := by
      refine integral_congr_ae ?_
      filter_upwards [hSp1, hSp2] with p hp1 hp2
      rw [hp1, hp2]; ring
    rw [hEqInt, integral_add hI1 hI2, hOrth, zero_add]
  -- Step 2: For EVERY `ψ ∈ C^∞_c(E)`, exact frozen-coefficient PDE identity:
  -- `∫_E (g_t ∂_t ψ + a₀ g_y ∂_y ψ) = ∫_E (a₀ - a) g_y ∂_y ψ + ∫_E ((f₁ - f₁ p₀) ∂_t ψ + (f₂ - f₂ p₀) ∂_y ψ)`!
  have hOscLpA : MemLp (fun p => (a₀ - a p) * g_y p) 2 (volume.restrict E) := by
    refine (hgyE.const_mul (H_a * R ^ α)).mono
      (((aestronglyMeasurable_const.sub haMeas)).mul hgyE.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_ellipticDisk p₀ a₀ R)] with p hp
    rw [norm_mul, norm_mul, Real.norm_eq_abs (a₀ - a p), Real.norm_eq_abs (H_a * R ^ α),
      abs_of_nonneg (by positivity : 0 ≤ H_a * R ^ α), abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (haOsc p hp) (norm_nonneg _)
  have hOscLpF1 : MemLp (fun p => f₁ p - f₁ p₀) 2 (volume.restrict E) := by
    refine MemLp.of_bound (hf₁Meas.sub aestronglyMeasurable_const) (H_f * R ^ α) ?_
    filter_upwards [ae_restrict_mem (measurableSet_ellipticDisk p₀ a₀ R)] with p hp
    simpa only [Real.norm_eq_abs] using hf₁Osc p hp
  have hOscLpF2 : MemLp (fun p => f₂ p - f₂ p₀) 2 (volume.restrict E) := by
    refine MemLp.of_bound (hf₂Meas.sub aestronglyMeasurable_const) (H_f * R ^ α) ?_
    filter_upwards [ae_restrict_mem (measurableSet_ellipticDisk p₀ a₀ R)] with p hp
    simpa only [Real.norm_eq_abs] using hf₂Osc p hp
  have hZeqRHS : Z = (∫ p in E, (a₀ - a p) * g_y p * z_y p) +
      (∫ p in E, ((f₁ p - f₁ p₀) * z_t p + (f₂ p - f₂ p₀) * z_y p)) := by
    -- Show the difference has `|...| ≤ ε` for every `ε > 0` by approximating `z` with `∇ψ`!
    let RHS := (∫ p in E, (a₀ - a p) * g_y p * z_y p) +
      (∫ p in E, ((f₁ p - f₁ p₀) * z_t p + (f₂ p - f₂ p₀) * z_y p))
    suffices hDiff : |Z - RHS| = 0 from sub_eq_zero.mp (abs_eq_zero.mp hDiff)
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _)
    rw [zero_add]
    let C_err := Real.sqrt (∫ p in E, (g_t p) ^ 2) +
      Real.sqrt a₀ * Real.sqrt (∫ p in E, (g_y p) ^ 2) +
      Real.sqrt (∫ p in E, ((a₀ - a p) * g_y p) ^ 2) * (Real.sqrt a₀)⁻¹ +
      Real.sqrt (∫ p in E, (f₁ p - f₁ p₀) ^ 2) +
      Real.sqrt (∫ p in E, (f₂ p - f₂ p₀) ^ 2) * (Real.sqrt a₀)⁻¹ + 1
    have hCerrPos : 0 < C_err := by dsimp only [C_err]; positivity
    obtain ⟨ψ, hψ, hSuppψ, hSubψ, hSmall⟩ := hApprox ((ε / C_err) ^ 2) (sq_pos_of_pos (div_pos hε hCerrPos))
    have hδ : Real.sqrt (∫ p in E, ((fderiv ℝ ψ p (1, 0) - z_t p) ^ 2 + a₀ * (fderiv ℝ ψ p (0, 1) - z_y p) ^ 2)) ≤ ε / C_err := by
      have h1 := Real.sqrt_le_sqrt hSmall.le
      rwa [Real.sqrt_sq (div_pos hε hCerrPos).le] at h1
    have hψtLp : MemLp (fun p => fderiv ℝ ψ p (1, 0)) 2 (volume.restrict E) := by
      have hC : Continuous (fun p => fderiv ℝ ψ p (1, 0)) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
      have hS : HasCompactSupport (fun p => fderiv ℝ ψ p (1, 0)) :=
        HasCompactSupport.of_support_subset_isCompact hSuppψ.isCompact fun p hp => by
          by_contra hNot; apply hp
          have h0 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hNot (tsupport_fderiv_subset ℝ h)
          simp [h0]
      exact (hC.memLp_of_hasCompactSupport hS).restrict _
    have hψyLp : MemLp (fun p => fderiv ℝ ψ p (0, 1)) 2 (volume.restrict E) := by
      have hC : Continuous (fun p => fderiv ℝ ψ p (0, 1)) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
      have hS : HasCompactSupport (fun p => fderiv ℝ ψ p (0, 1)) :=
        HasCompactSupport.of_support_subset_isCompact hSuppψ.isCompact fun p hp => by
          by_contra hNot; apply hp
          have h0 : fderiv ℝ ψ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hNot (tsupport_fderiv_subset ℝ h)
          simp [h0]
      exact (hC.memLp_of_hasCompactSupport hS).restrict _
    -- Exact frozen identity on `ψ`:
    have hFrozenψ : (∫ p in E, (g_t p * fderiv ℝ ψ p (1, 0) + a₀ * g_y p * fderiv ℝ ψ p (0, 1))) =
        (∫ p in E, (a₀ - a p) * g_y p * fderiv ℝ ψ p (0, 1)) +
        (∫ p in E, ((f₁ p - f₁ p₀) * fderiv ℝ ψ p (1, 0) + (f₂ p - f₂ p₀) * fderiv ℝ ψ p (0, 1))) := by
      have hZeroOut (F : ℝ × ℝ → ℝ) (hF : ∀ p, fderiv ℝ ψ p = 0 → F p = 0) :
          (∫ p : ℝ × ℝ, F p) = ∫ p in E, F p :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => hF p <|
          image_eq_zero_of_notMem_tsupport fun h => hp (hSubψ (tsupport_fderiv_subset ℝ h))).symm
      have hPDE_E := hPDE.weak_pde ψ hψ hSuppψ (hSubψ.trans (subset_closure.trans hClosSub))
      rw [hZeroOut _ (fun p h0 => by simp [h0]), hZeroOut _ (fun p h0 => by simp [h0])] at hPDE_E
      have hAx := integral_fderiv_axis_eq_zero (hψ.of_le (by simp)) hSuppψ
      have hZero1 : (∫ p in E, f₁ p₀ * fderiv ℝ ψ p (1, 0)) = 0 := by
        rw [integral_const_mul, ← hZeroOut _ (fun p h0 => by simp [h0]), hAx.1, mul_zero]
      have hZero2 : (∫ p in E, f₂ p₀ * fderiv ℝ ψ p (0, 1)) = 0 := by
        rw [integral_const_mul, ← hZeroOut _ (fun p h0 => by simp [h0]), hAx.2, mul_zero]
      have hI_gt : Integrable (fun p => g_t p * fderiv ℝ ψ p (1, 0)) (volume.restrict E) := hgtE.integrable_mul hψtLp
      have hI_agy : Integrable (fun p => a p * g_y p * fderiv ℝ ψ p (0, 1)) (volume.restrict E) := by
        have haLp : MemLp (fun p => a p * g_y p) 2 (volume.restrict E) := by
          have hEq : (fun p => a p * g_y p) = fun p => a₀ * g_y p - (a₀ - a p) * g_y p := funext fun p => by ring
          rw [hEq]; exact (hgyE.const_mul a₀).sub hOscLpA
        exact haLp.integrable_mul hψyLp
      have hI_a0gy : Integrable (fun p => a₀ * g_y p * fderiv ℝ ψ p (0, 1)) (volume.restrict E) :=
        (hgyE.const_mul a₀).integrable_mul hψyLp
      have hI_dA : Integrable (fun p => (a₀ - a p) * g_y p * fderiv ℝ ψ p (0, 1)) (volume.restrict E) :=
        hOscLpA.integrable_mul hψyLp
      have hI_f1 : Integrable (fun p => f₁ p * fderiv ℝ ψ p (1, 0)) (volume.restrict E) := by
        have hEq : f₁ = fun p => (f₁ p - f₁ p₀) + f₁ p₀ := funext fun p => by ring
        have hLp : MemLp f₁ 2 (volume.restrict E) := by rw [hEq]; exact hOscLpF1.add (memLp_const _)
        exact hLp.integrable_mul hψtLp
      have hI_f2 : Integrable (fun p => f₂ p * fderiv ℝ ψ p (0, 1)) (volume.restrict E) := by
        have hEq : f₂ = fun p => (f₂ p - f₂ p₀) + f₂ p₀ := funext fun p => by ring
        have hLp : MemLp f₂ 2 (volume.restrict E) := by rw [hEq]; exact hOscLpF2.add (memLp_const _)
        exact hLp.integrable_mul hψyLp
      have hI_df1 : Integrable (fun p => (f₁ p - f₁ p₀) * fderiv ℝ ψ p (1, 0)) (volume.restrict E) :=
        hOscLpF1.integrable_mul hψtLp
      have hI_df2 : Integrable (fun p => (f₂ p - f₂ p₀) * fderiv ℝ ψ p (0, 1)) (volume.restrict E) :=
        hOscLpF2.integrable_mul hψyLp
      have hI_c1 : Integrable (fun p => f₁ p₀ * fderiv ℝ ψ p (1, 0)) (volume.restrict E) := hψtLp.integrable one_le_two |>.const_mul _
      have hI_c2 : Integrable (fun p => f₂ p₀ * fderiv ℝ ψ p (0, 1)) (volume.restrict E) := hψyLp.integrable one_le_two |>.const_mul _
      rw [integral_add hI_gt hI_agy, integral_add hI_f1 hI_f2] at hPDE_E
      rw [integral_add hI_gt hI_a0gy, integral_add hI_df1 hI_df2]
      have hA_eq : (∫ p in E, (a₀ - a p) * g_y p * fderiv ℝ ψ p (0, 1)) =
          (∫ p in E, a₀ * g_y p * fderiv ℝ ψ p (0, 1)) - ∫ p in E, a p * g_y p * fderiv ℝ ψ p (0, 1) := by
        rw [← integral_sub hI_a0gy hI_agy]; refine integral_congr_ae (Eventually.of_forall fun p => by ring)
      have hF1_eq : (∫ p in E, (f₁ p - f₁ p₀) * fderiv ℝ ψ p (1, 0)) =
          (∫ p in E, f₁ p * fderiv ℝ ψ p (1, 0)) - ∫ p in E, f₁ p₀ * fderiv ℝ ψ p (1, 0) := by
        rw [← integral_sub hI_f1 hI_c1]; refine integral_congr_ae (Eventually.of_forall fun p => by ring)
      have hF2_eq : (∫ p in E, (f₂ p - f₂ p₀) * fderiv ℝ ψ p (0, 1)) =
          (∫ p in E, f₂ p * fderiv ℝ ψ p (0, 1)) - ∫ p in E, f₂ p₀ * fderiv ℝ ψ p (0, 1) := by
        rw [← integral_sub hI_f2 hI_c2]; refine integral_congr_ae (Eventually.of_forall fun p => by ring)
      rw [hA_eq, hF1_eq, hF2_eq, hZero1, hZero2, sub_zero, sub_zero]
      linarith only [hPDE_E]
    -- Bound the 5 approximation errors `‖∂_t ψ - z_t‖_{L²} ≤ ε / C_err` and `√a₀ ‖∂_y ψ - z_y‖_{L²} ≤ ε / C_err`!
    let e_t (p : ℝ × ℝ) : ℝ := fderiv ℝ ψ p (1, 0) - z_t p
    let e_y (p : ℝ × ℝ) : ℝ := fderiv ℝ ψ p (0, 1) - z_y p
    have hetLp : MemLp e_t 2 (volume.restrict E) := hψtLp.sub hz_t
    have heyLp : MemLp e_y 2 (volume.restrict E) := hψyLp.sub hz_y
    have hetNorm : Real.sqrt (∫ p in E, (e_t p) ^ 2) ≤ ε / C_err := by
      refine (Real.sqrt_le_sqrt ?_).trans hδ
      exact setIntegral_mono_on hetLp.integrable_sq (hetLp.integrable_sq.add (heyLp.integrable_sq.const_mul a₀))
        (measurableSet_ellipticDisk p₀ a₀ R) fun p _ => le_add_of_nonneg_right (mul_nonneg ha₀Pos.le (sq_nonneg _))
    have heyNorm : Real.sqrt (∫ p in E, (e_y p) ^ 2) ≤ (Real.sqrt a₀)⁻¹ * (ε / C_err) := by
      have h1 : a₀ * ∫ p in E, (e_y p) ^ 2 ≤ ∫ p in E, ((e_t p) ^ 2 + a₀ * (e_y p) ^ 2) := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on (heyLp.integrable_sq.const_mul a₀)
          (hetLp.integrable_sq.add (heyLp.integrable_sq.const_mul a₀))
          (measurableSet_ellipticDisk p₀ a₀ R) fun p _ => le_add_of_nonneg_left (sq_nonneg _)
      have h2 := (Real.sqrt_le_sqrt h1).trans hδ
      rw [Real.sqrt_mul ha₀Pos.le] at h2
      calc Real.sqrt (∫ p in E, (e_y p) ^ 2)
          = (Real.sqrt a₀)⁻¹ * (Real.sqrt a₀ * Real.sqrt (∫ p in E, (e_y p) ^ 2)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hsPos.ne', one_mul]
        _ ≤ (Real.sqrt a₀)⁻¹ * (ε / C_err) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hsPos.le)
    -- Express `Z - RHS` in terms of `e_t, e_y` using `hZeqG` and `hFrozenψ`!
    have hDiffEq : Z - RHS =
        -(∫ p in E, g_t p * e_t p) - a₀ * (∫ p in E, g_y p * e_y p) +
        (∫ p in E, ((a₀ - a p) * g_y p) * e_y p) +
        (∫ p in E, (f₁ p - f₁ p₀) * e_t p) +
        (∫ p in E, (f₂ p - f₂ p₀) * e_y p) := by
      have h1 : (∫ p in E, (g_t p * fderiv ℝ ψ p (1, 0) + a₀ * g_y p * fderiv ℝ ψ p (0, 1))) - Z =
          (∫ p in E, g_t p * e_t p) + a₀ * (∫ p in E, g_y p * e_y p) := by
        have hIA : IntegrableOn (fun p => g_t p * fderiv ℝ ψ p (1, 0) + a₀ * g_y p * fderiv ℝ ψ p (0, 1)) E :=
          (hgtE.integrable_mul hψtLp).add ((hgyE.const_mul a₀).integrable_mul hψyLp)
        have hIB : IntegrableOn (fun p => g_t p * z_t p + a₀ * g_y p * z_y p) E :=
          (hgtE.integrable_mul hz_t).add ((hgyE.const_mul a₀).integrable_mul hz_y)
        have hIC : IntegrableOn (fun p => g_t p * e_t p) E := hgtE.integrable_mul hetLp
        have hID : IntegrableOn (fun p => a₀ * (g_y p * e_y p)) E := (hgyE.integrable_mul heyLp).const_mul a₀
        rw [hZeqG, ← integral_const_mul, ← integral_add hIC hID, ← integral_sub hIA hIB]
        refine integral_congr_ae (Eventually.of_forall fun p => by dsimp only [e_t, e_y]; ring)
      have h2 : (∫ p in E, (a₀ - a p) * g_y p * fderiv ℝ ψ p (0, 1)) - (∫ p in E, (a₀ - a p) * g_y p * z_y p) =
          ∫ p in E, ((a₀ - a p) * g_y p) * e_y p := by
        have hIA : IntegrableOn (fun p => (a₀ - a p) * g_y p * fderiv ℝ ψ p (0, 1)) E := hOscLpA.integrable_mul hψyLp
        have hIB : IntegrableOn (fun p => (a₀ - a p) * g_y p * z_y p) E := hOscLpA.integrable_mul hz_y
        rw [← integral_sub hIA hIB]
        refine integral_congr_ae (Eventually.of_forall fun p => by dsimp only [e_y]; ring)
      have h3 : (∫ p in E, ((f₁ p - f₁ p₀) * fderiv ℝ ψ p (1, 0) + (f₂ p - f₂ p₀) * fderiv ℝ ψ p (0, 1))) -
          (∫ p in E, ((f₁ p - f₁ p₀) * z_t p + (f₂ p - f₂ p₀) * z_y p)) =
          (∫ p in E, (f₁ p - f₁ p₀) * e_t p) + (∫ p in E, (f₂ p - f₂ p₀) * e_y p) := by
        have hIA : IntegrableOn (fun p => (f₁ p - f₁ p₀) * fderiv ℝ ψ p (1, 0) + (f₂ p - f₂ p₀) * fderiv ℝ ψ p (0, 1)) E :=
          (hOscLpF1.integrable_mul hψtLp).add (hOscLpF2.integrable_mul hψyLp)
        have hIB : IntegrableOn (fun p => (f₁ p - f₁ p₀) * z_t p + (f₂ p - f₂ p₀) * z_y p) E :=
          (hOscLpF1.integrable_mul hz_t).add (hOscLpF2.integrable_mul hz_y)
        have hIC : IntegrableOn (fun p => (f₁ p - f₁ p₀) * e_t p) E := hOscLpF1.integrable_mul hetLp
        have hID : IntegrableOn (fun p => (f₂ p - f₂ p₀) * e_y p) E := hOscLpF2.integrable_mul heyLp
        rw [← integral_add hIC hID, ← integral_sub hIA hIB]
        refine integral_congr_ae (Eventually.of_forall fun p => by dsimp only [e_t, e_y]; ring)
      dsimp only [RHS]
      linarith only [hFrozenψ, h1, h2, h3]
    rw [hDiffEq]
    have hB1 := (hCS hgtE hetLp).trans (mul_le_mul_of_nonneg_left hetNorm (Real.sqrt_nonneg _))
    have hB2 : |a₀ * ∫ p in E, g_y p * e_y p| ≤ Real.sqrt a₀ * Real.sqrt (∫ p in E, (g_y p) ^ 2) * (ε / C_err) := by
      rw [abs_mul, abs_of_pos ha₀Pos]
      have hSqrtDiv : a₀ * (Real.sqrt a₀)⁻¹ = Real.sqrt a₀ := by
        calc a₀ * (Real.sqrt a₀)⁻¹
            = (Real.sqrt a₀ * Real.sqrt a₀) * (Real.sqrt a₀)⁻¹ := by rw [Real.mul_self_sqrt ha₀Pos.le]
          _ = Real.sqrt a₀ := by rw [mul_assoc, mul_inv_cancel₀ hsPos.ne', mul_one]
      calc a₀ * |∫ p in E, g_y p * e_y p|
          ≤ a₀ * (Real.sqrt (∫ p in E, (g_y p) ^ 2) * ((Real.sqrt a₀)⁻¹ * (ε / C_err))) :=
            mul_le_mul_of_nonneg_left ((hCS hgyE heyLp).trans (mul_le_mul_of_nonneg_left heyNorm (Real.sqrt_nonneg _))) ha₀Pos.le
        _ = (a₀ * (Real.sqrt a₀)⁻¹) * Real.sqrt (∫ p in E, (g_y p) ^ 2) * (ε / C_err) := by ring
        _ = Real.sqrt a₀ * Real.sqrt (∫ p in E, (g_y p) ^ 2) * (ε / C_err) := by rw [hSqrtDiv]
    have hB3 := (hCS hOscLpA heyLp).trans (mul_le_mul_of_nonneg_left heyNorm (Real.sqrt_nonneg _))
    have hB4 := (hCS hOscLpF1 hetLp).trans (mul_le_mul_of_nonneg_left hetNorm (Real.sqrt_nonneg _))
    have hB5 := (hCS hOscLpF2 heyLp).trans (mul_le_mul_of_nonneg_left heyNorm (Real.sqrt_nonneg _))
    have hTri : |-(∫ p in E, g_t p * e_t p) - a₀ * (∫ p in E, g_y p * e_y p) +
        (∫ p in E, ((a₀ - a p) * g_y p) * e_y p) +
        (∫ p in E, (f₁ p - f₁ p₀) * e_t p) +
        (∫ p in E, (f₂ p - f₂ p₀) * e_y p)| ≤
        |∫ p in E, g_t p * e_t p| + |a₀ * ∫ p in E, g_y p * e_y p| +
        |∫ p in E, ((a₀ - a p) * g_y p) * e_y p| +
        |∫ p in E, (f₁ p - f₁ p₀) * e_t p| +
        |∫ p in E, (f₂ p - f₂ p₀) * e_y p| := by
      have h1 := abs_add_le (-(∫ p in E, g_t p * e_t p) - a₀ * (∫ p in E, g_y p * e_y p) +
          (∫ p in E, ((a₀ - a p) * g_y p) * e_y p) + (∫ p in E, (f₁ p - f₁ p₀) * e_t p))
          (∫ p in E, (f₂ p - f₂ p₀) * e_y p)
      have h2 := abs_add_le (-(∫ p in E, g_t p * e_t p) - a₀ * (∫ p in E, g_y p * e_y p) +
          (∫ p in E, ((a₀ - a p) * g_y p) * e_y p)) (∫ p in E, (f₁ p - f₁ p₀) * e_t p)
      have h3 := abs_add_le (-(∫ p in E, g_t p * e_t p) - a₀ * (∫ p in E, g_y p * e_y p))
          (∫ p in E, ((a₀ - a p) * g_y p) * e_y p)
      have h4 := abs_sub (-(∫ p in E, g_t p * e_t p)) (a₀ * (∫ p in E, g_y p * e_y p))
      rw [abs_neg] at h4
      linarith only [h1, h2, h3, h4]
    have hTot : |∫ p in E, g_t p * e_t p| + |a₀ * ∫ p in E, g_y p * e_y p| +
        |∫ p in E, ((a₀ - a p) * g_y p) * e_y p| +
        |∫ p in E, (f₁ p - f₁ p₀) * e_t p| +
        |∫ p in E, (f₂ p - f₂ p₀) * e_y p| ≤ C_err * (ε / C_err) := by
      have hAlg : (Real.sqrt (∫ p in E, (g_t p) ^ 2) +
          Real.sqrt a₀ * Real.sqrt (∫ p in E, (g_y p) ^ 2) +
          Real.sqrt (∫ p in E, ((a₀ - a p) * g_y p) ^ 2) * (Real.sqrt a₀)⁻¹ +
          Real.sqrt (∫ p in E, (f₁ p - f₁ p₀) ^ 2) +
          Real.sqrt (∫ p in E, (f₂ p - f₂ p₀) ^ 2) * (Real.sqrt a₀)⁻¹) * (ε / C_err) ≤ C_err * (ε / C_err) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C_err]; linarith) (div_pos hε hCerrPos).le
      linarith only [hB1, hB2, hB3, hB4, hB5, hAlg]
    rw [mul_div_cancel₀ ε hCerrPos.ne'] at hTot
    exact hTri.trans hTot
  -- Step 3: Apply Cauchy–Schwarz to `hZeqRHS` to bound `Z ≤ A_total * √Z ⇒ Z ≤ A_total²`!
  have hZyLe : Real.sqrt (∫ p in E, (z_y p) ^ 2) ≤ (Real.sqrt a₀)⁻¹ * Real.sqrt Z := by
    have h1 : a₀ * ∫ p in E, (z_y p) ^ 2 ≤ Z := by
      dsimp only [Z]; rw [← integral_const_mul]
      exact setIntegral_mono_on (hz_y.integrable_sq.const_mul a₀)
        (hz_t.integrable_sq.add (hz_y.integrable_sq.const_mul a₀))
        (measurableSet_ellipticDisk p₀ a₀ R) fun p _ => le_add_of_nonneg_left (sq_nonneg _)
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul ha₀Pos.le] at h2
    calc Real.sqrt (∫ p in E, (z_y p) ^ 2)
        = (Real.sqrt a₀)⁻¹ * (Real.sqrt a₀ * Real.sqrt (∫ p in E, (z_y p) ^ 2)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hsPos.ne', one_mul]
      _ ≤ (Real.sqrt a₀)⁻¹ * Real.sqrt Z := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hsPos.le)
  have hZtLe : Real.sqrt (∫ p in E, (z_t p) ^ 2) ≤ Real.sqrt Z := by
    refine Real.sqrt_le_sqrt ?_
    exact setIntegral_mono_on hz_t.integrable_sq
      (hz_t.integrable_sq.add (hz_y.integrable_sq.const_mul a₀))
      (measurableSet_ellipticDisk p₀ a₀ R) fun p _ => le_add_of_nonneg_right (mul_nonneg ha₀Pos.le (sq_nonneg _))
  have hT1 : |∫ p in E, (a₀ - a p) * g_y p * z_y p| ≤ (H_a / lam) * R ^ α * Real.sqrt G * Real.sqrt Z := by
    have hA_sq : (∫ p in E, ((a₀ - a p) * g_y p) ^ 2) ≤ (H_a * R ^ α) ^ 2 / a₀ * G := by
      have hPt : ∀ p ∈ E, ((a₀ - a p) * g_y p) ^ 2 ≤ ((H_a * R ^ α) ^ 2 / a₀) * ((g_t p) ^ 2 + a₀ * (g_y p) ^ 2) := by
        intro p hp
        have h1 : (a₀ - a p) ^ 2 ≤ (H_a * R ^ α) ^ 2 := by
          rw [← sq_abs, abs_sub_comm]
          exact pow_le_pow_left₀ (abs_nonneg _) (haOsc p hp) 2
        have h2 : ((a₀ - a p) * g_y p) ^ 2 ≤ (H_a * R ^ α) ^ 2 * (g_y p) ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        have h3 : (H_a * R ^ α) ^ 2 * (g_y p) ^ 2 = ((H_a * R ^ α) ^ 2 / a₀) * (a₀ * (g_y p) ^ 2) := by
          field_simp [ha₀Pos.ne']
        rw [h3] at h2
        exact h2.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity))
      rw [← integral_const_mul]
      exact setIntegral_mono_on hOscLpA.integrable_sq
        ((hgtE.integrable_sq.add (hgyE.integrable_sq.const_mul a₀)).const_mul _)
        (measurableSet_ellipticDisk p₀ a₀ R) hPt
    have hSqrtA : Real.sqrt (∫ p in E, ((a₀ - a p) * g_y p) ^ 2) ≤ (H_a * R ^ α) * (Real.sqrt a₀)⁻¹ * Real.sqrt G := by
      calc Real.sqrt (∫ p in E, ((a₀ - a p) * g_y p) ^ 2)
          ≤ Real.sqrt ((H_a * R ^ α) ^ 2 / a₀ * G) := Real.sqrt_le_sqrt hA_sq
        _ = Real.sqrt ((H_a * R ^ α) ^ 2) * Real.sqrt a₀⁻¹ * Real.sqrt G := by
            rw [Real.sqrt_mul (by positivity), div_eq_mul_inv, Real.sqrt_mul (sq_nonneg _)]
        _ = (H_a * R ^ α) * (Real.sqrt a₀)⁻¹ * Real.sqrt G := by
            rw [Real.sqrt_sq (by positivity), Real.sqrt_inv]
    have hInvA : (Real.sqrt a₀)⁻¹ * (Real.sqrt a₀)⁻¹ = a₀⁻¹ := by
      rw [← sq, inv_pow, Real.sq_sqrt ha₀Pos.le]
    have hInvLe : a₀⁻¹ ≤ lam⁻¹ := inv_anti₀ hlam ha₀Ge
    calc |∫ p in E, (a₀ - a p) * g_y p * z_y p|
        ≤ Real.sqrt (∫ p in E, ((a₀ - a p) * g_y p) ^ 2) * Real.sqrt (∫ p in E, (z_y p) ^ 2) := hCS hOscLpA hz_y
      _ ≤ ((H_a * R ^ α) * (Real.sqrt a₀)⁻¹ * Real.sqrt G) * ((Real.sqrt a₀)⁻¹ * Real.sqrt Z) :=
          mul_le_mul hSqrtA hZyLe (Real.sqrt_nonneg _) (by positivity)
      _ = H_a * a₀⁻¹ * R ^ α * Real.sqrt G * Real.sqrt Z := by rw [← hInvA]; ring
      _ ≤ H_a * lam⁻¹ * R ^ α * Real.sqrt G * Real.sqrt Z := by
          have := mul_le_mul_of_nonneg_left hInvLe hHa
          have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ R ^ α * Real.sqrt G * Real.sqrt Z)
          linarith only [this]
      _ = (H_a / lam) * R ^ α * Real.sqrt G * Real.sqrt Z := by rw [div_eq_mul_inv]
  have hT2 : |∫ p in E, ((f₁ p - f₁ p₀) * z_t p + (f₂ p - f₂ p₀) * z_y p)| ≤
      Real.sqrt (1 + lam⁻¹) * H_f * Real.sqrt (volume.real E) * R ^ α * Real.sqrt Z := by
    have hPt : ∀ p ∈ E, |(f₁ p - f₁ p₀) * z_t p + (f₂ p - f₂ p₀) * z_y p| ≤
        (Real.sqrt (1 + lam⁻¹) * H_f * R ^ α) * Real.sqrt ((z_t p) ^ 2 + a₀ * (z_y p) ^ 2) := by
      intro p hp
      have h1 : |(f₁ p - f₁ p₀) * z_t p + (f₂ p - f₂ p₀) * z_y p| ≤
          H_f * R ^ α * (|z_t p| + (Real.sqrt a₀)⁻¹ * (Real.sqrt a₀ * |z_y p|)) := by
        have hEq : (Real.sqrt a₀)⁻¹ * (Real.sqrt a₀ * |z_y p|) = |z_y p| := inv_mul_cancel_left₀ hsPos.ne' _
        rw [hEq]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have ha := mul_le_mul_of_nonneg_right (hf₁Osc p hp) (abs_nonneg (z_t p))
        have hb := mul_le_mul_of_nonneg_right (hf₂Osc p hp) (abs_nonneg (z_y p))
        linarith only [ha, hb]
      have hCS2 : |z_t p| + (Real.sqrt a₀)⁻¹ * (Real.sqrt a₀ * |z_y p|) ≤
          Real.sqrt (1 + a₀⁻¹) * Real.sqrt ((z_t p) ^ 2 + a₀ * (z_y p) ^ 2) := by
        have hSq : (|z_t p| + (Real.sqrt a₀)⁻¹ * (Real.sqrt a₀ * |z_y p|)) ^ 2 ≤
            (1 + a₀⁻¹) * ((z_t p) ^ 2 + a₀ * (z_y p) ^ 2) := by
          have hInv : (Real.sqrt a₀)⁻¹ * (Real.sqrt a₀ * |z_y p|) = |z_y p| := inv_mul_cancel_left₀ hsPos.ne' _
          rw [hInv]
          have hDisc : 0 ≤ ((Real.sqrt a₀)⁻¹ * |z_t p| - Real.sqrt a₀ * |z_y p|) ^ 2 := sq_nonneg _
          rw [sub_sq, mul_pow, mul_pow, inv_pow, Real.sq_sqrt ha₀Pos.le, sq_abs, sq_abs] at hDisc
          have hMid : 2 * ((Real.sqrt a₀)⁻¹ * |z_t p|) * (Real.sqrt a₀ * |z_y p|) = 2 * |z_t p| * |z_y p| := by
            calc 2 * ((Real.sqrt a₀)⁻¹ * |z_t p|) * (Real.sqrt a₀ * |z_y p|)
                = 2 * ((Real.sqrt a₀)⁻¹ * Real.sqrt a₀) * |z_t p| * |z_y p| := by ring
              _ = 2 * |z_t p| * |z_y p| := by rw [inv_mul_cancel₀ hsPos.ne', mul_one]
          rw [hMid] at hDisc
          have hInvA : a₀⁻¹ * a₀ = 1 := inv_mul_cancel₀ ha₀Pos.ne'
          nlinarith only [hDisc, hInvA, sq_abs (z_t p), sq_abs (z_y p)]
        calc |z_t p| + (Real.sqrt a₀)⁻¹ * (Real.sqrt a₀ * |z_y p|)
            = Real.sqrt ((|z_t p| + (Real.sqrt a₀)⁻¹ * (Real.sqrt a₀ * |z_y p|)) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt ((1 + a₀⁻¹) * ((z_t p) ^ 2 + a₀ * (z_y p) ^ 2)) := Real.sqrt_le_sqrt hSq
          _ = Real.sqrt (1 + a₀⁻¹) * Real.sqrt ((z_t p) ^ 2 + a₀ * (z_y p) ^ 2) := Real.sqrt_mul (by positivity) _
      have hMono : Real.sqrt (1 + a₀⁻¹) ≤ Real.sqrt (1 + lam⁻¹) :=
        Real.sqrt_le_sqrt (add_le_add_right (inv_anti₀ hlam ha₀Ge) 1)
      have h2 := mul_le_mul_of_nonneg_left (hCS2.trans (mul_le_mul_of_nonneg_right hMono (Real.sqrt_nonneg _)))
        (by positivity : 0 ≤ H_f * R ^ α)
      linarith only [h1, h2]
    have hSqrtZLp : MemLp (fun p => Real.sqrt ((z_t p) ^ 2 + a₀ * (z_y p) ^ 2)) 2 (volume.restrict E) := by
      have hMeas : AEStronglyMeasurable (fun p => Real.sqrt ((z_t p) ^ 2 + a₀ * (z_y p) ^ 2)) (volume.restrict E) :=
        Real.continuous_sqrt.comp_aestronglyMeasurable
          ((hz_t.aestronglyMeasurable.pow 2).add ((hz_y.aestronglyMeasurable.pow 2).const_mul a₀))
      rw [memLp_two_iff_integrable_sq hMeas]
      have hIntSum : Integrable (fun p => (z_t p) ^ 2 + a₀ * (z_y p) ^ 2) (volume.restrict E) :=
        hz_t.integrable_sq.add (hz_y.integrable_sq.const_mul a₀)
      exact hIntSum.congr (Eventually.of_forall fun p => (Real.sq_sqrt (by positivity)).symm)
    have hCS_Z := hCS (memLp_const (1 : ℝ)) hSqrtZLp
    simp only [one_mul, one_pow, setIntegral_const, smul_eq_mul, mul_one] at hCS_Z
    have hSqEq : (∫ p in E, (Real.sqrt ((z_t p) ^ 2 + a₀ * (z_y p) ^ 2)) ^ 2) = Z :=
      setIntegral_congr_fun (measurableSet_ellipticDisk p₀ a₀ R) fun p _ => Real.sq_sqrt (by positivity)
    rw [hSqEq, abs_of_nonneg (setIntegral_nonneg (measurableSet_ellipticDisk p₀ a₀ R) fun _ _ => Real.sqrt_nonneg _)] at hCS_Z
    have hIntF : Integrable (fun p => (f₁ p - f₁ p₀) * z_t p + (f₂ p - f₂ p₀) * z_y p) (volume.restrict E) :=
      (hOscLpF1.integrable_mul hz_t).add (hOscLpF2.integrable_mul hz_y)
    calc |∫ p in E, ((f₁ p - f₁ p₀) * z_t p + (f₂ p - f₂ p₀) * z_y p)|
        ≤ ∫ p in E, |(f₁ p - f₁ p₀) * z_t p + (f₂ p - f₂ p₀) * z_y p| := abs_integral_le_integral_abs
      _ ≤ ∫ p in E, (Real.sqrt (1 + lam⁻¹) * H_f * R ^ α) * Real.sqrt ((z_t p) ^ 2 + a₀ * (z_y p) ^ 2) :=
          setIntegral_mono_on hIntF.abs ((hSqrtZLp.integrable one_le_two).const_mul _)
            (measurableSet_ellipticDisk p₀ a₀ R) hPt
      _ = (Real.sqrt (1 + lam⁻¹) * H_f * R ^ α) * ∫ p in E, Real.sqrt ((z_t p) ^ 2 + a₀ * (z_y p) ^ 2) :=
          integral_const_mul _ _
      _ ≤ (Real.sqrt (1 + lam⁻¹) * H_f * R ^ α) * (Real.sqrt (volume.real E) * Real.sqrt Z) :=
          mul_le_mul_of_nonneg_left hCS_Z (by positivity)
      _ = Real.sqrt (1 + lam⁻¹) * H_f * Real.sqrt (volume.real E) * R ^ α * Real.sqrt Z := by ring
  -- Combine `Z ≤ (A₁ + A₂) * √Z` ⇒ `Z ≤ 2 A₁² + 2 A₂²`!
  let A₁ := (H_a / lam) * R ^ α * Real.sqrt G
  let A₂ := Real.sqrt (1 + lam⁻¹) * H_f * Real.sqrt (volume.real E) * R ^ α
  have hZLe : Z ≤ (A₁ + A₂) * Real.sqrt Z := by
    have h1 : Z ≤ |∫ p in E, (a₀ - a p) * g_y p * z_y p| +
        |∫ p in E, ((f₁ p - f₁ p₀) * z_t p + (f₂ p - f₂ p₀) * z_y p)| := by
      rw [hZeqRHS]; exact add_le_add (le_abs_self _) (le_abs_self _)
    dsimp only [A₁, A₂]
    linarith only [h1, hT1, hT2]
  have hZSq : Z ≤ (A₁ + A₂) ^ 2 := by
    by_cases hZ0 : Z = 0
    · rw [hZ0]; exact sq_nonneg _
    · have hZPos : 0 < Z := lt_of_le_of_ne hZNN (Ne.symm hZ0)
      have hSqrtPos : 0 < Real.sqrt Z := Real.sqrt_pos.mpr hZPos
      have h1 : Real.sqrt Z ≤ A₁ + A₂ := by
        have h2 : Real.sqrt Z * Real.sqrt Z ≤ (A₁ + A₂) * Real.sqrt Z := by
          rwa [Real.mul_self_sqrt hZNN]
        exact le_of_mul_le_mul_right h2 hSqrtPos
      calc Z = (Real.sqrt Z) ^ 2 := (Real.sq_sqrt hZNN).symm
        _ ≤ (A₁ + A₂) ^ 2 := pow_le_pow_left₀ hSqrtPos.le h1 2
  have hPow2 : (R ^ α) ^ 2 = R ^ (2 * α) := by
    rw [← Real.rpow_natCast (R ^ α) 2, ← Real.rpow_mul hR.le]; congr 1; push_cast; ring
  have hA1Sq : A₁ ^ 2 = (H_a / lam) ^ 2 * R ^ (2 * α) * G := by
    dsimp only [A₁]; rw [mul_pow, mul_pow, Real.sq_sqrt hGNN, hPow2]
  have hA2Sq : A₂ ^ 2 = (1 + lam⁻¹) * H_f ^ 2 * volume.real E * R ^ (2 * α) := by
    dsimp only [A₂]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt measureReal_nonneg, hPow2]
  have h2Sum : (A₁ + A₂) ^ 2 ≤ 2 * A₁ ^ 2 + 2 * A₂ ^ 2 := by nlinarith only [sq_nonneg (A₁ - A₂)]
  have hFin := hZSq.trans h2Sum
  rw [hA1Sq, hA2Sq] at hFin
  linarith only [hFin]

set_option maxHeartbeats 600000 in
/-- **Classical `C¹` Upgrade from Continuous Weak Partials**:
if `w, gt, gy` are continuous on open `U ⊆ ℝ × ℝ` and satisfy the weak partial derivative
identities against all `ψ ∈ C^∞_c(U)`, then `w` is `C¹` on `U` (`ContDiffOn ℝ 1 w U`) with
`HasFDerivAt w (gt p • fst + gy p • snd) p` (so `fderiv ℝ w p (1, 0) = gt p` and
`fderiv ℝ w p (0, 1) = gy p`) at every `p ∈ U`. -/
theorem contDiffOn_one_of_weak_continuous_partials {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {w gt gy : ℝ × ℝ → ℝ}
    (hwCont : ContinuousOn w U) (hgtCont : ContinuousOn gt U) (hgyCont : ContinuousOn gy U)
    (hWeakDt : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∫ p : ℝ × ℝ, gt p * ψ p) = -(∫ p : ℝ × ℝ, w p * fderiv ℝ ψ p (1, 0)))
    (hWeakDy : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∫ p : ℝ × ℝ, gy p * ψ p) = -(∫ p : ℝ × ℝ, w p * fderiv ℝ ψ p (0, 1))) :
    ContDiffOn ℝ 1 w U ∧
    ∀ p ∈ U,
      HasFDerivAt w (gt p • ContinuousLinearMap.fst ℝ ℝ ℝ + gy p • ContinuousLinearMap.snd ℝ ℝ ℝ) p ∧
      fderiv ℝ w p (1, 0) = gt p ∧ fderiv ℝ w p (0, 1) = gy p := by
  have hHasFDeriv (p₀ : ℝ × ℝ) (hp₀ : p₀ ∈ U) :
      HasFDerivAt w (gt p₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + gy p₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ := by
    obtain ⟨r₀, hr₀Pos, hr₀Sub⟩ := Metric.isOpen_iff.mp hU p₀ hp₀
    let δ := r₀ / 4
    have hδPos : 0 < δ := by positivity
    have hClos3 : Metric.closedBall p₀ (3 * δ) ⊆ U :=
      (Metric.closedBall_subset_ball (by dsimp only [δ]; linarith only [hr₀Pos])).trans hr₀Sub
    -- Cut off `w, gt, gy` outside `ball p₀ (3 * δ)` so they are globally `L²` (and `LocallyIntegrable`)!
    let B3 := Metric.ball p₀ (3 * δ)
    let w₀ : ℝ × ℝ → ℝ := B3.indicator w
    let gt₀ : ℝ × ℝ → ℝ := B3.indicator gt
    let gy₀ : ℝ × ℝ → ℝ := B3.indicator gy
    have hMemLpOfCont {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f U) :
        MemLp (B3.indicator f) 2 volume := by
      haveI : IsFiniteMeasure (volume.restrict B3) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
      obtain ⟨M, hM⟩ := ((isCompact_closedBall p₀ (3 * δ)).image_of_continuousOn (hf.mono hClos3).norm).bddAbove
      rw [memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet]
      refine MemLp.of_bound ((hf.mono hClos3).aestronglyMeasurable measurableSet_closedBall |>.mono_measure
        (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)) (max M 0) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with q hq
      exact (hM ⟨q, Metric.ball_subset_closedBall hq, rfl⟩).trans (le_max_left M 0)
    have hw₀Lp : MemLp w₀ 2 volume := hMemLpOfCont hwCont
    have hgt₀Lp : MemLp gt₀ 2 volume := hMemLpOfCont hgtCont
    have hgy₀Lp : MemLp gy₀ 2 volume := hMemLpOfCont hgyCont
    -- For any `ContDiffBump (0 : ℝ × ℝ)` with `φ.rOut < δ`, mollify `w₀, gt₀, gy₀`:
    -- on `Metric.ball p₀ (2 * δ)`, `fderiv (ρ ⋆ w₀) q (1, 0) = (ρ ⋆ gt₀) q` and `(0, 1) = (ρ ⋆ gy₀) q`!
    have hMollDeriv (φ : ContDiffBump (0 : ℝ × ℝ)) (hφδ : φ.rOut < δ)
        (q : ℝ × ℝ) (hq : q ∈ Metric.ball p₀ (2 * δ)) :
        let ρ := φ.normed volume
        let w_φ := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w₀
        let gt_φ := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gt₀
        let gy_φ := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gy₀
        HasFDerivAt w_φ (gt_φ q • ContinuousLinearMap.fst ℝ ℝ ℝ + gy_φ q • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
      intro ρ w_φ gt_φ gy_φ
      have hρSmooth : ContDiff ℝ (⊤ : ℕ∞) ρ := φ.contDiff_normed
      have hρSupp : HasCompactSupport ρ := φ.hasCompactSupport_normed
      have hdW := hρSupp.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (hρSmooth.of_le (by simp)) (hw₀Lp.locallyIntegrable one_le_two) q
      let dW := (fderiv ℝ ρ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL (ℝ × ℝ), volume] w₀) q
      let ψ : ℝ × ℝ → ℝ := fun ζ => ρ (q - ζ)
      have hψSmooth : ContDiff ℝ (⊤ : ℕ∞) ψ := hρSmooth.comp (contDiff_const.sub contDiff_id)
      have hψClos : tsupport ψ ⊆ Metric.closedBall q φ.rOut := by
        refine closure_minimal (fun ζ hζ => ?_) Metric.isClosed_closedBall
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
        have hMem : q - ζ ∈ tsupport ρ := subset_tsupport ρ hζ
        rw [φ.tsupport_normed_eq (μ := volume), Metric.mem_closedBall, dist_zero_right] at hMem
        exact hMem
      have hψSubB3 : tsupport ψ ⊆ B3 := by
        refine hψClos.trans fun ζ hζ => ?_
        rw [Metric.mem_ball] at hq ⊢
        rw [Metric.mem_closedBall] at hζ
        calc dist ζ p₀ ≤ dist ζ q + dist q p₀ := dist_triangle ζ q p₀
          _ < φ.rOut + 2 * δ := add_lt_add_of_le_of_lt hζ hq
          _ < 3 * δ := by linarith only [hφδ]
      have hψSubU : tsupport ψ ⊆ U := hψSubB3.trans (Metric.ball_subset_closedBall.trans hClos3)
      have hψSupp : HasCompactSupport ψ :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall q φ.rOut) ((subset_tsupport ψ).trans hψClos)
      -- Evaluate `dW v = -(∫ ζ, w₀ ζ * fderiv ℝ ψ ζ v)`!
      have hDerivVal (v : ℝ × ℝ) : dW v = -(∫ ζ : ℝ × ℝ, w₀ ζ * fderiv ℝ ψ ζ v) := by
        have hSuppF : HasCompactSupport (fderiv ℝ ρ) := hρSupp.fderiv ℝ
        have hContF : Continuous (fderiv ℝ ρ) := hρSmooth.continuous_fderiv (by simp)
        obtain ⟨BF, hBF⟩ := (hSuppF.isCompact.image hContF.norm).bddAbove
        let B := max BF 0
        have hBNN : 0 ≤ B := le_max_right BF 0
        have hFBd (t : ℝ × ℝ) : ‖fderiv ℝ ρ t‖ ≤ B := by
          by_cases ht : t ∈ tsupport (fderiv ℝ ρ)
          · exact (hBF ⟨t, ht, rfl⟩).trans (le_max_left BF 0)
          · rw [image_eq_zero_of_notMem_tsupport ht, norm_zero]; exact hBNN
        have hShiftLp : MemLp (fun t : ℝ × ℝ => w₀ (q - t)) 2 volume :=
          hw₀Lp.comp_measurePreserving (Measure.measurePreserving_sub_left volume q)
        haveI : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : ℝ × ℝ) φ.rOut)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_closedBall_lt_top⟩
        have hDom : Integrable (fun t : ℝ × ℝ => B * (Metric.closedBall (0 : ℝ × ℝ) φ.rOut).indicator (fun s => ‖w₀ (q - s)‖) t) volume :=
          ((integrable_indicator_iff measurableSet_closedBall).mpr ((hShiftLp.restrict _).integrable one_le_two).norm).const_mul B
        have hIntConv : Integrable (fun t : ℝ × ℝ => ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (ℝ × ℝ)) (fderiv ℝ ρ t) (w₀ (q - t))) volume := by
          have hFunEq : (fun t : ℝ × ℝ => ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (ℝ × ℝ)) (fderiv ℝ ρ t) (w₀ (q - t))) =
              fun t : ℝ × ℝ => w₀ (q - t) • fderiv ℝ ρ t := by
            funext t
            exact ContinuousLinearMap.ext fun s => by
              simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply,
                ContinuousLinearMap.smul_apply, smul_eq_mul, mul_comm]
          rw [hFunEq]
          refine Integrable.mono' hDom (hShiftLp.aestronglyMeasurable.smul hContF.aestronglyMeasurable)
            (Eventually.of_forall fun t => ?_)
          rw [norm_smul, mul_comm]
          by_cases ht : t ∈ Metric.closedBall (0 : ℝ × ℝ) φ.rOut
          · rw [Set.indicator_of_mem ht]
            exact mul_le_mul_of_nonneg_right (hFBd t) (norm_nonneg _)
          · rw [Set.indicator_of_notMem ht, mul_zero]
            have hNot : t ∉ tsupport (fderiv ℝ ρ) := fun h => by
              have h1 : t ∈ tsupport ρ := tsupport_fderiv_subset ℝ h
              rw [φ.tsupport_normed_eq (μ := volume)] at h1; exact ht h1
            have h0 : fderiv ℝ ρ t = 0 := image_eq_zero_of_notMem_tsupport hNot
            simp only [h0, norm_zero, zero_mul, le_rfl]
        have hEval := (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hIntConv
        dsimp only [dW]; rw [convolution_def]
        change (ContinuousLinearMap.apply ℝ ℝ v) (∫ t : ℝ × ℝ, ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (ℝ × ℝ)) (fderiv ℝ ρ t) (w₀ (q - t))) = _
        rw [← hEval]
        simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.precompL_apply,
          ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        rw [← MeasureTheory.integral_sub_left_eq_self (fun t : ℝ × ℝ => fderiv ℝ ρ t v * w₀ (q - t)) volume q]
        simp only [sub_sub_cancel]
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
        have hChain : fderiv ℝ ψ ζ v = -(fderiv ℝ ρ (q - ζ) v) := by
          have h1 : HasFDerivAt (fun s : ℝ × ℝ => q - s) (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) ζ := by
            simpa only [Pi.sub_apply, id_eq, zero_sub] using! (hasFDerivAt_const q ζ).sub (hasFDerivAt_id (𝕜 := ℝ) ζ)
          have h2 := ((hρSmooth.differentiable (by simp) (q - ζ)).hasFDerivAt.comp ζ h1).fderiv
          change fderiv ℝ ψ ζ = (fderiv ℝ ρ (q - ζ)).comp (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) at h2
          rw [h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
            ContinuousLinearMap.id_apply, map_neg]
        dsimp only; rw [hChain]; ring
      have hDW1 : dW (1, 0) = gt_φ q := by
        rw [hDerivVal (1, 0)]
        have hEqW : (∫ ζ : ℝ × ℝ, w₀ ζ * fderiv ℝ ψ ζ (1, 0)) = ∫ ζ : ℝ × ℝ, w ζ * fderiv ℝ ψ ζ (1, 0) := by
          refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
          by_cases hζ : ζ ∈ B3
          · dsimp only [w₀]; rw [Set.indicator_of_mem hζ]
          · have h0 : fderiv ℝ ψ ζ = 0 := image_eq_zero_of_notMem_tsupport fun h => hζ (hψSubB3 (tsupport_fderiv_subset ℝ h))
            simp [h0]
        rw [hEqW, ← hWeakDt ψ hψSmooth hψSupp hψSubU]
        have hEqG : (∫ ζ : ℝ × ℝ, gt ζ * ψ ζ) = ∫ ζ : ℝ × ℝ, gt₀ ζ * ψ ζ := by
          refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
          by_cases hζ : ζ ∈ B3
          · dsimp only [gt₀]; rw [Set.indicator_of_mem hζ]
          · have h0 : ψ ζ = 0 := image_eq_zero_of_notMem_tsupport fun h => hζ (hψSubB3 h)
            simp [h0]
        rw [hEqG]
        unfold gt_φ MeasureTheory.convolution
        simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        rw [← MeasureTheory.integral_sub_left_eq_self (fun t : ℝ × ℝ => ρ t * gt₀ (q - t)) volume q]
        simp only [sub_sub_cancel]
        refine integral_congr_ae (Eventually.of_forall fun ζ => by dsimp only [ψ]; ring)
      have hDW2 : dW (0, 1) = gy_φ q := by
        rw [hDerivVal (0, 1)]
        have hEqW : (∫ ζ : ℝ × ℝ, w₀ ζ * fderiv ℝ ψ ζ (0, 1)) = ∫ ζ : ℝ × ℝ, w ζ * fderiv ℝ ψ ζ (0, 1) := by
          refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
          by_cases hζ : ζ ∈ B3
          · dsimp only [w₀]; rw [Set.indicator_of_mem hζ]
          · have h0 : fderiv ℝ ψ ζ = 0 := image_eq_zero_of_notMem_tsupport fun h => hζ (hψSubB3 (tsupport_fderiv_subset ℝ h))
            simp [h0]
        rw [hEqW, ← hWeakDy ψ hψSmooth hψSupp hψSubU]
        have hEqG : (∫ ζ : ℝ × ℝ, gy ζ * ψ ζ) = ∫ ζ : ℝ × ℝ, gy₀ ζ * ψ ζ := by
          refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
          by_cases hζ : ζ ∈ B3
          · dsimp only [gy₀]; rw [Set.indicator_of_mem hζ]
          · have h0 : ψ ζ = 0 := image_eq_zero_of_notMem_tsupport fun h => hζ (hψSubB3 h)
            simp [h0]
        rw [hEqG]
        unfold gy_φ MeasureTheory.convolution
        simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        rw [← MeasureTheory.integral_sub_left_eq_self (fun t : ℝ × ℝ => ρ t * gy₀ (q - t)) volume q]
        simp only [sub_sub_cancel]
        refine integral_congr_ae (Eventually.of_forall fun ζ => by dsimp only [ψ]; ring)
      have hLinEq : dW = gt_φ q • ContinuousLinearMap.fst ℝ ℝ ℝ + gy_φ q • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        apply ContinuousLinearMap.ext; intro v
        have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        conv_lhs => rw [hv]
        rw [map_add, map_smul, map_smul, hDW1, hDW2]
        simp [smul_eq_mul]; ring
      rwa [← hLinEq]
    -- Step 2: By 1D FTC on `w_φ` and uniform convergence of mollifications on `closedBall p₀ δ`,
    -- for EVERY `q = (x, y) ∈ Metric.ball p₀ δ`:
    -- `w (x, y) - w (p₀.1, y) = ∫ s in p₀.1..x, gt (s, y)` and `w (p₀.1, y) - w p₀ = ∫ s in p₀.2..y, gy (p₀.1, s)`!
    let φ : ℕ → ContDiffBump (0 : ℝ × ℝ) := fun k =>
      { rIn := δ / (2 * ((k + 2 : ℕ) : ℝ))
        rOut := δ / ((k + 2 : ℕ) : ℝ)
        rIn_pos := by positivity
        rIn_lt_rOut := by
          have hk : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
          rw [show δ / (2 * ((k + 2 : ℕ) : ℝ)) = (δ / ((k + 2 : ℕ) : ℝ)) / 2 by ring]
          exact half_lt_self (div_pos hδPos hk) }
    have hφLt (k : ℕ) : (φ k).rOut < δ := by
      dsimp only [φ]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ))]
      have : (1 : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < k + 2 by omega)
      nlinarith only [hδPos, this]
    have hφZero : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
      simpa only [mul_zero] using (tendsto_inv_atTop_zero.comp h1).const_mul δ |>.congr fun k => by
        dsimp only [φ, Function.comp_apply]; ring
    have hUnifMoll {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f U) :
        ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ q ∈ Metric.closedBall p₀ δ,
          |(((φ k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (B3.indicator f)) q - f q| ≤ ε := by
      intro ε hε
      have hUC := Metric.uniformContinuousOn_iff.mp ((isCompact_closedBall p₀ (3 * δ)).uniformContinuousOn_of_continuous (hf.mono hClos3))
      obtain ⟨η, hηPos, hη⟩ := hUC ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hφZero) (min δ η) (lt_min hδPos hηPos)
      refine ⟨N, fun k hk q hq => ?_⟩
      have hOut : (φ k).rOut < min δ η := by
        have h1 := hN k hk; rwa [Real.dist_eq, sub_zero, abs_of_pos (φ k).rOut_pos] at h1
      have hOutδ : (φ k).rOut < δ := hOut.trans_le (min_le_left _ _)
      have hOutη : (φ k).rOut < η := hOut.trans_le (min_le_right _ _)
      have hqB3 : q ∈ B3 := by
        rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hq; linarith only [hq, hδPos]
      have hDist := (φ k).dist_normed_convolution_le (g := B3.indicator f) (x₀ := q) (ε := ε)
        (hMemLpOfCont hf).aestronglyMeasurable fun y hy => by
          have hyB3 : y ∈ B3 := by
            rw [Metric.mem_ball] at hy ⊢; rw [Metric.mem_closedBall] at hq
            calc dist y p₀ ≤ dist y q + dist q p₀ := dist_triangle y q p₀
              _ < (φ k).rOut + δ := add_lt_add_of_lt_of_le hy hq
              _ < 3 * δ := by linarith only [hOutδ, hδPos]
          dsimp only [B3]; rw [Set.indicator_of_mem hyB3, Set.indicator_of_mem hqB3]
          exact (hη y (Metric.ball_subset_closedBall hyB3) q (Metric.ball_subset_closedBall hqB3)
            ((Metric.mem_ball.mp hy).trans hOutη)).le
      simpa only [Real.dist_eq, B3, Set.indicator_of_mem hqB3] using hDist
    have hIntX (q : ℝ × ℝ) (hq : q ∈ Metric.ball p₀ δ) :
        w (q.1, q.2) - w (p₀.1, q.2) = ∫ s in p₀.1..q.1, gt (s, q.2) := by
      have hSeg (s : ℝ) (hs : s ∈ uIcc p₀.1 q.1) : (s, q.2) ∈ Metric.closedBall p₀ δ := by
        rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hq
        have h1 : |s - p₀.1| ≤ |q.1 - p₀.1| := by
          rcases le_total p₀.1 q.1 with hle | hle
          · rw [Set.uIcc_of_le hle] at hs
            rw [abs_of_nonneg (by linarith only [hs.1]), abs_of_nonneg (by linarith only [hle])]; linarith only [hs.2]
          · rw [Set.uIcc_of_ge hle] at hs
            rw [abs_of_nonpos (by linarith only [hs.2]), abs_of_nonpos (by linarith only [hle])]; linarith only [hs.1]
        exact max_le (h1.trans ((le_max_left _ _).trans hq.le)) ((le_max_right _ _).trans hq.le)
      have hFTC (k : ℕ) :
          (((φ k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w₀) (q.1, q.2) -
          (((φ k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w₀) (p₀.1, q.2) =
          ∫ s in p₀.1..q.1, (((φ k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gt₀) (s, q.2) := by
        symm
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ => (((φ k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w₀) (s, q.2))
          (fun s hs => ?_) ?_
        · have hsBall : (s, q.2) ∈ Metric.ball p₀ (2 * δ) :=
            Metric.closedBall_subset_ball (by linarith only [hδPos]) (hSeg s hs)
          have hFD := hMollDeriv (φ k) (hφLt k) (s, q.2) hsBall
          have hProdX : HasDerivAt (fun t : ℝ => (t, q.2)) ((1 : ℝ), (0 : ℝ)) s := by
            exact (hasDerivAt_id s).prodMk (hasDerivAt_const s q.2)
          simpa [Function.comp_def] using! hFD.comp_hasDerivAt s hProdX
        · have hContG : Continuous (fun s : ℝ => (((φ k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gt₀) (s, q.2)) :=
            ((φ k).hasCompactSupport_normed.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
              (φ k).continuous_normed (hgt₀Lp.locallyIntegrable one_le_two)).comp (continuous_id.prodMk continuous_const)
          exact hContG.intervalIntegrable p₀.1 q.1
      have hLimL : Tendsto (fun k =>
          (((φ k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w₀) (q.1, q.2) -
          (((φ k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w₀) (p₀.1, q.2))
          atTop (𝓝 (w (q.1, q.2) - w (p₀.1, q.2))) := by
        have hPt (x : ℝ × ℝ) (hx : x ∈ Metric.closedBall p₀ δ) :
            Tendsto (fun k => (((φ k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w₀) x) atTop (𝓝 (w x)) := by
          rw [Metric.tendsto_atTop]; intro ε hε
          obtain ⟨N, hN⟩ := hUnifMoll hwCont (ε / 2) (half_pos hε)
          exact ⟨N, fun k hk => by rw [Real.dist_eq]; exact (hN k hk x hx).trans_lt (half_lt_self hε)⟩
        exact (hPt (q.1, q.2) (Metric.ball_subset_closedBall hq)).sub (hPt (p₀.1, q.2) (hSeg p₀.1 Set.left_mem_uIcc))
      have hLimR : Tendsto (fun k =>
          ∫ s in p₀.1..q.1, (((φ k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gt₀) (s, q.2))
          atTop (𝓝 (∫ s in p₀.1..q.1, gt (s, q.2))) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        let L := |q.1 - p₀.1| + 1
        have hLPos : 0 < L := by dsimp only [L]; linarith only [abs_nonneg (q.1 - p₀.1)]
        obtain ⟨N, hN⟩ := hUnifMoll hgtCont (ε / (2 * L)) (by positivity)
        refine ⟨N, fun k hk => ?_⟩
        have hI1 : IntervalIntegrable (fun s => (((φ k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gt₀) (s, q.2)) volume p₀.1 q.1 :=
          (((φ k).hasCompactSupport_normed.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
            (φ k).continuous_normed (hgt₀Lp.locallyIntegrable one_le_two)).comp (continuous_id.prodMk continuous_const)).intervalIntegrable p₀.1 q.1
        have hI2 : IntervalIntegrable (fun s => gt (s, q.2)) volume p₀.1 q.1 :=
          (hgtCont.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs =>
            (Metric.closedBall_subset_closedBall (by linarith only [hδPos]) (hSeg s hs)) |> hClos3).intervalIntegrable
        rw [Real.dist_eq, ← intervalIntegral.integral_sub hI1 hI2]
        have hBd : |∫ s in p₀.1..q.1, ((((φ k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gt₀) (s, q.2) - gt (s, q.2))| ≤
            (ε / (2 * L)) * |q.1 - p₀.1| := by
          simpa only [Real.norm_eq_abs, gt₀, gy₀] using! intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * L))
            fun s hs => by
              rw [Real.norm_eq_abs]; exact hN k hk (s, q.2) (hSeg s (Set.uIoc_subset_uIcc hs))
        have hLt : (ε / (2 * L)) * |q.1 - p₀.1| < ε := by
          have h1 : (ε / (2 * L)) * |q.1 - p₀.1| ≤ (ε / (2 * L)) * L :=
            mul_le_mul_of_nonneg_left (by dsimp only [L]; linarith) (by positivity)
          have h2 : (ε / (2 * L)) * L = ε / 2 := by field_simp [hLPos.ne']
          linarith only [h1, h2, hε]
        exact hBd.trans_lt hLt
      exact tendsto_nhds_unique hLimL (hLimR.congr fun k => (hFTC k).symm)
    have hIntY (q : ℝ × ℝ) (hq : q ∈ Metric.ball p₀ δ) :
        w (p₀.1, q.2) - w (p₀.1, p₀.2) = ∫ s in p₀.2..q.2, gy (p₀.1, s) := by
      have hSeg (s : ℝ) (hs : s ∈ uIcc p₀.2 q.2) : (p₀.1, s) ∈ Metric.closedBall p₀ δ := by
        rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hq
        have h1 : |s - p₀.2| ≤ |q.2 - p₀.2| := by
          rcases le_total p₀.2 q.2 with hle | hle
          · rw [Set.uIcc_of_le hle] at hs
            rw [abs_of_nonneg (by linarith only [hs.1]), abs_of_nonneg (by linarith only [hle])]; linarith only [hs.2]
          · rw [Set.uIcc_of_ge hle] at hs
            rw [abs_of_nonpos (by linarith only [hs.2]), abs_of_nonpos (by linarith only [hle])]; linarith only [hs.1]
        exact max_le hδPos.le (h1.trans ((le_max_right _ _).trans hq.le))
      have hFTC (k : ℕ) :
          (((φ k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w₀) (p₀.1, q.2) -
          (((φ k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w₀) (p₀.1, p₀.2) =
          ∫ s in p₀.2..q.2, (((φ k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gy₀) (p₀.1, s) := by
        symm
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ => (((φ k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w₀) (p₀.1, s))
          (fun s hs => ?_) ?_
        · have hsBall : (p₀.1, s) ∈ Metric.ball p₀ (2 * δ) :=
            Metric.closedBall_subset_ball (by linarith only [hδPos]) (hSeg s hs)
          have hFD := hMollDeriv (φ k) (hφLt k) (p₀.1, s) hsBall
          have hProdY : HasDerivAt (fun t : ℝ => (p₀.1, t)) ((0 : ℝ), (1 : ℝ)) s := by
            exact (hasDerivAt_const s p₀.1).prodMk (hasDerivAt_id s)
          simpa [Function.comp_def] using! hFD.comp_hasDerivAt s hProdY
        · have hContG : Continuous (fun s : ℝ => (((φ k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gy₀) (p₀.1, s)) :=
            ((φ k).hasCompactSupport_normed.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
              (φ k).continuous_normed (hgy₀Lp.locallyIntegrable one_le_two)).comp (continuous_const.prodMk continuous_id)
          exact hContG.intervalIntegrable p₀.2 q.2
      have hLimL : Tendsto (fun k =>
          (((φ k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w₀) (p₀.1, q.2) -
          (((φ k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w₀) (p₀.1, p₀.2))
          atTop (𝓝 (w (p₀.1, q.2) - w (p₀.1, p₀.2))) := by
        have hPt (x : ℝ × ℝ) (hx : x ∈ Metric.closedBall p₀ δ) :
            Tendsto (fun k => (((φ k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w₀) x) atTop (𝓝 (w x)) := by
          rw [Metric.tendsto_atTop]; intro ε hε
          obtain ⟨N, hN⟩ := hUnifMoll hwCont (ε / 2) (half_pos hε)
          exact ⟨N, fun k hk => by rw [Real.dist_eq]; exact (hN k hk x hx).trans_lt (half_lt_self hε)⟩
        exact (hPt (p₀.1, q.2) (hSeg q.2 Set.right_mem_uIcc)).sub (hPt (p₀.1, p₀.2) (Metric.mem_closedBall_self hδPos.le))
      have hLimR : Tendsto (fun k =>
          ∫ s in p₀.2..q.2, (((φ k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gy₀) (p₀.1, s))
          atTop (𝓝 (∫ s in p₀.2..q.2, gy (p₀.1, s))) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        let L := |q.2 - p₀.2| + 1
        have hLPos : 0 < L := by dsimp only [L]; linarith only [abs_nonneg (q.2 - p₀.2)]
        obtain ⟨N, hN⟩ := hUnifMoll hgyCont (ε / (2 * L)) (by positivity)
        refine ⟨N, fun k hk => ?_⟩
        have hI1 : IntervalIntegrable (fun s => (((φ k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gy₀) (p₀.1, s)) volume p₀.2 q.2 :=
          (((φ k).hasCompactSupport_normed.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
            (φ k).continuous_normed (hgy₀Lp.locallyIntegrable one_le_two)).comp (continuous_const.prodMk continuous_id)).intervalIntegrable p₀.2 q.2
        have hI2 : IntervalIntegrable (fun s => gy (p₀.1, s)) volume p₀.2 q.2 :=
          (hgyCont.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs =>
            (Metric.closedBall_subset_closedBall (by linarith only [hδPos]) (hSeg s hs)) |> hClos3).intervalIntegrable
        rw [Real.dist_eq, ← intervalIntegral.integral_sub hI1 hI2]
        have hBd : |∫ s in p₀.2..q.2, ((((φ k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gy₀) (p₀.1, s) - gy (p₀.1, s))| ≤
            (ε / (2 * L)) * |q.2 - p₀.2| := by
          simpa only [Real.norm_eq_abs, gt₀, gy₀] using! intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * L))
            fun s hs => by
              rw [Real.norm_eq_abs]; exact hN k hk (p₀.1, s) (hSeg s (Set.uIoc_subset_uIcc hs))
        have hLt : (ε / (2 * L)) * |q.2 - p₀.2| < ε := by
          have h1 : (ε / (2 * L)) * |q.2 - p₀.2| ≤ (ε / (2 * L)) * L :=
            mul_le_mul_of_nonneg_left (by dsimp only [L]; linarith) (by positivity)
          have h2 : (ε / (2 * L)) * L = ε / 2 := by field_simp [hLPos.ne']
          linarith only [h1, h2, hε]
        exact hBd.trans_lt hLt
      exact tendsto_nhds_unique hLimL (hLimR.congr fun k => (hFTC k).symm)
    -- Step 3: Deduce `HasFDerivAt w (gt p₀ • fst + gy p₀ • snd) p₀` directly from `hIntX` + `hIntY`!
    rw [HasFDerivAt, hasFDerivAtFilter_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hgtCA : ContinuousAt gt p₀ := hgtCont.continuousAt (hU.mem_nhds hp₀)
    have hgyCA : ContinuousAt gy p₀ := hgyCont.continuousAt (hU.mem_nhds hp₀)
    obtain ⟨η₁, hη₁Pos, hη₁⟩ := Metric.continuousAt_iff.mp hgtCA (c / 2) (half_pos hc)
    obtain ⟨η₂, hη₂Pos, hη₂⟩ := Metric.continuousAt_iff.mp hgyCA (c / 2) (half_pos hc)
    let η := min δ (min η₁ η₂)
    have hηPos : 0 < η := lt_min hδPos (lt_min hη₁Pos hη₂Pos)
    rw [Filter.prod_pure, Filter.eventually_map]
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds p₀ hηPos) fun q hq => ?_
    have hqδ : q ∈ Metric.ball p₀ δ := Metric.ball_subset_ball (min_le_left _ _) hq
    have hqη₁ : dist q p₀ < η₁ := (Metric.mem_ball.mp hq).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hqη₂ : dist q p₀ < η₂ := (Metric.mem_ball.mp hq).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hSplit : w q - w p₀ - (gt p₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + gy p₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) (q - p₀) =
        (∫ s in p₀.1..q.1, (gt (s, q.2) - gt p₀)) + (∫ s in p₀.2..q.2, (gy (p₀.1, s) - gy p₀)) := by
      have hIX := hIntX q hqδ
      have hIY := hIntY q hqδ
      have hCont1 : ContinuousOn (fun s => gt (s, q.2)) (uIcc p₀.1 q.1) := by
        refine hgtCont.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => ?_
        have hMem : (s, q.2) ∈ Metric.closedBall p₀ δ := by
          rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hqδ
          have h1 : |s - p₀.1| ≤ |q.1 - p₀.1| := by
            rcases le_total p₀.1 q.1 with hle | hle
            · rw [Set.uIcc_of_le hle] at hs
              rw [abs_of_nonneg (by linarith only [hs.1]), abs_of_nonneg (by linarith only [hle])]; linarith only [hs.2]
            · rw [Set.uIcc_of_ge hle] at hs
              rw [abs_of_nonpos (by linarith only [hs.2]), abs_of_nonpos (by linarith only [hle])]; linarith only [hs.1]
          exact max_le (h1.trans ((le_max_left _ _).trans hqδ.le)) ((le_max_right _ _).trans hqδ.le)
        exact hClos3 (Metric.closedBall_subset_closedBall (by linarith only [hδPos]) hMem)
      have hCont2 : ContinuousOn (fun s => gy (p₀.1, s)) (uIcc p₀.2 q.2) := by
        refine hgyCont.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => ?_
        have hMem : (p₀.1, s) ∈ Metric.closedBall p₀ δ := by
          rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hqδ
          have h1 : |s - p₀.2| ≤ |q.2 - p₀.2| := by
            rcases le_total p₀.2 q.2 with hle | hle
            · rw [Set.uIcc_of_le hle] at hs
              rw [abs_of_nonneg (by linarith only [hs.1]), abs_of_nonneg (by linarith only [hle])]; linarith only [hs.2]
            · rw [Set.uIcc_of_ge hle] at hs
              rw [abs_of_nonpos (by linarith only [hs.2]), abs_of_nonpos (by linarith only [hle])]; linarith only [hs.1]
          exact max_le hδPos.le (h1.trans ((le_max_right _ _).trans hqδ.le))
        exact hClos3 (Metric.closedBall_subset_closedBall (by linarith only [hδPos]) hMem)
      rw [intervalIntegral.integral_sub hCont1.intervalIntegrable intervalIntegrable_const,
        intervalIntegral.integral_sub hCont2.intervalIntegrable intervalIntegrable_const,
        intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul,
        ← hIX, ← hIY]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    rw [hSplit, Real.norm_eq_abs]
    have hB1 : |∫ s in p₀.1..q.1, (gt (s, q.2) - gt p₀)| ≤ (c / 2) * |q.1 - p₀.1| := by
      simpa only [Real.norm_eq_abs] using! intervalIntegral.norm_integral_le_of_norm_le_const (C := c / 2)
        fun s hs => by
          rw [Real.norm_eq_abs]
          have hhs := Set.uIoc_subset_uIcc hs
          have hD : dist (s, q.2) p₀ < η₁ := by
            rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hqη₁ ⊢
            have h1 : |s - p₀.1| ≤ |q.1 - p₀.1| := by
              rcases le_total p₀.1 q.1 with hle | hle
              · rw [Set.uIcc_of_le hle] at hhs
                rw [abs_of_nonneg (by linarith only [hhs.1]), abs_of_nonneg (by linarith only [hle])]; linarith only [hhs.2]
              · rw [Set.uIcc_of_ge hle] at hhs
                rw [abs_of_nonpos (by linarith only [hhs.2]), abs_of_nonpos (by linarith only [hle])]; linarith only [hhs.1]
            exact max_lt (h1.trans_lt ((le_max_left _ _).trans_lt hqη₁)) ((le_max_right _ _).trans_lt hqη₁)
          have h := hη₁ hD; rw [Real.dist_eq] at h; exact h.le
    have hB2 : |∫ s in p₀.2..q.2, (gy (p₀.1, s) - gy p₀)| ≤ (c / 2) * |q.2 - p₀.2| := by
      simpa only [Real.norm_eq_abs] using! intervalIntegral.norm_integral_le_of_norm_le_const (C := c / 2)
        fun s hs => by
          rw [Real.norm_eq_abs]
          have hhs := Set.uIoc_subset_uIcc hs
          have hD : dist (p₀.1, s) p₀ < η₂ := by
            rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hqη₂ ⊢
            rw [sub_self, abs_zero]
            have h1 : |s - p₀.2| ≤ |q.2 - p₀.2| := by
              rcases le_total p₀.2 q.2 with hle | hle
              · rw [Set.uIcc_of_le hle] at hhs
                rw [abs_of_nonneg (by linarith only [hhs.1]), abs_of_nonneg (by linarith only [hle])]; linarith only [hhs.2]
              · rw [Set.uIcc_of_ge hle] at hhs
                rw [abs_of_nonpos (by linarith only [hhs.2]), abs_of_nonpos (by linarith only [hle])]; linarith only [hhs.1]
            exact max_lt hη₂Pos (h1.trans_lt ((le_max_right _ _).trans_lt hqη₂))
          have h := hη₂ hD; rw [Real.dist_eq] at h; exact h.le
    have hN1 : |q.1 - p₀.1| ≤ ‖q - p₀‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_left _ _
    have hN2 : |q.2 - p₀.2| ≤ ‖q - p₀‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_right _ _
    have hTri := abs_add_le (∫ s in p₀.1..q.1, (gt (s, q.2) - gt p₀)) (∫ s in p₀.2..q.2, (gy (p₀.1, s) - gy p₀))
    nlinarith only [hTri, hB1, hB2, hN1, hN2, hc]
  -- Deduce `ContDiffOn ℝ 1 w U` from `hHasFDeriv` and continuity of `gt, gy` on `U`!
  have hCD1 : ContDiffOn ℝ 1 w U := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_fderivWithin hU.uniqueDiffOn]
    refine ⟨fun p hp => (hHasFDeriv p hp).differentiableAt.differentiableWithinAt, fun h => absurd h (by simp), ?_⟩
    rw [Nat.cast_zero, contDiffOn_zero]
    have hContL : ContinuousOn (fun p => gt p • ContinuousLinearMap.fst ℝ ℝ ℝ + gy p • ContinuousLinearMap.snd ℝ ℝ ℝ) U :=
      (hgtCont.smul continuousOn_const).add (hgyCont.smul continuousOn_const)
    refine hContL.congr fun p hp => ?_
    rw [fderivWithin_of_isOpen hU hp, (hHasFDeriv p hp).fderiv]
  refine ⟨hCD1, fun p hp => ⟨hHasFDeriv p hp, ?_, ?_⟩⟩
  · rw [(hHasFDeriv p hp).fderiv]; simp
  · rw [(hHasFDeriv p hp).fderiv]; simp

/-- Variance minimality: the mean `(volume.real S)⁻¹ * ∫_S f` minimizes `∫_S (f - c)²`
over all real constants `c`. -/
private lemma setIntegral_sub_avg_sq_le {S : Set (ℝ × ℝ)} (_hSMeas : MeasurableSet S)
    (hSFin : volume S < ⊤) (hSPos : 0 < volume.real S)
    {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict S)) (c : ℝ) :
    (∫ p in S, (f p - (volume.real S)⁻¹ * ∫ q in S, f q) ^ 2) ≤
      ∫ p in S, (f p - c) ^ 2 := by
  haveI : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hSFin⟩
  let m : ℝ := (volume.real S)⁻¹ * ∫ q in S, f q
  have hfInt : IntegrableOn f S := hf.integrable one_le_two
  have hmSub : MemLp (fun p => f p - m) 2 (volume.restrict S) := hf.sub (memLp_const m)
  have hI1 : IntegrableOn (fun p => (f p - m) ^ 2) S := hmSub.integrable_sq
  have hI2 : IntegrableOn (fun p => 2 * (m - c) * (f p - m)) S :=
    (hfInt.sub (integrableOn_const hSFin.ne)).const_mul (2 * (m - c))
  have hI3 : IntegrableOn (fun _ : ℝ × ℝ => (m - c) ^ 2) S := integrableOn_const hSFin.ne
  have hZero : (∫ p in S, (f p - m)) = 0 := by
    rw [integral_sub hfInt (integrableOn_const hSFin.ne), setIntegral_const, smul_eq_mul]
    dsimp only [m]
    rw [← mul_assoc, mul_inv_cancel₀ hSPos.ne', one_mul, sub_self]
  have hExp : (∫ p in S, (f p - c) ^ 2) =
      (∫ p in S, (f p - m) ^ 2) + volume.real S * (m - c) ^ 2 := by
    have hI12 : IntegrableOn (fun p => (f p - m) ^ 2 + 2 * (m - c) * (f p - m)) S := hI1.add hI2
    have hPt : (fun p => (f p - c) ^ 2) = fun p => ((f p - m) ^ 2 + 2 * (m - c) * (f p - m)) + (m - c) ^ 2 :=
      funext fun p => by ring
    rw [hPt, integral_add hI12 hI3, integral_add hI1 hI2,
      integral_const_mul, hZero, mul_zero, add_zero, setIntegral_const, smul_eq_mul]
  rw [hExp]
  exact le_add_of_nonneg_right (mul_nonneg hSPos.le (sq_nonneg _))

/-- Explicit quantitative `C^{1, α/2}` interior Schauder constant depending ONLY on the
structural parameters `(lam, Lam, α, H_a, H_f, R_pad, E_tot)` (independent of `Ω, U, a, f₁, f₂, w`). -/
def schauderConst (lam Lam α H_a H_f R_pad E_tot : ℝ) : ℝ :=
  let S_L : ℝ := max 1 (Real.sqrt Lam)
  let H_a' : ℝ := H_a * S_L ^ α
  let H_f' : ℝ := H_f * S_L ^ α
  let C_a : ℝ := 2 * (H_a' / lam) ^ 2
  let C_f : ℝ := 2 * (1 + lam⁻¹) * H_f' ^ 2 * (Real.sqrt Lam * Real.pi)
  let τ₁ : ℝ := (4 * 2 + 4 : ℝ) ^ (-(2 / (2 - (2 - α))))
  let σ₁ : ℝ := ((2 - α) + 2) / 2
  let C₁_1 : ℝ := τ₁ ^ (-(2 - α))
  let C₂_1 : ℝ := τ₁ ^ (-(2 - α)) / (τ₁ ^ (2 - α) - τ₁ ^ σ₁)
  let R₀ : ℝ := min (R_pad / (2 * S_L)) ((τ₁ ^ 2 / (C_a + 1)) ^ (1 / (2 * α)))
  let E_a : ℝ := max 1 Lam * E_tot
  let B₁ : ℝ := 2 * C_f * R₀ ^ (3 * α)
  let M₁ : ℝ := C₁_1 * R₀ ^ (-(2 - α)) * E_a + C₂_1 * B₁
  let τ₂ : ℝ := (4 * 4 + 4 : ℝ) ^ (-(2 / (4 - (2 + α))))
  let σ₂ : ℝ := ((2 + α) + 4) / 2
  let C₁_2 : ℝ := τ₂ ^ (-(2 + α))
  let C₂_2 : ℝ := τ₂ ^ (-(2 + α)) / (τ₂ ^ (2 + α) - τ₂ ^ σ₂)
  let B₂ : ℝ := 6 * (C_a * M₁ + C_f * R₀ ^ α)
  let M₂ : ℝ := C₁_2 * R₀ ^ (-(2 + α)) * E_a + C₂_2 * B₂
  let κ : ℝ := Real.sqrt (1 + lam⁻¹)
  let R₁ : ℝ := R₀ / κ
  let K : ℝ := max 1 lam⁻¹ * M₂ * κ ^ (2 + α)
  let q_r : ℝ := (2 : ℝ) ^ (-(α / 2))
  let C_sup : ℝ := (2 / (1 - q_r)) * Real.sqrt K * R₁ ^ (α / 2) + (2 * R₁)⁻¹ * Real.sqrt E_tot
  let C_hold_local : ℝ := ((6 * (2 : ℝ) ^ (α / 2)) / (1 - q_r)) * Real.sqrt K
  let C_hold_global : ℝ := max C_hold_local (2 * C_sup / (R₁ / 2) ^ (α / 2))
  max C_sup C_hold_global

set_option maxHeartbeats 600000 in
/-- **Interior `C^{1, α/2}` Schauder Regularity for 2D Divergence-Form Elliptic Equations**:
if `U ⊆ Ω ⊆ ℝ × ℝ` with `U` open and `∀ p ∈ U, Metric.closedBall p R_pad ⊆ Ω`,
`0 < lam ≤ a p ≤ Lam` on `Ω`, `0 < α < 2`, `a, f₁, f₂` are `C^{0, α}` on `Ω` with seminorms
`H_a, H_f ≥ 0`, `w` is continuous on `Ω`, `(w, g_t, g_y)` solves `div(diag(1, a) ∇w) = div(f₁, f₂)`
weakly on `Ω`, and `∀ p ∈ U, ∫_{B(p, R_pad)} (g_t² + g_y²) ≤ E_tot`, then:
1. `w` is classically `C¹` on `U` (`ContDiffOn ℝ 1 w U`);
2. `(g_t, g_y)` agrees a.e. on `U` with `(fderiv ℝ w · (1, 0), fderiv ℝ w · (0, 1))`;
3. For all `p, q ∈ U`, both partial derivatives satisfy the uniform `L^∞` and `C^{0, α/2}` bounds
   with explicit constant `C := schauderConst lam Lam α H_a H_f R_pad E_tot` depending ONLY on
   `(lam, Lam, α, H_a, H_f, R_pad, E_tot)`. -/
theorem schauder_interior_holder_of_weakDivElliptic
    {Ω U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {lam Lam α H_a H_f R_pad E_tot : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hαPos : 0 < α) (hαLt : α < 2)
    (hHa : 0 ≤ H_a) (hHf : 0 ≤ H_f) (hRpad : 0 < R_pad) (hE : 0 ≤ E_tot)
    (hPadSub : ∀ p ∈ U, Metric.closedBall p R_pad ⊆ Ω)
    {a f₁ f₂ w g_t g_y : ℝ × ℝ → ℝ}
    (haGe : ∀ p ∈ Ω, lam ≤ a p) (haLe : ∀ p ∈ Ω, a p ≤ Lam)
    (haHold : ∀ p ∈ Ω, ∀ q ∈ Ω, |a p - a q| ≤ H_a * dist p q ^ α)
    (hf₁Hold : ∀ p ∈ Ω, ∀ q ∈ Ω, |f₁ p - f₁ q| ≤ H_f * dist p q ^ α)
    (hf₂Hold : ∀ p ∈ Ω, ∀ q ∈ Ω, |f₂ p - f₂ q| ≤ H_f * dist p q ^ α)
    (hwCont : ContinuousOn w Ω)
    (hPDE : IsWeakDivEllipticRHS Ω a f₁ f₂ w g_t g_y)
    (hEnergy : ∀ p ∈ U, (∫ q in Metric.ball p R_pad, ((g_t q) ^ 2 + (g_y q) ^ 2)) ≤ E_tot) :
    let C := schauderConst lam Lam α H_a H_f R_pad E_tot
    0 ≤ C ∧
    ContDiffOn ℝ 1 w U ∧
    (g_t =ᵐ[volume.restrict U] fun p => fderiv ℝ w p (1, 0)) ∧
    (g_y =ᵐ[volume.restrict U] fun p => fderiv ℝ w p (0, 1)) ∧
    (∀ p ∈ U, |fderiv ℝ w p (1, 0)| ≤ C ∧ |fderiv ℝ w p (0, 1)| ≤ C) ∧
    (∀ p ∈ U, ∀ q ∈ U,
      |fderiv ℝ w p (1, 0) - fderiv ℝ w q (1, 0)| ≤ C * dist p q ^ (α / 2) ∧
      |fderiv ℝ w p (0, 1) - fderiv ℝ w q (0, 1)| ≤ C * dist p q ^ (α / 2)) := by
  -- Unpack structural constants matching `schauderConst`:
  let S_L : ℝ := max 1 (Real.sqrt Lam)
  let H_a' : ℝ := H_a * S_L ^ α
  let H_f' : ℝ := H_f * S_L ^ α
  let C_a : ℝ := 2 * (H_a' / lam) ^ 2
  let C_f : ℝ := 2 * (1 + lam⁻¹) * H_f' ^ 2 * (Real.sqrt Lam * Real.pi)
  let τ₁ : ℝ := (4 * 2 + 4 : ℝ) ^ (-(2 / (2 - (2 - α))))
  let σ₁ : ℝ := ((2 - α) + 2) / 2
  let C₁_1 : ℝ := τ₁ ^ (-(2 - α))
  let C₂_1 : ℝ := τ₁ ^ (-(2 - α)) / (τ₁ ^ (2 - α) - τ₁ ^ σ₁)
  let R₀ : ℝ := min (R_pad / (2 * S_L)) ((τ₁ ^ 2 / (C_a + 1)) ^ (1 / (2 * α)))
  let E_a : ℝ := max 1 Lam * E_tot
  let B₁ : ℝ := 2 * C_f * R₀ ^ (3 * α)
  let M₁ : ℝ := C₁_1 * R₀ ^ (-(2 - α)) * E_a + C₂_1 * B₁
  let τ₂ : ℝ := (4 * 4 + 4 : ℝ) ^ (-(2 / (4 - (2 + α))))
  let σ₂ : ℝ := ((2 + α) + 4) / 2
  let C₁_2 : ℝ := τ₂ ^ (-(2 + α))
  let C₂_2 : ℝ := τ₂ ^ (-(2 + α)) / (τ₂ ^ (2 + α) - τ₂ ^ σ₂)
  let B₂ : ℝ := 6 * (C_a * M₁ + C_f * R₀ ^ α)
  let M₂ : ℝ := C₁_2 * R₀ ^ (-(2 + α)) * E_a + C₂_2 * B₂
  let κ : ℝ := Real.sqrt (1 + lam⁻¹)
  let R₁ : ℝ := R₀ / κ
  let K : ℝ := max 1 lam⁻¹ * M₂ * κ ^ (2 + α)
  let q_r : ℝ := (2 : ℝ) ^ (-(α / 2))
  let C_sup : ℝ := (2 / (1 - q_r)) * Real.sqrt K * R₁ ^ (α / 2) + (2 * R₁)⁻¹ * Real.sqrt E_tot
  let C_hold_local : ℝ := ((6 * (2 : ℝ) ^ (α / 2)) / (1 - q_r)) * Real.sqrt K
  let C_hold_global : ℝ := max C_hold_local (2 * C_sup / (R₁ / 2) ^ (α / 2))
  have hLamPos : 0 < Lam := hlam.trans_le hLam
  have hSLGe1 : 1 ≤ S_L := le_max_left 1 _
  have hSLPos : 0 < S_L := zero_lt_one.trans_le hSLGe1
  have hHa'NN : 0 ≤ H_a' := by dsimp only [H_a']; positivity
  have hHf'NN : 0 ≤ H_f' := by dsimp only [H_f']; positivity
  have hCaNN : 0 ≤ C_a := by dsimp only [C_a]; positivity
  have hCfNN : 0 ≤ C_f := by dsimp only [C_f]; positivity
  have hτ₁Pos : 0 < τ₁ := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4 * 2 + 4) _
  have hτ₁Lt1 : τ₁ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 4 * 2 + 4)
      (neg_lt_zero.mpr (div_pos two_pos (by linarith only [hαPos])))
  have hτ₂Pos : 0 < τ₂ := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4 * 4 + 4) _
  have hτ₂Lt1 : τ₂ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 4 * 4 + 4)
      (neg_lt_zero.mpr (div_pos two_pos (by linarith only [hαLt])))
  have hC₁_1Pos : 0 < C₁_1 := Real.rpow_pos_of_pos hτ₁Pos _
  have hDen₁Pos : 0 < τ₁ ^ (2 - α) - τ₁ ^ σ₁ :=
    sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_gt hτ₁Pos hτ₁Lt1 (by dsimp only [σ₁]; linarith only [hαPos]))
  have hC₂_1Pos : 0 < C₂_1 := div_pos hC₁_1Pos hDen₁Pos
  have hC₁_2Pos : 0 < C₁_2 := Real.rpow_pos_of_pos hτ₂Pos _
  have hDen₂Pos : 0 < τ₂ ^ (2 + α) - τ₂ ^ σ₂ :=
    sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_gt hτ₂Pos hτ₂Lt1 (by dsimp only [σ₂]; linarith only [hαLt]))
  have hC₂_2Pos : 0 < C₂_2 := div_pos hC₁_2Pos hDen₂Pos
  have hR₀Pos : 0 < R₀ := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  have hR₀LePad : R₀ ≤ R_pad / (2 * S_L) := min_le_left _ _
  have hEaNN : 0 ≤ E_a := by dsimp only [E_a]; positivity
  have hB₁NN : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  have hM₁NN : 0 ≤ M₁ := by
    dsimp only [M₁]
    exact add_nonneg (mul_nonneg (mul_nonneg hC₁_1Pos.le (Real.rpow_nonneg hR₀Pos.le _)) hEaNN)
      (mul_nonneg hC₂_1Pos.le hB₁NN)
  have hB₂NN : 0 ≤ B₂ := by
    dsimp only [B₂]
    exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hCaNN hM₁NN) (mul_nonneg hCfNN (Real.rpow_nonneg hR₀Pos.le _)))
  have hM₂NN : 0 ≤ M₂ := by
    dsimp only [M₂]
    exact add_nonneg (mul_nonneg (mul_nonneg hC₁_2Pos.le (Real.rpow_nonneg hR₀Pos.le _)) hEaNN)
      (mul_nonneg hC₂_2Pos.le hB₂NN)
  have hκGe1 : 1 ≤ κ := by
    dsimp only [κ]
    exact Real.one_le_sqrt.mpr (by linarith only [inv_pos.mpr hlam])
  have hκPos : 0 < κ := zero_lt_one.trans_le hκGe1
  have hR₁Pos : 0 < R₁ := div_pos hR₀Pos hκPos
  have hR₁LeR₀ : R₁ ≤ R₀ := div_le_self hR₀Pos.le hκGe1
  have hR₀LtPad : R₀ < R_pad := by
    have h1 : R_pad / (2 * S_L) ≤ R_pad / 2 :=
      div_le_div_of_nonneg_left hRpad.le two_pos (by linarith only [hSLGe1])
    linarith only [hR₀LePad, h1, hRpad]
  have hR₁LtPad : R₁ < R_pad := hR₁LeR₀.trans_lt hR₀LtPad
  have hKNN : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left 1 _)) hM₂NN) (Real.rpow_nonneg hκPos.le _)
  have hqrLt1 : q_r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith only [hαPos])
  have h1mqPos : 0 < 1 - q_r := sub_pos.mpr hqrLt1
  have hCsupNN : 0 ≤ C_sup := by dsimp only [C_sup]; positivity
  have hCholdNN : 0 ≤ C_hold_global :=
    le_trans (by dsimp only [C_hold_local]; positivity) (le_max_left _ _)
  have hUsubΩ : U ⊆ Ω := fun p hp => hPadSub p hp (Metric.mem_closedBall_self hRpad.le)
  -- Helper: Hölder continuity on `Ω` implies `ContinuousOn · Ω`!
  have hContOfHold {h : ℝ × ℝ → ℝ} {H : ℝ} (hH : 0 ≤ H)
      (hh : ∀ p ∈ Ω, ∀ q ∈ Ω, |h p - h q| ≤ H * dist p q ^ α) : ContinuousOn h Ω := by
    intro p hp
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let δ : ℝ := (ε / (H + 1)) ^ (1 / α)
    have hδPos : 0 < δ := Real.rpow_pos_of_pos (div_pos hε (by linarith only [hH])) _
    refine ⟨δ, hδPos, fun q hq hDist => ?_⟩
    rw [Real.dist_eq]
    have h1 := hh q hq p hp
    have hPow : dist q p ^ α ≤ δ ^ α :=
      Real.rpow_le_rpow dist_nonneg hDist.le hαPos.le
    have hδPow : δ ^ α = ε / (H + 1) := by
      dsimp only [δ]
      rw [← Real.rpow_mul (div_pos hε (by linarith only [hH])).le, one_div_mul_cancel hαPos.ne', Real.rpow_one]
    have h2 : H * dist q p ^ α ≤ H * (ε / (H + 1)) := by
      rw [← hδPow]; exact mul_le_mul_of_nonneg_left hPow hH
    have h3 : H * (ε / (H + 1)) < ε := by
      have hH1 : 0 < H + 1 := by linarith only [hH]
      rw [mul_div_assoc', div_lt_iff₀ hH1]; nlinarith only [hε]
    exact (h1.trans h2).trans_lt h3
  have haCont : ContinuousOn a Ω := hContOfHold hHa haHold
  have hf₁Cont : ContinuousOn f₁ Ω := hContOfHold hHf hf₁Hold
  have hf₂Cont : ContinuousOn f₂ Ω := hContOfHold hHf hf₂Hold
  -- Key smallness condition for Pass 1: `C_a * R₀ ^ (2 * α) ≤ τ₁ ^ 2`!
  have hSmallCa : C_a * R₀ ^ (2 * α) ≤ τ₁ ^ 2 := by
    have hR₀Le2 : R₀ ≤ (τ₁ ^ 2 / (C_a + 1)) ^ (1 / (2 * α)) := min_le_right _ _
    have hPow : R₀ ^ (2 * α) ≤ τ₁ ^ 2 / (C_a + 1) := by
      calc R₀ ^ (2 * α)
          ≤ ((τ₁ ^ 2 / (C_a + 1)) ^ (1 / (2 * α))) ^ (2 * α) :=
            Real.rpow_le_rpow hR₀Pos.le hR₀Le2 (by positivity)
        _ = τ₁ ^ 2 / (C_a + 1) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one]
    have hMul := mul_le_mul_of_nonneg_left hPow hCaNN
    have hRatio : C_a * (τ₁ ^ 2 / (C_a + 1)) ≤ τ₁ ^ 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith only [hCaNN])]
      nlinarith only [sq_nonneg τ₁]
    exact hMul.trans hRatio
  -- Main per-point Campanato bound on square balls `Metric.ball p₀ s` (`0 < s ≤ R₁`)!
  have hCampSq (p₀ : ℝ × ℝ) (hp₀ : p₀ ∈ U) :
      (∀ s : ℝ, 0 < s → s ≤ R₁ →
        (∫ q in Metric.ball p₀ s, (g_t q - sqBallAvg g_t p₀ s) ^ 2) ≤ K * s ^ (2 + α) ∧
        (∫ q in Metric.ball p₀ s, (g_y q - sqBallAvg g_y p₀ s) ^ 2) ≤ K * s ^ (2 + α)) := by
    let a₀ : ℝ := a p₀
    have hp₀Ω : p₀ ∈ Ω := hUsubΩ hp₀
    have ha₀Ge : lam ≤ a₀ := haGe p₀ hp₀Ω
    have ha₀Le : a₀ ≤ Lam := haLe p₀ hp₀Ω
    have ha₀Pos : 0 < a₀ := hlam.trans_le ha₀Ge
    -- Geometry of elliptic disks `E(r) := ellipticDisk p₀ a₀ r` for `0 < r ≤ R₀`:
    have hEDist {r : ℝ} (hr : 0 < r) {p : ℝ × ℝ} (hp : p ∈ ellipticDisk p₀ a₀ r) :
        dist p p₀ < S_L * r := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [ellipticDisk, Set.mem_setOf_eq] at hp
      have h1 : (p.1 - p₀.1) ^ 2 < r ^ 2 := by
        nlinarith only [hp, inv_nonneg.mpr ha₀Pos.le, sq_nonneg (p.2 - p₀.2)]
      have h2 : (p.2 - p₀.2) ^ 2 < (Real.sqrt a₀ * r) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ha₀Pos.le]
        have h3 : a₀⁻¹ * (p.2 - p₀.2) ^ 2 < r ^ 2 := by nlinarith only [hp, sq_nonneg (p.1 - p₀.1)]
        have := mul_lt_mul_of_pos_left h3 ha₀Pos
        rwa [← mul_assoc, mul_inv_cancel₀ ha₀Pos.ne', one_mul] at this
      have ha1 : |p.1 - p₀.1| < r := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
      have ha2 : |p.2 - p₀.2| < Real.sqrt a₀ * r := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_pos (Real.sqrt_pos.mpr ha₀Pos) hr).le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) h2
      have hS1 : r ≤ S_L * r := le_mul_of_one_le_left hr.le hSLGe1
      have hS2 : Real.sqrt a₀ * r ≤ S_L * r :=
        mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt ha₀Le).trans (le_max_right 1 _)) hr.le
      exact max_lt (ha1.trans_le hS1) (ha2.trans_le hS2)
    have hEClosSubBall {r : ℝ} (hr : 0 < r) (hrLe : r ≤ R₀) :
        closure (ellipticDisk p₀ a₀ r) ⊆ Metric.ball p₀ R_pad := by
      have hSubC : ellipticDisk p₀ a₀ r ⊆ Metric.closedBall p₀ (R_pad / 2) := fun p hp => by
        rw [Metric.mem_closedBall]
        have h1 := (hEDist hr hp).le
        have h2 : S_L * r ≤ S_L * (R_pad / (2 * S_L)) := mul_le_mul_of_nonneg_left (hrLe.trans hR₀LePad) hSLPos.le
        have h3 : S_L * (R_pad / (2 * S_L)) = R_pad / 2 := by field_simp [hSLPos.ne']
        linarith only [h1, h2, h3]
      exact (closure_minimal hSubC Metric.isClosed_closedBall).trans
        (Metric.closedBall_subset_ball (by linarith only [hRpad]))
    have hEClosSubΩ {r : ℝ} (hr : 0 < r) (hrLe : r ≤ R₀) :
        closure (ellipticDisk p₀ a₀ r) ⊆ Ω :=
      (hEClosSubBall hr hrLe).trans (Metric.ball_subset_closedBall.trans (hPadSub p₀ hp₀))
    have hESub {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
        ellipticDisk p₀ a₀ r₁ ⊆ ellipticDisk p₀ a₀ r₂ := fun p hp => by
      simp only [ellipticDisk, Set.mem_setOf_eq] at hp ⊢
      have hSq : r₁ ^ 2 ≤ r₂ ^ 2 := pow_le_pow_left₀ hr₁.le hle 2
      linarith only [hp, hSq]
    have hEVolFin {r : ℝ} (hr : 0 < r) (hrLe : r ≤ R₀) : volume (ellipticDisk p₀ a₀ r) < ⊤ :=
      (measure_mono (subset_closure.trans (hEClosSubBall hr hrLe))).trans_lt MeasureTheory.measure_ball_lt_top
    have hgtMem {r : ℝ} (hr : 0 < r) (hrLe : r ≤ R₀) :
        MemLp g_t 2 (volume.restrict (ellipticDisk p₀ a₀ r)) :=
      (hPDE.gt_memLp (Metric.closedBall p₀ R_pad) (isCompact_closedBall p₀ R_pad) (hPadSub p₀ hp₀)).mono_measure
        (Measure.restrict_mono (subset_closure.trans ((hEClosSubBall hr hrLe).trans Metric.ball_subset_closedBall)) le_rfl)
    have hgyMem {r : ℝ} (hr : 0 < r) (hrLe : r ≤ R₀) :
        MemLp g_y 2 (volume.restrict (ellipticDisk p₀ a₀ r)) :=
      (hPDE.gy_memLp (Metric.closedBall p₀ R_pad) (isCompact_closedBall p₀ R_pad) (hPadSub p₀ hp₀)).mono_measure
        (Measure.restrict_mono (subset_closure.trans ((hEClosSubBall hr hrLe).trans Metric.ball_subset_closedBall)) le_rfl)
    -- Define energy `G(r)` and excess `Φ(r)` on `E(r)`:
    let G : ℝ → ℝ := fun r => ∫ p in ellipticDisk p₀ a₀ r, ((g_t p) ^ 2 + a₀ * (g_y p) ^ 2)
    let gtAvg : ℝ → ℝ := fun r => (volume.real (ellipticDisk p₀ a₀ r))⁻¹ * ∫ p in ellipticDisk p₀ a₀ r, g_t p
    let gyAvg : ℝ → ℝ := fun r => (volume.real (ellipticDisk p₀ a₀ r))⁻¹ * ∫ p in ellipticDisk p₀ a₀ r, g_y p
    let Φ : ℝ → ℝ := fun r =>
      ∫ p in ellipticDisk p₀ a₀ r, ((g_t p - gtAvg r) ^ 2 + a₀ * (g_y p - gyAvg r) ^ 2)
    have hGNN (r : ℝ) (_hr : 0 < r) (_hrLe : r ≤ R₀) : 0 ≤ G r :=
      setIntegral_nonneg (measurableSet_ellipticDisk p₀ a₀ r) fun _ _ => by positivity
    have hΦNN (r : ℝ) (_hr : 0 < r) (_hrLe : r ≤ R₀) : 0 ≤ Φ r :=
      setIntegral_nonneg (measurableSet_ellipticDisk p₀ a₀ r) fun _ _ => by positivity
    have hGMono (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) (hr₂ : r₂ ≤ R₀) : G r₁ ≤ G r₂ :=
      setIntegral_mono_set
        ((hgtMem (hr₁.trans_le hle) hr₂).integrable_sq.add ((hgyMem (hr₁.trans_le hle) hr₂).integrable_sq.const_mul a₀))
        (Eventually.of_forall fun _ => by positivity)
        (Eventually.of_forall fun _ h => hESub hr₁ hle h)
    have hΦLeAny {r : ℝ} (hr : 0 < r) (hrLe : r ≤ R₀) (c₁ c₂ : ℝ) :
        Φ r ≤ ∫ p in ellipticDisk p₀ a₀ r, ((g_t p - c₁) ^ 2 + a₀ * (g_y p - c₂) ^ 2) := by
      haveI : IsFiniteMeasure (volume.restrict (ellipticDisk p₀ a₀ r)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hEVolFin hr hrLe⟩
      have hVolPos : 0 < volume.real (ellipticDisk p₀ a₀ r) := by
        rw [volume_real_ellipticDisk p₀ ha₀Pos hr]; positivity
      have h1 := setIntegral_sub_avg_sq_le (measurableSet_ellipticDisk p₀ a₀ r) (hEVolFin hr hrLe) hVolPos
        (hgtMem hr hrLe) c₁
      have h2 := setIntegral_sub_avg_sq_le (measurableSet_ellipticDisk p₀ a₀ r) (hEVolFin hr hrLe) hVolPos
        (hgyMem hr hrLe) c₂
      have hI1L : IntegrableOn (fun p => (g_t p - gtAvg r) ^ 2) (ellipticDisk p₀ a₀ r) :=
        ((hgtMem hr hrLe).sub (memLp_const _)).integrable_sq
      have hI2L : IntegrableOn (fun p => a₀ * (g_y p - gyAvg r) ^ 2) (ellipticDisk p₀ a₀ r) :=
        ((hgyMem hr hrLe).sub (memLp_const _)).integrable_sq.const_mul a₀
      have hI1R : IntegrableOn (fun p => (g_t p - c₁) ^ 2) (ellipticDisk p₀ a₀ r) :=
        ((hgtMem hr hrLe).sub (memLp_const _)).integrable_sq
      have hI2R : IntegrableOn (fun p => a₀ * (g_y p - c₂) ^ 2) (ellipticDisk p₀ a₀ r) :=
        ((hgyMem hr hrLe).sub (memLp_const _)).integrable_sq.const_mul a₀
      dsimp only [Φ]
      rw [integral_add hI1L hI2L, integral_add hI1R hI2R, integral_const_mul, integral_const_mul]
      exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 ha₀Pos.le)
    have hΦMono (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) (hr₂ : r₂ ≤ R₀) : Φ r₁ ≤ Φ r₂ := by
      haveI : IsFiniteMeasure (volume.restrict (ellipticDisk p₀ a₀ r₂)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hEVolFin (hr₁.trans_le hle) hr₂⟩
      refine (hΦLeAny hr₁ (hle.trans hr₂) (gtAvg r₂) (gyAvg r₂)).trans ?_
      have hIntΦ2 : IntegrableOn (fun p => (g_t p - gtAvg r₂) ^ 2 + a₀ * (g_y p - gyAvg r₂) ^ 2)
          (ellipticDisk p₀ a₀ r₂) :=
        (((hgtMem (hr₁.trans_le hle) hr₂).sub (memLp_const _)).integrable_sq).add
          ((((hgyMem (hr₁.trans_le hle) hr₂).sub (memLp_const _)).integrable_sq).const_mul a₀)
      exact setIntegral_mono_set hIntΦ2 (Eventually.of_forall fun _ => by positivity)
        (Eventually.of_forall fun _ h => hESub hr₁ hle h)
    have hGR₀Le : G R₀ ≤ E_a := by
      have hgtBall : MemLp g_t 2 (volume.restrict (Metric.ball p₀ R_pad)) :=
        (hPDE.gt_memLp (Metric.closedBall p₀ R_pad) (isCompact_closedBall p₀ R_pad) (hPadSub p₀ hp₀)).mono_measure
          (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
      have hgyBall : MemLp g_y 2 (volume.restrict (Metric.ball p₀ R_pad)) :=
        (hPDE.gy_memLp (Metric.closedBall p₀ R_pad) (isCompact_closedBall p₀ R_pad) (hPadSub p₀ hp₀)).mono_measure
          (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
      have hSub : ellipticDisk p₀ a₀ R₀ ⊆ Metric.ball p₀ R_pad :=
        subset_closure.trans (hEClosSubBall hR₀Pos le_rfl)
      have h1 : G R₀ ≤ ∫ q in ellipticDisk p₀ a₀ R₀, (max 1 Lam * ((g_t q) ^ 2 + (g_y q) ^ 2)) := by
        refine setIntegral_mono_on
          ((hgtMem hR₀Pos le_rfl).integrable_sq.add ((hgyMem hR₀Pos le_rfl).integrable_sq.const_mul a₀))
          (((hgtMem hR₀Pos le_rfl).integrable_sq.add (hgyMem hR₀Pos le_rfl).integrable_sq).const_mul _)
          (measurableSet_ellipticDisk p₀ a₀ R₀) fun q _ => ?_
        have hM1 : 1 ≤ max 1 Lam := le_max_left 1 Lam
        have hM2 : a₀ ≤ max 1 Lam := ha₀Le.trans (le_max_right 1 Lam)
        nlinarith only [hM1, hM2, sq_nonneg (g_t q), sq_nonneg (g_y q)]
      have h2 : (∫ q in ellipticDisk p₀ a₀ R₀, ((g_t q) ^ 2 + (g_y q) ^ 2)) ≤
          ∫ q in Metric.ball p₀ R_pad, ((g_t q) ^ 2 + (g_y q) ^ 2) :=
        setIntegral_mono_set (hgtBall.integrable_sq.add hgyBall.integrable_sq)
          (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun _ h => hSub h)
      rw [integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (hEnergy p₀ hp₀)) (le_trans zero_le_one (le_max_left 1 _)))
    have hΦR₀Le : Φ R₀ ≤ E_a := by
      have h0 : Φ R₀ ≤ G R₀ := by simpa only [sub_zero] using hΦLeAny hR₀Pos le_rfl 0 0
      exact h0.trans hGR₀Le
    -- Core two-inequality freezing step for ANY `0 < ρ ≤ R ≤ R₀`:
    have hFreezeStep {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) (hRR₀ : R ≤ R₀) :
        G ρ ≤ 2 * (ρ / R) ^ 2 * G R + 2 * (C_a * R ^ (2 * α) * G R + C_f * R ^ (2 + 2 * α)) ∧
        Φ ρ ≤ 4 * (ρ / R) ^ 4 * Φ R + 6 * (C_a * R ^ (2 * α) * G R + C_f * R ^ (2 + 2 * α)) := by
      have hR : 0 < R := hρ.trans_le hρR
      have hCurlR : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ ellipticDisk p₀ a₀ R →
          (∫ p : ℝ × ℝ, (g_t p * fderiv ℝ ψ p (0, 1) - g_y p * fderiv ℝ ψ p (1, 0))) = 0 :=
        fun ψ hψ hS hSub => weak_curl_eq_zero_of_weak_partials hPDE hψ hS (hSub.trans (subset_closure.trans (hEClosSubΩ hR hRR₀)))
      obtain ⟨v_t, v_y, z_t, z_y, hvt, hvy, hzt, hzy, hSp1, hSp2, hOrth, hApprox, hDec⟩ :=
        exists_ellipticHarmonic_split ha₀Pos hR (hgtMem hR hRR₀) (hgyMem hR hRR₀) hCurlR
      let E_R := ellipticDisk p₀ a₀ R
      let E_ρ := ellipticDisk p₀ a₀ ρ
      have hSubρR : E_ρ ⊆ E_R := hESub hρ hρR
      have hSp1ρ : g_t =ᵐ[volume.restrict E_ρ] fun p => v_t p + z_t p :=
        ae_restrict_of_ae_restrict_of_subset hSubρR hSp1
      have hSp2ρ : g_y =ᵐ[volume.restrict E_ρ] fun p => v_y p + z_y p :=
        ae_restrict_of_ae_restrict_of_subset hSubρR hSp2
      -- Bound `Z := ∫_{E_R} (z_t² + a₀ z_y²)` via `elliptic_freezing_z_energy_bound`:
      let Z : ℝ := ∫ p in E_R, ((z_t p) ^ 2 + a₀ * (z_y p) ^ 2)
      have hZNN : 0 ≤ Z := setIntegral_nonneg (measurableSet_ellipticDisk p₀ a₀ R) fun _ _ => by positivity
      have hZLe : Z ≤ C_a * R ^ (2 * α) * G R + C_f * R ^ (2 + 2 * α) := by
        have hSubΩ : E_R ⊆ Ω := subset_closure.trans (hEClosSubΩ hR hRR₀)
        have haOsc : ∀ p ∈ E_R, |a p - a p₀| ≤ H_a' * R ^ α := fun p hp => by
          have h1 := haHold p (hSubΩ hp) p₀ hp₀Ω
          have h2 : dist p p₀ ^ α ≤ (S_L * R) ^ α := Real.rpow_le_rpow dist_nonneg (hEDist hR hp).le hαPos.le
          rw [Real.mul_rpow hSLPos.le hR.le] at h2
          exact h1.trans (by dsimp only [H_a']; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hHa)
        have hf₁Osc : ∀ p ∈ E_R, |f₁ p - f₁ p₀| ≤ H_f' * R ^ α := fun p hp => by
          have h1 := hf₁Hold p (hSubΩ hp) p₀ hp₀Ω
          have h2 : dist p p₀ ^ α ≤ (S_L * R) ^ α := Real.rpow_le_rpow dist_nonneg (hEDist hR hp).le hαPos.le
          rw [Real.mul_rpow hSLPos.le hR.le] at h2
          exact h1.trans (by dsimp only [H_f']; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hHf)
        have hf₂Osc : ∀ p ∈ E_R, |f₂ p - f₂ p₀| ≤ H_f' * R ^ α := fun p hp => by
          have h1 := hf₂Hold p (hSubΩ hp) p₀ hp₀Ω
          have h2 : dist p p₀ ^ α ≤ (S_L * R) ^ α := Real.rpow_le_rpow dist_nonneg (hEDist hR hp).le hαPos.le
          rw [Real.mul_rpow hSLPos.le hR.le] at h2
          exact h1.trans (by dsimp only [H_f']; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hHf)
        have hFr := elliptic_freezing_z_energy_bound hPDE hlam hR hHa'NN hHf'NN ha₀Ge (hEClosSubΩ hR hRR₀)
          ((haCont.mono hSubΩ).aestronglyMeasurable (measurableSet_ellipticDisk p₀ a₀ R))
          ((hf₁Cont.mono hSubΩ).aestronglyMeasurable (measurableSet_ellipticDisk p₀ a₀ R))
          ((hf₂Cont.mono hSubΩ).aestronglyMeasurable (measurableSet_ellipticDisk p₀ a₀ R))
          haOsc hf₁Osc hf₂Osc hvt hvy hzt hzy hSp1 hSp2 hOrth hApprox
        have hVolBound : volume.real E_R * R ^ (2 * α) ≤ (Real.sqrt Lam * Real.pi) * R ^ (2 + 2 * α) := by
          rw [volume_real_ellipticDisk p₀ ha₀Pos hR]
          have hPow : R ^ 2 * R ^ (2 * α) = R ^ (2 + 2 * α) := by
            rw [Real.rpow_add hR, Real.rpow_two]
          calc Real.sqrt a₀ * Real.pi * R ^ 2 * R ^ (2 * α)
              = (Real.sqrt a₀ * Real.pi) * (R ^ 2 * R ^ (2 * α)) := by ring
            _ = (Real.sqrt a₀ * Real.pi) * R ^ (2 + 2 * α) := by rw [hPow]
            _ ≤ (Real.sqrt Lam * Real.pi) * R ^ (2 + 2 * α) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ha₀Le) Real.pi_pos.le)
                  (Real.rpow_nonneg hR.le _)
        have hT2Le : 2 * (1 + lam⁻¹) * H_f' ^ 2 * volume.real E_R * R ^ (2 * α) ≤ C_f * R ^ (2 + 2 * α) := by
          dsimp only [C_f]
          have hMul := mul_le_mul_of_nonneg_left hVolBound (by positivity : 0 ≤ 2 * (1 + lam⁻¹) * H_f' ^ 2)
          linarith only [hMul]
        dsimp only [Z, C_a, G] at hFr ⊢
        linarith only [hFr, hT2Le]
      -- Orthogonality `V(R) ≤ G(R)`:
      have hVRLeGR : (∫ p in E_R, ((v_t p) ^ 2 + a₀ * (v_y p) ^ 2)) ≤ G R := by
        have hIV : IntegrableOn (fun p => (v_t p) ^ 2 + a₀ * (v_y p) ^ 2) E_R :=
          hvt.integrable_sq.add (hvy.integrable_sq.const_mul a₀)
        have hIZ : IntegrableOn (fun p => (z_t p) ^ 2 + a₀ * (z_y p) ^ 2) E_R :=
          hzt.integrable_sq.add (hzy.integrable_sq.const_mul a₀)
        have hIC : IntegrableOn (fun p => 2 * (v_t p * z_t p + a₀ * v_y p * z_y p)) E_R :=
          ((hvt.integrable_mul hzt).add ((hvy.const_mul a₀).integrable_mul hzy)).const_mul 2
        have hEq : G R = (∫ p in E_R, ((v_t p) ^ 2 + a₀ * (v_y p) ^ 2)) + Z := by
          have hIVZ : IntegrableOn (fun p => ((v_t p) ^ 2 + a₀ * (v_y p) ^ 2) + ((z_t p) ^ 2 + a₀ * (z_y p) ^ 2)) E_R :=
            hIV.add hIZ
          have h1 : G R = ∫ p in E_R, (((v_t p) ^ 2 + a₀ * (v_y p) ^ 2) + ((z_t p) ^ 2 + a₀ * (z_y p) ^ 2) +
              2 * (v_t p * z_t p + a₀ * v_y p * z_y p)) := by
            refine integral_congr_ae ?_
            filter_upwards [hSp1, hSp2] with p h1 h2; rw [h1, h2]; ring
          rw [h1, integral_add hIVZ hIC, integral_add hIV hIZ, integral_const_mul, hOrth, mul_zero, add_zero]
        linarith only [hEq, hZNN]
      have hZρLe : (∫ p in E_ρ, ((z_t p) ^ 2 + a₀ * (z_y p) ^ 2)) ≤ Z :=
        setIntegral_mono_set (hzt.integrable_sq.add (hzy.integrable_sq.const_mul a₀))
          (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun _ h => hSubρR h)
      have hvtρ : MemLp v_t 2 (volume.restrict E_ρ) := hvt.mono_measure (Measure.restrict_mono hSubρR le_rfl)
      have hvyρ : MemLp v_y 2 (volume.restrict E_ρ) := hvy.mono_measure (Measure.restrict_mono hSubρR le_rfl)
      have hztρ : MemLp z_t 2 (volume.restrict E_ρ) := hzt.mono_measure (Measure.restrict_mono hSubρR le_rfl)
      have hzyρ : MemLp z_y 2 (volume.restrict E_ρ) := hzy.mono_measure (Measure.restrict_mono hSubρR le_rfl)
      constructor
      · -- Inequality 1: `G ρ ≤ 2 * (ρ / R)² * G R + 2 * Z`!
        have hGρLe : G ρ ≤ 2 * (∫ p in E_ρ, ((v_t p) ^ 2 + a₀ * (v_y p) ^ 2)) +
            2 * (∫ p in E_ρ, ((z_t p) ^ 2 + a₀ * (z_y p) ^ 2)) := by
          have hIV : IntegrableOn (fun p => (v_t p) ^ 2 + a₀ * (v_y p) ^ 2) E_ρ :=
            hvtρ.integrable_sq.add (hvyρ.integrable_sq.const_mul a₀)
          have hIZ : IntegrableOn (fun p => (z_t p) ^ 2 + a₀ * (z_y p) ^ 2) E_ρ :=
            hztρ.integrable_sq.add (hzyρ.integrable_sq.const_mul a₀)
          rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hIV.const_mul 2) (hIZ.const_mul 2)]
          refine integral_mono_ae ((hgtMem hρ (hρR.trans hRR₀)).integrable_sq.add ((hgyMem hρ (hρR.trans hRR₀)).integrable_sq.const_mul a₀))
            ((hIV.const_mul 2).add (hIZ.const_mul 2)) ?_
          filter_upwards [hSp1ρ, hSp2ρ] with p h1 h2
          rw [h1, h2]
          have ha : (v_t p + z_t p) ^ 2 ≤ 2 * (v_t p) ^ 2 + 2 * (z_t p) ^ 2 := by nlinarith only [sq_nonneg (v_t p - z_t p)]
          have hb : (v_y p + z_y p) ^ 2 ≤ 2 * (v_y p) ^ 2 + 2 * (z_y p) ^ 2 := by nlinarith only [sq_nonneg (v_y p - z_y p)]
          nlinarith only [ha, hb, ha₀Pos]
        have hVDec := (hDec ρ hρ hρR).1
        have h1 : 2 * (∫ p in E_ρ, ((v_t p) ^ 2 + a₀ * (v_y p) ^ 2)) ≤ 2 * (ρ / R) ^ 2 * G R := by
          have := mul_le_mul_of_nonneg_left (hVDec.trans (mul_le_mul_of_nonneg_left hVRLeGR (sq_nonneg _))) zero_le_two
          linarith only [this]
        linarith only [hGρLe, h1, hZρLe, hZLe]
      · -- Inequality 2: `Φ ρ ≤ 4 * (ρ / R)⁴ * Φ R + 6 * Z`!
        let vt_avg : ℝ := (Real.sqrt a₀ * Real.pi * ρ ^ 2)⁻¹ * ∫ p in E_ρ, v_t p
        let vy_avg : ℝ := (Real.sqrt a₀ * Real.pi * ρ ^ 2)⁻¹ * ∫ p in E_ρ, v_y p
        haveI : IsFiniteMeasure (volume.restrict E_ρ) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hEVolFin hρ (hρR.trans hRR₀)⟩
        haveI : IsFiniteMeasure (volume.restrict E_R) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hEVolFin hR hRR₀⟩
        have hΦρ1 := hΦLeAny hρ (hρR.trans hRR₀) vt_avg vy_avg
        have hΦρ2 : (∫ p in E_ρ, ((g_t p - vt_avg) ^ 2 + a₀ * (g_y p - vy_avg) ^ 2)) ≤
            2 * (∫ p in E_ρ, ((v_t p - vt_avg) ^ 2 + a₀ * (v_y p - vy_avg) ^ 2)) +
            2 * (∫ p in E_ρ, ((z_t p) ^ 2 + a₀ * (z_y p) ^ 2)) := by
          have hIG : IntegrableOn (fun p => (g_t p - vt_avg) ^ 2 + a₀ * (g_y p - vy_avg) ^ 2) E_ρ :=
            (((hgtMem hρ (hρR.trans hRR₀)).sub (memLp_const _)).integrable_sq).add
              ((((hgyMem hρ (hρR.trans hRR₀)).sub (memLp_const _)).integrable_sq).const_mul a₀)
          have hIV : IntegrableOn (fun p => (v_t p - vt_avg) ^ 2 + a₀ * (v_y p - vy_avg) ^ 2) E_ρ :=
            ((hvtρ.sub (memLp_const _)).integrable_sq).add (((hvyρ.sub (memLp_const _)).integrable_sq).const_mul a₀)
          have hIZ : IntegrableOn (fun p => (z_t p) ^ 2 + a₀ * (z_y p) ^ 2) E_ρ :=
            hztρ.integrable_sq.add (hzyρ.integrable_sq.const_mul a₀)
          rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hIV.const_mul 2) (hIZ.const_mul 2)]
          refine integral_mono_ae hIG ((hIV.const_mul 2).add (hIZ.const_mul 2)) ?_
          filter_upwards [hSp1ρ, hSp2ρ] with p h1 h2
          rw [h1, h2]
          have ha : (v_t p + z_t p - vt_avg) ^ 2 ≤ 2 * (v_t p - vt_avg) ^ 2 + 2 * (z_t p) ^ 2 := by
            nlinarith only [sq_nonneg ((v_t p - vt_avg) - z_t p)]
          have hb : (v_y p + z_y p - vy_avg) ^ 2 ≤ 2 * (v_y p - vy_avg) ^ 2 + 2 * (z_y p) ^ 2 := by
            nlinarith only [sq_nonneg ((v_y p - vy_avg) - z_y p)]
          nlinarith only [ha, hb, ha₀Pos]
        have hVDec2 := (hDec ρ hρ hρR).2 (gtAvg R) (gyAvg R)
        have hVROsc : (∫ p in E_R, ((v_t p - gtAvg R) ^ 2 + a₀ * (v_y p - gyAvg R) ^ 2)) ≤ 2 * Φ R + 2 * Z := by
          have hIV : IntegrableOn (fun p => (v_t p - gtAvg R) ^ 2 + a₀ * (v_y p - gyAvg R) ^ 2) E_R :=
            ((hvt.sub (memLp_const _)).integrable_sq).add (((hvy.sub (memLp_const _)).integrable_sq).const_mul a₀)
          have hIG : IntegrableOn (fun p => (g_t p - gtAvg R) ^ 2 + a₀ * (g_y p - gyAvg R) ^ 2) E_R :=
            (((hgtMem hR hRR₀).sub (memLp_const _)).integrable_sq).add
              ((((hgyMem hR hRR₀).sub (memLp_const _)).integrable_sq).const_mul a₀)
          have hIZ : IntegrableOn (fun p => (z_t p) ^ 2 + a₀ * (z_y p) ^ 2) E_R :=
            hzt.integrable_sq.add (hzy.integrable_sq.const_mul a₀)
          dsimp only [Φ, Z]
          rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hIG.const_mul 2) (hIZ.const_mul 2)]
          refine integral_mono_ae hIV ((hIG.const_mul 2).add (hIZ.const_mul 2)) ?_
          filter_upwards [hSp1, hSp2] with p h1 h2
          rw [h1, h2]
          have ha : (v_t p - gtAvg R) ^ 2 ≤ 2 * (v_t p + z_t p - gtAvg R) ^ 2 + 2 * (z_t p) ^ 2 := by
            nlinarith only [sq_nonneg ((v_t p + z_t p - gtAvg R) + z_t p)]
          have hb : (v_y p - gyAvg R) ^ 2 ≤ 2 * (v_y p + z_y p - gyAvg R) ^ 2 + 2 * (z_y p) ^ 2 := by
            nlinarith only [sq_nonneg ((v_y p + z_y p - gyAvg R) + z_y p)]
          nlinarith only [ha, hb, ha₀Pos]
        have hPow4Le1 : (ρ / R) ^ 4 ≤ 1 := pow_le_one₀ (div_nonneg hρ.le hR.le) ((div_le_one hR).mpr hρR)
        have hComb : 2 * (ρ / R) ^ 4 * (2 * Φ R + 2 * Z) ≤ 4 * (ρ / R) ^ 4 * Φ R + 4 * Z := by
          have := mul_le_mul_of_nonneg_right hPow4Le1 hZNN
          linarith only [this]
        have hMid : 2 * (∫ p in E_ρ, ((v_t p - vt_avg) ^ 2 + a₀ * (v_y p - vy_avg) ^ 2)) ≤
            2 * (ρ / R) ^ 4 * (2 * Φ R + 2 * Z) := by
          have h1 : (∫ p in E_ρ, ((v_t p - vt_avg) ^ 2 + a₀ * (v_y p - vy_avg) ^ 2)) ≤
              (ρ / R) ^ 4 * (2 * Φ R + 2 * Z) :=
            hVDec2.trans (mul_le_mul_of_nonneg_left hVROsc (by positivity))
          linarith only [h1]
        linarith only [hΦρ1, hΦρ2, hMid, hComb, hZρLe, hZLe]
    -- PASS 1: Morrey energy growth `G(r) ≤ M₁ * r ^ (2 - α)` for all `0 < r ≤ R₀`!
    have hPass1Step (ρ R : ℝ) (hρ : 0 < ρ) (hρR : ρ ≤ R) (hRR₀ : R ≤ R₀) :
        G ρ ≤ 2 * ((ρ / R) ^ (2 : ℝ) + C_a * R₀ ^ (2 * α)) * G R + B₁ * R ^ (2 - α) := by
      have hR : 0 < R := hρ.trans_le hρR
      have h1 := (hFreezeStep hρ hρR hRR₀).1
      have hPowA : R ^ (2 * α) ≤ R₀ ^ (2 * α) := Real.rpow_le_rpow hR.le hRR₀ (by positivity)
      have hT1 : C_a * R ^ (2 * α) * G R ≤ C_a * R₀ ^ (2 * α) * G R :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowA hCaNN) (hGNN R hR hRR₀)
      have hPowF : R ^ (2 + 2 * α) ≤ R₀ ^ (3 * α) * R ^ (2 - α) := by
        have hEq : R ^ (2 + 2 * α) = R ^ (3 * α) * R ^ (2 - α) := by
          rw [← Real.rpow_add hR]; congr 1; ring
        rw [hEq]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hR.le hRR₀ (by positivity)) (Real.rpow_nonneg hR.le _)
      have hT2 : 2 * (C_f * R ^ (2 + 2 * α)) ≤ B₁ * R ^ (2 - α) := by
        dsimp only [B₁]
        have := mul_le_mul_of_nonneg_left hPowF (mul_nonneg zero_le_two hCfNN)
        linarith only [this]
      rw [Real.rpow_two]
      linarith only [h1, hT1, hT2]
    have hPass1It := campanato_iteration hR₀Pos two_pos hB₁NN (by linarith only [hαLt]) (by linarith only [hαPos])
      hGNN hGMono hPass1Step (by rw [Real.rpow_two]; exact hSmallCa)
    have hGBound (r : ℝ) (hr : 0 < r) (hrLe : r ≤ R₀) : G r ≤ M₁ * r ^ (2 - α) := by
      have h1 : G r ≤ C₁_1 * (r / R₀) ^ (2 - α) * G R₀ + C₂_1 * B₁ * r ^ (2 - α) :=
        hPass1It.2.2 r R₀ hr hrLe le_rfl
      have hDiv : (r / R₀) ^ (2 - α) = R₀ ^ (-(2 - α)) * r ^ (2 - α) := by
        rw [Real.div_rpow hr.le hR₀Pos.le, div_eq_mul_inv, ← Real.rpow_neg hR₀Pos.le, mul_comm]
      rw [hDiv] at h1
      have h2 : C₁_1 * (R₀ ^ (-(2 - α)) * r ^ (2 - α)) * G R₀ ≤
          C₁_1 * R₀ ^ (-(2 - α)) * E_a * r ^ (2 - α) := by
        have hNN : 0 ≤ C₁_1 * R₀ ^ (-(2 - α)) * r ^ (2 - α) :=
          mul_nonneg (mul_nonneg hC₁_1Pos.le (Real.rpow_nonneg hR₀Pos.le _)) (Real.rpow_nonneg hr.le _)
        have := mul_le_mul_of_nonneg_left hGR₀Le hNN
        linarith only [this]
      dsimp only [M₁]
      linarith only [h1, h2]
    -- PASS 2: Campanato excess decay `Φ(r) ≤ M₂ * r ^ (2 + α)` for all `0 < r ≤ R₀`!
    have hPass2Step (ρ R : ℝ) (hρ : 0 < ρ) (hρR : ρ ≤ R) (hRR₀ : R ≤ R₀) :
        Φ ρ ≤ 4 * ((ρ / R) ^ (4 : ℝ) + 0) * Φ R + B₂ * R ^ (2 + α) := by
      have hR : 0 < R := hρ.trans_le hρR
      have h1 := (hFreezeStep hρ hρR hRR₀).2
      have hPowG : R ^ (2 * α) * R ^ (2 - α) = R ^ (2 + α) := by
        rw [← Real.rpow_add hR]; congr 1; ring
      have hT1 : C_a * R ^ (2 * α) * G R ≤ C_a * M₁ * R ^ (2 + α) := by
        calc C_a * R ^ (2 * α) * G R
            ≤ C_a * R ^ (2 * α) * (M₁ * R ^ (2 - α)) :=
              mul_le_mul_of_nonneg_left (hGBound R hR hRR₀) (mul_nonneg hCaNN (Real.rpow_nonneg hR.le _))
          _ = C_a * M₁ * (R ^ (2 * α) * R ^ (2 - α)) := by ring
          _ = C_a * M₁ * R ^ (2 + α) := by rw [hPowG]
      have hT2 : C_f * R ^ (2 + 2 * α) ≤ C_f * R₀ ^ α * R ^ (2 + α) := by
        have hEq : R ^ (2 + 2 * α) = R ^ α * R ^ (2 + α) := by
          rw [← Real.rpow_add hR]; congr 1; ring
        rw [hEq]
        have hLe := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hR.le hRR₀ hαPos.le) (Real.rpow_nonneg hR.le (2 + α))
        have := mul_le_mul_of_nonneg_left hLe hCfNN
        linarith only [this]
      have hPow4 : (ρ / R) ^ (4 : ℝ) = (ρ / R) ^ 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hPow4, add_zero]
      dsimp only [B₂]
      linarith only [h1, hT1, hT2]
    have hPass2It := campanato_iteration hR₀Pos (by norm_num : (0 : ℝ) < 4) hB₂NN
      (by linarith only [hαPos]) (by linarith only [hαLt]) hΦNN hΦMono hPass2Step
      (Real.rpow_nonneg hτ₂Pos.le _)
    have hΦBound (r : ℝ) (hr : 0 < r) (hrLe : r ≤ R₀) : Φ r ≤ M₂ * r ^ (2 + α) := by
      have h1 : Φ r ≤ C₁_2 * (r / R₀) ^ (2 + α) * Φ R₀ + C₂_2 * B₂ * r ^ (2 + α) :=
        hPass2It.2.2 r R₀ hr hrLe le_rfl
      have hDiv : (r / R₀) ^ (2 + α) = R₀ ^ (-(2 + α)) * r ^ (2 + α) := by
        rw [Real.div_rpow hr.le hR₀Pos.le, div_eq_mul_inv, ← Real.rpow_neg hR₀Pos.le, mul_comm]
      rw [hDiv] at h1
      have h2 : C₁_2 * (R₀ ^ (-(2 + α)) * r ^ (2 + α)) * Φ R₀ ≤
          C₁_2 * R₀ ^ (-(2 + α)) * E_a * r ^ (2 + α) := by
        have hNN : 0 ≤ C₁_2 * R₀ ^ (-(2 + α)) * r ^ (2 + α) :=
          mul_nonneg (mul_nonneg hC₁_2Pos.le (Real.rpow_nonneg hR₀Pos.le _)) (Real.rpow_nonneg hr.le _)
        have := mul_le_mul_of_nonneg_left hΦR₀Le hNN
        linarith only [this]
      dsimp only [M₂]
      linarith only [h1, h2]
    -- Convert `Φ(κ * s)` on `ellipticDisk p₀ a₀ (κ * s)` into square-ball excess on `Metric.ball p₀ s`:
    intro s hs hsLe
    let r : ℝ := κ * s
    have hrPos : 0 < r := mul_pos hκPos hs
    have hrLeR₀ : r ≤ R₀ := by
      have h1 : κ * s ≤ κ * R₁ := mul_le_mul_of_nonneg_left hsLe hκPos.le
      have h2 : κ * R₁ = R₀ := mul_div_cancel₀ R₀ hκPos.ne'
      linarith only [h1, h2]
    have hBallSubE : Metric.ball p₀ s ⊆ ellipticDisk p₀ a₀ r := fun p hp => by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hp
      have h1 : |p.1 - p₀.1| < s := (le_max_left _ _).trans_lt hp
      have h2 : |p.2 - p₀.2| < s := (le_max_right _ _).trans_lt hp
      have h1Sq : (p.1 - p₀.1) ^ 2 < s ^ 2 := by nlinarith only [abs_lt.mp h1, hs]
      have h2Sq : (p.2 - p₀.2) ^ 2 < s ^ 2 := by nlinarith only [abs_lt.mp h2, hs]
      simp only [ellipticDisk, Set.mem_setOf_eq, r]
      have hκSq : κ ^ 2 = 1 + lam⁻¹ := Real.sq_sqrt (by positivity)
      rw [mul_pow, hκSq]
      have hInvLe : a₀⁻¹ ≤ lam⁻¹ := inv_anti₀ hlam ha₀Ge
      have h3 : a₀⁻¹ * (p.2 - p₀.2) ^ 2 < a₀⁻¹ * s ^ 2 := mul_lt_mul_of_pos_left h2Sq (inv_pos.mpr ha₀Pos)
      have h4 : a₀⁻¹ * s ^ 2 ≤ lam⁻¹ * s ^ 2 := mul_le_mul_of_nonneg_right hInvLe (sq_nonneg s)
      linarith only [h1Sq, h3, h4]
    haveI : IsFiniteMeasure (volume.restrict (ellipticDisk p₀ a₀ r)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hEVolFin hrPos hrLeR₀⟩
    have hVolSqPos : 0 < volume.real (Metric.ball p₀ s) := by rw [volume_real_sqBall p₀ hs]; positivity
    have hgtSq : MemLp g_t 2 (volume.restrict (Metric.ball p₀ s)) :=
      (hgtMem hrPos hrLeR₀).mono_measure (Measure.restrict_mono hBallSubE le_rfl)
    have hgySq : MemLp g_y 2 (volume.restrict (Metric.ball p₀ s)) :=
      (hgyMem hrPos hrLeR₀).mono_measure (Measure.restrict_mono hBallSubE le_rfl)
    have hPowR : r ^ (2 + α) = κ ^ (2 + α) * s ^ (2 + α) :=
      Real.mul_rpow hκPos.le hs.le
    constructor
    · have hMin := setIntegral_sub_avg_sq_le measurableSet_ball MeasureTheory.measure_ball_lt_top hVolSqPos
        hgtSq (gtAvg r)
      rw [volume_real_sqBall p₀ hs] at hMin
      have hSub1 : (∫ q in Metric.ball p₀ s, (g_t q - gtAvg r) ^ 2) ≤
          ∫ q in ellipticDisk p₀ a₀ r, (g_t q - gtAvg r) ^ 2 :=
        setIntegral_mono_set ((hgtMem hrPos hrLeR₀).sub (memLp_const _)).integrable_sq
          (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ h => hBallSubE h)
      have hLeΦ : (∫ q in ellipticDisk p₀ a₀ r, (g_t q - gtAvg r) ^ 2) ≤ Φ r :=
        setIntegral_mono_on ((hgtMem hrPos hrLeR₀).sub (memLp_const _)).integrable_sq
          ((((hgtMem hrPos hrLeR₀).sub (memLp_const _)).integrable_sq).add
            ((((hgyMem hrPos hrLeR₀).sub (memLp_const _)).integrable_sq).const_mul a₀))
          (measurableSet_ellipticDisk p₀ a₀ r) fun _ _ => le_add_of_nonneg_right (by positivity)
      have hM : M₂ * (κ ^ (2 + α) * s ^ (2 + α)) ≤ K * s ^ (2 + α) := by
        dsimp only [K]
        have h1 : 1 * M₂ ≤ max 1 lam⁻¹ * M₂ := mul_le_mul_of_nonneg_right (le_max_left 1 _) hM₂NN
        have := mul_le_mul_of_nonneg_right h1
          (mul_nonneg (Real.rpow_nonneg hκPos.le (2 + α)) (Real.rpow_nonneg hs.le (2 + α)))
        linarith only [this]
      exact (hMin.trans (hSub1.trans (hLeΦ.trans (hΦBound r hrPos hrLeR₀)))).trans (by rw [hPowR]; exact hM)
    · have hMin := setIntegral_sub_avg_sq_le measurableSet_ball MeasureTheory.measure_ball_lt_top hVolSqPos
        hgySq (gyAvg r)
      rw [volume_real_sqBall p₀ hs] at hMin
      have hSub1 : (∫ q in Metric.ball p₀ s, (g_y q - gyAvg r) ^ 2) ≤
          ∫ q in ellipticDisk p₀ a₀ r, (g_y q - gyAvg r) ^ 2 :=
        setIntegral_mono_set ((hgyMem hrPos hrLeR₀).sub (memLp_const _)).integrable_sq
          (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ h => hBallSubE h)
      have hLeΦ : a₀ * (∫ q in ellipticDisk p₀ a₀ r, (g_y q - gyAvg r) ^ 2) ≤ Φ r := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on (((hgyMem hrPos hrLeR₀).sub (memLp_const _)).integrable_sq.const_mul a₀)
          ((((hgtMem hrPos hrLeR₀).sub (memLp_const _)).integrable_sq).add
            ((((hgyMem hrPos hrLeR₀).sub (memLp_const _)).integrable_sq).const_mul a₀))
          (measurableSet_ellipticDisk p₀ a₀ r) fun _ _ => le_add_of_nonneg_left (sq_nonneg _)
      have hDiv : (∫ q in ellipticDisk p₀ a₀ r, (g_y q - gyAvg r) ^ 2) ≤ lam⁻¹ * Φ r := by
        have h1 := mul_le_mul_of_nonneg_left hLeΦ (inv_nonneg.mpr ha₀Pos.le)
        rw [← mul_assoc, inv_mul_cancel₀ ha₀Pos.ne', one_mul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hlam ha₀Ge) (hΦNN r hrPos hrLeR₀))
      have hM : lam⁻¹ * (M₂ * (κ ^ (2 + α) * s ^ (2 + α))) ≤ K * s ^ (2 + α) := by
        dsimp only [K]
        have h1 : lam⁻¹ * M₂ ≤ max 1 lam⁻¹ * M₂ := mul_le_mul_of_nonneg_right (le_max_right 1 _) hM₂NN
        have := mul_le_mul_of_nonneg_right h1
          (mul_nonneg (Real.rpow_nonneg hκPos.le (2 + α)) (Real.rpow_nonneg hs.le (2 + α)))
        linarith only [this]
      exact (hMin.trans (hSub1.trans (hDiv.trans (mul_le_mul_of_nonneg_left (hΦBound r hrPos hrLeR₀)
        (inv_nonneg.mpr hlam.le))))).trans (by rw [hPowR]; exact hM)
  -- Apply `campanato_holder_embedding` to `g_t` and `g_y` on `U`!
  have hgtBallLp : ∀ p ∈ U, MemLp g_t 2 (volume.restrict (Metric.ball p R₁)) := fun p hp =>
    (hPDE.gt_memLp (Metric.closedBall p R_pad) (isCompact_closedBall p R_pad) (hPadSub p hp)).mono_measure
      (Measure.restrict_mono ((Metric.ball_subset_ball hR₁LtPad.le).trans Metric.ball_subset_closedBall) le_rfl)
  have hgyBallLp : ∀ p ∈ U, MemLp g_y 2 (volume.restrict (Metric.ball p R₁)) := fun p hp =>
    (hPDE.gy_memLp (Metric.closedBall p R_pad) (isCompact_closedBall p R_pad) (hPadSub p hp)).mono_measure
      (Measure.restrict_mono ((Metric.ball_subset_ball hR₁LtPad.le).trans Metric.ball_subset_closedBall) le_rfl)
  obtain ⟨gt_rep, hgtCont, hgtAvgBd, hgtHoldLoc, hgtAE⟩ :=
    campanato_holder_embedding hU hR₁Pos hαPos hKNN hgtBallLp (fun p hp s hs hsLe => (hCampSq p hp s hs hsLe).1)
  obtain ⟨gy_rep, hgyCont, hgyAvgBd, hgyHoldLoc, hgyAE⟩ :=
    campanato_holder_embedding hU hR₁Pos hαPos hKNN hgyBallLp (fun p hp s hs hsLe => (hCampSq p hp s hs hsLe).2)
  -- Upgrade to classical `C¹` on `U` via `contDiffOn_one_of_weak_continuous_partials`:
  have hWeakRep {g g_rep : ℝ × ℝ → ℝ} (hAE : g =ᵐ[volume.restrict U] g_rep)
      {ψ : ℝ × ℝ → ℝ} (hSub : tsupport ψ ⊆ U) :
      (∫ p : ℝ × ℝ, g_rep p * ψ p) = ∫ p : ℝ × ℝ, g p * ψ p := by
    have hOut (h : ℝ × ℝ → ℝ) : (∫ p : ℝ × ℝ, h p * ψ p) = ∫ p in U, h p * ψ p :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
        rw [image_eq_zero_of_notMem_tsupport fun h' => hp (hSub h'), mul_zero]).symm
    rw [hOut g_rep, hOut g]
    refine integral_congr_ae ?_
    filter_upwards [hAE] with p hp; rw [hp]
  obtain ⟨hCD1, hFDerivAll⟩ := contDiffOn_one_of_weak_continuous_partials hU (hwCont.mono hUsubΩ) hgtCont hgyCont
    (fun ψ hψ hS hSub => by rw [hWeakRep hgtAE hSub]; exact hPDE.weak_dt ψ hψ hS (hSub.trans hUsubΩ))
    (fun ψ hψ hS hSub => by rw [hWeakRep hgyAE hSub]; exact hPDE.weak_dy ψ hψ hS (hSub.trans hUsubΩ))
  -- Uniform `L^∞` bound `|gt_rep p| ≤ C_sup` and `|gy_rep p| ≤ C_sup` on `U`:
  have hAvgBound {g : ℝ × ℝ → ℝ} (hgLp : ∀ p ∈ U, MemLp g 2 (volume.restrict (Metric.ball p R₁)))
      (hgE : ∀ p ∈ U, (∫ q in Metric.ball p R₁, (g q) ^ 2) ≤ E_tot) (p : ℝ × ℝ) (hp : p ∈ U) :
      |sqBallAvg g p R₁| ≤ (2 * R₁)⁻¹ * Real.sqrt E_tot := by
    haveI : IsFiniteMeasure (volume.restrict (Metric.ball p R₁)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact MeasureTheory.measure_ball_lt_top⟩
    have hCS : |∫ q in Metric.ball p R₁, g q| ≤ Real.sqrt (4 * R₁ ^ 2) * Real.sqrt (∫ q in Metric.ball p R₁, (g q) ^ 2) := by
      have h1 : MemLp (fun _ : ℝ × ℝ => (1 : ℝ)) 2 (volume.restrict (Metric.ball p R₁)) := memLp_const 1
      have hInner : (∫ q in Metric.ball p R₁, g q) = ⟪h1.toLp (fun _ => (1 : ℝ)), (hgLp p hp).toLp g⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [h1.coeFn_toLp, (hgLp p hp).coeFn_toLp] with q hq1 hq2
        rw [RCLike.inner_apply, conj_trivial, hq1, hq2, mul_one]
      have hN1 : ‖h1.toLp (fun _ => (1 : ℝ))‖ = Real.sqrt (4 * R₁ ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
        congr 1
        have hEq : (∫ q in Metric.ball p R₁, ⟪h1.toLp (fun _ => (1 : ℝ)) q, h1.toLp (fun _ => (1 : ℝ)) q⟫_ℝ) =
            ∫ _q in Metric.ball p R₁, (1 : ℝ) := by
          refine integral_congr_ae ?_
          filter_upwards [h1.coeFn_toLp] with q hq1; rw [RCLike.inner_apply, conj_trivial, hq1, mul_one]
        rw [hEq, setIntegral_const, smul_eq_mul, mul_one, volume_real_sqBall p hR₁Pos]
      have hN2 : ‖(hgLp p hp).toLp g‖ = Real.sqrt (∫ q in Metric.ball p R₁, (g q) ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [(hgLp p hp).coeFn_toLp] with q hq2; rw [RCLike.inner_apply, conj_trivial, hq2, sq]
      rw [hInner, ← hN1, ← hN2]
      exact abs_real_inner_le_norm _ _
    dsimp only [sqBallAvg]
    rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 4 * R₁ ^ 2))]
    have hSqrt4 : Real.sqrt (4 * R₁ ^ 2) = 2 * R₁ := by
      rw [show (4 * R₁ ^ 2 : ℝ) = (2 * R₁) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hE1 : Real.sqrt (∫ q in Metric.ball p R₁, (g q) ^ 2) ≤ Real.sqrt E_tot := Real.sqrt_le_sqrt (hgE p hp)
    calc (4 * R₁ ^ 2)⁻¹ * |∫ q in Metric.ball p R₁, g q|
        ≤ (4 * R₁ ^ 2)⁻¹ * (2 * R₁ * Real.sqrt E_tot) := by
          rw [hSqrt4] at hCS
          exact mul_le_mul_of_nonneg_left (hCS.trans (mul_le_mul_of_nonneg_left hE1 (by positivity))) (by positivity)
      _ = (2 * R₁)⁻¹ * Real.sqrt E_tot := by field_simp [hR₁Pos.ne']; ring
  have hgtE : ∀ p ∈ U, (∫ q in Metric.ball p R₁, (g_t q) ^ 2) ≤ E_tot := fun p hp => by
    have hgtPad : MemLp g_t 2 (volume.restrict (Metric.ball p R_pad)) :=
      (hPDE.gt_memLp (Metric.closedBall p R_pad) (isCompact_closedBall p R_pad) (hPadSub p hp)).mono_measure
        (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
    have hgyPad : MemLp g_y 2 (volume.restrict (Metric.ball p R_pad)) :=
      (hPDE.gy_memLp (Metric.closedBall p R_pad) (isCompact_closedBall p R_pad) (hPadSub p hp)).mono_measure
        (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
    have h1 : (∫ q in Metric.ball p R₁, (g_t q) ^ 2) ≤ ∫ q in Metric.ball p R_pad, (g_t q) ^ 2 :=
      setIntegral_mono_set hgtPad.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall fun _ h => Metric.ball_subset_ball hR₁LtPad.le h)
    have h2 : (∫ q in Metric.ball p R_pad, (g_t q) ^ 2) ≤ ∫ q in Metric.ball p R_pad, ((g_t q) ^ 2 + (g_y q) ^ 2) :=
      setIntegral_mono_on hgtPad.integrable_sq (hgtPad.integrable_sq.add hgyPad.integrable_sq)
        measurableSet_ball fun _ _ => le_add_of_nonneg_right (sq_nonneg _)
    exact (h1.trans h2).trans (hEnergy p hp)
  have hgyE : ∀ p ∈ U, (∫ q in Metric.ball p R₁, (g_y q) ^ 2) ≤ E_tot := fun p hp => by
    have hgtPad : MemLp g_t 2 (volume.restrict (Metric.ball p R_pad)) :=
      (hPDE.gt_memLp (Metric.closedBall p R_pad) (isCompact_closedBall p R_pad) (hPadSub p hp)).mono_measure
        (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
    have hgyPad : MemLp g_y 2 (volume.restrict (Metric.ball p R_pad)) :=
      (hPDE.gy_memLp (Metric.closedBall p R_pad) (isCompact_closedBall p R_pad) (hPadSub p hp)).mono_measure
        (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
    have h1 : (∫ q in Metric.ball p R₁, (g_y q) ^ 2) ≤ ∫ q in Metric.ball p R_pad, (g_y q) ^ 2 :=
      setIntegral_mono_set hgyPad.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall fun _ h => Metric.ball_subset_ball hR₁LtPad.le h)
    have h2 : (∫ q in Metric.ball p R_pad, (g_y q) ^ 2) ≤ ∫ q in Metric.ball p R_pad, ((g_t q) ^ 2 + (g_y q) ^ 2) :=
      setIntegral_mono_on hgyPad.integrable_sq (hgtPad.integrable_sq.add hgyPad.integrable_sq)
        measurableSet_ball fun _ _ => le_add_of_nonneg_left (sq_nonneg _)
    exact (h1.trans h2).trans (hEnergy p hp)
  have hgtSup (p : ℝ × ℝ) (hp : p ∈ U) : |gt_rep p| ≤ C_sup := by
    have h1 := hgtAvgBd p hp R₁ hR₁Pos le_rfl
    have h2 := hAvgBound hgtBallLp hgtE p hp
    have hTri : |gt_rep p| ≤ |gt_rep p - sqBallAvg g_t p R₁| + |sqBallAvg g_t p R₁| := by
      simpa only [sub_add_cancel] using abs_add_le (gt_rep p - sqBallAvg g_t p R₁) (sqBallAvg g_t p R₁)
    dsimp only [C_sup]; linarith only [hTri, h1, h2]
  have hgySup (p : ℝ × ℝ) (hp : p ∈ U) : |gy_rep p| ≤ C_sup := by
    have h1 := hgyAvgBd p hp R₁ hR₁Pos le_rfl
    have h2 := hAvgBound hgyBallLp hgyE p hp
    have hTri : |gy_rep p| ≤ |gy_rep p - sqBallAvg g_y p R₁| + |sqBallAvg g_y p R₁| := by
      simpa only [sub_add_cancel] using abs_add_le (gy_rep p - sqBallAvg g_y p R₁) (sqBallAvg g_y p R₁)
    dsimp only [C_sup]; linarith only [hTri, h1, h2]
  have hGlobalHold {f : ℝ × ℝ → ℝ}
      (hfSup : ∀ p ∈ U, |f p| ≤ C_sup)
      (hfLoc : ∀ p ∈ U, ∀ q ∈ U, dist p q ≤ R₁ / 2 → |f p - f q| ≤ C_hold_local * dist p q ^ (α / 2))
      (p : ℝ × ℝ) (hp : p ∈ U) (q : ℝ × ℝ) (hq : q ∈ U) :
      |f p - f q| ≤ C_hold_global * dist p q ^ (α / 2) := by
    by_cases hD : dist p q ≤ R₁ / 2
    · exact (hfLoc p hp q hq hD).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
    · push_neg at hD
      have hHalfPos : 0 < R₁ / 2 := half_pos hR₁Pos
      have hPowPos : 0 < (R₁ / 2) ^ (α / 2) := Real.rpow_pos_of_pos hHalfPos _
      have hPowLe : (R₁ / 2) ^ (α / 2) ≤ dist p q ^ (α / 2) :=
        Real.rpow_le_rpow hHalfPos.le hD.le (by positivity)
      have h1 : |f p - f q| ≤ 2 * C_sup := by
        have hTri := abs_sub (f p) (f q)
        linarith only [hTri, hfSup p hp, hfSup q hq]
      have h2 : 2 * C_sup = (2 * C_sup / (R₁ / 2) ^ (α / 2)) * (R₁ / 2) ^ (α / 2) :=
        (div_mul_cancel₀ (2 * C_sup) hPowPos.ne').symm
      calc |f p - f q|
          ≤ (2 * C_sup / (R₁ / 2) ^ (α / 2)) * (R₁ / 2) ^ (α / 2) := h2 ▸ h1
        _ ≤ C_hold_global * (R₁ / 2) ^ (α / 2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hPowPos.le
        _ ≤ C_hold_global * dist p q ^ (α / 2) :=
            mul_le_mul_of_nonneg_left hPowLe hCholdNN
  -- Assemble all conclusions with `C := schauderConst lam Lam α H_a H_f R_pad E_tot`!
  dsimp only
  change 0 ≤ max C_sup C_hold_global ∧ _
  refine ⟨le_trans hCsupNN (le_max_left _ _), hCD1, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hgtAE, ae_restrict_mem hU.measurableSet] with p hp hpU
    rw [hp, (hFDerivAll p hpU).2.1]
  · filter_upwards [hgyAE, ae_restrict_mem hU.measurableSet] with p hp hpU
    rw [hp, (hFDerivAll p hpU).2.2]
  · intro p hp
    rw [(hFDerivAll p hp).2.1, (hFDerivAll p hp).2.2]
    exact ⟨(hgtSup p hp).trans (le_max_left _ _), (hgySup p hp).trans (le_max_left _ _)⟩
  · intro p hp q hq
    rw [(hFDerivAll p hp).2.1, (hFDerivAll q hq).2.1, (hFDerivAll p hp).2.2, (hFDerivAll q hq).2.2]
    exact ⟨(hGlobalHold hgtSup hgtHoldLoc p hp q hq).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)),
      (hGlobalHold hgySup hgyHoldLoc p hp q hq).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))⟩

end

end AggarwalHuang

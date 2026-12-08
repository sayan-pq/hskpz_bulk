import AggarwalHuang.ClosedDysonLogEightVariance
import AggarwalHuang.FreeBridgeCorollary113ProvedMeanLogEightVariance

/-! # Unconditional Corollary 11.3 at the original paper times

Discharges the count-variance hypothesis of
`exists_freeBridgeCorollary113_of_logEight_count_variance_at_paper_times` unconditionally
using `closedDysonCountVariance_le_polynomial_sources`.
-/
namespace AggarwalHuang
open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1500000

theorem exists_freeBridgeCorollary113_unconditional_at_paper_times
    {Dpoly C B : ℝ} (hDpoly : 0 < Dpoly) (hC : 0 < C) (hB : 5 ≤ B) :
    ∃ R : ℝ, 2 ≤ R ∧ ∃ (K : ℕ) (_hK : 4 ≤ K),
      ∀ (k : ℕ) (_hk : K ≤ k), ∀ m : ℕ, k ≤ m + 2 → ((m + 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ Dpoly →
      ∀ L : ℝ, 1 ≤ L → L ≤ ((m + 2 : ℕ) : ℝ) →
        ((m + 2 : ℕ) : ℝ) / (k : ℝ) = L ^ (3 / 2 : ℝ) →
      ∀ Dheight : ℝ, 3 ≤ Dheight →
      let scale := (k : ℝ) ^ (-(1 / 2 : ℝ))
      ∀ {x y : Fin (m + 2) → ℝ}, StrictAnti x → StrictAnti y →
      (∀ i, scale * x i ∈ Icc
          (-B - B * (((i.val : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ)) (B - (((i.val : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ) / B) ∧
        scale * y i ∈ Icc
          (-B - B * (((i.val : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ)) (B - (((i.val : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ) / B)) →
      (scale * x 0 ≤ 0 ∧ scale * y 0 ≤ 0) →
      ∀ (τ : UnitTime) (_hτ : 0 < (τ : ℝ)) (_hτ' : (τ : ℝ) < 1),
      B⁻¹ ≤ (τ : ℝ) → (τ : ℝ) ≤ 1 - B⁻¹ →
      ∃ (ν : Measure ℝ) (r : ℝ → ℝ),
        Integrable r volume ∧ ν = volume.withDensity (fun q => ENNReal.ofReal (r q)) ∧
        IsFiniteMeasure ν ∧ ν.real univ = ((m + 2 : ℕ) : ℝ) / (k : ℝ) ∧
        (∀ q, 0 ≤ r q ∧ r q ≤ R * (max 1 (-q)) ^ (3 / 4 : ℝ)) ∧
        (∀ q ∉ Icc (-R * L) (R * L ^ (3 / 4 : ℝ)), r q = 0) ∧
        (∀ j : ℤ, (⌊Real.log ((m + 2 : ℕ) : ℝ) ^ 6⌋₊ : ℤ) + 1 ≤ j → j ≤ m + 2 →
          finiteClassicalLocation ν (m + 2) j ∈
            Icc ((-R * ((j : ℝ) / (k : ℝ)) ^ (2 / 3 : ℝ) - R : ℝ) : EReal)
              ((R - R⁻¹ * ((j : ℝ) / (k : ℝ)) ^ (2 / 3 : ℝ) : ℝ) : EReal)) ∧
        (∀ q : ℝ, q ≤ -1 → ν.real (Ici q) ≤ R * |q| ^ (3 / 2 : ℝ)) ∧
        ν.real (Ici R) ≤ R / (k : ℝ) * Real.log ((m + 2 : ℕ) : ℝ) ^ 6 ∧
        let d (j : ℕ) := ⌈C * Real.log ((m + 2 : ℕ) : ℝ) * Real.sqrt (max ((j : ℝ) + 1) (k : ℝ))⌉₊
        freeOrderedBridgeMeasure x y
          (finiteBridgeQuantileEvent (m + 1) (m + 2) τ scale (finiteClassicalLocation ν (m + 2)) d 0)ᶜ ≤
            ENNReal.ofReal (Real.exp (-(C ^ 2 / 96) * Real.log ((m + 2 : ℕ) : ℝ) ^ 2)) := by
  let Cmoment : ℝ := (2 * 10 ^ 54 : ℝ) * (2 : ℝ) ^ 8
  have hCmoment : 8192 ≤ Cmoment := by dsimp only [Cmoment]; norm_num
  obtain ⟨R, hR, K₀, hK₀, hCor⟩ :=
    exists_freeBridgeCorollary113_of_logEight_count_variance_at_paper_times hDpoly hC hB hCmoment
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 * B))
  refine ⟨R, hR, max K₀ K₁, hK₀.trans (le_max_left _ _), ?_⟩
  intro k hk m hkm hPoly L hL hLn hAspect Dheight hDheight scale x y hx hy
    hEndpoints hTop τ hτ hτ' hTimeLower hTimeUpper
  have hk₀ : K₀ ≤ k := (le_max_left _ _).trans hk
  have hk₁ : K₁ ≤ k := (le_max_right _ _).trans hk
  have hkP : 0 < k := by omega
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hkP
  have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast hkP
  have hB2 : 0 < 2 * B := by linarith only [hB]
  have hEq : criticalCount (m + 1) = ((m + 2 : ℕ) : ℝ) := by
    simp only [criticalCount, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring
  have hKN : (k : ℝ) ≤ criticalCount (m + 1) := by rw [hEq]; exact_mod_cast hkm
  have hN : 2 ≤ criticalCount (m + 1) := by
    rw [hEq]; exact_mod_cast (show (2 : ℕ) ≤ m + 2 by omega)
  have hN0 : 0 < criticalCount (m + 1) := criticalCount_pos (m + 1)
  have hNO : 1 ≤ criticalCount (m + 1) := by linarith only [hN]
  have hBN : 4 * (2 * B) ≤ criticalCount (m + 1) := by
    have h := (hK₁ k hk₁).trans hKN; linarith only [h]
  have hLN : L ≤ criticalCount (m + 1) := by rwa [hEq]
  have hVariance := paperBridgeTime_variance_bounds (by linarith only [hB] : 2 ≤ B)
    (show (τ : ℝ) ∈ Icc B⁻¹ (1 - B⁻¹) from ⟨hTimeLower, hTimeUpper⟩)
  apply hCor k hk₀ m hkm hPoly L hL hLn hAspect Dheight hDheight
    hx hy hEndpoints hTop τ hτ hτ' hTimeLower hTimeUpper
  intro v hv s
  let u := (τ : ℝ) * (1 - (τ : ℝ))
  have hu : 0 < u := mul_pos hτ (sub_pos.mpr hτ')
  have hTimePos : 0 < (k : ℝ)⁻¹ * u := mul_pos (inv_pos.mpr hkR) hu
  have hXPoly (i : Fin (m + 2)) : |v.val i| ≤ (criticalCount (m + 1)) ^ (2 : ℝ) := by
    rw [abs_of_nonpos (hv i).2, Real.rpow_two]
    have h1 : -v.val i ≤ 4 * (2 * B) * L := by linarith only [(hv i).1]
    have h2 : 4 * (2 * B) * L ≤ 4 * (2 * B) * criticalCount (m + 1) :=
      mul_le_mul_of_nonneg_left hLN (by positivity)
    nlinarith only [h1, h2, hBN, hN0]
  have hTimePoly : (k : ℝ)⁻¹ * u ≤ (criticalCount (m + 1)) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    have hKInv : (k : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hkR).mpr hkOne
    have hTimeB : (k : ℝ)⁻¹ * u ≤ 2 * B :=
      (mul_le_mul_of_nonneg_right hKInv hu.le).trans (by simpa only [one_mul] using hVariance.2)
    nlinarith only [hTimeB, hBN, hNO]
  have hInvPoly : ((k : ℝ)⁻¹ * u)⁻¹ ≤ (criticalCount (m + 1)) ^ (2 : ℝ) := by
    rw [mul_inv, inv_inv, Real.rpow_two]
    have hUInv : u⁻¹ ≤ 2 * B := by
      simpa only [inv_inv] using (inv_le_inv₀ hu (inv_pos.mpr hB2)).mpr hVariance.1
    have hUB : (k : ℝ) * u⁻¹ ≤ criticalCount (m + 1) * (2 * B) :=
      mul_le_mul hKN hUInv (inv_nonneg.mpr hu.le) hN0.le
    nlinarith only [hUB, hBN, hN0]
  have hVar := closedDysonCountVariance_le_polynomial_sources hTimePos v hN (by norm_num : (1 : ℝ) ≤ 2)
    hXPoly hTimePoly hInvPoly s
  simpa only [hEq, Cmoment] using hVar

end
end AggarwalHuang

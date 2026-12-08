import AggarwalHuang.ClosedDysonLogEightVariance
import AggarwalHuang.FreeBridgeProposition112ProvedMeanLogEightVariance

/-! # Unconditional Proposition 11.2 for non-intersecting Brownian bridges

Discharges the count-variance hypothesis of
`exists_freeBridgeProposition112_of_logEight_count_variance` unconditionally using
`closedDysonCountVariance_le_polynomial_sources`.
-/
namespace AggarwalHuang
open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1500000

theorem exists_freeBridgeProposition112_unconditional
    {Dpoly B : ℝ} (hDpoly : 0 < Dpoly) (hB : 5 ≤ B) :
    ∃ R : ℝ, 2 ≤ R ∧ ∃ (K : ℕ) (hK : 4 ≤ K), ∃ F c : ℝ, 0 < F ∧ 0 < c ∧
      ∀ (k : ℕ) (hk : K ≤ k), ∀ m : ℕ, k ≤ m + 2 → ((m + 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ Dpoly →
      ∀ L : ℝ, 1 ≤ L → L ≤ ((m + 2 : ℕ) : ℝ) → ((m + 2 : ℕ) : ℝ) / (k : ℝ) = L ^ (3 / 2 : ℝ) →
      ∀ Dheight : ℝ, 3 ≤ Dheight →
      let scale := (k : ℝ) ^ (-(1 / 2 : ℝ))
      ∀ {x y : Fin (m + 2) → ℝ}, StrictAnti x → StrictAnti y →
      (∀ i, scale * x i ∈ Icc
          (-B - B * (((i.val : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ)) (B - (((i.val : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ) / B) ∧
        scale * y i ∈ Icc
          (-B - B * (((i.val : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ)) (B - (((i.val : ℝ) + 1) / (k : ℝ)) ^ (2 / 3 : ℝ) / B)) →
      (∀ i, scale * x i ∈ Icc (-4 * B * L) 0 ∧ scale * y i ∈ Icc (-4 * B * L) 0) →
      ∀ (τ : UnitTime) (hτ : 0 < (τ : ℝ)) (hτ' : (τ : ℝ) < 1),
      B⁻¹ ≤ (τ : ℝ) * (1 - (τ : ℝ)) → (τ : ℝ) * (1 - (τ : ℝ)) ≤ B →
      let hMass : 0 < ((m + 2 : ℕ) : ℝ) / (k : ℝ) :=
        div_pos (by positivity) (by exact_mod_cast (show 0 < k by omega))
      let hTime := mul_pos hτ (sub_pos.mpr hτ')
      ∃ (A : Block (m + 1) → Fin (m + 2) → ℝ) (G : Set (Block (m + 1))),
        Measurable A ∧ MeasurableSet G ∧ (∀ p, Monotone (A p)) ∧
        let ν (p : Block (m + 1)) := semicircleFreeConvolutionMeasure
          ((((m + 2 : ℕ) : ℝ) / (k : ℝ)).toNNReal • (dysonEmpiricalLaw (A p) : Measure ℝ))
          (smul_dysonEmpiricalLaw_ne_zero (A p) hMass) hTime
        let ρ := randomEmpiricalConvolutionProfile A hMass hTime
        let padding := ⌊Real.log ((m + 2 : ℕ) : ℝ) ^ 6⌋₊
        let δ := ((m + 2 : ℕ) : ℝ) ^ (-Dheight)
        Measurable ν ∧ Measurable (Function.uncurry ρ) ∧
        (∀ p, Integrable (ρ p) volume ∧ ν p = volume.withDensity (fun q => ENNReal.ofReal (ρ p q)) ∧
          IsFiniteMeasure (ν p) ∧ (ν p).real univ = ((m + 2 : ℕ) : ℝ) / (k : ℝ) ∧ ∀ q, 0 ≤ ρ p q) ∧
        (∀ p ∈ G, ∀ i, A p i ∈ Icc (-4 * B * L) 0) ∧
        (∀ p ∈ G, ∀ i : Fin (m + 2),
          finiteClassicalLocation (ν p) (m + 2) ((i.val : ℤ) + 1 + (padding : ℤ)) - (δ : EReal) ≤
            ((scale * p i τ : ℝ) : EReal) ∧
          ((scale * p i τ : ℝ) : EReal) ≤
            finiteClassicalLocation (ν p) (m + 2) ((i.val : ℤ) + 1 - (padding : ℤ)) + (δ : EReal)) ∧
        (∀ p ∈ G,
          (∀ j : ℤ, (padding : ℤ) + 1 ≤ j → j ≤ m + 2 → finiteClassicalLocation (ν p) (m + 2) j ∈
            Icc ((-R * ((j : ℝ) / (k : ℝ)) ^ (2 / 3 : ℝ) - R : ℝ) : EReal)
              ((R - R⁻¹ * ((j : ℝ) / (k : ℝ)) ^ (2 / 3 : ℝ) : ℝ) : EReal)) ∧
          (∀ q, ρ p q ≤ R * (max 1 (-q)) ^ (3 / 4 : ℝ)) ∧
          (∀ q ∉ Icc (-R * L) (R * L ^ (3 / 4 : ℝ)), ρ p q = 0) ∧
          (∀ q : ℝ, q ≤ -1 → (ν p).real (Ici q) ≤ R * |q| ^ (3 / 2 : ℝ)) ∧
          (ν p).real (Ici R) ≤ R / (k : ℝ) * Real.log ((m + 2 : ℕ) : ℝ) ^ 6) ∧
        freeOrderedBridgeMeasure x y Gᶜ ≤ ENNReal.ofReal (F * Real.exp (-c * Real.log ((m + 2 : ℕ) : ℝ) ^ 2)) := by
  let Cmoment : ℝ := (2 * 10 ^ 54 : ℝ) * (2 : ℝ) ^ 8
  have hCmoment : 8192 ≤ Cmoment := by dsimp only [Cmoment]; norm_num
  obtain ⟨R, hR, K₀, hK₀, F, c, hF, hc, hProp⟩ :=
    exists_freeBridgeProposition112_of_logEight_count_variance hDpoly hB hCmoment
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * B))
  refine ⟨R, hR, max K₀ K₁, hK₀.trans (le_max_left _ _), F, c, hF, hc, ?_⟩
  intro k hk m hkm hPoly L hL hLn hAspect Dheight hDheight scale x y hx hy
    hEndpoints hSourceEndpoints τ hτ hτ' hτLower hτUpper hMass hTime
  have hk₀ : K₀ ≤ k := (le_max_left _ _).trans hk
  have hk₁ : K₁ ≤ k := (le_max_right _ _).trans hk
  have hkP : 0 < k := by omega
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hkP
  have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast hkP
  have hB0 : 0 < B := by linarith only [hB]
  have hEq : criticalCount (m + 1) = ((m + 2 : ℕ) : ℝ) := by
    simp only [criticalCount, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring
  have hKN : (k : ℝ) ≤ criticalCount (m + 1) := by rw [hEq]; exact_mod_cast hkm
  have hN : 2 ≤ criticalCount (m + 1) := by
    rw [hEq]; exact_mod_cast (show (2 : ℕ) ≤ m + 2 by omega)
  have hN0 : 0 < criticalCount (m + 1) := criticalCount_pos (m + 1)
  have hNO : 1 ≤ criticalCount (m + 1) := by linarith only [hN]
  have hBN : 4 * B ≤ criticalCount (m + 1) := (hK₁ k hk₁).trans hKN
  have hLN : L ≤ criticalCount (m + 1) := by rwa [hEq]
  apply hProp k hk₀ m hkm hPoly L hL hLn hAspect Dheight hDheight
    hx hy hEndpoints hSourceEndpoints τ hτ hτ' hτLower hτUpper
  intro v hv s
  let u := (τ : ℝ) * (1 - (τ : ℝ))
  have hu : 0 < u := mul_pos hτ (sub_pos.mpr hτ')
  have hTimePos : 0 < (k : ℝ)⁻¹ * u := mul_pos (inv_pos.mpr hkR) hu
  have hXPoly (i : Fin (m + 2)) : |v.val i| ≤ (criticalCount (m + 1)) ^ (2 : ℝ) := by
    rw [abs_of_nonpos (hv i).2, Real.rpow_two]
    have h1 : -v.val i ≤ 4 * B * L := by linarith only [(hv i).1]
    have h2 : 4 * B * L ≤ 4 * B * criticalCount (m + 1) := mul_le_mul_of_nonneg_left hLN (by positivity)
    nlinarith only [h1, h2, hBN, hN0]
  have hTimePoly : (k : ℝ)⁻¹ * u ≤ (criticalCount (m + 1)) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    have hKInv : (k : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hkR).mpr hkOne
    have hTimeB : (k : ℝ)⁻¹ * u ≤ B := (mul_le_mul_of_nonneg_right hKInv hu.le).trans (by simpa only [one_mul] using hτUpper)
    nlinarith only [hTimeB, hBN, hNO]
  have hInvPoly : ((k : ℝ)⁻¹ * u)⁻¹ ≤ (criticalCount (m + 1)) ^ (2 : ℝ) := by
    rw [mul_inv, inv_inv, Real.rpow_two]
    have hUInv : u⁻¹ ≤ B := by
      simpa only [inv_inv] using (inv_le_inv₀ hu (inv_pos.mpr hB0)).mpr hτLower
    have hUB : (k : ℝ) * u⁻¹ ≤ criticalCount (m + 1) * B :=
      mul_le_mul hKN hUInv (inv_nonneg.mpr hu.le) hN0.le
    nlinarith only [hUB, hBN, hN0]
  have hVar := closedDysonCountVariance_le_polynomial_sources hTimePos v hN (by norm_num : (1 : ℝ) ≤ 2)
    hXPoly hTimePoly hInvPoly s
  simpa only [hEq, Cmoment] using hVar

end
end AggarwalHuang

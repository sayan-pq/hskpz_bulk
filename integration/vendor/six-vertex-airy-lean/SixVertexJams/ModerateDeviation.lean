import SixVertexJams.ParabolicScaling
import SixVertexJams.TangentProbeBounds

/-!
# The sharp upper bound in Proposition 5.1(i)

Use the symmetric tilt at distance `√M / (χ N^(1/3))` and the fifth-order
remainder from Proposition 3.13.
-/

namespace SixVertexJams.Probe

open Set Spectral

noncomputable section

theorem pow_one_third_mul {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    (a ^ (1 / 3 : ℝ)) ^ m = a ^ (m / 3 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  congr 1
  ring

theorem pow_sqrt {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    (Real.sqrt a) ^ m = a ^ (m / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha]
  congr 1
  ring

/-- The uniform sharp upper-tail bound at a row with entry cut at or below
the tangent height, including the row `floor (N*y)` of Proposition 5.1(i). -/
theorem upperTailProbability_moderateDeviation (P : Parameters) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      ∀ (n : ℕ) (u M : ℝ), u ∈ Icc a b → 0 < M → M ≤ ε * (n + 1 : ℝ) ^ (2 / 3 : ℝ) →
        ∀ j : Fin (n + 1), (j.val : ℝ) ≤ (n + 1 : ℝ) * curveHeightAtTilt P u →
          upperTailProbability P.weights j ((n + 1 : ℝ) * curveAbscissaAtTilt P u +
            arcticPhaseScale P u * M * (n + 1 : ℝ) ^ (1 / 3 : ℝ)) ≤
          (1 + C * Real.sqrt M / (n + 1 : ℝ) ^ (1 / 3 : ℝ)) *
            Real.exp (-(4 / 3 : ℝ) * M ^ (3 / 2 : ℝ) +
              C * M ^ (5 / 2 : ℝ) / (n + 1 : ℝ) ^ (2 / 3 : ℝ)) := by
  have hIa : Icc (a / 2) b ⊆ Ioi (0 : ℝ) := fun u hu => (half_pos ha).trans_le hu.1
  obtain ⟨kI, K, hkI, hK, _, hMean⟩ := arctic_meanRejection_small_probe P _ isCompact_Icc hIa
  obtain ⟨A, δ₀, hA, hδ₀, hTaylor⟩ := arcticPhase_uniform_expansion P ha hab
  have hχc : ContinuousOn (arcticPhaseScale P) (Icc a b) :=
    fun u hu => (continuousAt_arcticPhaseScale P (ha.trans_le hu.1)).continuousWithinAt
  obtain ⟨u₀, hu₀, hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hχc
  let c := arcticPhaseScale P u₀
  have hc : 0 < c := arcticPhaseScale_pos P (ha.trans_le hu₀.1)
  let δ := min (min (a / 2) δ₀) (min (kI / 4) (1 / 2))
  have hδ : 0 < δ := lt_min (lt_min (half_pos ha) hδ₀)
    (lt_min (div_pos hkI (by norm_num)) (by norm_num))
  let C := max ((4 + 6 * K) / c) (A / c ^ 5)
  have hC : 0 < C := (div_pos (by positivity) hc).trans_le (le_max_left _ _)
  refine ⟨C, (c * δ) ^ 2, hC, by positivity, ?_⟩
  intro n u M hu hM hSmall j hj
  let N : ℝ := n + 1
  let B := N ^ (1 / 3 : ℝ)
  let H := Real.sqrt M
  let χ := arcticPhaseScale P u
  let t := H / (χ * B)
  have hN : 0 < N := by dsimp [N]; positivity
  have hB : 0 < B := Real.rpow_pos_of_pos hN _
  have hH : 0 < H := Real.sqrt_pos.mpr hM
  have hχ : 0 < χ := arcticPhaseScale_pos P (ha.trans_le hu.1)
  have hcχ : c ≤ χ := hMin hu
  have ht : 0 < t := div_pos hH (mul_pos hχ hB)
  have hB2 : B ^ 2 = N ^ (2 / 3 : ℝ) := pow_one_third_mul hN.le 2
  have hB3 : B ^ 3 = N := by
    rw [show B ^ 3 = N ^ (3 / 3 : ℝ) from pow_one_third_mul hN.le 3, div_self (by norm_num), Real.rpow_one]
  have hH2 : H ^ 2 = M := Real.sq_sqrt hM.le
  have hH3 : H ^ 3 = M ^ (3 / 2 : ℝ) := pow_sqrt hM.le 3
  have hH5 : H ^ 5 = M ^ (5 / 2 : ℝ) := pow_sqrt hM.le 5
  have hθ : t ≤ δ := by
    apply (div_le_iff₀ (mul_pos hχ hB)).mpr
    have hSq : H ^ 2 ≤ (c * δ * B) ^ 2 := by
      rw [hH2, mul_pow, hB2]
      exact hSmall
    have hT : H ≤ c * δ * B := (sq_le_sq₀ hH.le (by positivity)).mp hSq
    exact hT.trans (by
      calc
        c * δ * B ≤ χ * δ * B := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcχ hδ.le) hB.le
        _ = δ * (χ * B) := by ring)
  have hθa := hθ.trans ((min_le_left _ _).trans (min_le_left (a / 2) δ₀))
  have hθA := hθ.trans ((min_le_left _ _).trans (min_le_right (a / 2) δ₀))
  have hθk := hθ.trans ((min_le_right _ _).trans (min_le_left (kI / 4) (1 / 2)))
  have hθhalf := hθ.trans ((min_le_right _ _).trans (min_le_right (kI / 4) (1 / 2)))
  have hmem : u - t ∈ Icc (a / 2) b := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hMk : |2 * t| < kI := by rw [abs_of_pos (by positivity)]; linarith
  have hBound := (abs_le.mp (hMean n (u - t) (2 * t) hmem hMk)).2
  rw [abs_of_pos (show 0 < 2 * t by positivity)] at hBound
  have hMean' : Real.exp (-(n + 1 : ℝ) * arcticRejectionRate P (u - t) (2 * t)) *
        meanRejectionTransform P.weights n (u - t) (2 * t) ≤ 1 + 2 * K * t := by linarith
  have hRow := upperTail_le_straddlingPhase P (d := χ * M * B)
    (hIa hmem) ht hθhalf hK.le hMean' j hj
  have hExpansion := (abs_le.mp (hTaylor u hu t (by rwa [abs_of_pos ht])).2).2
  rw [abs_of_pos ht] at hExpansion
  let D := arcticPhase P u (u + t) - arcticPhase P u (u - t)
  have hPhase : D ≤ 2 * χ ^ 3 * t ^ 3 / 3 + A * t ^ 5 := by
    change D - 2 * χ ^ 3 * t ^ 3 / 3 ≤ A * t ^ 5 at hExpansion
    linarith
  have hcub : N * (2 * χ ^ 3 * t ^ 3 / 3) - 2 * t * (χ * M * B) = -(4 / 3 : ℝ) * H ^ 3 := by
    rw [← hB3, ← hH2]
    dsimp only [t]
    field_simp
    ring
  have hrem : N * (A * t ^ 5) = (A / χ ^ 5) * H ^ 5 / B ^ 2 := by
    rw [← hB3]
    dsimp only [t]
    field_simp
  have hC₁ : (4 + 6 * K) / χ ≤ C :=
    (div_le_div_of_nonneg_left (by positivity) hc hcχ).trans (le_max_left _ _)
  have hC₂ : A / χ ^ 5 ≤ C :=
    (div_le_div_of_nonneg_left hA.le (by positivity) (by gcongr)).trans (le_max_right _ _)
  change upperTailProbability P.weights j (N * curveAbscissaAtTilt P u + χ * M * B) ≤
    (1 + C * H / B) * Real.exp (-(4 / 3 : ℝ) * M ^ (3 / 2 : ℝ) +
      C * M ^ (5 / 2 : ℝ) / N ^ (2 / 3 : ℝ))
  apply hRow.trans
  apply mul_le_mul _ (Real.exp_le_exp.mpr _) (Real.exp_nonneg _) (by positivity)
  · rw [show (4 + 6 * K) * t = ((4 + 6 * K) / χ) * H / B by dsimp [t]; ring]
    exact add_le_add_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ hH.le) hB.le) _
  · change N * D - 2 * t * (χ * M * B) ≤ _
    calc
      _ ≤ N * (2 * χ ^ 3 * t ^ 3 / 3 + A * t ^ 5) - 2 * t * (χ * M * B) :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hPhase hN.le) _
      _ = -(4 / 3 : ℝ) * H ^ 3 + (A / χ ^ 5) * H ^ 5 / B ^ 2 := by
        rw [mul_add, add_sub_right_comm, hcub, hrem]
      _ ≤ _ := by rw [hH3, hH5, ← hB2]; gcongr

end

end SixVertexJams.Probe

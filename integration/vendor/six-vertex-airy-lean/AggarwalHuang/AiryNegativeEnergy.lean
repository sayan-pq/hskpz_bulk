import AggarwalHuang.AiryDifferential

/-!
# Energy of the Airy function on the negative half-line

An integrable correction to the normalized energy gives a limiting amplitude
and a quantitative error. The argument uses the Airy differential equation.
-/

namespace AggarwalHuang

open MeasureTheory Set Filter SixVertexJams Airy
open scoped Topology

noncomputable section

private def normalizedAiryEnergy (x : ℝ) : ℝ :=
  aiPrime (-x) ^ 2 / Real.sqrt x + Real.sqrt x * ai (-x) ^ 2

private def airyCrossTerm (x : ℝ) : ℝ := ai (-x) * aiPrime (-x)

private def correctedAiryEnergy (x : ℝ) : ℝ :=
  normalizedAiryEnergy x - airyCrossTerm x / (2 * Real.sqrt x ^ 3)

private def correctedAiryEnergyDerivative (x : ℝ) : ℝ :=
  3 * airyCrossTerm x / (4 * Real.sqrt x ^ 5)

private theorem hasDerivAt_reverseAi (x : ℝ) :
    HasDerivAt (fun y => ai (-y)) (-aiPrime (-x)) x := by
  simpa using! (hasDerivAt_ai (-x)).comp x ((hasDerivAt_id x).neg)

private theorem hasDerivAt_reverseAiPrime (x : ℝ) :
    HasDerivAt (fun y => aiPrime (-y)) (x * ai (-x)) x := by
  simpa using! (hasDerivAt_aiPrime (-x)).comp x ((hasDerivAt_id x).neg)

private theorem hasDerivAt_correctedAiryEnergy {x : ℝ} (hx : 0 < x) :
    HasDerivAt correctedAiryEnergy (correctedAiryEnergyDerivative x) x := by
  have hs := Real.hasDerivAt_sqrt hx.ne'
  have hs' := (Real.sqrt_pos.2 hx).ne'
  have hA := hasDerivAt_reverseAi x
  have hB := hasDerivAt_reverseAiPrime x
  have h := (((hB.pow 2).div hs hs').add (hs.mul (hA.pow 2))).sub
    ((hA.mul hB).div ((hs.pow 3).const_mul 2) (by positivity : (2 * Real.sqrt x ^ 3) ≠ 0))
  convert h using 1
  · rfl
  simp only [correctedAiryEnergyDerivative, airyCrossTerm, Pi.pow_apply, Pi.mul_apply]
  generalize ai (-x) = A
  generalize aiPrime (-x) = B
  have hSq := Real.sq_sqrt hx.le
  generalize Real.sqrt x = s at *
  rw [← hSq]
  field_simp
  ring

private theorem abs_airyCrossTerm_le {x : ℝ} (hx : 0 < x) :
    |airyCrossTerm x| ≤ normalizedAiryEnergy x / 2 := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  unfold airyCrossTerm normalizedAiryEnergy
  rw [abs_mul, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have h : 0 ≤ ((Real.sqrt x * |ai (-x)| - |aiPrime (-x)|) ^ 2) / Real.sqrt x :=
    div_nonneg (sq_nonneg _) hs.le
  have he :
      (Real.sqrt x * |ai (-x)| - |aiPrime (-x)|) ^ 2 / Real.sqrt x =
        aiPrime (-x) ^ 2 / Real.sqrt x + Real.sqrt x * ai (-x) ^ 2 -
          |ai (-x)| * |aiPrime (-x)| * 2 := by
    field_simp
    rw [← sq_abs (aiPrime (-x)), ← sq_abs (ai (-x))]
    ring
  linarith only [h, he]

private theorem normalizedAiryEnergy_nonneg (x : ℝ) : 0 ≤ normalizedAiryEnergy x := by
  unfold normalizedAiryEnergy
  positivity

private theorem correctedAiryEnergy_bounds {x : ℝ} (hx : 1 ≤ x) :
    3 / 4 * normalizedAiryEnergy x ≤ correctedAiryEnergy x ∧
      correctedAiryEnergy x ≤ 5 / 4 * normalizedAiryEnergy x := by
  have hPos : 0 < x := zero_lt_one.trans_le hx
  have hs : 1 ≤ Real.sqrt x := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hx
  have hden : 2 ≤ 2 * Real.sqrt x ^ 3 := by
    have hPow : 1 ≤ Real.sqrt x ^ 3 := one_le_pow₀ hs
    linarith
  have h : |airyCrossTerm x / (2 * Real.sqrt x ^ 3)| ≤ normalizedAiryEnergy x / 4 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt x ^ 3)]
    calc
      |airyCrossTerm x| / (2 * Real.sqrt x ^ 3) ≤ (normalizedAiryEnergy x / 2) / 2 := by
        exact (div_le_div_of_nonneg_right (abs_airyCrossTerm_le hPos) (by positivity)).trans
          (div_le_div_of_nonneg_left (div_nonneg (normalizedAiryEnergy_nonneg x) (by norm_num))
            (by norm_num) hden)
      _ = _ := by ring
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  unfold correctedAiryEnergy
  constructor <;> linarith

private theorem abs_correctedAiryEnergyDerivative_le {x : ℝ} (hx : 1 ≤ x) :
    |correctedAiryEnergyDerivative x| ≤ correctedAiryEnergy x / (2 * Real.sqrt x ^ 5) := by
  have hPos : 0 < x := zero_lt_one.trans_le hx
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hPos
  have hp : 0 < Real.sqrt x ^ 5 := pow_pos hs _
  rw [correctedAiryEnergyDerivative, abs_div, abs_mul,
    abs_of_pos (show (0 : ℝ) < 3 by norm_num), abs_of_pos (mul_pos (by norm_num) hp)]
  calc
    _ ≤ (3 * (normalizedAiryEnergy x / 2)) / (4 * Real.sqrt x ^ 5) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_airyCrossTerm_le hPos) (by norm_num)) (by positivity)
    _ = (3 / 4 * normalizedAiryEnergy x) / (2 * Real.sqrt x ^ 5) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (correctedAiryEnergy_bounds hx).1 (by positivity)

private def energyWeightExponent (x : ℝ) : ℝ := 1 / (3 * Real.sqrt x ^ 3)

private theorem hasDerivAt_energyWeightExponent {x : ℝ} (hx : 0 < x) :
    HasDerivAt energyWeightExponent (-(1 / (2 * Real.sqrt x ^ 5))) x := by
  have hs := Real.hasDerivAt_sqrt hx.ne'
  have hs' := (Real.sqrt_pos.2 hx).ne'
  convert (hasDerivAt_const x (1 : ℝ)).div ((hs.pow 3).const_mul 3)
    (by positivity : (3 * Real.sqrt x ^ 3) ≠ 0) using 1
  · unfold energyWeightExponent
    funext y
    simp only [Pi.div_apply, Pi.pow_apply, mul_comm]
  simp only [Pi.pow_apply]
  generalize Real.sqrt x = s at *
  field_simp
  ring

private theorem correctedAiryEnergy_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≥ 1, correctedAiryEnergy x ≤ C := by
  let w (x : ℝ) := Real.exp (energyWeightExponent x)
  let G (x : ℝ) := w x * correctedAiryEnergy x
  have hDeriv {x : ℝ} (hx : 0 < x) : HasDerivAt G
      (w x * (correctedAiryEnergyDerivative x - correctedAiryEnergy x / (2 * Real.sqrt x ^ 5))) x := by
    convert ((hasDerivAt_energyWeightExponent hx).exp.mul (hasDerivAt_correctedAiryEnergy hx)) using 1
    unfold w
    ring
  have hAnti : AntitoneOn G (Ici 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (1 : ℝ))
    · intro x hx
      exact (hDeriv (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hDeriv (zero_lt_one.trans hx)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
        (sub_nonpos.mpr ((le_abs_self _).trans (abs_correctedAiryEnergyDerivative_le hx.le)))
  refine ⟨G 1, mul_nonneg (Real.exp_nonneg _) ?_, fun x hx => ?_⟩
  · exact (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (normalizedAiryEnergy_nonneg _)).trans
      (correctedAiryEnergy_bounds le_rfl).1
  · have hw : 1 ≤ w x := Real.one_le_exp (by unfold energyWeightExponent; positivity)
    have hF : 0 ≤ correctedAiryEnergy x :=
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (normalizedAiryEnergy_nonneg _)).trans
        (correctedAiryEnergy_bounds hx).1
    calc
      correctedAiryEnergy x ≤ G x := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hw hF
      _ ≤ G 1 := hAnti (mem_Ici.mpr (le_rfl : (1 : ℝ) ≤ 1)) (show x ∈ Ici 1 from hx) hx

private def energyTailWeight (x : ℝ) : ℝ := 1 / (2 * Real.sqrt x ^ 5)

private theorem integrableOn_energyTailWeight_Ioi {s : ℝ} (hs : 0 < s) :
    IntegrableOn energyTailWeight (Ioi s) := by
  apply ((integrableOn_Ioi_rpow_of_lt (a := -(5 / 2 : ℝ)) (by norm_num) hs).div_const 2).congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := s))] with x hx
  have hPos : 0 < x := hs.trans hx
  unfold energyTailWeight
  rw [Real.rpow_neg hPos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hPos.le]
  norm_num
  ring

private theorem integral_Ioi_energyTailWeight {s : ℝ} (hs : 0 < s) :
    (∫ t in Ioi s, energyTailWeight t) = energyWeightExponent s := by
  have hT : Tendsto energyWeightExponent atTop (𝓝 0) := by
    have hSqrt : Tendsto Real.sqrt atTop atTop := by
      rw [show Real.sqrt = fun x => x ^ (1 / 2 : ℝ) from funext Real.sqrt_eq_rpow]
      exact tendsto_rpow_atTop (by norm_num)
    have hDen : Tendsto (fun x : ℝ => 3 * Real.sqrt x ^ 3) atTop atTop :=
      ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hSqrt).const_mul_atTop (by norm_num)
    rw [show energyWeightExponent = fun x => (3 * Real.sqrt x ^ 3)⁻¹ from
      funext fun x => one_div _]
    exact tendsto_inv_atTop_zero.comp hDen
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x hx => hasDerivAt_energyWeightExponent (hs.trans_le hx))
    (integrableOn_energyTailWeight_Ioi hs).neg hT
  rw [integral_neg, zero_sub, neg_inj] at h
  exact h

private theorem correctedAiryEnergy_approaches_limit :
    ∃ ℓ C : ℝ, 0 ≤ C ∧ (∀ x ≥ 1, correctedAiryEnergy x ≤ C) ∧
      ∀ x ≥ 1, |correctedAiryEnergy x - ℓ| ≤ C * energyWeightExponent x := by
  obtain ⟨C, hC, hB⟩ := correctedAiryEnergy_bounded
  have hDeriv : ∀ x ∈ Ioi (1 : ℝ),
      HasDerivAt correctedAiryEnergy (correctedAiryEnergyDerivative x) x :=
    fun x hx => hasDerivAt_correctedAiryEnergy (zero_lt_one.trans hx)
  have hNorm {x : ℝ} (hx : 1 ≤ x) :
      ‖correctedAiryEnergyDerivative x‖ ≤ C * energyTailWeight x := by
    rw [Real.norm_eq_abs]
    refine (abs_correctedAiryEnergyDerivative_le hx).trans ?_
    rw [energyTailWeight, mul_one_div]
    exact div_le_div_of_nonneg_right (hB x hx) (by positivity)
  have hDomInt : IntegrableOn (fun x => C * energyTailWeight x) (Ioi 1) :=
    (integrableOn_energyTailWeight_Ioi zero_lt_one).const_mul C
  have hInt : IntegrableOn correctedAiryEnergyDerivative (Ioi 1) := by
    refine hDomInt.mono' ?_ ?_
    · unfold correctedAiryEnergyDerivative airyCrossTerm
      have hA : Continuous ai :=
        (show Differentiable ℝ ai from fun x => (hasDerivAt_ai x).differentiableAt).continuous
      have hB : Continuous aiPrime :=
        (show Differentiable ℝ aiPrime from fun x => (hasDerivAt_aiPrime x).differentiableAt).continuous
      exact (by fun_prop : Measurable
        (fun x => 3 * (ai (-x) * aiPrime (-x)) / (4 * Real.sqrt x ^ 5))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1 : ℝ)))] with x hx
      exact hNorm (le_of_lt hx)
  let ℓ := limUnder atTop correctedAiryEnergy
  have hLim : Tendsto correctedAiryEnergy atTop (𝓝 ℓ) :=
    tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi hDeriv hInt
  refine ⟨ℓ, C, hC, hB, fun x hx => ?_⟩
  have hxPos : 0 < x := zero_lt_one.trans_le hx
  have hsub : Ioi x ⊆ Ioi (1 : ℝ) := Ioi_subset_Ioi hx
  have hInt' := hInt.mono_set hsub
  have hDomInt' := hDomInt.mono_set hsub
  have hDiff := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t ht => hasDerivAt_correctedAiryEnergy (hxPos.trans_le ht)) hInt' hLim
  rw [abs_sub_comm, ← hDiff, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ t in Ioi x, ‖correctedAiryEnergyDerivative t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi x, C * energyTailWeight t := by
      apply integral_mono_ae hInt'.norm hDomInt'
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := x))] with t ht
      exact hNorm (hx.trans (le_of_lt ht))
    _ = _ := by rw [integral_const_mul, integral_Ioi_energyTailWeight hxPos]

/-- The negative Airy diagonal has a square-root leading term with inverse-linear error.
The leading coefficient is identified separately by the Gaussian Airy pairing. -/
theorem airyKernel_negative_diag_asymptotic :
    ∃ ℓ C : ℝ, 0 ≤ C ∧ ∀ x ≥ 1, |airyKernel (-x) (-x) - ℓ * Real.sqrt x| ≤ C / x := by
  obtain ⟨ℓ, C, hC, hB, hError⟩ := correctedAiryEnergy_approaches_limit
  refine ⟨ℓ, 2 * C / 3, by positivity, fun x hx => ?_⟩
  have hPos : 0 < x := zero_lt_one.trans_le hx
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hPos
  have hEnergy : 3 / 4 * normalizedAiryEnergy x ≤ C :=
    (correctedAiryEnergy_bounds hx).1.trans (hB x hx)
  have hCross : |airyCrossTerm x| ≤ 2 * C / 3 := by
    linarith only [hEnergy, abs_airyCrossTerm_le hPos]
  have hDiag : airyKernel (-x) (-x) = Real.sqrt x * normalizedAiryEnergy x := by
    rw [airyKernel_diag, normalizedAiryEnergy]
    field_simp
    nlinarith only [Real.sq_sqrt hPos.le]
  have hErrE : |normalizedAiryEnergy x - ℓ| ≤ (2 * C / 3) / Real.sqrt x ^ 3 := by
    have hDec : normalizedAiryEnergy x - ℓ =
        (correctedAiryEnergy x - ℓ) + airyCrossTerm x / (2 * Real.sqrt x ^ 3) := by
      unfold correctedAiryEnergy
      ring
    rw [hDec]
    calc
      _ ≤ |correctedAiryEnergy x - ℓ| + |airyCrossTerm x / (2 * Real.sqrt x ^ 3)| := abs_add_le _ _
      _ ≤ C * energyWeightExponent x + (2 * C / 3) / (2 * Real.sqrt x ^ 3) := by
        gcongr
        · exact hError x hx
        · rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt x ^ 3)]
          exact div_le_div_of_nonneg_right hCross (by positivity)
      _ = _ := by unfold energyWeightExponent; ring
  rw [hDiag, mul_comm ℓ, ← mul_sub, abs_mul, abs_of_pos hs]
  calc
    _ ≤ Real.sqrt x * ((2 * C / 3) / Real.sqrt x ^ 3) := mul_le_mul_of_nonneg_left hErrE hs.le
    _ = 2 * C / 3 / x := by
      calc
        _ = 2 * C / 3 / (Real.sqrt x ^ 2) := by field_simp
        _ = _ := by rw [Real.sq_sqrt hPos.le]

/-- The product of the Airy function and its derivative stays bounded on the negative tail. -/
theorem ai_mul_aiPrime_bounded_negative :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≥ 1, |ai (-x) * aiPrime (-x)| ≤ C := by
  obtain ⟨C, hC, hB⟩ := correctedAiryEnergy_bounded
  refine ⟨2 * C / 3, by positivity, fun x hx => ?_⟩
  have hEnergy : 3 / 4 * normalizedAiryEnergy x ≤ C :=
    (correctedAiryEnergy_bounds hx).1.trans (hB x hx)
  change |airyCrossTerm x| ≤ _
  linarith only [hEnergy, abs_airyCrossTerm_le (zero_lt_one.trans_le hx)]

/-- Bounds on the two squares and the diagonal at negative spatial arguments. -/
theorem ai_aiPrime_sq_negative_bounds :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ≥ 1,
      ai (-x) ^ 2 ≤ M / Real.sqrt x ∧
      aiPrime (-x) ^ 2 ≤ M * Real.sqrt x ∧
      airyKernel (-x) (-x) ≤ M * Real.sqrt x := by
  obtain ⟨C, hC, hB⟩ := correctedAiryEnergy_bounded
  refine ⟨4 * C / 3, by positivity, fun x hx => ?_⟩
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 (zero_lt_one.trans_le hx)
  have hE : normalizedAiryEnergy x ≤ 4 * C / 3 := by
    linarith [(correctedAiryEnergy_bounds hx).1.trans (hB x hx)]
  have hS := Real.sq_sqrt (zero_le_one.trans hx)
  unfold normalizedAiryEnergy at hE
  refine ⟨(le_div_iff₀ hs).2 ?_, (div_le_iff₀ hs).1 ?_, ?_⟩
  · have h := div_nonneg (sq_nonneg (aiPrime (-x))) hs.le
    nlinarith
  · have h := mul_nonneg hs.le (sq_nonneg (ai (-x)))
    linarith
  · have hd : airyKernel (-x) (-x) =
        (aiPrime (-x) ^ 2 / Real.sqrt x + Real.sqrt x * ai (-x) ^ 2) * Real.sqrt x := by
      rw [airyKernel_diag]
      field_simp
      nlinarith only [hS]
    rw [hd]
    exact mul_le_mul_of_nonneg_right hE hs.le

end

end AggarwalHuang

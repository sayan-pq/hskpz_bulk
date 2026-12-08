import SixVertexJams.WitnessWindowConsequence
import SixVertexJams.TangentRateEndpoints

namespace SixVertexJams.WindowLowerTail

open Set Spectral
open scoped BigOperators

noncomputable section

private theorem exists_uniform_arcticGraph_slope_range (P : Parameters) {a b : ℝ}
    (hab : a ≤ b) (hSub : Icc a b ⊆ arcticHeightRange P) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∀ y ∈ Icc a b, deriv (arcticGraph P) y ∈ Icc α β := by
  let v := deriv (arcticGraph P)
  have hC : ContinuousOn v (Icc a b) := fun y hy =>
    (analyticAt_arcticGraph P (hSub hy)).deriv.continuousAt.continuousWithinAt
  obtain ⟨ymin, hymin, hlo⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hC
  obtain ⟨ymax, hymax, hhi⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hC
  have hPos (y : ℝ) (hy : y ∈ Icc a b) : 0 < v y := by
    dsimp only [v]
    rw [(hasDerivAt_arcticGraph P (hSub hy)).deriv, stepMean_eq_rowSlope]
    exact rowSlope_pos (pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _) (curveTiltAtHeight_pos P (hSub hy))
  exact ⟨v ymin, v ymax, hPos _ hymin, hPos _ hymax, fun y hy => ⟨hlo hy, hhi hy⟩⟩

/-- Proposition 5.7 from the window-witness bound of Proposition 5.4. The
larger compact height interval supplies the two witness windows. The result
includes small deviations, windows displaced by rounding, and the full
upper range of possible deviations. -/
theorem exists_arctic_singleRow_lower_tail_on_compact (P : Parameters)
    {A B a b Aw Cw cw : ℝ} (hAa : A < a) (hab : a ≤ b) (hbB : b < B)
    (hI : Icc A B ⊆ arcticHeightRange P) (hAw : 0 < Aw) (hCw : 0 < Cw) (hcw : 0 < cw)
    (hWitness : ∀ (N : ℕ) (y m Q : ℝ), y ∈ Icc A B → 1 ≤ m → 1 ≤ Q → Q ^ 3 = N →
      probabilityOnConfigurations P.weights (arcticWitnessFailure P (N := N) y Aw m Q) ≤
        Cw * Real.exp (-cw * (m * Real.sqrt m))) :
    ∃ C > 0, ∃ c > 0, ∀ (N s : ℕ) (y M Q : ℝ),
      0 < s → s ≤ N → y ∈ Icc a b → |(s : ℝ) - (N : ℝ) * y| ≤ 1 →
      0 ≤ M → 1 ≤ Q → Q ^ 3 = N →
      probabilityOnConfigurations P.weights (fun σ : Configuration N =>
        (outerPosition σ s : ℝ) ≤ (N : ℝ) * arcticGraph P y - M * Q) ≤
          C * Real.exp (-c * (M * Real.sqrt M)) := by
  have hSub : Icc a b ⊆ Icc A B := fun _ h => ⟨hAa.le.trans h.1, h.2.trans hbB.le⟩
  obtain ⟨α, β, hα, hβ, hSlope⟩ := exists_uniform_arcticGraph_slope_range P hab (hSub.trans hI)
  obtain ⟨K, hK, hCurvature⟩ := Probe.exists_uniform_abs_arcticGraph_second_derivative P
    (hAa.le.trans (hab.trans hbB.le)) hI
  let ρ := 1 / (4 * (12 * K * Aw ^ 2 + 1))
  have hρ : 0 < ρ := by positivity
  have hLoss : (12 * K * Aw ^ 2 + 1) * ρ ≤ 1 / 4 := by
    have hDen : 0 < 12 * K * Aw ^ 2 + 1 := by positivity
    dsimp only [ρ]
    apply le_of_eq
    field_simp [hDen.ne']
  let δ := min (a - A) (B - b)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hAa) (sub_pos.mpr hbB)
  let u := δ / (3 * Aw * Real.sqrt ρ)
  have hu : 0 < u := by positivity
  let U := u ^ 2
  have hU : 0 < U := by positivity
  let f : ℝ := min (1 / 2) U
  have hf : 0 < f := lt_min (by norm_num) hU
  have hf₁ : f ≤ 1 / 2 := min_le_left _ _
  have hf₂ : f ≤ U := min_le_right _ _
  let d₀ := max 1 (1 / (2 * α))
  have hd₀ : 0 < d₀ := zero_lt_one.trans_le (le_max_left _ _)
  let m₀ := max 8 (max (1 / ρ) ((d₀ / Aw) ^ 2 / ρ))
  have hm₀ : 8 ≤ m₀ := le_max_left _ _
  have hm₁ : 1 / ρ ≤ m₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hm₂ : (d₀ / Aw) ^ 2 / ρ ≤ m₀ := (le_max_right _ _).trans (le_max_right _ _)
  let M₀ := max (2 * β) (m₀ / f)
  have hM₀ : 0 < M₀ := (by positivity : 0 < 2 * β).trans_le (le_max_left _ _)
  obtain ⟨C, hC, c, hc, hCore⟩ := exists_arctic_singleRow_lower_tail_of_witnessWindow P hI
    hCurvature hK.le hα hAw hρ hU hCw hcw hLoss hWitness (β := β)
  let c₀ := c * f * Real.sqrt f
  have hc₀ : 0 < c₀ := by positivity
  let C₀ := max C (Real.exp (c₀ * (M₀ * Real.sqrt M₀)))
  have hC₀ : 0 < C₀ := hC.trans_le (le_max_left _ _)
  refine ⟨C₀, hC₀, c₀, hc₀, ?_⟩
  intro N s y M Q hs hsN hy hRound hM hQ hCube
  have hN := hs.trans_le hsN
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  let E (σ : Configuration N) : Prop :=
    (outerPosition σ s : ℝ) ≤ (N : ℝ) * arcticGraph P y - M * Q
  change probabilityOnConfigurations P.weights E ≤ _
  by_cases hSmall : M < M₀
  · refine (probabilityOnConfigurations_le_one P.weights E).trans ?_
    have hM' : M * Real.sqrt M ≤ M₀ * Real.sqrt M₀ :=
      mul_le_mul hSmall.le (Real.sqrt_le_sqrt hSmall.le) (Real.sqrt_nonneg _) hM₀.le
    calc
      1 ≤ Real.exp (c₀ * (M₀ * Real.sqrt M₀) + -c₀ * (M * Real.sqrt M)) :=
        Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left hM' hc₀.le])
      _ = Real.exp (c₀ * (M₀ * Real.sqrt M₀)) * Real.exp (-c₀ * (M * Real.sqrt M)) :=
        Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
  push_neg at hSmall
  by_cases hLarge : Q ^ 2 < M
  · have hImpossible (σ : Configuration N) : ¬E σ := by
      have hPos : (1 : ℝ) ≤ (outerPosition σ s : ℝ) := by
        exact_mod_cast one_le_outerPosition σ ⟨hs, hsN⟩
      have hG := Probe.arcticGraph_lt_one P (hI (hSub hy))
      have hGX := mul_lt_mul_of_pos_left hG hNR
      have hQX := mul_lt_mul_of_pos_right hLarge hQpos
      rw [← pow_succ Q 2, hCube] at hQX
      unfold E
      linarith
    rw [probabilityOnConfigurations_eq_zero _ _ hImpossible]
    positivity
  push_neg at hLarge
  let m := f * M
  have hmPos : 0 < m := mul_pos hf (hM₀.trans_le hSmall)
  have hm : m₀ ≤ m := by
    have h := (le_max_right (2 * β) (m₀ / f)).trans hSmall
    exact (by simpa [m, mul_comm] using (div_le_iff₀ hf).mp h)
  have hMix : 1 ≤ ρ * m := by
    rw [mul_comm]
    exact (div_le_iff₀ hρ).mp (hm₁.trans hm)
  have h8 : 8 ≤ m * Q := by
    calc
      _ ≤ m := hm₀.trans hm
      _ = m * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hQ hmPos.le
  have hCap : m ≤ U * Q ^ 2 := mul_le_mul hf₂ hLarge hM hU.le
  let d := Aw * Real.sqrt (ρ * m) * Q ^ 2
  have h1Q2 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ
  have hLower : d₀ ≤ d := by
    have hSq : (d₀ / Aw) ^ 2 ≤ ρ * m := by
      rw [mul_comm]
      exact (div_le_iff₀ hρ).mp (hm₂.trans hm)
    have hRoot : d₀ / Aw ≤ Real.sqrt (ρ * m) := by
      apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      simpa only [Real.sq_sqrt (by positivity : 0 ≤ ρ * m)] using hSq
    have hProd := (div_le_iff₀ hAw).mp hRoot
    calc
      _ ≤ Aw * Real.sqrt (ρ * m) := by linarith only [hProd]
      _ = Aw * Real.sqrt (ρ * m) * 1 := by ring
      _ ≤ d := mul_le_mul_of_nonneg_left h1Q2 (by positivity)
  have hd : 1 ≤ d := (le_max_left _ _).trans hLower
  have hLong : 1 ≤ 2 * α * d := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < 2 * α)).mp ((le_max_right _ _).trans hLower)
  have hDisplacement : 3 * d / (N : ℝ) ≤ δ := by
    have hRoot : Real.sqrt m ≤ u * Q := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt hmPos.le]
      exact hCap
    have hEq : 3 * d / (N : ℝ) = (3 * Aw * Real.sqrt ρ) * Real.sqrt m / Q := by
      dsimp only [d]
      rw [Real.sqrt_mul hρ.le, ← hCube]
      field_simp [hQpos.ne']
    rw [hEq]
    apply (div_le_iff₀ hQpos).2
    have hh : (3 * Aw * Real.sqrt ρ) * u = δ := by
      dsimp only [u]
      field_simp
    exact (mul_le_mul_of_nonneg_left hRoot (by positivity)).trans_eq (by rw [← mul_assoc, hh])
  have hDisp0 : 0 ≤ 3 * d / (N : ℝ) := by positivity
  have hLeft : y - 3 * d / (N : ℝ) ∈ Icc A B := by
    refine ⟨?_, ?_⟩
    · linarith only [hy.1, hDisplacement, show δ ≤ a - A from min_le_left _ _]
    · linarith only [hy.2, hbB, hDisp0]
  have hRight : y + 3 * d / (N : ℝ) ∈ Icc A B := by
    refine ⟨?_, ?_⟩
    · linarith only [hy.1, hAa, hDisp0]
    · linarith only [hy.2, hDisplacement, show δ ≤ B - b from min_le_right _ _]
  have hV := hSlope y hy
  have hCore' := hCore N s y m Q hN (hSub hy) hV hMix hQ hCube h8 hCap hRound hd hLong hLeft hRight
  refine (probabilityOnConfigurations_mono P.weights (F := fun σ : Configuration N =>
    (outerPosition σ s : ℝ) ≤ graphTangentOnLattice P N y s - m * Q) ?_).trans (hCore'.trans ?_)
  · intro σ hσ
    have hMβ : 2 * β ≤ M := (le_max_left _ _).trans hSmall
    have hmLe : m ≤ M / 2 := by
      calc
        m ≤ (1 / 2 : ℝ) * M := mul_le_mul_of_nonneg_right hf₁ hM
        _ = _ := by ring
    have hGap : β ≤ (M - m) * Q := by
      calc
        _ ≤ M - m := by linarith
        _ = (M - m) * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hQ (by linarith)
    let v := deriv (arcticGraph P) y
    have h₁ : -(v * 1) ≤ v * ((s : ℝ) - (N : ℝ) * y) := by
      simpa only [mul_neg] using mul_le_mul_of_nonneg_left (abs_le.mp hRound).1 (hα.le.trans hV.1)
    have h₂ : v ≤ β := hV.2
    rw [graphTangentOnLattice_affine P hN]
    change (outerPosition σ s : ℝ) ≤ (N : ℝ) * arcticGraph P y - v * ((N : ℝ) * y) + v * s - m * Q
    change (outerPosition σ s : ℝ) ≤ (N : ℝ) * arcticGraph P y - M * Q at hσ
    nlinarith only [hσ, hGap, h₁, h₂]
  · have hExponent : -c * (m * Real.sqrt m) = -c₀ * (M * Real.sqrt M) := by
      dsimp only [m, c₀]
      rw [Real.sqrt_mul hf.le]
      ring
    rw [hExponent]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)

end

end SixVertexJams.WindowLowerTail

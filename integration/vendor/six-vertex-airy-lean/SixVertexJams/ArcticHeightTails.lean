import SixVertexJams.SingleRowLowerTail
import SixVertexJams.MaximumDeviation

namespace SixVertexJams.WindowLowerTail

open Set Spectral

noncomputable section

theorem cubeRoot_of_positive_nat {N : ℕ} (hN : 0 < N) :
    let Q := (N : ℝ) ^ (1 / 3 : ℝ)
    1 ≤ Q ∧ Q ^ 3 = N := by
  intro Q
  have hR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨Real.one_le_rpow hR (by norm_num), ?_⟩
  dsimp only [Q]
  rw [Probe.pow_one_third_mul (by positivity) 3]
  norm_num

theorem mul_sqrt_eq_rpow_three_halves {M : ℝ} (hM : 0 ≤ M) :
    M * Real.sqrt M = M ^ (3 / 2 : ℝ) := by
  have h := Probe.pow_sqrt hM 3
  norm_num at h
  rw [← h, pow_succ, Real.sq_sqrt hM]

private theorem tilt_mem_compact_interval (P : Parameters) {a b : ℝ} (hab : a ≤ b)
    (hI : Icc a b ⊆ arcticHeightRange P) :
    let l := curveTiltAtHeight P a
    let r := curveTiltAtHeight P b
    0 < l ∧ l ≤ r ∧ ∀ y ∈ Icc a b, curveTiltAtHeight P y ∈ Icc l r := by
  intro l r
  have ha := hI (left_mem_Icc.mpr hab)
  have hb := hI (right_mem_Icc.mpr hab)
  let hMono := (curveTiltAtHeight_strictMonoOn P).monotoneOn
  refine ⟨curveTiltAtHeight_pos P ha, hMono ha hb hab, ?_⟩
  intro y hy
  exact ⟨hMono ha (hI hy) hy.1, hMono (hI hy) hb hy.2⟩

theorem upperTailProbability_eq_oneBased {n : ℕ} (W : Weights) (j : Fin (n + 1)) (L : ℝ) :
    Probe.upperTailProbability W j L = probabilityOnConfigurations W
      (fun σ : Configuration (n + 1) => L ≤ (outerPosition σ (j.val + 1) : ℝ)) := by
  classical
  rw [probabilityOnConfigurations_eq_sum]
  simp only [Probe.upperTailProbability, outerPosition_eq_exitPosition]

private theorem prob_above_le_pathTail {n : ℕ} (W : Weights) (j : Fin (n + 1))
    (L : ℝ) (f : Fin (n + 1) → ℝ) (h : f j ≤ L) :
    probabilityOnConfigurations W (fun σ : Configuration (n + 1) =>
      L ≤ (outerPosition σ (j.val + 1) : ℝ)) ≤ Probe.pathTailProbability W f := by
  classical
  rw [show Probe.pathTailProbability W f = probabilityOnConfigurations W
      (fun σ : Configuration (n + 1) => ∃ i, f i ≤ (Probe.exitPosition σ i : ℝ)) by
    rw [probabilityOnConfigurations_eq_sum]
    rfl]
  apply probabilityOnConfigurations_mono
  intro σ hσ
  rw [outerPosition_eq_exitPosition] at hσ
  exact ⟨j, h.trans hσ⟩

/-- The sharp upper-tail estimate of Theorem 1.5 at the physical row
`j.val + 1`, with (y=(j.val+1)/N). -/
theorem exists_arctic_row_moderate_deviation (P : Parameters)
    {a b : ℝ} (hab : a ≤ b) (hI : Icc a b ⊆ arcticHeightRange P) :
    ∃ C > 0, ∃ ε > 0, ∀ (n : ℕ) (j : Fin (n + 1)) (M : ℝ),
      let y := ((j.val + 1 : ℕ) : ℝ) / (n + 1 : ℝ)
      let χ := arcticPhaseScale P (curveTiltAtHeight P y)
      y ∈ Icc a b → 0 < M → M ≤ ε * (n + 1 : ℝ) ^ (2 / 3 : ℝ) →
      probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
        (n + 1 : ℝ) * arcticGraph P y + χ * M * (n + 1 : ℝ) ^ (1 / 3 : ℝ) ≤
          (outerPosition σ (j.val + 1) : ℝ)) ≤
        (1 + C * Real.sqrt M / (n + 1 : ℝ) ^ (1 / 3 : ℝ)) *
          Real.exp (-(4 / 3 : ℝ) * M ^ (3 / 2 : ℝ) +
            C * M ^ (5 / 2 : ℝ) / (n + 1 : ℝ) ^ (2 / 3 : ℝ)) := by
  obtain ⟨ha, hab', hT⟩ := tilt_mem_compact_interval P hab hI
  obtain ⟨C, ε, hC, hε, h⟩ := Probe.upperTailProbability_moderateDeviation P ha hab'
  refine ⟨C, hC, ε, hε, ?_⟩
  intro n j M y χ hy hM hRange
  let u := curveTiltAtHeight P y
  have hY : curveHeightAtTilt P u = y := curveHeightAtTilt_curveTiltAtHeight P (hI hy)
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hEq : (n + 1 : ℝ) * y = (j.val : ℝ) + 1 := by
    dsimp only [y]
    push_cast
    field_simp
  have hj : (j.val : ℝ) ≤ (n + 1 : ℝ) * curveHeightAtTilt P u := by
    rw [hY, hEq]
    linarith
  rw [← upperTailProbability_eq_oneBased]
  exact h n u M (hT y hy) hM hRange j hj

/-- Uniform upper tail in the unnormalized cube-root units of Theorem 1.5. -/
theorem exists_arctic_row_upper_tail (P : Parameters)
    {a b : ℝ} (hab : a ≤ b) (hI : Icc a b ⊆ arcticHeightRange P) :
    ∃ C > 0, ∃ c > 0, ∀ (n : ℕ) (j : Fin (n + 1)) (M : ℝ),
      let y := ((j.val + 1 : ℕ) : ℝ) / (n + 1 : ℝ)
      let Q := (n + 1 : ℝ) ^ (1 / 3 : ℝ)
      y ∈ Icc a b → 0 ≤ M →
      probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
        (n + 1 : ℝ) * arcticGraph P y + M * Q ≤ (outerPosition σ (j.val + 1) : ℝ)) ≤
        C * Real.exp (-c * (M * Real.sqrt M)) := by
  let l := curveTiltAtHeight P a
  let r := curveTiltAtHeight P b
  obtain ⟨hl, hlr, hT⟩ := tilt_mem_compact_interval P hab hI
  have hχC : ContinuousOn (arcticPhaseScale P) (Icc l r) :=
    fun u hu => (continuousAt_arcticPhaseScale P (hl.trans_le hu.1)).continuousWithinAt
  obtain ⟨w, hw, hMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlr) hχC
  let H := arcticPhaseScale P w
  have hH : 0 < H := arcticPhaseScale_pos P (hl.trans_le hw.1)
  obtain ⟨C, c, hC, hc, hTail⟩ := Probe.pathTailProbability_maximumDeviation P hl hlr
  refine ⟨C, hC, c / H / Real.sqrt H, by positivity, ?_⟩
  intro n j M y Q hy hM
  let u := curveTiltAtHeight P y
  have hu := hT y hy
  have hY : curveHeightAtTilt P u = y := curveHeightAtTilt_curveTiltAtHeight P (hI hy)
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hEq : (n + 1 : ℝ) * y = (j.val : ℝ) + 1 := by
    dsimp only [y]
    push_cast
    field_simp
  have hv : 0 ≤ stepMean P.weights u := by
    rw [stepMean_eq_rowSlope]
    exact (rowSlope_pos (pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _) (hl.trans_le hu.1)).le
  let m := M / H
  have hm : 0 ≤ m := by positivity
  have hScale : Q = (n + 1 : ℝ) ^ (1 / 3 : ℝ) := rfl
  have hQ : 0 < Q := by positivity
  apply (prob_above_le_pathTail P.weights j _ _ ?_).trans
  · have hD := hTail n u m hu hm
    rw [← mul_sqrt_eq_rpow_three_halves hm] at hD
    refine hD.trans_eq ?_
    congr 2
    dsimp only [m]
    rw [Real.sqrt_div hM]
    ring
  · unfold Probe.discreteArcticTangent
    rw [hY, hEq]
    have hχ : arcticPhaseScale P u * m ≤ M := by
      calc
        _ ≤ H * m := mul_le_mul_of_nonneg_right (hMax hu) hm
        _ = _ := by dsimp only [m]; field_simp
    have hRes := mul_le_mul_of_nonneg_right hχ hQ.le
    rw [← hScale]
    change (n + 1 : ℝ) * arcticGraph P y +
      stepMean P.weights u * ((j.val : ℝ) - ((j.val : ℝ) + 1)) +
      arcticPhaseScale P u * m * Q ≤ _
    nlinarith only [hv, hRes]

/-- The two-sided height bound of Theorem 1.5, from the uniform witness
estimate on the larger compact height interval. -/
theorem exists_arctic_row_twoSided_tail_of_witness (P : Parameters)
    {A B a b Aw Cw cw : ℝ} (hAa : A < a) (hab : a ≤ b) (hbB : b < B)
    (hI : Icc A B ⊆ arcticHeightRange P) (hAw : 0 < Aw) (hCw : 0 < Cw) (hcw : 0 < cw)
    (hWitness : ∀ (N : ℕ) (y m Q : ℝ), y ∈ Icc A B → 1 ≤ m → 1 ≤ Q → Q ^ 3 = N →
      probabilityOnConfigurations P.weights (arcticWitnessFailure P (N := N) y Aw m Q) ≤
        Cw * Real.exp (-cw * (m * Real.sqrt m))) :
    ∃ C > 0, ∃ c > 0, ∀ (n : ℕ) (j : Fin (n + 1)) (M : ℝ),
      let y := ((j.val + 1 : ℕ) : ℝ) / (n + 1 : ℝ)
      let Q := (n + 1 : ℝ) ^ (1 / 3 : ℝ)
      y ∈ Icc a b → 0 ≤ M →
      probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
        M * Q ≤ |(outerPosition σ (j.val + 1) : ℝ) - (n + 1 : ℝ) * arcticGraph P y|) ≤
        C * Real.exp (-c * (M * Real.sqrt M)) := by
  have hSub : Icc a b ⊆ arcticHeightRange P :=
    fun _ h => hI ⟨hAa.le.trans h.1, h.2.trans hbB.le⟩
  obtain ⟨C₁, hC₁, c₁, hc₁, hUpper⟩ := exists_arctic_row_upper_tail P hab hSub
  obtain ⟨C₂, hC₂, c₂, hc₂, hLower⟩ := exists_arctic_singleRow_lower_tail_on_compact P hAa hab hbB
    hI hAw hCw hcw hWitness
  let c := min c₁ c₂
  refine ⟨C₁ + C₂, by positivity, c, lt_min hc₁ hc₂, ?_⟩
  intro n j M y Q hy hM
  obtain ⟨hQ, hQ3⟩ := cubeRoot_of_positive_nat (Nat.succ_pos n)
  have hRound : |((j.val + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * y| ≤ 1 := by
    have hY : ((n + 1 : ℕ) : ℝ) * y = ((j.val + 1 : ℕ) : ℝ) := by
      dsimp only [y]
      push_cast
      field_simp
    rw [hY, sub_self, abs_zero]
    norm_num
  have hu := hUpper n j M hy hM
  have hl := hLower (n + 1) (j.val + 1) y M Q (Nat.succ_pos _) j.isLt hy hRound hM
    (by simpa only [Q, Nat.cast_add, Nat.cast_one, Nat.cast_succ] using hQ)
    (by simpa only [Q, Nat.cast_add, Nat.cast_one, Nat.cast_succ] using hQ3)
  let upper (σ : Configuration (n + 1)) : Prop :=
    (n + 1 : ℝ) * arcticGraph P y + M * Q ≤ (outerPosition σ (j.val + 1) : ℝ)
  let lower (σ : Configuration (n + 1)) : Prop :=
    (outerPosition σ (j.val + 1) : ℝ) ≤ (n + 1 : ℝ) * arcticGraph P y - M * Q
  refine (probabilityOnConfigurations_mono P.weights (F := fun σ => upper σ ∨ lower σ) ?_).trans
    ((probabilityOnConfigurations_or_le P.weights upper lower).trans ?_)
  · intro σ hσ
    rcases le_total 0 ((outerPosition σ (j.val + 1) : ℝ) - (n + 1 : ℝ) * arcticGraph P y) with h | h
    · rw [abs_of_nonneg h] at hσ
      exact Or.inl (by unfold upper; linarith)
    · rw [abs_of_nonpos h] at hσ
      exact Or.inr (by unfold lower; linarith)
  · have hE (d : ℝ) (hd : c ≤ d) :
        Real.exp (-d * (M * Real.sqrt M)) ≤ Real.exp (-c * (M * Real.sqrt M)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) (by positivity))
    have h₁ := hu.trans (mul_le_mul_of_nonneg_left (hE c₁ (min_le_left _ _)) hC₁.le)
    have h₂ := hl.trans (mul_le_mul_of_nonneg_left (hE c₂ (min_le_right _ _)) hC₂.le)
    rw [add_mul]
    exact add_le_add h₁ (by push_cast at h₂; exact h₂)

end

end SixVertexJams.WindowLowerTail

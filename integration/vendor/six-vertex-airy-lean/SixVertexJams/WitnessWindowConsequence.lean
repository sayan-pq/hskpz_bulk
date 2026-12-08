import SixVertexJams.WindowLowerTailTransfer
import SixVertexJams.WitnessWindowGeometry

namespace SixVertexJams.WindowLowerTail

open Set Spectral
open scoped BigOperators

noncomputable section

theorem probabilityOnConfigurations_mono {N : ℕ} (W : Weights) {E F : Configuration N → Prop}
    (h : ∀ σ, E σ → F σ) : probabilityOnConfigurations W E ≤ probabilityOnConfigurations W F := by
  classical
  rw [probabilityOnConfigurations_eq_sum, probabilityOnConfigurations_eq_sum]
  apply Finset.sum_le_sum
  intro σ _
  by_cases hE : E σ
  · simp [hE, h σ hE]
  · by_cases hF : F σ <;> simp [hE, hF, (Configuration.probability_pos W σ).le]

theorem probabilityOnConfigurations_or_le {N : ℕ} (W : Weights) (E F : Configuration N → Prop) :
    probabilityOnConfigurations W (fun σ => E σ ∨ F σ) ≤
      probabilityOnConfigurations W E + probabilityOnConfigurations W F := by
  classical
  rw [probabilityOnConfigurations_eq_sum, probabilityOnConfigurations_eq_sum,
    probabilityOnConfigurations_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro σ _
  by_cases hE : E σ <;> by_cases hF : F σ <;>
    simp [hE, hF, (Configuration.probability_pos W σ).le]

theorem probabilityOnConfigurations_le_one {N : ℕ} (W : Weights) (E : Configuration N → Prop) :
    probabilityOnConfigurations W E ≤ 1 := by
  classical
  rw [probabilityOnConfigurations_eq_sum, ← Configuration.sum_probability N W]
  apply Finset.sum_le_sum
  intro σ _
  split
  · exact le_rfl
  · exact (Configuration.probability_pos W σ).le

theorem probabilityOnConfigurations_eq_zero {N : ℕ} (W : Weights) (E : Configuration N → Prop)
    (hE : ∀ σ, ¬E σ) : probabilityOnConfigurations W E = 0 := by
  classical
  simp [probabilityOnConfigurations_eq_sum, hE]

theorem one_le_outerPosition {N : ℕ} (σ : Configuration N) {s : ℕ}
    (hs : 0 < s ∧ s ≤ N) : 1 ≤ outerPosition σ s := by
  rw [outerPosition, dif_pos hs]
  omega

/-- The tangent to the arctic graph in lattice coordinates. -/
def graphTangentOnLattice (P : Parameters) (N : ℕ) (y r : ℝ) : ℝ :=
  (N : ℝ) * Probe.graphTangentAt P y (r / N)

theorem graphTangentOnLattice_affine (P : Parameters) {N : ℕ} (hN : 0 < N) (y r : ℝ) :
    graphTangentOnLattice P N y r =
      ((N : ℝ) * arcticGraph P y - deriv (arcticGraph P) y * ((N : ℝ) * y)) +
        deriv (arcticGraph P) y * r := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold graphTangentOnLattice Probe.graphTangentAt
  field_simp
  ring

/-- Failure of the witness in the prescribed window of Proposition 5.4. -/
def arcticWitnessFailure (P : Parameters) {N : ℕ} (y A m Q : ℝ) (σ : Configuration N) : Prop :=
  ∀ r ∈ windowRows N ((N : ℝ) * y) (A * Real.sqrt m * Q ^ 2),
    (outerPosition σ r : ℝ) < graphTangentOnLattice P N y r - m * Q

/-- Failure of a shifted window at the central tangent level implies failure
at the nearby tangent level when the curvature loss fits in the threshold. -/
theorem arcticWitnessFailure_of_affineFailure (P : Parameters)
    {N : ℕ} (hN : 0 < N) {B₀ B₁ K y w A m Q M : ℝ}
    (hI : Icc B₀ B₁ ⊆ arcticHeightRange P)
    (hK : ∀ t ∈ Icc B₀ B₁, |deriv (deriv (arcticGraph P)) t| ≤ K)
    (hK0 : 0 ≤ K) (hA : 0 ≤ A) (hm : 0 ≤ m) (hQ : 0 ≤ Q) (hCube : Q ^ 3 = N)
    (hy : y ∈ Icc B₀ B₁) (hw : w ∈ Icc B₀ B₁)
    (hSep : |w - y| ≤ 3 * (A * Real.sqrt m * Q ^ 2 / N))
    (hLoss : (12 * K * A ^ 2 + 1) * m ≤ M / 4)
    (σ : Configuration N)
    (hFail : ∀ r ∈ windowRows N ((N : ℝ) * w) (A * Real.sqrt m * Q ^ 2),
      (outerPosition σ r : ℝ) < graphTangentOnLattice P N y r - M * Q / 4) :
    arcticWitnessFailure P w A m Q σ := by
  intro r hr
  let d := A * Real.sqrt m * Q ^ 2
  have hd : 0 ≤ d := by positivity
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hRT : |(r : ℝ) / N - w| ≤ d / N := by
    have hEq : (r : ℝ) / N - w = ((r : ℝ) - (N : ℝ) * w) / N := by
      field_simp
    rw [hEq, abs_div, abs_of_pos hNR]
    exact div_le_div_of_nonneg_right (mem_windowRows.mp hr).2 hNR.le
  have hNear := Probe.graphTangentAt_nearby_abs_le P hI hK hK0 (div_nonneg hd hNR.le) hy hw hSep hRT
  have hNear' : |graphTangentOnLattice P N w r - graphTangentOnLattice P N y r| ≤
      12 * K * A ^ 2 * m * Q := by
    unfold graphTangentOnLattice
    rw [← mul_sub, abs_mul, abs_of_pos hNR]
    apply (mul_le_mul_of_nonneg_left hNear hNR.le).trans_eq
    dsimp only [d]
    have hQpos : 0 < Q := by
      by_contra! hh
      have h0 := le_antisymm hh hQ
      rw [h0] at hCube
      norm_num at hCube
      linarith
    have hRatio : A * Real.sqrt m * Q ^ 2 / (N : ℝ) = A * Real.sqrt m / Q := by
      rw [← hCube]
      field_simp [hQpos.ne']
    rw [hRatio, ← hCube]
    calc
      _ = 12 * K * A ^ 2 * Real.sqrt m ^ 2 * Q := by field_simp [hQpos.ne']
      _ = _ := by rw [Real.sq_sqrt hm]
  have hLoss' := mul_le_mul_of_nonneg_right hLoss hQ
  have hLow := hFail r hr
  linarith only [hLow, (abs_le.mp hNear').1, hLoss']

/-- Transfer the witness estimate at two nearby points to the central row in
the parameter range where both witness windows fit in the compact interval. -/
theorem exists_arctic_singleRow_lower_tail_of_witnessWindow (P : Parameters)
    {B₀ B₁ K α β A ρ U Cw cw : ℝ}
    (hI : Icc B₀ B₁ ⊆ arcticHeightRange P)
    (hK : ∀ t ∈ Icc B₀ B₁, |deriv (deriv (arcticGraph P)) t| ≤ K)
    (hK0 : 0 ≤ K) (hα : 0 < α) (hA : 0 < A) (hρ : 0 < ρ) (hU : 0 < U)
    (hCw : 0 < Cw) (hcw : 0 < cw) (hLoss : (12 * K * A ^ 2 + 1) * ρ ≤ 1 / 4)
    (hWitness : ∀ (N : ℕ) (y m Q : ℝ), y ∈ Icc B₀ B₁ → 1 ≤ m → 1 ≤ Q →
      Q ^ 3 = N → probabilityOnConfigurations P.weights (arcticWitnessFailure P (N := N) y A m Q) ≤
        Cw * Real.exp (-cw * (m * Real.sqrt m))) :
    ∃ C > 0, ∃ c > 0, ∀ (N s : ℕ) (y M Q : ℝ),
      let d := A * Real.sqrt (ρ * M) * Q ^ 2
      0 < N → y ∈ Icc B₀ B₁ → deriv (arcticGraph P) y ∈ Icc α β →
      1 ≤ ρ * M → 1 ≤ Q → Q ^ 3 = N → 8 ≤ M * Q → M ≤ U * Q ^ 2 →
      |(s : ℝ) - (N : ℝ) * y| ≤ 1 → 1 ≤ d → 1 ≤ 2 * α * d →
      y - 3 * d / N ∈ Icc B₀ B₁ → y + 3 * d / N ∈ Icc B₀ B₁ →
      probabilityOnConfigurations P.weights (fun σ : Configuration N =>
        (outerPosition σ s : ℝ) ≤ graphTangentOnLattice P N y s - M * Q) ≤
          C * Real.exp (-c * (M * Real.sqrt M)) := by
  obtain ⟨Cb, hCb, cb, hcb, hBridge⟩ := exists_twoWindow_singleRow_scaled P.weights
    P.weights_admissible hα (β := β) (L := 8 * A * Real.sqrt ρ) (U := U)
    (by positivity) hU
  let c := min cb (cw * ρ * Real.sqrt ρ)
  have hc₂ : 0 < cw * ρ * Real.sqrt ρ := by positivity
  have hc : 0 < c := lt_min hcb hc₂
  refine ⟨2 * Cw + Cb, by positivity, c, hc, ?_⟩
  intro N s y M Q d hN hy hv hm hQ hCube hMQ hRange hs hd hdLong hLeft hRight
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hM : 0 < M := by
    by_contra! h
    have h0 := mul_nonpos_of_nonneg_of_nonpos hρ.le h
    linarith
  have hQpos : 0 < Q := by linarith
  let H := offsetWindows N s ((N : ℝ) * y) d hs hd
  let m := ρ * M
  let v := deriv (arcticGraph P) y
  let a := (N : ℝ) * arcticGraph P y - v * ((N : ℝ) * y)
  let w₁ := y - 3 * d / N
  let w₂ := y + 3 * d / N
  have hAff (r : ℝ) : graphTangentOnLattice P N y r = a + v * r :=
    graphTangentOnLattice_affine P hN y r
  have hdR : d = A * Real.sqrt ρ * Real.sqrt M * Q ^ 2 := by
    dsimp only [d]
    rw [Real.sqrt_mul hρ.le]
    ring
  have hL : ∀ l ∈ H.left, ∀ r ∈ H.right,
      1 / ((r - l : ℕ) : ℝ) ≤ α / 2 ∧ ((r - l : ℕ) : ℝ) ≤
        (8 * A * Real.sqrt ρ) * Real.sqrt M * Q ^ 2 := by
    intro l hl r hr
    obtain ⟨hLo, hHi⟩ := offsetWindows_length hs hd hl hr
    constructor
    · have hn0 : 0 < ((r - l : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hLo
      apply (div_le_iff₀ hn0).mpr
      have hmul := mul_le_mul_of_nonneg_left hLo (show 0 ≤ α / 2 by positivity)
      nlinarith only [hdLong, hmul]
    · rw [hdR] at hHi
      convert hHi using 1; ring
  have hSmall : (12 * K * A ^ 2 + 1) * m ≤ M / 4 := by
    calc
      _ = ((12 * K * A ^ 2 + 1) * ρ) * M := by dsimp only [m]; ring
      _ ≤ (1 / 4) * M := mul_le_mul_of_nonneg_right hLoss hM.le
      _ = _ := by ring
  let bad₁ := fun σ : Configuration N => ∀ r ∈ H.left,
    ¬WitnessWindows.witness (a - M * Q / 4) v σ r
  let bad₂ := fun σ : Configuration N => ∀ r ∈ H.right,
    ¬WitnessWindows.witness (a - M * Q / 4) v σ r
  have hBad₁ : ∀ σ, bad₁ σ → arcticWitnessFailure P w₁ A m Q σ := by
    intro σ hσ
    have hCenter : (N : ℝ) * w₁ = (N : ℝ) * y - 3 * d := by
      dsimp only [w₁]
      field_simp
    apply arcticWitnessFailure_of_affineFailure P hN hI hK hK0 hA.le (by positivity) hQpos.le hCube hy hLeft
      (hLoss := hSmall) (σ := σ)
    · have hh : w₁ - y = -(3 * (d / (N : ℝ))) := by dsimp only [w₁]; ring
      rw [hh, abs_neg, abs_of_nonneg (by positivity)]
    · intro r hr
      change r ∈ windowRows N ((N : ℝ) * w₁) d at hr
      rw [hCenter] at hr
      have h := lt_of_not_ge (hσ r hr)
      rw [hAff]
      change (outerPosition σ r : ℝ) < a - M * Q / 4 + v * r at h
      linarith
  have hBad₂ : ∀ σ, bad₂ σ → arcticWitnessFailure P w₂ A m Q σ := by
    intro σ hσ
    have hCenter : (N : ℝ) * w₂ = (N : ℝ) * y + 3 * d := by
      dsimp only [w₂]
      field_simp
    apply arcticWitnessFailure_of_affineFailure P hN hI hK hK0 hA.le (by positivity) hQpos.le hCube hy hRight
      (hLoss := hSmall) (σ := σ)
    · have hh : w₂ - y = 3 * (d / (N : ℝ)) := by dsimp only [w₂]; ring
      rw [hh, abs_of_nonneg (by positivity)]
    · intro r hr
      change r ∈ windowRows N ((N : ℝ) * w₂) d at hr
      rw [hCenter] at hr
      have h := lt_of_not_ge (hσ r hr)
      rw [hAff]
      change (outerPosition σ r : ℝ) < a - M * Q / 4 + v * r at h
      linarith
  have hCommon : -cw * (m * Real.sqrt m) ≤ -c * (M * Real.sqrt M) := by
    dsimp only [m]
    rw [Real.sqrt_mul hρ.le]
    calc
      _ = -(cw * ρ * Real.sqrt ρ) * (M * Real.sqrt M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (by positivity)
  have hB₁ := (probabilityOnConfigurations_mono P.weights hBad₁).trans
    (hWitness N w₁ m Q hLeft hm hQ hCube)
  have hB₂ := (probabilityOnConfigurations_mono P.weights hBad₂).trans
    (hWitness N w₂ m Q hRight hm hQ hCube)
  simp only [hAff]
  refine (hBridge H a v M Q hv hM hQpos hMQ hRange hL).trans ?_
  have hExp := Real.exp_le_exp.mpr hCommon
  have hExpB : Real.exp (-cb * (M * Real.sqrt M)) ≤ Real.exp (-c * (M * Real.sqrt M)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (by positivity))
  calc
    _ ≤ (probabilityOnConfigurations P.weights bad₁ + probabilityOnConfigurations P.weights bad₂) +
          Cb * Real.exp (-cb * (M * Real.sqrt M)) :=
      add_le_add_right (probabilityOnConfigurations_or_le P.weights bad₁ bad₂) _
    _ ≤ (Cw * Real.exp (-c * (M * Real.sqrt M)) + Cw * Real.exp (-c * (M * Real.sqrt M))) +
          Cb * Real.exp (-c * (M * Real.sqrt M)) :=
      add_le_add (add_le_add (hB₁.trans (mul_le_mul_of_nonneg_left hExp hCw.le))
        (hB₂.trans (mul_le_mul_of_nonneg_left hExp hCw.le)))
        (mul_le_mul_of_nonneg_left hExpB hCb.le)
    _ = _ := by ring

end

end SixVertexJams.WindowLowerTail

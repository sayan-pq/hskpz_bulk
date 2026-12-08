import AggarwalHuang.DysonEmpiricalConvergence

/-!
# Stability of the square-root empirical hypotheses under particle perturbations
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped ENNReal

noncomputable section

theorem squareRootEdgeMeasure_real_Icc_eq {a b : ℝ} (hab : a ≤ b) :
    squareRootEdgeMeasure.real (Icc a b) = squareRootEdgeSurvival a-squareRootEdgeSurvival b := by
  have h := measure_mono (μ := squareRootEdgeMeasure) (Ici_subset_Ici.mpr hab)
  rw [squareRootEdgeMeasure_Ici,squareRootEdgeMeasure_Ici] at h
  have hNon : 0 ≤ squareRootEdgeSurvival a := by unfold squareRootEdgeSurvival; positivity
  have hAnti := (ENNReal.ofReal_le_ofReal_iff hNon).mp h
  rw [measureReal_def,squareRootEdgeMeasure_Icc hab,ENNReal.toReal_ofReal (sub_nonneg.mpr hAnti)]

/-- Moving each normalized starting position by at most `δ` perturbs both conditions in (4.19)
by a fixed multiple of `δ`. This covers closed intervals and empirical atoms. -/
theorem hasSquareRootDysonEmpirical_of_close {m : ℕ} {η δ : ℝ}
    {x y : Fin (m+1) → ℝ} (hx : HasSquareRootDysonEmpirical η x) (hδ : 0 ≤ δ)
    (hxy : ∀ i, |y i/criticalCount m-x i/criticalCount m| ≤ δ) :
    HasSquareRootDysonEmpirical (η+max 1 (3/dysonSquareRootCutoff)*δ) y := by
  classical
  let C := 3/(2*dysonSquareRootCutoff)
  have hC : 0 ≤ C := div_nonneg (by norm_num)
    (mul_nonneg (by norm_num) dysonSquareRootCutoff_pos.le)
  have hCC : 2*C = 3/dysonSquareRootCutoff := by dsimp only [C]; ring
  have hFactor : 2*C*δ ≤ max 1 (3/dysonSquareRootCutoff)*δ := by
    rw [hCC]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hδ
  have hη : 0 ≤ η := by
    obtain ⟨z,_,hz⟩ := hx.1 (0 : Fin (m+1))
    exact (abs_nonneg _).trans hz
  refine ⟨fun i => ?_,fun a b hab => ?_⟩
  · obtain ⟨z,hz,hi⟩ := hx.1 i
    refine ⟨z,hz,?_⟩
    have he : y i/criticalCount m-z =
        (y i/criticalCount m-x i/criticalCount m)+(x i/criticalCount m-z) := by ring
    rw [he]
    have hF := mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) (3/dysonSquareRootCutoff)) hδ
    rw [one_mul] at hF
    exact (abs_add_le _ _).trans (by linarith only [hxy i,hi,hF])
  · let X (p q : ℝ) : Finset (Fin (m+1)) := Finset.univ.filter fun i => x i/criticalCount m ∈ Icc p q
    let Y : Finset (Fin (m+1)) := Finset.univ.filter fun i => y i/criticalCount m ∈ Icc a b
    let F (p q : ℝ) : ℝ := (X p q).card/criticalCount m
    let G : ℝ := Y.card/criticalCount m
    let Ψ := squareRootEdgeSurvival
    have hUpper : G ≤ F (a-δ) (b+δ) := by
      apply div_le_div_of_nonneg_right _ (criticalCount_pos m).le
      apply Nat.cast_le.mpr (Finset.card_le_card ?_)
      intro i hi
      have hY := (Finset.mem_filter.mp hi).2
      have hD := abs_le.mp (hxy i)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨by linarith only [hY.1,hD.2],
        by linarith only [hY.2,hD.1]⟩⟩
    have hLower : F (a+δ) (b-δ) ≤ G := by
      apply div_le_div_of_nonneg_right _ (criticalCount_pos m).le
      apply Nat.cast_le.mpr (Finset.card_le_card ?_)
      intro i hi
      have hX := (Finset.mem_filter.mp hi).2
      have hD := abs_le.mp (hxy i)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨by linarith only [hX.1,hD.1],
        by linarith only [hX.2,hD.2]⟩⟩
    have hLeft (p : ℝ) : |Ψ (p-δ)-Ψ p| ≤ C*δ := by
      simpa only [Ψ,C,sub_sub_cancel_left,abs_neg,abs_of_nonneg hδ] using
        squareRootEdgeSurvival_lipschitz (p-δ) p
    have hRight (p : ℝ) : |Ψ (p+δ)-Ψ p| ≤ C*δ := by
      simpa only [Ψ,C,add_sub_cancel_left,abs_of_nonneg hδ] using
        squareRootEdgeSurvival_lipschitz (p+δ) p
    rw [squareRootEdgeMeasure_real_Icc_eq hab]
    change |G-(Ψ a-Ψ b)| ≤ _
    apply abs_le.mpr
    constructor
    · by_cases hL : a+δ ≤ b-δ
      · have hEmp := hx.2 (a+δ) (b-δ) hL
        rw [squareRootEdgeMeasure_real_Icc_eq hL] at hEmp
        have h := (abs_le.mp hEmp).1
        change -η ≤ F (a+δ) (b-δ)-(Ψ (a+δ)-Ψ (b-δ)) at h
        linarith only [h,hLower,(abs_le.mp (hRight a)).1,(abs_le.mp (hLeft b)).2,hFactor]
      · have hDiff : Ψ a-Ψ b ≤ 2*C*δ := by
          have h := (le_abs_self (Ψ a-Ψ b)).trans (squareRootEdgeSurvival_lipschitz a b)
          rw [abs_of_nonpos (sub_nonpos.mpr hab)] at h
          have hL' : b-a ≤ 2*δ := by linarith only [lt_of_not_ge hL]
          calc
            _ ≤ C * (-(a-b)) := h
            _ ≤ C * (2*δ) := mul_le_mul_of_nonneg_left (by linarith only [hL']) hC
            _ = _ := by ring
        have hG : 0 ≤ G := div_nonneg (Nat.cast_nonneg _) (criticalCount_pos m).le
        linarith only [hDiff,hG,hFactor,hη]
    · have hU : a-δ ≤ b+δ := by linarith only [hab,hδ]
      have hEmp := hx.2 (a-δ) (b+δ) hU
      rw [squareRootEdgeMeasure_real_Icc_eq hU] at hEmp
      have h := (abs_le.mp hEmp).2
      change F (a-δ) (b+δ)-(Ψ (a-δ)-Ψ (b+δ)) ≤ η at h
      linarith only [h,hUpper,(abs_le.mp (hLeft a)).2,(abs_le.mp (hRight b)).1,hFactor]

end
end AggarwalHuang

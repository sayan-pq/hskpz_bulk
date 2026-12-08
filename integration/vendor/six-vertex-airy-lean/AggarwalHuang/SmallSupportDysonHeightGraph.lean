import AggarwalHuang.DysonHeightGraphPhase

/-!
# The variance-one finite Dyson height graph for small initial data
-/

namespace AggarwalHuang

open Set

noncomputable section

private theorem normalizedDysonSaddle_mem_Icc {m : ℕ} {x : Fin (m+1) → ℝ}
    {ρ b : ℝ} (hx : ∀ i, |x i| ≤ ρ) (hb : ∀ i, x i < b)
    (hMass : finiteDysonReciprocalMoment x b 2 = criticalCount m) :
    b ∈ Icc (1-ρ) (1+ρ) := by
  have hL : ∑ _ : Fin (m+1), (1:ℝ) = criticalCount m := by simp [criticalCount]
  constructor
  · by_contra! h
    have hI (i : Fin (m+1)) : (1:ℝ) < ((b-x i)^2)⁻¹ := by
      have hp : 0 < b-x i := sub_pos.mpr (hb i)
      have hHi : b-x i < 1 := by linarith [(abs_le.mp (hx i)).1]
      rw [← inv_one]
      exact inv_strictAnti₀ (sq_pos_of_pos hp) (by nlinarith only [hp,hHi,mul_pos hp (sub_pos.mpr hHi)])
    have hSum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hI i)
    change (∑ _ : Fin (m+1), (1:ℝ)) < finiteDysonReciprocalMoment x b 2 at hSum
    rw [hL,hMass] at hSum
    exact (lt_irrefl _) hSum
  · by_contra! h
    have hI (i : Fin (m+1)) : ((b-x i)^2)⁻¹ < (1:ℝ) := by
      have hp : 1 < b-x i := by linarith [(abs_le.mp (hx i)).2]
      rw [← inv_one]
      exact inv_strictAnti₀ zero_lt_one (by nlinarith only [hp,sq_nonneg (b-x i-1)])
    have hSum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hI i)
    change finiteDysonReciprocalMoment x b 2 < (∑ _ : Fin (m+1), (1:ℝ)) at hSum
    rw [hL,hMass] at hSum
    exact (lt_irrefl _) hSum

/-- If the rescaled starting particles are in the indicated small
interval, their finite Dyson height graph exists between two edges close
to the two semicircle saddle positions. -/
theorem exists_smallSupport_dysonHeightGraph {m : ℕ} (x : Fin (m+1) → ℝ)
    (hx : ∀ i, |x i| ≤ (1/100:ℝ)) :
    ∃ (a b : ℝ) (v : ℝ → ℝ),
      a ∈ Icc (-(101/100:ℝ)) (-(99/100:ℝ)) ∧ b ∈ Icc (99/100:ℝ) (101/100:ℝ) ∧
      (∀ i, x i ∈ Ioo a b) ∧
      finiteDysonReciprocalMoment x a 2 = criticalCount m ∧
      finiteDysonReciprocalMoment x b 2 = criticalCount m ∧
      Continuous v ∧ v a = 0 ∧ v b = 0 ∧
      (∀ s ∈ Ioo a b, 0 < v s ∧ dysonHeightMass x s (v s) = criticalCount m) := by
  obtain ⟨b,hB,-⟩ := existsUnique_finiteDysonSaddle x zero_lt_one
  obtain ⟨c,hC,-⟩ := existsUnique_finiteDysonSaddle (fun i => -x i) zero_lt_one
  let a := -c
  have hBmass : finiteDysonReciprocalMoment x b 2 = criticalCount m := by simpa using hB.2
  have hCmass : finiteDysonReciprocalMoment (fun i => -x i) c 2 = criticalCount m := by simpa using hC.2
  have hAmass : finiteDysonReciprocalMoment x a 2 = criticalCount m := by
    rw [← finiteDysonReciprocalMoment_neg_two]
    simpa only [a,neg_neg] using hCmass
  have hBwidth := normalizedDysonSaddle_mem_Icc hx hB.1 hBmass
  have hCwidth := normalizedDysonSaddle_mem_Icc (ρ := (1/100:ℝ))
    (fun i => by simpa only [abs_neg] using hx i) hC.1 hCmass
  have hAw : a ∈ Icc (-(101/100:ℝ)) (-(99/100:ℝ)) := by
    constructor <;> unfold a <;> linarith [hCwidth.1,hCwidth.2]
  have hBw : b ∈ Icc (99/100:ℝ) (101/100:ℝ) := by
    constructor <;> linarith [hBwidth.1,hBwidth.2]
  have ha : a < -(1/100:ℝ) := by linarith [hAw.2]
  have hb : (1/100:ℝ) < b := by linarith [hBw.1]
  have hM (s : ℝ) (hs : s ∈ Icc (-(1/100:ℝ)) (1/100:ℝ)) :
      (criticalCount m) ≤ dysonHeightMass x s (1/2) := by
    have hS : ∑ _ : Fin (m+1), (1:ℝ) = criticalCount m := by simp [criticalCount]
    rw [← hS]
    unfold dysonHeightMass dysonDistanceSq
    apply Finset.sum_le_sum
    intro i _
    have hL : -(1/50:ℝ) ≤ s-x i := by linarith [hs.1,(abs_le.mp (hx i)).2]
    have hR : s-x i ≤ (1/50:ℝ) := by linarith [hs.2,(abs_le.mp (hx i)).1]
    have hd : 0 < (s-x i)^2+(1/2:ℝ)^2 := by positivity
    have hD : (s-x i)^2+(1/2:ℝ)^2 ≤ 1 :=
      by nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hR)]
    simpa only [inv_one] using inv_anti₀ hd hD
  obtain ⟨v,hv,haV,hbV,hV⟩ := exists_dysonHeightGraph_between x
    (inv_pos.mpr (criticalCount_pos m)) (by norm_num : (0:ℝ)<1/2) ha hb
    (fun i => abs_le.mp (hx i)) (by rw [inv_inv]; exact hAmass)
    (by rw [inv_inv]; exact hBmass) (fun s hs => by rw [inv_inv]; exact hM s hs)
  exact ⟨a,b,v,hAw,hBw,fun i => ⟨ha.trans_le (abs_le.mp (hx i)).1,(abs_le.mp (hx i)).2.trans_lt hb⟩,
    hAmass,hBmass,hv,haV,hbV,fun s hs => by simpa only [inv_inv] using hV s hs⟩

end
end AggarwalHuang

module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalEntranceTriangle

/-! # Coercivity and stability of the arbitrary-width entrance energy -/

noncomputable section
public section

open Filter Metric Real Set
open scoped Topology BigOperators

namespace HalfSpaceKPZ.Polymer

private theorem norm_le_oyEntranceRankEnergy (n : ℕ) (x : Fin (n+2) → ℝ) (y : Fin (n+1) → ℝ) :
    ‖y‖ ≤ ‖x‖+oyEntranceRankEnergy n x y := by
  apply (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (oyEntranceRankEnergy_nonneg ..))).mpr
  intro i
  let f (j : Fin (n+1)) := (↑(n+1-j.val : ℕ):ℝ)*exp (y j-x j.castSucc)+
    (j.val+1:ℝ)*exp (x j.succ-y j)
  have hf : f i ≤ oyEntranceRankEnergy n x y := by
    change f i ≤ ∑ j, f j
    exact Finset.single_le_sum (f := f) (fun j _ ↦ by dsimp [f]; positivity) (Finset.mem_univ i)
  have h₁ : (1:ℝ) ≤ (↑(n+1-i.val : ℕ):ℝ) := by
    have hi := i.isLt
    exact_mod_cast (show 1 ≤ n+1-i.val by omega)
  have h₂ : (1:ℝ) ≤ i.val+1 := by linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have hLeft : y i-x i.castSucc ≤ oyEntranceRankEnergy n x y := by
    have hL := mul_le_mul_of_nonneg_right h₁ (exp_pos (y i-x i.castSucc)).le
    have hP : 0 ≤ (i.val+1:ℝ)*exp (x i.succ-y i) := by positivity
    dsimp only [f] at hf
    linarith only [hL,hP,hf,add_one_le_exp (y i-x i.castSucc)]
  have hRight : x i.succ-y i ≤ oyEntranceRankEnergy n x y := by
    have hR := mul_le_mul_of_nonneg_right h₂ (exp_pos (x i.succ-y i)).le
    have hP : 0 ≤ (↑(n+1-i.val : ℕ):ℝ)*exp (y i-x i.castSucc) := by positivity
    dsimp only [f] at hf
    linarith only [hR,hP,hf,add_one_le_exp (x i.succ-y i)]
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  exact ⟨by linarith [((abs_le.mp (norm_le_pi_norm x i.succ)).1)],
    by linarith [((abs_le.mp (norm_le_pi_norm x i.castSucc)).2)]⟩

/-- The energy controls the whole hidden triangle linearly, even when
the observed top row is perturbed. -/
theorem norm_le_oyEntranceTriangleEnergy (n : ℕ) (x : Fin (n+1) → ℝ) (p : OYEntranceTriangle n) :
    ‖p‖ ≤ ‖x‖+oyEntranceTriangleEnergy n x p := by
  induction n with
  | zero =>
      apply (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (oyEntranceTriangleEnergy_nonneg ..))).mpr
      intro i
      exact i.elim0
  | succ n ih =>
      let y := oyEntranceTriangleLast p
      let q := oyEntranceTrianglePrefix p
      have hy := norm_le_oyEntranceRankEnergy n x y
      have hq := ih y q
      have hN := oyEntranceTriangleEnergy_nonneg n y q
      change ‖p‖ ≤ ‖x‖+(oyEntranceRankEnergy n x y+oyEntranceTriangleEnergy n y q)
      have hB : 0 ≤ ‖x‖+(oyEntranceRankEnergy n x y+oyEntranceTriangleEnergy n y q) :=
        add_nonneg (norm_nonneg _) (add_nonneg (oyEntranceRankEnergy_nonneg ..) hN)
      apply (pi_norm_le_iff_of_nonneg hB).mpr
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · change ‖y‖ ≤ _
        linarith
      · change ‖q j‖ ≤ _
        exact (norm_le_pi_norm q j).trans (by linarith)

/-- Every closed set at positive distance from the entrance minimizer
has a strictly larger infimum of the energy. -/
theorem exists_gap_oyEntranceTriangleEnergy (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g > 0, ∀ p : OYEntranceTriangle n, ε ≤ ‖p‖ →
      oyEntranceTriangleEnergy n 0 0+g ≤ oyEntranceTriangleEnergy n 0 p := by
  let E (p : OYEntranceTriangle n) := oyEntranceTriangleEnergy n 0 p
  have cE : Continuous E := (continuous_oyEntranceTriangleEnergy n).comp (continuous_const.prodMk continuous_id)
  let S : Set (OYEntranceTriangle n) := {p | ε ≤ ‖p‖} ∩ closedBall 0 (E 0+1)
  have hC : IsCompact S := (isCompact_closedBall ..).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter isClosed_closedBall) inter_subset_right
  by_cases hS : S.Nonempty
  · obtain ⟨q,hq,hMin⟩ := hC.exists_isMinOn hS cE.continuousOn
    have hEq : E 0 < E q := by
      apply lt_of_le_of_ne (oyEntranceTriangleEnergy_minimum n q)
      intro h
      have hq₀ := eq_zero_of_oyEntranceTriangleEnergy_minimum n q h.symm
      have hqε : ε ≤ ‖q‖ := hq.1
      rw [hq₀,norm_zero] at hqε
      exact (not_le_of_gt hε) hqε
    let g := min 1 (E q-E 0)
    refine ⟨g,lt_min zero_lt_one (sub_pos.mpr hEq),?_⟩
    intro p hp
    change E 0+g ≤ E p
    by_cases h : p ∈ closedBall 0 (E 0+1)
    · have hE : E q ≤ E p := hMin ⟨hp,h⟩
      linarith only [hE,min_le_right 1 (E q-E 0)]
    · have hE : E 0+1 < ‖p‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using h
      have hpE := norm_le_oyEntranceTriangleEnergy n 0 p
      simp only [norm_zero,zero_add] at hpE
      linarith only [hE,hpE,min_le_left 1 (E q-E 0)]
  · refine ⟨1,zero_lt_one,fun p hp ↦ ?_⟩
    have h : p ∉ closedBall 0 (E 0+1) := fun hh ↦ hS ⟨p,hp,hh⟩
    have hE : E 0+1 < ‖p‖ := by simpa only [mem_closedBall,dist_zero_right,not_le] using h
    have hpE := norm_le_oyEntranceTriangleEnergy n 0 p
    simpa only [norm_zero,zero_add] using hE.le.trans hpE

/-- A small perturbation of the observed top row changes the total
Whittaker energy by the corresponding exponential factors. -/
theorem oyEntranceTriangleEnergy_bounds (n : ℕ) (x : Fin (n+1) → ℝ) {η : ℝ}
    (hη : 0 ≤ η) (hx : ‖x‖ ≤ η) (p : OYEntranceTriangle n) :
    exp (-η)*oyEntranceTriangleEnergy n 0 p ≤ oyEntranceTriangleEnergy n x p ∧
      oyEntranceTriangleEnergy n x p ≤ exp η*oyEntranceTriangleEnergy n 0 p := by
  cases n with
  | zero => simp [oyEntranceTriangleEnergy]
  | succ n =>
      let y := oyEntranceTriangleLast p
      let q := oyEntranceTrianglePrefix p
      let E := oyEntranceTriangleEnergy n y q
      have hE : 0 ≤ E := oyEntranceTriangleEnergy_nonneg ..
      have hExp (a d : ℝ) (hd : |d| ≤ η) :
          exp (-η)*exp a ≤ exp (a+d) ∧ exp (a+d) ≤ exp η*exp a := by
        rw [← exp_add,← exp_add]
        exact ⟨exp_le_exp.mpr (by linarith [(abs_le.mp hd).1]),exp_le_exp.mpr (by linarith [(abs_le.mp hd).2])⟩
      have hL (i : Fin (n+1)) := hExp (y i) (-x i.castSucc)
        (by simpa only [abs_neg,← Real.norm_eq_abs] using (norm_le_pi_norm x i.castSucc).trans hx)
      have hR (i : Fin (n+1)) := hExp (-y i) (x i.succ)
        (by simpa only [← Real.norm_eq_abs] using (norm_le_pi_norm x i.succ).trans hx)
      have hLow : exp (-η)*oyEntranceRankEnergy n 0 y ≤ oyEntranceRankEnergy n x y := by
        unfold oyEntranceRankEnergy
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum fun i _ ↦ ?_
        simp only [Pi.zero_apply,sub_zero,zero_sub,mul_add]
        have h₁ := mul_le_mul_of_nonneg_left (hL i).1 (Nat.cast_nonneg (α := ℝ) (n+1-i.val))
        have h₂ := mul_le_mul_of_nonneg_left (hR i).1 (show (0:ℝ) ≤ i.val+1 by positivity)
        convert add_le_add h₁ h₂ using 1 <;> ring
      have hHigh : oyEntranceRankEnergy n x y ≤ exp η*oyEntranceRankEnergy n 0 y := by
        unfold oyEntranceRankEnergy
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum fun i _ ↦ ?_
        simp only [Pi.zero_apply,sub_zero,zero_sub,mul_add]
        have h₁ := mul_le_mul_of_nonneg_left (hL i).2 (Nat.cast_nonneg (α := ℝ) (n+1-i.val))
        have h₂ := mul_le_mul_of_nonneg_left (hR i).2 (show (0:ℝ) ≤ i.val+1 by positivity)
        convert add_le_add h₁ h₂ using 1 <;> ring
      have hExpLow := exp_le_one_iff.mpr (neg_nonpos.mpr hη)
      have hExpHigh := one_le_exp hη
      change exp (-η)*(oyEntranceRankEnergy n 0 y+E) ≤ oyEntranceRankEnergy n x y+E ∧
        oyEntranceRankEnergy n x y+E ≤ exp η*(oyEntranceRankEnergy n 0 y+E)
      rw [mul_add,mul_add]
      exact ⟨add_le_add hLow (mul_le_of_le_one_left hE hExpLow),
        add_le_add hHigh (le_mul_of_one_le_left hE hExpHigh)⟩

end HalfSpaceKPZ.Polymer

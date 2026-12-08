import AggarwalHuang.ThinRectangleBarrier

/-!
# Exponential boundary screening on a thin rectangle
-/

namespace AggarwalHuang

open Set

noncomputable section

def thinRectangle (L : ℝ) : Set (ℝ × ℝ) := Ioo 0 L⁻¹ ×ˢ Ioo (-1) 1

def closedThinRectangle (L : ℝ) : Set (ℝ × ℝ) := Icc 0 L⁻¹ ×ˢ Icc (-1) 1

theorem closure_thinRectangle {L : ℝ} (hL : 0 < L) :
    closure (thinRectangle L) = closedThinRectangle L := by
  rw [thinRectangle,closure_prod_eq,closure_Ioo (inv_pos.mpr hL).ne,
    closure_Ioo (by norm_num : (-1:ℝ)≠1)]
  rfl

theorem thinRectangle_scaled_time {L : ℝ} (hL : 0 < L) {p : ℝ × ℝ}
    (hp : p ∈ closedThinRectangle L) : 0 ≤ L*p.1 ∧ L*p.1 ≤ 1 := by
  refine ⟨mul_nonneg hL.le hp.1.1,?_⟩
  simpa only [mul_inv_cancel₀ hL.ne'] using mul_le_mul_of_nonneg_left hp.1.2 hL.le

theorem thinRectangleBarrier_nonneg {L rate M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    {p : ℝ × ℝ} (hp : p ∈ closedThinRectangle L) : 0 ≤ thinRectangleBarrier L rate M p := by
  have ht := thinRectangle_scaled_time hL hp
  have hC := (thinRectangleBarrier_factor_bounds ht.1 ht.2).1
  unfold thinRectangleBarrier
  exact mul_nonneg (mul_nonneg hM (le_trans (by norm_num) hC))
    (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

theorem thinRectangleBarrier_end_lower {L rate M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    {p : ℝ × ℝ} (hp : p ∈ closedThinRectangle L) (hEnd : p.2 = -1 ∨ p.2 = 1) :
    M ≤ thinRectangleBarrier L rate (2*M) p := by
  have ht := thinRectangle_scaled_time hL hp
  have hC := (thinRectangleBarrier_factor_bounds ht.1 ht.2).1
  have hS : 1 ≤ Real.exp (rate*(p.2-1))+Real.exp (-rate*(p.2+1)) := by
    rcases hEnd with h | h
    · rw [h]
      have hZero : (-rate)*((-1:ℝ)+1) = 0 := by ring
      rw [hZero,Real.exp_zero]
      linarith only [Real.exp_pos (rate*((-1:ℝ)-1))]
    · rw [h]
      simp only [sub_self,mul_zero,Real.exp_zero]
      linarith only [Real.exp_pos (-rate*((1:ℝ)+1))]
  have hC₀ : 0 ≤ 1-(L*p.1-1/2)^2 := le_trans (by norm_num) hC
  have hProd := mul_le_mul_of_nonneg_left hS hC₀
  unfold thinRectangleBarrier
  nlinarith only [mul_le_mul_of_nonneg_left hC hM,
    mul_le_mul_of_nonneg_left hProd hM,hM]

theorem thinRectangleBarrier_interior_upper {L rate M r : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M) (hRate : 0 ≤ rate)
    {p : ℝ × ℝ} (hp : p ∈ closedThinRectangle L)
    (hy : r-1 ≤ p.2) (hy' : p.2 ≤ 1-r) :
    thinRectangleBarrier L rate (2*M) p ≤ 4*M*Real.exp (-rate*r) := by
  have ht := thinRectangle_scaled_time hL hp
  have hC := thinRectangleBarrier_factor_bounds ht.1 ht.2
  have hP : Real.exp (rate*(p.2-1)) ≤ Real.exp (-rate*r) :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hy' hRate])
  have hN : Real.exp (-rate*(p.2+1)) ≤ Real.exp (-rate*r) :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hy hRate])
  unfold thinRectangleBarrier
  calc
    _ ≤ 2*M*(Real.exp (rate*(p.2-1))+Real.exp (-rate*(p.2+1))) := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hC.2 (by positivity : 0 ≤ 2*M))
        (add_nonneg (Real.exp_pos (rate*(p.2-1))).le (Real.exp_pos (-rate*(p.2+1))).le)
      simpa only [mul_one] using h
    _ ≤ 2*M*(Real.exp (-rate*r)+Real.exp (-rate*r)) :=
      mul_le_mul_of_nonneg_left (add_le_add hP hN) (by positivity)
    _ = _ := by ring

theorem verticalDriftEllipticOperator_thinRectangle_upper
    {a b U : ℝ × ℝ → ℝ} {A D L M r : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hL : 1 ≤ L) (hM : 0 ≤ M)
    (hU : ContinuousOn U (closedThinRectangle L)) (hU₂ : ContDiffOn ℝ 2 U (thinRectangle L))
    (ha : ∀ p ∈ thinRectangle L, 0 ≤ a p ∧ a p ≤ A)
    (hb : ∀ p ∈ thinRectangle L, |b p| ≤ D)
    (hEquation : ∀ p ∈ thinRectangle L, 0 ≤ verticalDriftEllipticOperator a b U p)
    (hSides : ∀ p ∈ closedThinRectangle L, p.1 = 0 ∨ p.1 = L⁻¹ → U p ≤ 0)
    (hEnds : ∀ p ∈ closedThinRectangle L, p.2 = -1 ∨ p.2 = 1 → U p ≤ M) :
    ∀ p ∈ closedThinRectangle L, r-1 ≤ p.2 → p.2 ≤ 1-r →
      U p ≤ 4*M*Real.exp (-(L/(2*(A+D+1)))*r) := by
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  let rate := L/(2*(A+D+1))
  have hRate : 0 ≤ rate := by dsimp only [rate]; positivity
  let H := thinRectangleBarrier L rate (2*M)
  have hH : ContDiff ℝ 2 H := contDiff_thinRectangleBarrier _ _ _
  have hOpen : IsOpen (thinRectangle L) := isOpen_Ioo.prod isOpen_Ioo
  have hBound : Bornology.IsBounded (thinRectangle L) :=
    (Metric.isBounded_Ioo 0 L⁻¹).prod (Metric.isBounded_Ioo (-1) 1)
  have hClosure := closure_thinRectangle hLpos
  have hCompare : ∀ p ∈ closedThinRectangle L, U p ≤ H p := by
    have h := verticalDriftEllipticOperator_maximum_principle hOpen hBound
      (U := fun p => U p-H p) (by rw [hClosure]; exact hU.sub hH.continuous.continuousOn)
      (hU₂.sub hH.contDiffOn) (fun p hp => (ha p hp).1) (by
        intro p hp
        rw [verticalDriftEllipticOperator_sub (hU₂.contDiffAt (hOpen.mem_nhds hp)) hH.contDiffAt]
        have ht := thinRectangle_scaled_time hLpos (by rw [← hClosure]; exact subset_closure hp)
        have hBarrier := thinRectangleBarrier_operator_nonpos (by positivity : 0 ≤ 2*M)
          hRate ht.1 ht.2 (ha p hp).1 (ha p hp).2 (hb p hp)
          ((thinRectangleBarrier_rate_budget hA hD hL).trans (by nlinarith only [sq_nonneg L]))
        exact sub_nonneg.mpr (hBarrier.trans (hEquation p hp))) (by
        intro p hp
        have hpClosed : p ∈ closedThinRectangle L := by rw [← hClosure]; exact frontier_subset_closure hp
        have hpNot : p ∉ thinRectangle L := by
          have h : p ∉ interior (thinRectangle L) := hp.2
          rwa [hOpen.interior_eq] at h
        by_cases hSide : p.1 = 0 ∨ p.1 = L⁻¹
        · exact sub_nonpos.mpr ((hSides p hpClosed hSide).trans
            (thinRectangleBarrier_nonneg hLpos (by positivity) hpClosed))
        · have hEnd : p.2 = -1 ∨ p.2 = 1 := by
            by_contra h
            apply hpNot
            have hSide' := not_or.mp hSide
            have hEnd' := not_or.mp h
            exact ⟨⟨lt_of_le_of_ne hpClosed.1.1 (Ne.symm hSide'.1),
              lt_of_le_of_ne hpClosed.1.2 hSide'.2⟩,
              ⟨lt_of_le_of_ne hpClosed.2.1 (Ne.symm hEnd'.1),
              lt_of_le_of_ne hpClosed.2.2 hEnd'.2⟩⟩
          exact sub_nonpos.mpr ((hEnds p hpClosed hEnd).trans
            (thinRectangleBarrier_end_lower hLpos hM hpClosed hEnd)))
    intro p hp
    exact sub_nonpos.mp (h p (by rwa [hClosure]))
  intro p hp hy hy'
  exact (hCompare p hp).trans (thinRectangleBarrier_interior_upper hLpos hM hRate hp hy hy')

theorem verticalDriftEllipticOperator_neg (a b U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    verticalDriftEllipticOperator a b (fun q => -U q) p = -verticalDriftEllipticOperator a b U p := by
  simp only [verticalDriftEllipticOperator,inverseHeightPartialY,inverseHeightSecondT,
    inverseHeightSecondY,deriv.fun_neg',deriv.fun_neg]
  ring

theorem verticalDriftEllipticOperator_thinRectangle_abs
    {a b U : ℝ × ℝ → ℝ} {A D L M r : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hL : 1 ≤ L) (hM : 0 ≤ M)
    (hU : ContinuousOn U (closedThinRectangle L)) (hU₂ : ContDiffOn ℝ 2 U (thinRectangle L))
    (ha : ∀ p ∈ thinRectangle L, 0 ≤ a p ∧ a p ≤ A)
    (hb : ∀ p ∈ thinRectangle L, |b p| ≤ D)
    (hEquation : ∀ p ∈ thinRectangle L, verticalDriftEllipticOperator a b U p = 0)
    (hSides : ∀ p ∈ closedThinRectangle L, p.1 = 0 ∨ p.1 = L⁻¹ → U p = 0)
    (hEnds : ∀ p ∈ closedThinRectangle L, p.2 = -1 ∨ p.2 = 1 → |U p| ≤ M) :
    ∀ p ∈ closedThinRectangle L, r-1 ≤ p.2 → p.2 ≤ 1-r →
      |U p| ≤ 4*M*Real.exp (-(L/(2*(A+D+1)))*r) := by
  have hUpper := verticalDriftEllipticOperator_thinRectangle_upper (r := r) hA hD hL hM hU hU₂ ha hb
    (fun p hp => (hEquation p hp).ge) (fun p hp hs => (hSides p hp hs).le)
    (fun p hp he => (abs_le.mp (hEnds p hp he)).2)
  have hEqNeg (p : ℝ × ℝ) (hp : p ∈ thinRectangle L) :
      0 ≤ verticalDriftEllipticOperator a b (-U) p := by
    change 0 ≤ verticalDriftEllipticOperator a b (fun q => -U q) p
    rw [verticalDriftEllipticOperator_neg,hEquation p hp,neg_zero]
  have hSideNeg (p : ℝ × ℝ) (hp : p ∈ closedThinRectangle L)
      (hs : p.1 = 0 ∨ p.1 = L⁻¹) : (-U) p ≤ 0 := by
    change -U p ≤ 0
    rw [hSides p hp hs,neg_zero]
  have hEndNeg (p : ℝ × ℝ) (hp : p ∈ closedThinRectangle L)
      (he : p.2 = -1 ∨ p.2 = 1) : (-U) p ≤ M :=
    neg_le.mp (abs_le.mp (hEnds p hp he)).1
  have hLower := verticalDriftEllipticOperator_thinRectangle_upper (r := r) hA hD hL hM
    hU.neg hU₂.neg ha hb hEqNeg hSideNeg hEndNeg
  intro p hp hy hy'
  exact abs_le.mpr ⟨neg_le.mp (hLower p hp hy hy'),hUpper p hp hy hy'⟩

end

end AggarwalHuang

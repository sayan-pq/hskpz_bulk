import AggarwalHuang.SmallSupportDysonStrictReduction

/-!
# From quantitative ordered-particle estimates to the small-support gap bound
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Dyson
open scoped ENNReal Topology

noncomputable section

theorem antitone_onScaleInverseRank : Antitone onScaleInverseRank := by
  intro i j hij
  unfold onScaleInverseRank
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add_left (Nat.cast_le.mpr hij) _) (by norm_num)

/-- A failure of the gap estimate must come from a location failure
at at least one of its two ranks. -/
theorem spectralGapFailure_subset_rankFailures {n : ℕ} {γ : Fin n → ℝ} {R η ε : ℝ}
    (hε : 0 ≤ ε) (hη : 2*ε ≤ η)
    (hγ : ∀ i j : Fin n, i < j → j.val < n/2 →
      γ i-γ j ≤ R*(onScaleRankHeight j-onScaleRankHeight i)) :
    spectralGapFailure n R η ⊆ ⋃ i : {i : Fin n // i.val < n/2},
      {z : Fin n → ℝ | ε*onScaleInverseRank i.val < |z i.val.rev-γ i.val|} := by
  rintro z ⟨i,j,hij,hj,hFail⟩
  by_contra! h
  have hi : |z i.rev-γ i| ≤ ε*onScaleInverseRank i := by
    by_contra! hi
    exact h (mem_iUnion.mpr ⟨⟨i,(Fin.lt_def.mp hij).trans hj⟩,hi⟩)
  have hj' : |z j.rev-γ j| ≤ ε*onScaleInverseRank j := by
    by_contra! hj'
    exact h (mem_iUnion.mpr ⟨⟨j,hj⟩,hj'⟩)
  have hdec : onScaleInverseRank j ≤ onScaleInverseRank i :=
    antitone_onScaleInverseRank (Fin.le_def.mp hij.le)
  have hPos : 0 ≤ onScaleInverseRank i := by unfold onScaleInverseRank; positivity
  have hJ := hj'.trans (mul_le_mul_of_nonneg_left hdec hε)
  have hE := mul_le_mul_of_nonneg_right hη hPos
  have hI := (abs_le.mp hi).2
  have hR := (abs_le.mp hJ).1
  have hG := hγ i j hij hj
  linarith only [hFail,hG,hI,hR,hE]

private theorem sufficientlyLarge_log_pow_suppression {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)*(c⁻¹*Real.exp (-c*(Real.log (n:ℝ))^2)) ≤
        (c/2)⁻¹*Real.exp (-(c/2)*(Real.log (n:ℝ))^2) := by
  have hLog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hLog.eventually_ge_atTop (2/c),eventually_ge_atTop (1:ℕ)] with n hn hN
  have hN' : 0 < (n:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN)
  let L := Real.log (n:ℝ)
  have hL : 0 ≤ L := (div_nonneg (by norm_num) hc.le).trans hn
  have hL' : 2 ≤ c*L := by
    have h := (div_le_iff₀ hc).mp hn
    linarith only [h]
  have hExp : (n:ℝ) ≤ Real.exp ((c/2)*L^2) := by
    rw [← Real.exp_log hN']
    have h := mul_le_mul_of_nonneg_right hL' hL
    exact Real.exp_le_exp.mpr (by nlinarith only [h])
  change (n:ℝ)*(c⁻¹*Real.exp (-c*L^2)) ≤ (c/2)⁻¹*Real.exp (-(c/2)*L^2)
  refine (mul_le_mul_of_nonneg_right hExp (by positivity)).trans ?_
  rw [← mul_left_comm c⁻¹,← Real.exp_add,show (c/2)*L^2+(-c*L^2) = -(c/2)*L^2 by ring]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (by linarith only [hc])) (by positivity)

/-- A rankwise tail, uniform over strictly ordered small data, suffices
for the exact fixed-time gap estimate that is used in Corollary 4.30. -/
theorem hasSmallSupportDysonGapBounds_of_strict_rankEstimates
    (h : ∃ ρ > (0:ℝ), ∃ R > (1:ℝ), ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ x : strictChamber n, (∀ i, |x.val i| ≤ ρ*onScaleTime n^2) →
        ∃ γ : Fin n → ℝ,
          (∀ i j : Fin n, i < j → j.val < n/2 →
            γ i-γ j ≤ R*(onScaleRankHeight j-onScaleRankHeight i)) ∧
          (∀ i : Fin n, i.val < n/2 → dysonMotionMeasure (onScaleTime n) ⟨x.val,x.property.monotone⟩
            {z | ((Real.log (n:ℝ))^17)*onScaleInverseRank i < |z i.rev-γ i|} ≤
              ENNReal.ofReal (c⁻¹*Real.exp (-c*(Real.log (n:ℝ))^2)))) :
    HasSmallSupportDysonGapBounds := by
  obtain ⟨ρ,hρ,R,hR,c,hc,h⟩ := h
  apply hasSmallSupportDysonGapBounds_of_strict
  refine ⟨ρ,hρ,R,hR,c/2,by positivity,?_⟩
  have hT : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h,sufficientlyLarge_log_pow_suppression hc,hT.eventually_ge_atTop (2:ℝ)]
    with n hn hSupp hLog
  intro x hx
  obtain ⟨γ,hGeom,hP⟩ := hn x hx
  let L := Real.log (n:ℝ)
  have hL : 0 ≤ L := (by norm_num : (0:ℝ) ≤ 2).trans hLog
  have hE : 2*L^17 ≤ L^20 := by
    rw [show (20:ℕ) = 3+17 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (2:ℝ) ≤ 2^3).trans
      (pow_le_pow_left₀ (by norm_num) hLog _)) (pow_nonneg hL _)
  have hSub := spectralGapFailure_subset_rankFailures (γ := γ) (R := R) (pow_nonneg hL 17) hE hGeom
  refine (measure_mono hSub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  refine (Finset.sum_le_sum (fun i _ => hP i.val i.property)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hCard : ((Fintype.card {i : Fin n // i.val < n/2} : ℕ):ℝ≥0∞) ≤ (n:ℝ≥0∞) := by
    exact_mod_cast (Fintype.card_subtype_le (fun i : Fin n => i.val < n/2) |>.trans_eq (Fintype.card_fin n))
  refine (mul_le_mul_left hCard _).trans ?_
  rw [← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hSupp

end
end AggarwalHuang

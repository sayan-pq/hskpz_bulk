import AggarwalHuang.LogCubeTail
import AggarwalHuang.RecenteringGapEstimates

/-!
# Quantitative errors in the bridge gap mesh
-/

namespace AggarwalHuang

open Filter
open scoped Topology

noncomputable section

theorem eventually_bridgeGapMesh_error (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop, ∀ i < n,
      2*(K*(n:ℝ)^3)*(1/(2*((n^15:ℕ):ℝ)))^(1/3:ℝ) ≤
        Real.log (n:ℝ)^24*onScaleInverseRank i := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := Real.tendsto_log_atTop.comp hN
  filter_upwards [hN.eventually_ge_atTop (2*K),hLog.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with n hn hLogn hn₁
  intro i hi
  let r : ℝ := n
  have hr₁ : 1 ≤ r := Nat.one_le_cast.mpr hn₁
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have hM : (1/(2*((n^15:ℕ):ℝ)))^(1/3:ℝ) ≤ (r^5)⁻¹ := by
    have h' : 1/(2*((n^15:ℕ):ℝ)) ≤ 1/(r^15) := by
      apply one_div_le_one_div_of_le (pow_pos hr _)
      push_cast
      change r^15 ≤ 2*r^15
      linarith [pow_nonneg hr.le 15]
    refine (Real.rpow_le_rpow (by positivity) h' (by norm_num : (0:ℝ) ≤ 1/3)).trans_eq ?_
    rw [Real.div_rpow zero_le_one (pow_nonneg hr.le _),Real.one_rpow,
      ← Real.rpow_natCast_mul hr.le]
    have hFive : ((15:ℕ):ℝ)*(1/3) = ((5:ℕ):ℝ) := by norm_num
    rw [hFive,Real.rpow_natCast,one_div]
  have hR : r⁻¹ ≤ onScaleInverseRank i := by
    have hi' : (i:ℝ)+1 ≤ r := by
      change (i:ℝ)+1 ≤ (n:ℝ)
      exact_mod_cast Nat.succ_le_of_lt hi
    calc
      r⁻¹ = r^(-(1:ℝ)) := by rw [Real.rpow_neg hr.le,Real.rpow_one]
      _ ≤ r^(-(1/3:ℝ)) := Real.rpow_le_rpow_of_exponent_le hr₁ (by norm_num)
      _ ≤ onScaleInverseRank i :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hi' (by norm_num)
  have h₀ : 2*(K*r^3)*(r^5)⁻¹ ≤ r⁻¹ := by
    apply le_of_mul_le_mul_right (a := r^5) _ (pow_pos hr _)
    field_simp [hr.ne']
    exact hn
  exact (mul_le_mul_of_nonneg_left hM (by positivity)).trans
    (h₀.trans (hR.trans (le_mul_of_one_le_left
      (Real.rpow_nonneg (by positivity) _) (one_le_pow₀ hLogn))))

set_option maxHeartbeats 600000 in
theorem eventually_bridgeGapMesh_tail {c C₀ C : ℝ} (hc : 0 < c) (hC₀ : 0 < C₀) (hC : 0 < C) :
    ∃ c' > 0, ∀ᶠ n : ℕ in atTop,
      (n:ℝ)*(2*C₀*Real.exp (-(n:ℝ)/5)+C*Real.exp (5*(n:ℝ)-(n:ℝ)^2/16))+
        (((n^15+1:ℕ):ℝ))*(c⁻¹*Real.exp (-c*Real.log (n:ℝ)^2)) ≤
          c'⁻¹*Real.exp (-c'*Real.log (n:ℝ)^2) := by
  let B := 2*C₀+C+2*c⁻¹
  let c' := min (c/2) (B+1)⁻¹
  have hB : 0 < B := by dsimp only [B]; positivity
  have hc' : 0 < c' := lt_min (div_pos hc (by norm_num)) (inv_pos.mpr (by linarith))
  refine ⟨c',hc',?_⟩
  have hC' : B ≤ c'⁻¹ := by
    refine (le_add_of_nonneg_right zero_le_one).trans ?_
    have h := inv_anti₀ hc' (min_le_right (c/2) (B+1)⁻¹)
    simpa only [inv_inv] using h
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := Real.tendsto_log_atTop.comp hN
  filter_upwards [hN.eventually_ge_atTop 100,
    hLog.eventually_ge_atTop (max 1 (max (c/2) (30/c))),
    eventually_logCube_le_linear (show 0 < (1/20:ℝ) by norm_num)] with n hn hLn hCube
  let r : ℝ := n
  let l := Real.log r
  let q := Real.exp (-(c/2)*l^2)
  have hr : 0 < r := (by norm_num : (0:ℝ) < 100).trans_le hn
  have hr₁ : 1 ≤ r := (by norm_num : (1:ℝ) ≤ 100).trans hn
  have hl : 1 ≤ l := (le_max_left _ _).trans hLn
  have hcL : c/2 ≤ l := ((le_max_left _ _).trans (le_max_right _ _)).trans hLn
  have h15 : 30/c ≤ l := ((le_max_right _ _).trans (le_max_right _ _)).trans hLn
  have hG₀ : Real.exp (5*r-r^2/16) ≤ Real.exp (-r/5) := by
    apply Real.exp_le_exp.mpr
    have h := mul_nonneg (sub_nonneg.mpr (show (100:ℝ) ≤ r from hn)) hr.le
    nlinarith only [h,hr.le]
  have hG₁ : r*Real.exp (-r/5) ≤ q := by
    have hEx : r*Real.exp (-r/5) = Real.exp (l-r/5) := by
      rw [sub_eq_add_neg,Real.exp_add,show Real.exp l = r from Real.exp_log hr,neg_div]
    rw [hEx]
    apply Real.exp_le_exp.mpr
    have h₁ : l ≤ l^3 := by
      rw [pow_succ' l 2]
      exact le_mul_of_one_le_right (zero_le_one.trans hl) (one_le_pow₀ hl)
    have h₂ : c/2*l^2 ≤ l^3 := by
      rw [pow_succ' l 2]
      exact mul_le_mul_of_nonneg_right hcL (sq_nonneg l)
    change l-r/5 ≤ -(c/2)*l^2
    change l^3 ≤ (1/20:ℝ)*r at hCube
    linarith only [h₁,h₂,hCube,hr.le]
  have hG₂ : r^15*Real.exp (-c*l^2) ≤ q := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos hr,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp h15) (zero_le_one.trans hl)
    change l*((15:ℕ):ℝ) + -c*l^2 ≤ -(c/2)*l^2
    norm_num only [Nat.cast_ofNat]
    nlinarith only [h]
  have hG₃ : (((n^15+1:ℕ):ℝ)) ≤ 2*r^15 := by
    push_cast
    change r^15+1 ≤ 2*r^15
    linarith [one_le_pow₀ hr₁ (n := 15)]
  have hFinal : q ≤ Real.exp (-c'*l^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left _ _)) (sq_nonneg l))
  calc
    _ ≤ (2*C₀+C)*(r*Real.exp (-r/5))+(2*c⁻¹)*(r^15*Real.exp (-c*l^2)) := by
      have h₁ := mul_le_mul_of_nonneg_left hG₀ hC.le
      have h₂ := mul_le_mul_of_nonneg_left h₁ hr.le
      have h₃ := mul_le_mul_of_nonneg_right hG₃ (by positivity : 0 ≤ c⁻¹*Real.exp (-c*l^2))
      change r*(2*C₀*Real.exp (-r/5)+C*Real.exp (5*r-r^2/16))+
        (((n^15+1:ℕ):ℝ))*(c⁻¹*Real.exp (-c*l^2)) ≤ _
      linarith only [h₂,h₃]
    _ ≤ B*q := by
      exact (add_le_add (mul_le_mul_of_nonneg_left hG₁ (show 0 ≤ 2*C₀+C by positivity))
        (mul_le_mul_of_nonneg_left hG₂ (show 0 ≤ 2*c⁻¹ by positivity))).trans_eq
        (by dsimp only [B]; ring)
    _ ≤ _ := mul_le_mul hC' hFinal (Real.exp_nonneg _) (inv_nonneg.mpr hc'.le)

end

end AggarwalHuang

import AggarwalHuang.NoWallGapRates

/-!
# Arithmetic budgets for simultaneous Dyson gap estimates

The explicit Brownian modulus, the polynomial time mesh, and the
critical-time gap failure estimate fit into a single Gaussian
logarithmic probability bound.  The mesh modulus consumes one unit
of inverse-rank error, which is absorbed into the paper's log power.
-/

namespace AggarwalHuang

open Filter
open scoped Topology

noncomputable section

theorem dysonPath_matrix_modulus_coefficient_le {B : ℝ} {n : ℕ}
    (hB : 1 ≤ B) (hn : 1 ≤ n) :
    19*(n:ℝ)*Real.sqrt ((n:ℝ)^2*(B*onScaleTime n)) ≤
      (19*Real.sqrt B)*(n:ℝ)^3 := by
  have hN : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hN0 : (0:ℝ) ≤ n := zero_le_one.trans hN
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hScale : onScaleTime n ≤ (n:ℝ)^2 := by
    unfold onScaleTime
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hN
      (by norm_num : (1/3:ℝ) ≤ 2)
  have hRoot : Real.sqrt (onScaleTime n) ≤ (n:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨hN0,hScale⟩
  rw [Real.sqrt_mul (sq_nonneg (n:ℝ)),Real.sqrt_sq hN0,Real.sqrt_mul hB0]
  have h := mul_le_mul_of_nonneg_left hRoot
    (show 0 ≤ 19*Real.sqrt B*(n:ℝ)^2 by positivity)
  convert h using 1 <;> ring

theorem dysonPath_mesh_oneThird_eq (n : ℕ) :
    (((n^15:ℕ):ℝ)⁻¹)^(1/3:ℝ) = ((n:ℝ)^5)⁻¹ := by
  rw [Nat.cast_pow,Real.inv_rpow (pow_nonneg (Nat.cast_nonneg n) 15),
    ←Real.rpow_natCast_mul (Nat.cast_nonneg n)]
  norm_num only [Nat.cast_ofNat,mul_one_div,div_self (by norm_num : (3:ℝ) ≠ 0)]
  exact congrArg Inv.inv (Real.rpow_natCast (n:ℝ) (5:ℕ))

theorem eventually_dysonPath_mesh_error (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop, ∀ i < n,
      2*(K*(n:ℝ)^3)*(((n^15:ℕ):ℝ)⁻¹)^(1/3:ℝ) ≤ onScaleInverseRank i := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hN.eventually_ge_atTop (2*K),eventually_ge_atTop (1:ℕ)] with n hn hn₁
  intro i hi
  let r : ℝ := n
  have hr₁ : 1 ≤ r := Nat.one_le_cast.mpr hn₁
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have hR : r⁻¹ ≤ onScaleInverseRank i := by
    have hi' : (i:ℝ)+1 ≤ r := by
      change (i:ℝ)+1 ≤ (n:ℝ)
      exact_mod_cast Nat.succ_le_of_lt hi
    calc
      r⁻¹ = r^(-(1:ℝ)) := by rw [Real.rpow_neg hr.le,Real.rpow_one]
      _ ≤ r^(-(1/3:ℝ)) := Real.rpow_le_rpow_of_exponent_le hr₁ (by norm_num)
      _ ≤ onScaleInverseRank i :=
        Real.rpow_le_rpow_of_exponent_nonpos (by positivity) hi' (by norm_num)
  have h₀ : 2*(K*r^3)*(r^5)⁻¹ ≤ r⁻¹ := by
    apply le_of_mul_le_mul_right (a := r^5) _ (pow_pos hr _)
    field_simp [hr.ne']
    exact hn
  have hMesh : (((n^15:ℕ):ℝ)⁻¹)^(1/3:ℝ) ≤ (r^5)⁻¹ := (dysonPath_mesh_oneThird_eq n).le
  exact (mul_le_mul_of_nonneg_left hMesh (by positivity)).trans (h₀.trans hR)

theorem eventually_dysonPath_mesh_time {B : ℝ} (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, B*((n^15:ℕ):ℝ)⁻¹ ≤ B⁻¹/2 := by
  have hPow : Tendsto (fun n : ℕ => (n:ℝ)^15) atTop atTop :=
    (tendsto_pow_atTop (by decide : (15:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hLimit : Tendsto (fun n : ℕ => B*((n^15:ℕ):ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [Nat.cast_pow,mul_zero] using (tendsto_inv_atTop_zero.comp hPow).const_mul B
  exact (hLimit.eventually_lt_const (half_pos (inv_pos.mpr hB))).mono fun _ h => h.le

theorem dysonPath_modulus_failure_le_bridgeGapMesh {n : ℕ} (hn : 1 ≤ n) :
    10*(n:ℝ)^2*Real.exp (-(n:ℝ)^2/2) ≤
      (n:ℝ)*(2*Real.exp (-(n:ℝ)/5)+10*Real.exp (5*(n:ℝ)-(n:ℝ)^2/16)) := by
  let r : ℝ := n
  have hr : 0 ≤ r := zero_le_one.trans (Nat.one_le_cast.mpr hn)
  have hExp : r ≤ Real.exp r := by linarith only [Real.add_one_le_exp r]
  have hRate : r*Real.exp (-r^2/2) ≤ Real.exp (5*r-r^2/16) := by
    calc
      _ ≤ Real.exp r*Real.exp (-r^2/2) :=
        mul_le_mul_of_nonneg_right hExp (Real.exp_nonneg _)
      _ = Real.exp (r-r^2/2) := by rw [←Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hr,sq_nonneg r])
  have hMul := mul_le_mul_of_nonneg_left hRate (show 0 ≤ 10*r by positivity)
  have hExtra : 0 ≤ r*(2*Real.exp (-r/5)) := by positivity
  change 10*r^2*Real.exp (-r^2/2) ≤ r*(2*Real.exp (-r/5)+10*Real.exp (5*r-r^2/16))
  nlinarith only [hMul,hExtra]

theorem exists_dysonPath_simultaneous_failure_budget :
    ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      10*(n:ℝ)^2*Real.exp (-(n:ℝ)^2/2)+
        ((n^15+1:ℕ):ℝ)*(2*Real.exp (-(1/2:ℝ)*(Real.log (n:ℝ))^2)) ≤
      c⁻¹*Real.exp (-c*(Real.log (n:ℝ))^2) := by
  obtain ⟨c,hc,hTail⟩ := eventually_bridgeGapMesh_tail (c := (1/2:ℝ))
    (C₀ := 1) (C := 10) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨c,hc,?_⟩
  filter_upwards [hTail,eventually_ge_atTop (1:ℕ)] with n hTail hn
  have hTail' : (n:ℝ)*(2*Real.exp (-(n:ℝ)/5)+10*Real.exp (5*(n:ℝ)-(n:ℝ)^2/16))+
      ((n^15+1:ℕ):ℝ)*(2*Real.exp (-(1/2:ℝ)*(Real.log (n:ℝ))^2)) ≤
      c⁻¹*Real.exp (-c*(Real.log (n:ℝ))^2) := by
    simpa only [mul_one,inv_div,inv_one,div_one] using hTail
  exact (add_le_add_right (dysonPath_modulus_failure_le_bridgeGapMesh hn) _).trans hTail'

theorem eventually_dysonPath_logNineteen_absorbed (B : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      Real.sqrt B*(Real.log (n:ℝ))^19+1 ≤ (Real.log (n:ℝ))^20 := by
  have hLog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hLog.eventually_ge_atTop (max 1 (Real.sqrt B+1))] with n hn
  have hOne : 1 ≤ Real.log (n:ℝ) := (le_max_left _ _).trans hn
  have hLarge : Real.sqrt B+1 ≤ Real.log (n:ℝ) := (le_max_right _ _).trans hn
  have hPower : 1 ≤ (Real.log (n:ℝ))^19 := one_le_pow₀ hOne
  have hMul := mul_le_mul_of_nonneg_left hLarge
    (pow_nonneg (zero_le_one.trans hOne) 19)
  nlinarith only [hPower,hMul]

end
end AggarwalHuang

import AggarwalHuang.CriticalDysonScaling
import AggarwalHuang.SemicircleQuantiles

/-!
# The curvature of the semicircle comparison wall
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

def criticalSemicircleStretch (δ : ℝ) : ℝ := 1+Real.sqrt δ

def criticalSemicircleCount (m : ℕ) (δ : ℝ) : ℕ :=
  ⌊(criticalSemicircleStretch δ)^2*(criticalRadius m δ)^3⌋₊

def criticalSemicircleRank (m : ℕ) (δ : ℝ) : ℝ :=
  (criticalCount m+1)/(criticalSemicircleCount m δ:ℝ)

def criticalSemicircleCoefficient (m : ℕ) (δ : ℝ) : ℝ :=
  criticalSemicircleStretch δ * semicircleLocation (criticalSemicircleRank m δ)

theorem semicircleLocation_depth_le {q : ℝ} (hq : q ∈ Icc (0:ℝ) (1/2)) :
    2-semicircleLocation q ≤ (Real.sqrt 2/(3*Real.pi))^(-(2/3:ℝ))*q^(2/3:ℝ) := by
  let d := 2-semicircleLocation q
  let c := Real.sqrt 2/(3*Real.pi)
  have hC : 0 < c := by unfold c; positivity
  have hD : 0 ≤ d := sub_nonneg.mpr (semicircleLocation_spec
    ⟨hq.1,hq.2.trans (by norm_num)⟩).1.2
  have h := (semicircleLocation_depth_bounds_near_edge hq).1
  have h1 : d^(3/2:ℝ) ≤ q/c := (le_div_iff₀ hC).mpr (by simpa [d,c,mul_comm] using h)
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hD _) h1 (by norm_num : (0:ℝ) ≤ 2/3)
  change d ≤ c^(-(2/3:ℝ))*q^(2/3:ℝ)
  rwa [← Real.rpow_mul hD,show (3/2:ℝ)*(2/3) = 1 by norm_num,Real.rpow_one,
    Real.div_rpow hq.1 hC.le,div_eq_inv_mul,← Real.rpow_neg hC.le] at h2

theorem criticalSemicircleRank_le {m : ℕ} {δ : ℝ} (hδ : δ ∈ Ioo (0:ℝ) (1/4)) :
    criticalSemicircleRank m δ ∈ Icc (0:ℝ) (4*δ^3) ∧
      2*criticalCount m ≤ (criticalSemicircleCount m δ:ℝ) := by
  let N := criticalCount m
  let T := criticalRadius m δ
  let σ := criticalSemicircleStretch δ
  let M := criticalSemicircleCount m δ
  have hN := criticalCount_pos m
  have hN₁ : 1 ≤ N := by unfold N criticalCount; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hσ : 1 ≤ σ := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hT : T^3 = N/δ^3 := by
    dsimp only [T,criticalRadius,N]
    rw [div_pow,criticalTimeScale_cube]
  have hδ3 := pow_pos hδ.1 3
  have hδ' : δ^3 ≤ (1/4:ℝ)^3 := pow_le_pow_left₀ hδ.1.le hδ.2.le _
  have hPow : N/δ^3 ≤ σ^2*T^3 := by
    rw [hT]
    exact le_mul_of_one_le_left (div_nonneg hN.le hδ3.le) (one_le_pow₀ hσ)
  have hBig : 4*N ≤ N/δ^3 := by
    apply (le_div_iff₀ hδ3).mpr
    have h := mul_le_mul_of_nonneg_left hδ' (show 0 ≤ 4*N by positivity)
    norm_num at h
    linarith
  have hFloor : σ^2*T^3 < (M:ℝ)+1 := Nat.lt_floor_add_one _
  have hHalf : N/(2*δ^3) ≤ (M:ℝ) := by
    rw [show N/(2*δ^3) = (N/δ^3)/2 by ring]
    have h2 : 2 ≤ N/δ^3 := by linarith
    linarith
  have hM : 0 < (M:ℝ) := (div_pos hN (mul_pos (by norm_num) hδ3)).trans_le hHalf
  have hR : (N+1)/(M:ℝ) ≤ 4*δ^3 := calc
    _ ≤ (2*N)/(N/(2*δ^3)) :=
      div_le_div₀ (by positivity) (by linarith) (by positivity) hHalf
    _ = _ := by field_simp [hN.ne',hδ.1.ne']; ring
  exact ⟨⟨div_nonneg (by positivity) hM.le,hR⟩,by linarith⟩

theorem eventually_criticalSemicircleCoefficient {δ : ℕ → ℝ}
    (hδ : ∀ m, δ m ∈ Ioo (0:ℝ) (1/4)) (hδ₀ : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ m in atTop, 2+Real.sqrt 2*δ m ≤ criticalSemicircleCoefficient m (δ m) := by
  let C := (Real.sqrt 2/(3*Real.pi))^(-(2/3:ℝ))*(4:ℝ)^(2/3:ℝ)
  have hC : 0 < C := by unfold C; positivity
  have hU : Tendsto (fun m => Real.sqrt (δ m)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hδ₀
  filter_upwards [hU.eventually_lt_const (show 0 < 1/(4*C) by positivity)] with m hm
  let d := δ m
  let u := Real.sqrt d
  let q := criticalSemicircleRank m d
  let γ := semicircleLocation q
  have hd : d ∈ Ioo (0:ℝ) (1/4) := hδ m
  have hu : 0 < u := Real.sqrt_pos.mpr hd.1
  have hu2 : u^2 = d := Real.sq_sqrt hd.1.le
  have hU₁ : u ≤ 1/2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [hd.2]⟩
  have hQ := (criticalSemicircleRank_le (m := m) hd).1
  have hqHalf : q ∈ Icc (0:ℝ) (1/2) := by
    refine ⟨hQ.1,hQ.2.trans ?_⟩
    have h := pow_le_pow_left₀ hd.1.le hd.2.le 3
    norm_num at h
    linarith
  have hγ : 2-γ ≤ C*d^2 := by
    refine (semicircleLocation_depth_le hqHalf).trans ?_
    have hR := Real.rpow_le_rpow hQ.1 hQ.2 (by norm_num : (0:ℝ) ≤ 2/3)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (pow_nonneg hd.1.le _),
      ← Real.rpow_natCast_mul hd.1.le, show (↑(3:ℕ):ℝ)*(2/3) = 2 by norm_num] at hR
    have hTwo : d^(2:ℝ) = d^(2:ℕ) := Real.rpow_natCast d 2
    rw [hTwo] at hR
    unfold C
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hR (Real.rpow_nonneg (by positivity) _)
  have huC : 4*C*u ≤ 1 := by
    have h := (lt_div_iff₀ (show 0 < 4*C by positivity)).mp hm
    change (Real.sqrt d)*(4*C) < 1 at h
    nlinarith
  have hD₂ : d^2 ≤ u^2 := by
    have hdU : d ≤ u := by
      rw [← hu2]
      nlinarith [mul_nonneg hu.le (show 0 ≤ 1-u by linarith)]
    exact pow_le_pow_left₀ hd.1.le hdU 2
  have hcost : (1+u)*(2-γ) ≤ u/2 := calc
    _ ≤ (1+u)*(C*d^2) := mul_le_mul_of_nonneg_left hγ (by positivity)
    _ ≤ 2*(C*u^2) := mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hD₂ hC.le)
      (by positivity) (by norm_num)
    _ ≤ u/2 := by
      have h := mul_le_mul_of_nonneg_right huC hu.le
      nlinarith
  have hRoot : Real.sqrt 2*d ≤ u := by
    have hR : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    have h := mul_le_mul_of_nonneg_left hU₁ hu.le
    rw [← hu2]
    nlinarith [mul_le_mul_of_nonneg_right hR (sq_nonneg u)]
  change 2+Real.sqrt 2*d ≤ (1+u)*γ
  nlinarith only [hcost,hRoot,hu]

end

end AggarwalHuang

module

public import HalfSpaceKPZ.Polymer.BoundPhaseIntegrated

/-! # The bound-phase normalization for the touching term -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem cuberoot_cube {T : ℝ} (hT : 0 ≤ T) : (T^(1/3:ℝ))^3 = T := by
  rw [← rpow_mul_natCast hT]
  norm_num

/-- The cube-root expressions give the physical boundary strength and
spatial offset used in Theorem 1.4. -/
theorem touchingPhase_parameter_formulas {T : ℝ} (hT : 0 < T) (c β : ℝ) :
    c*β/T^(1/3:ℝ) = c*β*T^(-(1/3):ℝ) ∧
      β*(T^(1/3:ℝ))^2 = β*T^(2/3:ℝ) := by
  constructor
  · rw [rpow_neg hT.le,div_eq_mul_inv]
  · rw [← rpow_mul_natCast hT.le]
    norm_num

private theorem touching_gap {T β c t : ℝ} (hT : 0 < T) :
    let r := T^(1/3:ℝ)
    c*β/r*(T*t)-2*β*r^2 = (c*t-2)*β*r^2 := by
  intro r
  have hr : 0 < r := rpow_pos_of_pos hT _
  have hT' : r^3 = T := cuberoot_cube hT.le
  rw [← hT']
  field_simp [hr.ne']

/-- Exact rescaling from the bound-phase point height to (5.18), keeping
the moving duration in both the center and the variance. -/
theorem boundPhaseNormalize_eq_touching {T β c t : ℝ} (hT : 0 < T)
    (hβ : 0 < β) (ht : 2 < c*t) (H : ℝ) :
    let r := T^(1/3:ℝ)
    boundPhaseNormalize (c*β/r) (T*t) (2*β*r^2) H =
      ((H+T*t/24)/r-c/2*(c*t-4)*β^2)/sqrt ((c*t-2)*β) := by
  intro r
  have hr : 0 < r := rpow_pos_of_pos hT _
  have hT' : r^3 = T := cuberoot_cube hT.le
  have hG : 0 < (c*t-2)*β := mul_pos (sub_pos.mpr ht) hβ
  have hD : sqrt ((c*t-2)*β*r^2) = sqrt ((c*t-2)*β)*r := by
    rw [sqrt_mul hG.le,sqrt_sq hr.le]
  unfold boundPhaseNormalize
  rw [touching_gap hT,hD]
  have he : (c*β/r)^2*(T*t)/2-c*β/r*(2*β*r^2) = r*(c/2*(c*t-4)*β^2) := by
    rw [← hT']
    field_simp [hr.ne']
    ring
  have hnum : H+T*t/24-(c*β/r)^2*(T*t)/2+c*β/r*(2*β*r^2) =
      H+T*t/24-r*(c/2*(c*t-4)*β^2) := by linarith
  rw [hnum]
  rw [mul_comm (sqrt ((c*t-2)*β)),← div_div,sub_div,mul_div_cancel_left₀ _ hr.ne']

/-- For `c*t ≥ 3`, the manuscript's touching parameters satisfy all
moving-parameter hypotheses of Proposition 3.5, with gap fraction `1/3`. -/
theorem touchingPhase_boundPhase_hypotheses (T β t : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hT₀ : ∀ N, 0 < T N) (hT : Tendsto T atTop atTop)
    (hβ₀ : ∀ N, 0 < β N) (hβ : Tendsto β atTop atTop)
    (ht₀ : ∀ N, 0 < t N) (ht : ∀ᶠ N in atTop, 3 ≤ c*t N) :
    let r (N : ℕ) := (T N)^(1/3:ℝ)
    let b (N : ℕ) := c*β N/r N
    let u (N : ℕ) := T N*t N
    let x (N : ℕ) : ℝ≥0 := (2*β N*(r N)^2).toNNReal
    (∀ N, 0 < u N) ∧ Tendsto u atTop atTop ∧ Tendsto x atTop atTop ∧
      (∀ N, 0 < b N) ∧ Tendsto (fun N ↦ b N*(u N)^(1/3:ℝ)) atTop atTop ∧
      (∀ᶠ N in atTop, (1/3:ℝ)*(b N*u N) ≤ b N*u N-(x N : ℝ)) := by
  intro r b u x
  have hr (N : ℕ) : 0 < r N := rpow_pos_of_pos (hT₀ N) _
  have hr' : Tendsto r atTop atTop := (tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp hT
  have hu (N : ℕ) : 0 < u N := mul_pos (hT₀ N) (ht₀ N)
  have hb (N : ℕ) : 0 < b N := div_pos (mul_pos hc (hβ₀ N)) (hr N)
  have hx (N : ℕ) : (x N : ℝ) = 2*β N*(r N)^2 :=
    Real.coe_toNNReal _ (mul_nonneg (mul_nonneg two_pos.le (hβ₀ N).le) (sq_nonneg _))
  refine ⟨hu,?_,?_,hb,?_,?_⟩
  · refine tendsto_atTop_mono' _ ?_ (hT.const_mul_atTop (show 0 < (3:ℝ)/c by positivity))
    filter_upwards [ht] with N hN
    change (3/c)*T N ≤ T N*t N
    rw [mul_comm (3/c) (T N)]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mpr (by linarith)) (hT₀ N).le
  · rw [← NNReal.tendsto_coe_atTop]
    simp only [hx]
    exact (hβ.const_mul_atTop two_pos).atTop_mul_atTop₀ ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hr')
  · let K := (3/c)^(1/3:ℝ)
    have hK : 0 < K := rpow_pos_of_pos (div_pos (by norm_num) hc) _
    refine tendsto_atTop_mono' _ ?_ ((hβ.const_mul_atTop hc).const_mul_atTop hK)
    filter_upwards [ht] with N hN
    change K*(c*β N) ≤ c*β N/r N*(T N*t N)^(1/3:ℝ)
    rw [mul_rpow (hT₀ N).le (ht₀ N).le]
    change K*(c*β N) ≤ c*β N/r N*(r N*(t N)^(1/3:ℝ))
    rw [show c*β N/r N*(r N*(t N)^(1/3:ℝ)) = c*β N*(t N)^(1/3:ℝ) by field_simp [(hr N).ne'],mul_comm K]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (div_nonneg (by norm_num) hc.le)
      ((div_le_iff₀ hc).mpr (by linarith)) (by norm_num)) (mul_pos hc (hβ₀ N)).le
  · filter_upwards [ht] with N hN
    have hbu : b N*u N = c*t N*β N*(r N)^2 := by
      change c*β N/r N*(T N*t N) = _
      rw [← cuberoot_cube (hT₀ N).le]
      change c*β N/r N*((r N)^3*t N) = _
      field_simp [(hr N).ne']
    rw [hbu,hx]
    nlinarith [mul_nonneg (show 0 ≤ c*t N-3 by linarith) (mul_nonneg (hβ₀ N).le (sq_nonneg (r N)))]

/-- The moving critical duration lies in the touching regime, and the
touching mean and standard deviation have their critical limits. -/
theorem criticalTouchingScales (β t : ℕ → ℝ) {c κ : ℝ} (hc : 0 < c)
    (hβ₀ : ∀ N, 0 < β N) (hβ : Tendsto β atTop atTop)
    (hκ : Tendsto (fun N ↦ (β N)^(3/2:ℝ)*(t N-4/c)) atTop (𝓝 κ)) :
    Tendsto t atTop (𝓝 (4/c)) ∧ (∀ᶠ N in atTop, 3 ≤ c*t N) ∧
      Tendsto (fun N ↦ (c/2*(c*t N-4)*(β N)^2)/sqrt (2*β N)) atTop (𝓝 (c^2*κ/(2*sqrt 2))) ∧
      Tendsto (fun N ↦ sqrt ((c*t N-2)*β N)/sqrt (2*β N)) atTop (𝓝 1) := by
  let v (N : ℕ) := (β N)^(3/2:ℝ)
  have hv₀ N : 0 < v N := rpow_pos_of_pos (hβ₀ N) _
  have hv : Tendsto v atTop atTop := (tendsto_rpow_atTop (by norm_num : 0 < (3/2:ℝ))).comp hβ
  have ht₀ : Tendsto (fun N ↦ t N-4/c) atTop (𝓝 0) := by
    have h := hκ.mul (hv.const_div_atTop (1:ℝ))
    rw [mul_zero] at h
    refine h.congr' (Eventually.of_forall fun N ↦ ?_)
    change v N*(t N-4/c)*(1/v N) = _
    field_simp [(hv₀ N).ne']
  have ht : Tendsto t atTop (𝓝 (4/c)) := by
    simpa only [sub_add_cancel,zero_add] using ht₀.add_const (4/c)
  have hc₄ : c*(4/c) = 4 := by field_simp
  have hct : Tendsto (fun N ↦ c*t N) atTop (𝓝 4) := by simpa only [hc₄] using ht.const_mul c
  have h₃ : ∀ᶠ N in atTop, 3 ≤ c*t N := hct.eventually (eventually_ge_nhds (by norm_num))
  refine ⟨ht,h₃,?_,?_⟩
  · have hh := hκ.const_mul (c^2/(2*sqrt 2))
    rw [div_mul_eq_mul_div] at hh
    refine hh.congr' (Eventually.of_forall fun N ↦ ?_)
    change c^2/(2*sqrt 2)*(v N*(t N-4/c)) = (c/2*(c*t N-4)*(β N)^2)/sqrt (2*β N)
    rw [sqrt_mul (by norm_num : 0 ≤ (2:ℝ)),mul_comm (sqrt 2) (sqrt (β N))]
    have hhβ : (β N)^2/sqrt (β N) = v N := by
      rw [sqrt_eq_rpow,← rpow_natCast,← rpow_sub (hβ₀ N)]
      norm_num [v]
    rw [← div_div (c/2*(c*t N-4)*(β N)^2) (sqrt (β N)) (sqrt 2),
      mul_div_assoc (c/2*(c*t N-4)) ((β N)^2) (sqrt (β N)),hhβ]
    field_simp [hc.ne',sqrt_ne_zero'.mpr (show 0 < (2:ℝ) by norm_num)]
  · have h : Tendsto (fun N ↦ (c*t N-2)/2) atTop (𝓝 1) := by
      convert (hct.sub_const 2).div_const 2 using 1
      norm_num
    have hh := (continuous_sqrt.tendsto (1:ℝ)).comp h
    rw [sqrt_one] at hh
    refine hh.congr' ?_
    filter_upwards [h₃] with N hN
    change sqrt ((c*t N-2)/2) = sqrt ((c*t N-2)*β N)/sqrt (2*β N)
    rw [sqrt_div (by linarith),sqrt_mul (by linarith : 0 ≤ c*t N-2),sqrt_mul (by norm_num : 0 ≤ (2:ℝ))]
    field_simp [sqrt_ne_zero'.mpr (hβ₀ N),sqrt_ne_zero'.mpr (show 0 < (2:ℝ) by norm_num)]

end HalfSpaceKPZ.Polymer

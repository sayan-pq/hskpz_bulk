import AggarwalHuang.SquareRootQuantileGaps

/-!
# Square-root density mass in windows around an edge quantile
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped Interval

noncomputable section

theorem edgeMass_bounds_of_squareRootDensity {f : ℝ → ℝ} (hf : Continuous f)
    {L E a b : ℝ}
    (h : ∀ y ∈ Icc L E, a*Real.sqrt (E-y) ≤ f y ∧ f y ≤ b*Real.sqrt (E-y))
    {x : ℝ} (hx : x ∈ Icc L E) :
    ((2/3:ℝ)*a)*(E-x)^(3/2:ℝ) ≤ (∫ y in x..E, f y) ∧
      (∫ y in x..E, f y) ≤ ((2/3:ℝ)*b)*(E-x)^(3/2:ℝ) := by
  have hA : Continuous (fun y => a*Real.sqrt (E-y)) := by fun_prop
  have hB : Continuous (fun y => b*Real.sqrt (E-y)) := by fun_prop
  have hLo := intervalIntegral.integral_mono_on hx.2 (hA.intervalIntegrable (μ := volume) x E)
    (hf.intervalIntegrable (μ := volume) x E) (fun y hy => (h y ⟨hx.1.trans hy.1,hy.2⟩).1)
  have hHi := intervalIntegral.integral_mono_on hx.2 (hf.intervalIntegrable (μ := volume) x E)
    (hB.intervalIntegrable (μ := volume) x E) (fun y hy => (h y ⟨hx.1.trans hy.1,hy.2⟩).2)
  rw [intervalIntegral.integral_const_mul,integral_sqrt_rightEndpoint] at hLo hHi
  constructor
  · convert hLo using 1
    ring
  · convert hHi using 1
    ring

theorem edgeQuantile_depth_le_mass_rpow {f : ℝ → ℝ} (hf : Continuous f)
    {L E a b : ℝ} (ha : 0 < a)
    (h : ∀ y ∈ Icc L E, a*Real.sqrt (E-y) ≤ f y ∧ f y ≤ b*Real.sqrt (E-y))
    {x p : ℝ} (hx : x ∈ Icc L E) (hMass : (∫ y in x..E, f y) = p) :
    E-x ≤ (p/((2/3:ℝ)*a))^(2/3:ℝ) := by
  have hA : 0 < (2/3:ℝ)*a := by positivity
  have hD : 0 ≤ E-x := sub_nonneg.mpr hx.2
  have hL := (edgeMass_bounds_of_squareRootDensity hf h hx).1
  rw [hMass] at hL
  have hI : (E-x)^(3/2:ℝ) ≤ p/((2/3:ℝ)*a) :=
    (le_div_iff₀ hA).mpr (by nlinarith only [hL])
  have hR := Real.rpow_le_rpow (Real.rpow_nonneg hD _) hI (by norm_num : (0:ℝ)≤2/3)
  rw [← Real.rpow_mul hD,show (3/2:ℝ)*(2/3)=1 by norm_num,Real.rpow_one] at hR
  exact hR

/-- A leftward quantile displacement increases the count mass by at
least the window width times the square-root lower density at the
original quantile. -/
theorem edgeMass_increase_of_left_shift {f : ℝ → ℝ} (hf : Continuous f)
    {L E a b : ℝ} (ha : 0 < a)
    (h : ∀ y ∈ Icc L E, a*Real.sqrt (E-y) ≤ f y ∧ f y ≤ b*Real.sqrt (E-y))
    {x ε : ℝ} (hε : 0 ≤ ε) (hx : x ≤ E) (hL : L ≤ x-ε) :
    ε*(a*Real.sqrt (E-x)) ≤ (∫ y in x-ε..E, f y)-(∫ y in x..E, f y) := by
  have hx' : x-ε ≤ x := sub_le_self _ hε
  have hI (y : ℝ) (hy : y ∈ Icc (x-ε) x) : a*Real.sqrt (E-x) ≤ f y :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_left hy.2 _)) ha.le).trans
      (h y ⟨hL.trans hy.1,hy.2.trans hx⟩).1
  have hW := intervalIntegral.integral_mono_on hx'
    (continuous_const.intervalIntegrable (μ := volume) (x-ε) x)
    (hf.intervalIntegrable (μ := volume) (x-ε) x) hI
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_sub_cancel] at hW
  have hAdd := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (x-ε) x)
    (hf.intervalIntegrable (μ := volume) x E)
  linarith only [hW,hAdd]

/-- A rightward shift removes at least the mass in its first half-depth
subwindow, including when the new threshold lies past the edge. -/
theorem edgeMass_decrease_of_right_shift {f : ℝ → ℝ} (hf : Continuous f)
    {L E a b : ℝ} (ha : 0 < a)
    (h : ∀ y ∈ Icc L E, a*Real.sqrt (E-y) ≤ f y ∧ f y ≤ b*Real.sqrt (E-y))
    {x ε : ℝ} (hε : 0 ≤ ε) (hx : x ∈ Icc L E) :
    min ε ((E-x)/2)*(a*Real.sqrt ((E-x)/2)) ≤
      (∫ y in x..E, f y)-(∫ y in min (x+ε) E..E, f y) := by
  let d := min ε ((E-x)/2)
  let u := x+d
  let v := min (x+ε) E
  have hD : 0 ≤ d := le_min hε (div_nonneg (sub_nonneg.mpr hx.2) (by norm_num))
  have hX : x ≤ u := le_add_of_nonneg_right hD
  have hU : u ≤ E := by unfold u; linarith [(min_le_right ε ((E-x)/2)),hx.2]
  have hUV : u ≤ v := le_min (add_le_add_right (min_le_left _ _) _) hU
  have hV : v ≤ E := min_le_right _ _
  have hI (y : ℝ) (hy : y ∈ Icc x u) : a*Real.sqrt ((E-x)/2) ≤ f y := by
    have hG : (E-x)/2 ≤ E-y := by
      have hh := hy.2
      change y ≤ x+d at hh
      linarith [min_le_right ε ((E-x)/2)]
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) ha.le).trans
      (h y ⟨hx.1.trans hy.1,hy.2.trans hU⟩).1
  have hW := intervalIntegral.integral_mono_on hX
    (continuous_const.intervalIntegrable (μ := volume) x u)
    (hf.intervalIntegrable (μ := volume) x u) hI
  rw [intervalIntegral.integral_const,smul_eq_mul,show u-x=d by unfold u; ring] at hW
  have hNon : 0 ≤ ∫ y in u..v, f y :=
    intervalIntegral.integral_nonneg hUV fun y hy =>
      (mul_nonneg ha.le (Real.sqrt_nonneg _)).trans (h y ⟨hx.1.trans (hX.trans hy.1),hy.2.trans hV⟩).1
  have hA := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) x u) (hf.intervalIntegrable (μ := volume) u v)
  have hB := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) x v) (hf.intervalIntegrable (μ := volume) v E)
  change d*(a*Real.sqrt ((E-x)/2)) ≤ (∫ y in x..E, f y)-(∫ y in v..E, f y)
  linarith only [hW,hNon,hA,hB]

end
end AggarwalHuang

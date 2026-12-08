import AggarwalHuang.SemicircleQuantiles
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Quantile gaps for a density with a square-root right edge
-/

namespace AggarwalHuang

open Set MeasureTheory
open scoped Interval

noncomputable section

theorem integral_sqrt_rightEndpoint (x E : ℝ) :
    (∫ y in x..E, Real.sqrt (E-y)) = (2/3:ℝ)*(E-x)^(3/2:ℝ) := by
  rw [intervalIntegral.integral_comp_sub_left Real.sqrt E,sub_self]
  simp_rw [Real.sqrt_eq_rpow]
  rw [integral_rpow (by left; norm_num)]
  norm_num
  ring

/-- The cumulative square-root upper bound converts a lower density
bound into a lower bound in terms of cumulative mass itself. -/
theorem squareRootDensity_ge_mass_rpow {f : ℝ → ℝ} (hf : Continuous f)
    {L E a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ x ∈ Icc L E, a*Real.sqrt (E-x) ≤ f x ∧ f x ≤ b*Real.sqrt (E-x))
    {x : ℝ} (hx : x ∈ Icc L E) :
    (a/((2/3:ℝ)*b)^(1/3:ℝ))*(∫ y in x..E, f y)^(1/3:ℝ) ≤ f x := by
  let F := ∫ y in x..E, f y
  have hCont : Continuous (fun y : ℝ => b*Real.sqrt (E-y)) := by fun_prop
  have hB := intervalIntegral.integral_mono_on hx.2 (hf.intervalIntegrable (μ := volume) x E)
    (hCont.intervalIntegrable (μ := volume) x E)
    (fun y hy => (h y ⟨hx.1.trans hy.1,hy.2⟩).2)
  rw [intervalIntegral.integral_const_mul,integral_sqrt_rightEndpoint] at hB
  have hF : 0 ≤ F := intervalIntegral.integral_nonneg hx.2 fun y hy =>
    (mul_nonneg ha.le (Real.sqrt_nonneg _)).trans (h y ⟨hx.1.trans hy.1,hy.2⟩).1
  have hC : 0 < (2/3:ℝ)*b := by positivity
  have hR := Real.rpow_le_rpow hF (show F ≤ ((2/3:ℝ)*b)*(E-x)^(3/2:ℝ) from hB.trans_eq (by ring))
    (show (0:ℝ) ≤ 1/3 by norm_num)
  rw [Real.mul_rpow hC.le (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _),
    ← Real.rpow_mul (sub_nonneg.mpr hx.2),show (3/2:ℝ)*(1/3) = 1/2 by norm_num,
    ← Real.sqrt_eq_rpow] at hR
  have hD : 0 < ((2/3:ℝ)*b)^(1/3:ℝ) := Real.rpow_pos_of_pos hC _
  refine (mul_le_mul_of_nonneg_left hR (div_nonneg ha.le hD.le)).trans ?_
  have he : a/((2/3:ℝ)*b)^(1/3:ℝ)*(((2/3:ℝ)*b)^(1/3:ℝ)*Real.sqrt (E-x)) =
      a*Real.sqrt (E-x) := by
    rw [← mul_assoc,div_mul_cancel₀ _ hD.ne']
  rw [he]
  exact (h x hx).1

/-- The classical (q^{2/3}-p^{2/3}) quantile gap estimate used in
the small-support Dyson argument. -/
theorem gap_le_of_squareRootDensity {f : ℝ → ℝ} (hf : Continuous f)
    {L E a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ x ∈ Icc L E, a*Real.sqrt (E-x) ≤ f x ∧ f x ≤ b*Real.sqrt (E-x))
    {x y p q : ℝ} (hx : L ≤ x) (hxy : x ≤ y) (hy : y ≤ E)
    (hp : 0 < p) (hpx : (∫ z in y..E, f z) = p) (hqx : (∫ z in x..E, f z) = q) :
    y-x ≤ (3*((2/3:ℝ)*b)^(1/3:ℝ)/(2*a))*(q^(2/3:ℝ)-p^(2/3:ℝ)) := by
  let F (z : ℝ) := ∫ w in z..E, f w
  let B := ((2/3:ℝ)*b)^(1/3:ℝ)
  let C := (2/3:ℝ)*(a/B)
  let G (z : ℝ) := F z^(2/3:ℝ)+C*z
  have hB : 0 < B := Real.rpow_pos_of_pos (by positivity) _
  have hC : 0 < C := by positivity
  have hFp (z : ℝ) (hz : z ∈ Icc x y) : 0 < F z := by
    refine hp.trans_le ?_
    have hI : 0 ≤ ∫ w in z..y, f w :=
      intervalIntegral.integral_nonneg hz.2 (fun w hw =>
        (mul_nonneg ha.le (Real.sqrt_nonneg _)).trans
          (h w ⟨hx.trans (hz.1.trans hw.1),hw.2.trans hy⟩).1)
    have hS := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) z y) (hf.intervalIntegrable (μ := volume) y E)
    change _+F y = F z at hS
    rw [show F y = p from hpx] at hS
    linarith only [hI,hS]
  have hF' (z : ℝ) : HasDerivAt F (-f z) z := by
    exact intervalIntegral.integral_hasDerivAt_left
      (hf.intervalIntegrable (μ := volume) z E)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hG (z : ℝ) (hz : z ∈ Icc x y) :
      HasDerivAt G ((2/3:ℝ)*(F z)^((2/3:ℝ)-1)*(-f z)+C) z := by
    have hD := ((hF' z).rpow_const (p := (2/3:ℝ)) (Or.inl (hFp z hz).ne')).add
      ((hasDerivAt_id z).const_mul C)
    convert hD using 1
    · rfl
    · simp only [mul_one]
      ring
  have hAnti : AntitoneOn G (Icc x y) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x y)
      (fun z hz => (hG z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hG z (interior_subset hz)).hasDerivWithinAt) (fun z hz => ?_)
    have hz' := interior_subset hz
    have hL := squareRootDensity_ge_mass_rpow hf ha hb h ⟨hx.trans hz'.1,hz'.2.trans hy⟩
    change (a/B)*(F z)^(1/3:ℝ) ≤ f z at hL
    have hP : 0 < (F z)^(1/3:ℝ) := Real.rpow_pos_of_pos (hFp z hz') _
    rw [show (2/3:ℝ)-1 = -(1/3:ℝ) by norm_num,Real.rpow_neg (hFp z hz').le]
    have h := (div_le_div_of_nonneg_right hL hP.le)
    rw [mul_div_cancel_right₀ _ hP.ne'] at h
    have hh := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2/3 by norm_num)
    change _+((2/3:ℝ)*(a/B)) ≤ 0
    linarith only [hh,show (2/3:ℝ)*((F z)^(1/3:ℝ))⁻¹*(-f z) =
      -(2/3:ℝ)*(f z/(F z)^(1/3:ℝ)) by ring]
  have hc := hAnti (show x ∈ Icc x y from ⟨le_rfl,hxy⟩)
    (show y ∈ Icc x y from ⟨hxy,le_rfl⟩) hxy
  change (F y)^(2/3:ℝ)+C*y ≤ (F x)^(2/3:ℝ)+C*x at hc
  rw [show F y = p from hpx,show F x = q from hqx] at hc
  have hDiv : y-x ≤ (q^(2/3:ℝ)-p^(2/3:ℝ))/C := (le_div_iff₀ hC).mpr (by linarith only [hc])
  refine hDiv.trans_eq ?_
  change (q^(2/3:ℝ)-p^(2/3:ℝ))/((2/3:ℝ)*(a/B)) = (3*B/(2*a))*(q^(2/3:ℝ)-p^(2/3:ℝ))
  field_simp

end
end AggarwalHuang

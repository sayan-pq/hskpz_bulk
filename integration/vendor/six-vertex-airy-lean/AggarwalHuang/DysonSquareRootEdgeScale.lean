import AggarwalHuang.SquareRootEdgeIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The scale at the square-root edge

The density in (19.7) has prefactor 2^(3/4)/π and cutoff
2^(-7/6)(3π)^(2/3). The edge equation determines z from the second
reciprocal moment, and the third reciprocal moment determines the
scale in (4.18).
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Interval Topology

noncomputable section

def dysonSquareRootCutoff : ℝ := (2:ℝ)^(-(7/6:ℝ))*(3*Real.pi)^(2/3:ℝ)

def dysonSquareRootPrefactor : ℝ := (2:ℝ)^(3/4:ℝ)/Real.pi

theorem dysonSquareRootCutoff_pos : 0 < dysonSquareRootCutoff := by
  unfold dysonSquareRootCutoff
  positivity

theorem dysonSquareRootPrefactor_pos : 0 < dysonSquareRootPrefactor := by
  unfold dysonSquareRootPrefactor
  positivity

private theorem squareRootEdgeIntegral_two_continuousOn {C : ℝ} (hC : 0 ≤ C) :
    ContinuousOn (fun z => squareRootEdgeIntegral C z 2) (Ioi 0) := by
  have hRad : ContinuousOn (dysonEdgeRadius C) (Ioi 0) :=
    Real.continuous_sqrt.continuousOn.comp
      (continuousOn_const.div continuousOn_id (fun z hz => (show 0 < z from hz).ne'))
      (fun _ _ => mem_univ _)
  have hPrim : Continuous rationalEdgePrimitive2 := by
    unfold rationalEdgePrimitive2
    have hDen : Continuous (fun w : ℝ => 1 + w ^ 2) := by fun_prop
    exact Real.continuous_arctan.sub (continuous_id.div hDen
      (fun w => (show 0 < 1 + w ^ 2 by positivity).ne'))
  have h := (hPrim.comp_continuousOn hRad).div Real.continuous_sqrt.continuousOn
    (fun z hz => (Real.sqrt_pos.mpr (show 0 < z from hz)).ne')
  apply h.congr
  intro z hz
  apply (eq_div_iff (Real.sqrt_pos.mpr (show 0 < z from hz)).ne').mpr
  rw [mul_comm]
  exact squareRootEdgeIntegral_two hC hz

theorem edgeEquation_strictAnti {C : ℝ} (hC : 0 < C) :
    StrictAntiOn (fun z => squareRootEdgeIntegral C z 2) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hCont (z : ℝ) (hz : 0 < z) :
      ContinuousOn (fun s : ℝ => Real.sqrt s/(z+s)^2) (Icc 0 C) := by
    apply Real.continuous_sqrt.continuousOn.div ((continuous_const.add continuous_id).pow 2).continuousOn
    intro s hs
    exact (pow_pos (add_pos_of_pos_of_nonneg hz hs.1) 2).ne'
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hC
    (hCont y hy') (hCont x hx')
  · intro s hs
    apply div_le_div_of_nonneg_left (Real.sqrt_nonneg s)
      (pow_pos (add_pos_of_pos_of_nonneg hx' hs.1.le) 2)
    exact pow_le_pow_left₀ (add_pos_of_pos_of_nonneg hx' hs.1.le).le
      (add_le_add_left hxy.le s) 2
  · refine ⟨C,⟨hC.le,le_rfl⟩,?_⟩
    exact div_lt_div_of_pos_left (Real.sqrt_pos.mpr hC)
      (pow_pos (add_pos hx' hC) 2) (pow_lt_pow_left₀
        (add_lt_add_left hxy C) (add_pos hx' hC).le (by decide : 2 ≠ 0))

/-- The unique real solution to the edge equation for the density in
(19.7). Existence uses only the two limits of the reciprocal moment. -/
theorem exists_unique_dysonSquareRootEdge {t : ℝ} (ht : 0 < t) :
    ∃! z : ℝ, 0 < z ∧ dysonSquareRootPrefactor *
      squareRootEdgeIntegral dysonSquareRootCutoff z 2 = t⁻¹ := by
  let C := dysonSquareRootCutoff
  let a := dysonSquareRootPrefactor
  have hC : 0 < C := dysonSquareRootCutoff_pos
  have ha : 0 < a := dysonSquareRootPrefactor_pos
  let f (z : ℝ) := a*squareRootEdgeIntegral C z 2
  have hF : ContinuousOn f (Ioi 0) :=
    continuousOn_const.mul (squareRootEdgeIntegral_two_continuousOn hC.le)
  have hMono : StrictAntiOn f (Ioi 0) := fun x hx y hy hxy =>
    mul_lt_mul_of_pos_left (edgeEquation_strictAnti hC hx hy hxy) ha
  have hFormula {z : ℝ} (hz : 0 < z) :
      f z = a*rationalEdgePrimitive2 (dysonEdgeRadius C z)/Real.sqrt z := by
    have h := squareRootEdgeIntegral_two hC.le hz
    apply (eq_div_iff (Real.sqrt_pos.mpr hz).ne').mpr
    dsimp only [f]
    rw [mul_assoc,mul_comm (squareRootEdgeIntegral C z 2),h]
  let R := (a*(Real.pi/2)*t+1)^2
  let p := rationalEdgePrimitive2 1
  have hp : 0 < p := (rationalEdgePrimitive2_bounds (by norm_num)).1
  let l := min C ((a*p*t/2)^2)
  have hR : 0 < R := sq_pos_of_pos (by positivity)
  have hl : 0 < l := lt_min hC (sq_pos_of_pos (by positivity))
  have hRight : f R ≤ t⁻¹ := by
    rw [hFormula hR]
    have hS : Real.sqrt R = a*(Real.pi/2)*t+1 :=
      Real.sqrt_sq (by positivity)
    have hR' : 0 < dysonEdgeRadius C R := Real.sqrt_pos.mpr (div_pos hC hR)
    have hM := (rationalEdgePrimitive2_bounds hR').2.1
    rw [hS]
    apply (div_le_iff₀ (by positivity : 0 < a*(Real.pi/2)*t+1)).mpr
    have hMul := mul_le_mul_of_nonneg_left hM ha.le
    have hCancel : t⁻¹*(a*(Real.pi/2)*t+1) = a*(Real.pi/2)+t⁻¹ := by
      rw [mul_add, mul_one]
      field_simp [ht.ne']
    rw [hCancel]
    exact hMul.trans (le_add_of_nonneg_right (inv_nonneg.mpr ht.le))
  have hLeft : t⁻¹ ≤ f l := by
    rw [hFormula hl]
    have hS : Real.sqrt l ≤ a*p*t/2 :=
      (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
    have hr : 1 ≤ dysonEdgeRadius C l := (Real.le_sqrt zero_le_one (div_nonneg hC.le hl.le)).mpr (by
      rw [one_pow,le_div_iff₀ hl,one_mul]
      exact min_le_left _ _)
    have hRP : p ≤ rationalEdgePrimitive2 (dysonEdgeRadius C l) := by
      dsimp only [p]
      rw [← integral_rationalEdge2, ← integral_rationalEdge2]
      have hC : Continuous (fun s : ℝ => 2*s^2/(1+s^2)^2) :=
        (show Continuous (fun s : ℝ => 2 * s ^ 2) by fun_prop).div
          (show Continuous (fun s : ℝ => (1 + s ^ 2) ^ 2) by fun_prop)
          (fun s => (show 0 < (1 + s ^ 2) ^ 2 by positivity).ne')
      exact intervalIntegral.integral_mono_interval le_rfl zero_le_one hr
        (ae_of_all _ fun s => by positivity) (hC.intervalIntegrable _ _)
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hl)).mpr
    have hZ := mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr ht.le)
    have he : t⁻¹*(a*p*t/2) = a*p/2 := by field_simp [ht.ne']
    rw [he] at hZ
    refine hZ.trans ((half_le_self (mul_nonneg ha.le hp.le)).trans ?_)
    exact mul_le_mul_of_nonneg_left hRP ha.le
  have hLR : l ≤ R := by
    by_contra! h
    exact (not_lt_of_ge (hRight.trans hLeft)) (hMono hR hl h)
  have hImage := intermediate_value_Icc' hLR
    (hF.mono (fun z hz => hl.trans_le hz.1)) (show t⁻¹ ∈ Icc (f R) (f l) from ⟨hRight,hLeft⟩)
  obtain ⟨z,hz,hEq⟩ := hImage
  have hz0 := hl.trans_le hz.1
  refine ⟨z,⟨hz0,hEq⟩,?_⟩
  intro w hw
  exact hMono.injOn hw.1 hz0 (hw.2.trans hEq.symm)

end

end AggarwalHuang

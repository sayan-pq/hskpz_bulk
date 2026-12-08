import AggarwalHuang.SmallSupportDysonClassicalLocations
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The explicit classical-gap coefficient in the small-source estimate

The square-root density constants give a coefficient below twenty-four.
Consequently the actual small-source density and classical locations
can be chosen with the paper's fixed gap coefficient twenty-five.
-/

namespace AggarwalHuang

open MeasureTheory Set
open scoped Interval

noncomputable section

theorem smallSupportDyson_classicalGapCoefficient_le_twentyFour :
    3*((2/3:ℝ)*(Real.sqrt 3/Real.pi))^(1/3:ℝ)/
      (2/(Real.sqrt 30*Real.pi)) ≤ 24 := by
  have hPiL : (3:ℝ) ≤ Real.pi := Real.pi_gt_three.le
  have hPiU : Real.pi ≤ (16/5:ℝ) := by linarith only [Real.pi_lt_d2]
  have hS3 : Real.sqrt 3 ≤ (7/4:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  have hS30 : Real.sqrt 30 ≤ (6:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  let b : ℝ := (2/3:ℝ)*(Real.sqrt 3/Real.pi)
  have hb : 0 ≤ b := by unfold b; positivity
  have hbU : b ≤ (3/4:ℝ)^3 := by
    have hQuot : Real.sqrt 3/Real.pi ≤ (7/12:ℝ) := by
      apply (div_le_iff₀ Real.pi_pos).mpr
      nlinarith only [hS3,hPiL]
    have hMul := mul_le_mul_of_nonneg_left hQuot (by norm_num : 0 ≤ (2/3:ℝ))
    dsimp only [b]
    nlinarith only [hMul]
  have hCube : (b^(1/3:ℝ))^3=b := by
    simpa only [one_div, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hb (by decide : (3:ℕ) ≠ 0)
  have hRoot : b^(1/3:ℝ) ≤ (3/4:ℝ) := by
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hb _) (by norm_num : 0 ≤ (3/4:ℝ))
      (by decide : (3:ℕ) ≠ 0)).mp
    rw [hCube]
    exact hbU
  have hDU : Real.sqrt 30*Real.pi ≤ (96/5:ℝ) := by
    have hMul := mul_le_mul hS30 hPiU Real.pi_pos.le (by norm_num : 0 ≤ (6:ℝ))
    norm_num at hMul ⊢
    exact hMul
  change 3*b^(1/3:ℝ)/(2/(Real.sqrt 30*Real.pi)) ≤ 24
  calc
    _ = (3/2:ℝ)*b^(1/3:ℝ)*(Real.sqrt 30*Real.pi) := by field_simp
    _ ≤ (3/2:ℝ)*(3/4:ℝ)*(96/5:ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hRoot (by norm_num)) hDU (by positivity) (by norm_num)
    _ ≤ 24 := by norm_num

/-- The actual deterministic density and classical locations have
the paper's fixed coefficient twenty-five, for every finite source
in the stated small support interval. -/
theorem exists_smallSupport_dysonClassicalLocations_twentyFive
    (m : ℕ) (x : Fin (m+1) → ℝ) (hx : ∀ i, |x i| ≤ (1/100:ℝ)) :
    ∃ (a b : ℝ) (v f : ℝ → ℝ) (γ : Fin (m+1) → ℝ),
      let ξ (u : ℝ) := dysonGraphEdge (criticalCount m)⁻¹ x u (v u)
      let L := ξ (-(3/4:ℝ))
      let E := ξ b
      Continuous v ∧ v a = 0 ∧ v b = 0 ∧ Continuous f ∧
      (∀ u ∈ Icc (-(3/4:ℝ)) b, f (ξ u) = v u/Real.pi) ∧
      (∀ i : Fin (m+1), i.val < (m+1)/2 →
        γ i ∈ Icc L E ∧ (∫ y in γ i..E, f y)=((i.val:ℝ)+1)/criticalCount m) ∧
      (∀ i j : Fin (m+1), i < j → j.val < (m+1)/2 →
        onScaleTime (m+1)^2*(γ i-γ j) ≤ 25*(onScaleRankHeight j-onScaleRankHeight i)) := by
  let A : ℝ := 1/(Real.sqrt 30*Real.pi)
  let B : ℝ := Real.sqrt 3/Real.pi
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  let C := 3*((2/3:ℝ)*B)^(1/3:ℝ)/(2*A)
  have hC : C ≤ 24 := by
    simpa only [C,A,B,mul_one_div] using smallSupportDyson_classicalGapCoefficient_le_twentyFour
  obtain ⟨a,b,v,ha,hb,hX,_,hRight,hv,hva,hvb,hMid⟩ := exists_smallSupport_dysonHeightGraph x hx
  have hR : dysonHeightMass x b 0=criticalCount m := (dysonHeightMass_zero x b).trans hRight
  obtain ⟨f,hf,hEq,hBounds,hMass⟩ :=
    exists_smallSupport_dysonDensity_of_heightGraph hx ha.2 hb hv hvb hMid hR
  let ξ (s : ℝ) := dysonGraphEdge (criticalCount m)⁻¹ x s (v s)
  let L := ξ (-(3/4:ℝ))
  let E := ξ b
  have hLE : L ≤ E := by
    have hAnti := strictMonoOn_dysonGraphEdge_along x (inv_pos.mpr (criticalCount_pos m)) hX hv (by
      intro r hr
      simpa only [inv_inv] using hMid r hr)
    exact hAnti.monotoneOn (show -(3/4:ℝ) ∈ Icc a b from ⟨by linarith [ha.2],by linarith [hb.1]⟩)
      (show b ∈ Icc a b from ⟨by linarith [ha.2,hb.1],le_rfl⟩) (by linarith [hb.1])
  obtain ⟨γ,hLoc,hGap⟩ := exists_onScale_quantiles_of_edgeDensity hf hLE hA hB hBounds hMass
    (m+1) (by omega)
  refine ⟨a,b,v,f,γ,hv,hva,hvb,hf,hEq,?_,?_⟩
  · intro i hi
    simpa only [L, E, ξ, criticalCount, Nat.cast_add, Nat.cast_one] using hLoc i hi
  · intro i j hij hj
    have hMon : onScaleRankHeight i ≤ onScaleRankHeight j := by
      unfold onScaleRankHeight
      apply Real.rpow_le_rpow (by positivity)
      exact add_le_add_left (Nat.cast_le.mpr (Fin.le_def.mp hij.le)) _
      norm_num
    exact (hGap i j hij hj).trans (mul_le_mul_of_nonneg_right (by linarith only [hC] : C ≤ 25)
      (sub_nonneg.mpr hMon))

end
end AggarwalHuang

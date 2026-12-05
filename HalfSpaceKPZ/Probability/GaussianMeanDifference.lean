module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # The independent common mode for two Gaussian midpoint coordinates -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace HalfSpaceKPZ

/-- The mean and half difference of two independent centered normals of
variance `v` are two independent centered normals of variance `v/2`. -/
theorem map_gaussianReal_prod_mean_halfDifference (v : ℝ≥0) :
    ((gaussianReal 0 v).prod (gaussianReal 0 v)).map
      (fun p : ℝ × ℝ ↦ ((p.1+p.2)/2,(p.1-p.2)/2)) =
      (gaussianReal 0 (v/2)).prod (gaussianReal 0 (v/2)) := by
  let γ := gaussianReal 0 v
  let μ := γ.prod γ
  let X : ℝ × ℝ → ℝ := Prod.fst
  let Y : ℝ × ℝ → ℝ := Prod.snd
  let S := fun p ↦ (X p+Y p)/2
  let D := fun p ↦ (X p-Y p)/2
  have hX : HasLaw X γ μ := measurePreserving_fst.hasLaw
  have hY : HasLaw Y γ μ := measurePreserving_snd.hasLaw
  have mX : Measurable X := measurable_fst
  have mY : Measurable Y := measurable_snd
  have hI : IndepFun X Y μ := indepFun_prod measurable_id measurable_id
  have hG := hI.hasGaussianLaw hX.hasGaussianLaw hY.hasGaussianLaw
  let L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    ((1/2:ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
      ((1/2:ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hLG : HasGaussianLaw (fun p ↦ (S p,D p)) μ := by
    convert hG.map L using 1
    funext p
    apply Prod.ext
    · change (X p+Y p)/2 = (1/2:ℝ)*(X p+Y p)
      ring
    · change (X p-Y p)/2 = (1/2:ℝ)*(X p-Y p)
      ring
  have hLpX := hX.hasGaussianLaw.memLp_two
  have hLpY := hY.hasGaussianLaw.memLp_two
  have hXY : covariance X Y μ = 0 := hI.covariance_eq_zero hLpX hLpY
  have hYX : covariance Y X μ = 0 := hI.symm.covariance_eq_zero hLpY hLpX
  have hXX : covariance X X μ = (v:ℝ) := by
    rw [covariance_self hX.aemeasurable,← variance_id_map hX.aemeasurable,hX.map_eq,variance_id_gaussianReal]
  have hYY : covariance Y Y μ = (v:ℝ) := by
    rw [covariance_self hY.aemeasurable,← variance_id_map hY.aemeasurable,hY.map_eq,variance_id_gaussianReal]
  have hSD : IndepFun S D μ := by
    apply hLG.indepFun_of_covariance_eq_zero
    have hS : S = fun p ↦ (1/2:ℝ)*(X p+Y p) := by funext; unfold S; ring
    have hD : D = fun p ↦ (1/2:ℝ)*(X p-Y p) := by funext; unfold D; ring
    rw [hS,hD,covariance_const_mul_left,covariance_const_mul_right]
    change (1/2:ℝ)*((1/2:ℝ)*covariance (X+Y) (fun p ↦ X p-Y p) μ) = _
    rw [covariance_fun_sub_right (hLpX.add hLpY) hLpX hLpY]
    change (1/2:ℝ)*((1/2:ℝ)*(covariance (X+Y) X μ-covariance (X+Y) Y μ)) = _
    rw [covariance_add_left hLpX hLpY hLpX,covariance_add_left hLpX hLpY hLpY,hXX,hYY,hXY,hYX]
    ring
  have hV : NNReal.mk ((1/2:ℝ)^2) (sq_nonneg _)*(v+v) = v/2 := by
    apply NNReal.eq
    change ((1/2:ℝ)^2)*((v:ℝ)+(v:ℝ)) = _
    rw [NNReal.coe_div,NNReal.coe_ofNat]
    ring
  have mS : Measurable S := (mX.add mY).div_const _
  have mD : Measurable D := (mX.sub mY).div_const _
  have hS : μ.map S = gaussianReal 0 (v/2) := by
    have hSum : HasLaw (fun p ↦ X p+Y p) (gaussianReal 0 (v+v)) μ :=
      ⟨(mX.add mY).aemeasurable,by simpa only [zero_add,Pi.add_def] using gaussianReal_add_gaussianReal_of_indepFun hI hX hY⟩
    have h := (gaussianReal_const_mul hSum (1/2:ℝ)).map_eq
    rw [mul_zero,hV] at h
    simpa only [S,div_eq_mul_inv,mul_comm,one_mul] using h
  have hD : μ.map D = gaussianReal 0 (v/2) := by
    have hNeg : HasLaw (fun p ↦ -Y p) γ μ := by simpa only [γ,neg_zero,Pi.neg_def] using gaussianReal_neg hY
    have hI' : IndepFun X (fun p ↦ -Y p) μ := hI.comp measurable_id measurable_neg
    have hSum : HasLaw (fun p ↦ X p-Y p) (gaussianReal 0 (v+v)) μ :=
      ⟨(mX.sub mY).aemeasurable,by simpa only [zero_add,Pi.add_def,sub_eq_add_neg] using
        gaussianReal_add_gaussianReal_of_indepFun hI' hX hNeg⟩
    have h := (gaussianReal_const_mul hSum (1/2:ℝ)).map_eq
    rw [mul_zero,hV] at h
    simpa only [D,div_eq_mul_inv,mul_comm,one_mul] using h
  change μ.map (fun p ↦ (S p,D p)) = _
  rw [hSD.map_prod_eq_prod_map_map mS.aemeasurable mD.aemeasurable,hS,hD]

end HalfSpaceKPZ

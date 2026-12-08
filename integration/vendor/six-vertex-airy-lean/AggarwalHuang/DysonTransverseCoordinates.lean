import AggarwalHuang.GaussianSeparatedPoleIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Volume-preserving coordinates for the transverse saddle rays
-/

namespace AggarwalHuang

open Complex MeasureTheory

noncomputable section

def dysonTransverseLinearEquiv : ℂ ≃ₗ[ℝ] ℂ where
  toFun z := (((z.re+z.im)/2:ℝ):ℂ)+((z.re-z.im:ℝ):ℂ)*I
  invFun z := ((z.re+z.im/2:ℝ):ℂ)+((z.re-z.im/2:ℝ):ℂ)*I
  left_inv z := by apply Complex.ext <;> simp <;> ring
  right_inv z := by apply Complex.ext <;> simp <;> ring
  map_add' z w := by apply Complex.ext <;> simp <;> ring
  map_smul' r z := by apply Complex.ext <;> simp <;> ring

theorem dysonTransverseLinearEquiv_det :
    LinearMap.det dysonTransverseLinearEquiv.toLinearMap= -1 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI]
  have hMat : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI dysonTransverseLinearEquiv.toLinearMap=
      !![(1/2:ℝ),1/2;1,-1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [LinearMap.toMatrix_apply,Complex.coe_basisOneI,Complex.coe_basisOneI_repr,
        dysonTransverseLinearEquiv]
  rw [hMat,Matrix.det_fin_two]
  norm_num

theorem measurePreserving_dysonTransverseLinearEquiv :
    MeasurePreserving dysonTransverseLinearEquiv (volume : Measure ℂ) volume := by
  refine ⟨dysonTransverseLinearEquiv.toContinuousLinearEquiv.continuous.measurable,?_⟩
  change Measure.map dysonTransverseLinearEquiv.toLinearMap volume=volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume
    (by rw [dysonTransverseLinearEquiv_det]; norm_num),dysonTransverseLinearEquiv_det]
  norm_num

def dysonTransverseCoordinate (p : ℝ×ℝ) : ℂ :=
  (((p.1+p.2)/2:ℝ):ℂ)+((p.1-p.2:ℝ):ℂ)*I

theorem dysonTransverseCoordinate_eq_comp : dysonTransverseCoordinate=
    dysonTransverseLinearEquiv ∘ Complex.measurableEquivRealProd.symm := by
  funext p
  simp only [dysonTransverseCoordinate,Function.comp_apply,dysonTransverseLinearEquiv,
    LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,Complex.measurableEquivRealProd_symm_apply]

theorem measurePreserving_dysonTransverseCoordinate :
    MeasurePreserving dysonTransverseCoordinate ((volume : Measure ℝ).prod volume) volume := by
  rw [dysonTransverseCoordinate_eq_comp,← Measure.volume_eq_prod]
  exact measurePreserving_dysonTransverseLinearEquiv.comp Complex.volume_preserving_equiv_real_prod.symm

theorem measurableEmbedding_dysonTransverseCoordinate : MeasurableEmbedding dysonTransverseCoordinate := by
  rw [dysonTransverseCoordinate_eq_comp]
  exact dysonTransverseLinearEquiv.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding.comp
    Complex.measurableEquivRealProd.symm.measurableEmbedding

theorem dysonTransverseCoordinate_norm_sq_le (p : ℝ×ℝ) :
    ‖dysonTransverseCoordinate p‖^2≤2*(p.1^2+p.2^2) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [dysonTransverseCoordinate,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero,
    Complex.add_im,Complex.mul_im,mul_one,zero_add]
  nlinarith only [sq_nonneg (p.1+p.2)]

end
end AggarwalHuang

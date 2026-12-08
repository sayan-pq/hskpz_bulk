import AggarwalHuang.BridgePairMultiplicativeMoments
import AggarwalHuang.GaussianPairPencilRealRoots

/-!
# The exact half-line count generating function for a bridge marginal
-/

namespace AggarwalHuang

open Matrix Set MeasureTheory
open SixVertexJams.Dyson

noncomputable section

private theorem heatPairPencilMatrix_zero_entry {n : ℕ} (t u : ℝ) (x y : Fin n → ℝ)
    (s : ℝ) (i j : Fin n) :
    heatPairPencilMatrix t u x y s 0 i j=
      ∫ z in Ioi s,heatDensity t (z-x i)*heatDensity u (z-y j) := by
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    by_cases hz : s < z <;> simp [heatPairPencilMatrix,heatHalflinePencilWeight,hz]

/-- The actual bridge count has the finite determinant generating
function with the two-Gaussian-family half-line compression. -/
theorem integral_pow_one_add_gueCountAbove_bridge {n : ℕ} {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y) (s v : ℝ) :
    (∫ z,(1+v)^(gueCountAbove s z)
      ∂dysonBridgeMarginalMeasure t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩) =
      (1+v • heatPairCountCompression t u x y s).det := by
  classical
  let w (z : ℝ) := if z ∈ Ioi s then 1+v else 1
  have hw : Measurable w := Measurable.ite measurableSet_Ioi measurable_const measurable_const
  have hB (z : ℝ) : ‖w z‖ ≤ max 1 ‖1+v‖ := by
    by_cases hz : z ∈ Ioi s
    · simpa only [w,if_pos hz] using le_max_right (1:ℝ) ‖1+v‖
    · simpa only [w,if_neg hz,norm_one] using le_max_left (1:ℝ) ‖1+v‖
  have hProd (z : Fin n → ℝ) : (1+v)^(gueCountAbove s z)=∏ j,w (z j) := by
    rw [← dysonCountIn_Ioi,dysonCountIn,← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hz : s < z j <;> simp [w,mem_Ioi,hz]
  simp_rw [hProd]
  rw [integral_prod_dysonBridgeMarginalMeasure ht hu hx hy hw hB]
  let M := heatMatrix (t+u) x y
  let H := heatPairPencilMatrix t u x y s 0
  let D := heatPairCountCompression t u x y s
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr (det_heatMatrix_pos (add_pos ht hu) hx hy).ne'
  have hWeighted : (Matrix.of fun i j : Fin n => ∫ z,heatDensity t (z-x i)*(heatDensity u (y j-z)*w z))=M+v • H := by
    ext i j
    let f := fun z => heatDensity t (z-x i)*heatDensity u (z-y j)
    have hf := integrable_heatPair ht hu (x i) (y j)
    have hWeight (z : ℝ) : heatDensity t (z-x i)*(heatDensity u (y j-z)*w z)=
        f z+v*(Ioi s).indicator f z := by
      rw [heatDensity_sub_symm u (y j) z]
      by_cases hz : s < z <;> simp [w,mem_Ioi,hz,f] <;> ring
    simp only [Matrix.of_apply]
    simp_rw [hWeight]
    rw [integral_add hf ((hf.indicator measurableSet_Ioi).const_mul v),integral_const_mul,
      integral_indicator measurableSet_Ioi]
    have hFull : (∫ z,f z)=heatDensity (t+u) (y j-x i) := by
      simpa only [heatDensity_sub_symm u (y j)] using integral_heatDensity_mul t u (x i) (y j) ht hu
    rw [hFull]
    simp only [M,H,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,heatPairPencilMatrix_zero_entry,heatMatrix]
  rw [hWeighted]
  have hMat : (M+v • H)*M⁻¹=1+v • D := by
    rw [add_mul,smul_mul_assoc,Matrix.mul_nonsing_inv _ hM]
    rfl
  rw [← hMat,Matrix.det_mul,Matrix.det_nonsing_inv,div_eq_mul_inv,Ring.inverse_eq_inv]

theorem integral_exp_gueCountAbove_bridge {n : ℕ} {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y) (s θ : ℝ) :
    (∫ z,Real.exp (θ*(gueCountAbove s z:ℝ))
      ∂dysonBridgeMarginalMeasure t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩) =
      (1+(Real.exp θ-1) • heatPairCountCompression t u x y s).det := by
  have h := integral_pow_one_add_gueCountAbove_bridge ht hu hx hy s (Real.exp θ-1)
  have hOne : 1+(Real.exp θ-1)=Real.exp θ := by ring
  simpa only [hOne,← Real.exp_nat_mul,mul_comm θ] using h

end
end AggarwalHuang

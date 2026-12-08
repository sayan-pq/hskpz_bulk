import AggarwalHuang.StieltjesConvolutionScaling
import AggarwalHuang.TallRectangleDensityRegularity
import Mathlib.Data.Real.Pointwise

/-!
# The classical locations under the rescaling used in Lemma 11.5
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped ENNReal NNReal Pointwise

noncomputable section

theorem measureReal_smul_map_mul_Ici (μ : Measure ℝ) (a : ℝ≥0)
    {b : ℝ} (hb : 0 < b) (s : ℝ) :
    (a • μ.map (fun x : ℝ => b*x)).real (Ici (b*s)) = (a:ℝ)*μ.real (Ici s) := by
  have hMap : Measurable (fun x : ℝ => b*x) := measurable_const.mul measurable_id
  have he : (fun x : ℝ => b*x) ⁻¹' Ici (b*s) = Ici s := by
    ext x
    simp only [mem_preimage,mem_Ici,mul_le_mul_iff_right₀ hb]
  rw [measureReal_nnreal_smul_apply,map_measureReal_apply hMap measurableSet_Ici,he]

theorem upperTailQuantile_smul_map_mul (μ : Measure ℝ) {a : ℝ≥0} (ha : 0 < a)
    {b : ℝ} (hb : 0 < b) (y : ℝ) :
    upperTailQuantile (fun s => (a • μ.map (fun x : ℝ => b*x)).real (Ici s)) ((a:ℝ)*y) =
      b*upperTailQuantile (fun s => μ.real (Ici s)) y := by
  let ν := a • μ.map (fun x : ℝ => b*x)
  have haR : 0 < (a:ℝ) := NNReal.coe_pos.mpr ha
  have he : {z : ℝ | (a:ℝ)*y ≤ ν.real (Ici z)} = b • {s : ℝ | y ≤ μ.real (Ici s)} := by
    ext z
    change ((a:ℝ)*y ≤ ν.real (Ici z)) ↔ z ∈ (fun s : ℝ => b*s) '' {s : ℝ | y ≤ μ.real (Ici s)}
    constructor
    · intro hz
      have hB : b*(z/b) = z := by field_simp
      refine ⟨z/b,?_ ,hB⟩
      change y ≤ μ.real (Ici (z/b))
      rw [← hB,measureReal_smul_map_mul_Ici μ a hb,mul_le_mul_iff_right₀ haR] at hz
      exact hz
    · rintro ⟨s,hs,rfl⟩
      rw [measureReal_smul_map_mul_Ici μ a hb,mul_le_mul_iff_right₀ haR]
      exact hs
  unfold upperTailQuantile
  change sSup {z : ℝ | (a:ℝ)*y ≤ ν.real (Ici z)} = _
  rw [he,Real.sSup_smul_of_nonneg hb.le,smul_eq_mul]

/-- Definition 4.21 commutes with positive spatial dilation and is unchanged by mass normalization.
The statement includes the extended-real locations at out-of-range ranks. -/
theorem finiteClassicalLocation_smul_map_mul (μ : Measure ℝ) {a : ℝ≥0} (ha : 0 < a)
    {b : ℝ} (hb : 0 < b) (n : ℕ) (j : ℤ) :
    finiteClassicalLocation (a • μ.map (fun x : ℝ => b*x)) n j =
      (b:EReal)*finiteClassicalLocation μ n j := by
  have hMap : Measurable (fun x : ℝ => b*x) := measurable_const.mul measurable_id
  unfold finiteClassicalLocation
  by_cases h₁ : j < 1
  · simp only [h₁,if_true,EReal.coe_mul_top_of_pos hb]
  · simp only [h₁,if_false]
    by_cases h₂ : (n:ℤ) < j
    · simp only [h₂,if_true,EReal.coe_mul_bot_of_pos hb]
    · simp only [h₂,if_false]
      have hm : (a • μ.map (fun x : ℝ => b*x)).real univ = (a:ℝ)*μ.real univ := by
        rw [measureReal_nnreal_smul_apply,map_measureReal_apply hMap MeasurableSet.univ,preimage_univ]
      rw [hm]
      rw [show (a:ℝ)*μ.real univ*(2*(j:ℝ)-1)/(2*(n:ℝ)) =
          (a:ℝ)*(μ.real univ*(2*(j:ℝ)-1)/(2*(n:ℝ))) by ring,
        upperTailQuantile_smul_map_mul μ ha hb,EReal.coe_mul]

end

end AggarwalHuang

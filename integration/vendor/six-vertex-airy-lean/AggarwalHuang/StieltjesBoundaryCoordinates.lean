import AggarwalHuang.StieltjesAdmissibleBoundary
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Global real coordinates for the Stieltjes characteristic
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology NNReal

noncomputable section

def stieltjesBoundaryCoordinate (μ : Measure ℝ) (τ E : ℝ) : ℝ :=
  (stieltjesCharacteristic μ τ (stieltjesBoundaryPoint μ τ E)).re

theorem continuous_stieltjesBoundaryCoordinate
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    Continuous (stieltjesBoundaryCoordinate μ τ) := by
  let w := stieltjesBoundaryPoint μ τ
  have hW := continuous_stieltjesBoundaryPoint μ hμ hτ
  have hL : LipschitzOnWith (τ⁻¹).toNNReal (stieltjesTransform μ) (range w) := by
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    rintro _ ⟨E,rfl⟩ _ ⟨F,rfl⟩
    obtain ⟨hE,hEI,hEJ⟩ := admissible_stieltjesBoundaryPoint μ hμ hτ E
    obtain ⟨hF,hFI,hFJ⟩ := admissible_stieltjesBoundaryPoint μ hμ hτ F
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hτ.le)]
    exact norm_stieltjesTransform_sub_le_of_square_bounds μ hF hE hFI hEI hFJ hEJ
  have hm : Continuous (fun E => stieltjesTransform μ (w E)) :=
    continuousOn_univ.mp (hL.continuousOn.comp hW.continuousOn
      (fun E _ => mem_range_self E))
  exact Complex.continuous_re.comp (hW.sub (continuous_const.mul hm))

theorem strictMono_stieltjesBoundaryCoordinate
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    StrictMono (stieltjesBoundaryCoordinate μ τ) := by
  intro E F hEF
  obtain ⟨hE,hEI,hEJ⟩ := admissible_stieltjesBoundaryPoint μ hμ hτ E
  obtain ⟨hF,hFI,hFJ⟩ := admissible_stieltjesBoundaryPoint μ hμ hτ F
  have hJ₁ : τ*(∫ x : ℝ, ‖((x:ℂ)-stieltjesBoundaryPoint μ τ E)⁻¹‖^2 ∂μ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hEJ hτ.le).trans_eq (mul_inv_cancel₀ hτ.ne')
  have hJ₂ : τ*(∫ x : ℝ, ‖((x:ℂ)-stieltjesBoundaryPoint μ τ F)⁻¹‖^2 ∂μ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hFJ hτ.le).trans_eq (mul_inv_cancel₀ hτ.ne')
  exact re_stieltjesCharacteristic_lt_of_re_lt μ hμ hτ
    (by simpa only [stieltjesBoundaryPoint,stieltjesSpectralPoint_re] using hEF)
    hE hF hEI hFI hJ₁ hJ₂
    (stieltjesCharacteristic_boundaryPoint_im μ hμ hτ E)
    (stieltjesCharacteristic_boundaryPoint_im μ hμ hτ F)

theorem abs_stieltjesBoundaryCoordinate_sub_le
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (E : ℝ) :
    |stieltjesBoundaryCoordinate μ τ E-E| ≤ τ*((τ⁻¹+μ.real univ)/2) := by
  obtain ⟨-,hI,hJ⟩ := admissible_stieltjesBoundaryPoint μ hμ hτ E
  have hm := norm_stieltjesTransform_le_of_square_bound μ hI hJ
  unfold stieltjesBoundaryCoordinate stieltjesCharacteristic
  rw [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    show (stieltjesBoundaryPoint μ τ E).re = E from stieltjesSpectralPoint_re _ _,
    sub_sub_cancel_left,abs_neg,abs_mul,abs_of_pos hτ]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hm) hτ.le

theorem surjective_stieltjesBoundaryCoordinate
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    Function.Surjective (stieltjesBoundaryCoordinate μ τ) := by
  let Y := stieltjesBoundaryCoordinate μ τ
  let C := τ*((τ⁻¹+μ.real univ)/2)
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg hτ.le (div_nonneg (add_nonneg (inv_nonneg.mpr hτ.le) ENNReal.toReal_nonneg) (by norm_num))
  have hY := continuous_stieltjesBoundaryCoordinate μ hμ hτ
  intro y
  let a := y-C-1
  let b := y+C+1
  have ha := abs_le.mp (abs_stieltjesBoundaryCoordinate_sub_le μ hμ hτ a)
  have hb := abs_le.mp (abs_stieltjesBoundaryCoordinate_sub_le μ hμ hτ b)
  have hab : a ≤ b := by dsimp only [a,b]; linarith only [hC]
  have hya : Y a ≤ y := by
    have hh : Y a-a ≤ C := ha.2
    dsimp only [a] at hh ⊢
    linarith only [hh]
  have hyb : y ≤ Y b := by
    have hh : -C ≤ Y b-b := hb.1
    dsimp only [b] at hh ⊢
    linarith only [hh]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc hab hY.continuousOn (show y ∈ Icc (Y a) (Y b) from ⟨hya,hyb⟩)
  exact ⟨x,hx⟩

def stieltjesBoundaryOrderIso
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (stieltjesBoundaryCoordinate μ τ)
    (strictMono_stieltjesBoundaryCoordinate μ hμ hτ)
    (surjective_stieltjesBoundaryCoordinate μ hμ hτ)

/-- The inverse real characteristic point, defined on the entire real axis. -/
def stieltjesBoundaryInverse
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) : ℂ :=
  stieltjesBoundaryPoint μ τ ((stieltjesBoundaryOrderIso μ hμ hτ).symm x)

theorem continuous_stieltjesBoundaryInverse
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    Continuous (stieltjesBoundaryInverse μ hμ hτ) :=
  (continuous_stieltjesBoundaryPoint μ hμ hτ).comp (stieltjesBoundaryOrderIso μ hμ hτ).symm.continuous

theorem stieltjesCharacteristic_boundaryInverse_eq
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    stieltjesCharacteristic μ τ (stieltjesBoundaryInverse μ hμ hτ x) = (x:ℂ) := by
  let I := stieltjesBoundaryOrderIso μ hμ hτ
  apply Complex.ext
  · change stieltjesBoundaryCoordinate μ τ (I.symm x) = x
    exact I.apply_symm_apply x
  · change (stieltjesCharacteristic μ τ (stieltjesBoundaryPoint μ τ (I.symm x))).im = 0
    exact stieltjesCharacteristic_boundaryPoint_im μ hμ hτ (I.symm x)

end

end AggarwalHuang

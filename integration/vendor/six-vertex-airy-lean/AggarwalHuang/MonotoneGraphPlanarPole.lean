import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A monotone graph has a shifted planar pole majorant

The reference zero may lie outside the original interval. Linear
extrapolation from the appropriate endpoint handles that case directly.
No global extension of either graph coordinate is required.
-/
namespace AggarwalHuang
open Complex Set
noncomputable section

set_option maxHeartbeats 600000

theorem exists_monotone_graph_zero_reference {a b : ℝ} (hab : a ≤ b)
    (Y : ℝ → ℝ) (hY : ContinuousOn Y (Icc a b))
    (hGrowth : ∀ r ∈ Icc a b,∀ q ∈ Icc a b,r ≤ q → (q-r)/4 ≤ Y q-Y r) :
    ∃ r ∈ Icc a b,∃ β : ℝ,∀ q ∈ Icc a b,
      |q-r| ≤ |q-β| ∧ |q-β| ≤ 4*|Y q| := by
  by_cases hA : 0 ≤ Y a
  · refine ⟨a,⟨le_rfl,hab⟩,a-4*Y a,fun q hq => ?_⟩
    have hQ : a-4*Y a ≤ q := by linarith only [hq.1,hA]
    rw [abs_of_nonneg (sub_nonneg.mpr hq.1),abs_of_nonneg (sub_nonneg.mpr hQ)]
    have h := hGrowth a ⟨le_rfl,hab⟩ q hq hq.1
    constructor
    · linarith only [hA]
    · linarith only [h,le_abs_self (Y q)]
  · by_cases hB : Y b ≤ 0
    · refine ⟨b,⟨hab,le_rfl⟩,b-4*Y b,fun q hq => ?_⟩
      have hQ : q ≤ b-4*Y b := by linarith only [hq.2,hB]
      rw [abs_of_nonpos (sub_nonpos.mpr hq.2),abs_of_nonpos (sub_nonpos.mpr hQ)]
      have h := hGrowth q hq b ⟨hab,le_rfl⟩ hq.2
      constructor
      · linarith only [hB]
      · linarith only [h,neg_le_abs (Y q)]
    · obtain ⟨r,hr,hZero⟩ := intermediate_value_Icc hab hY
        (show (0:ℝ) ∈ Icc (Y a) (Y b) from ⟨(lt_of_not_ge hA).le,(lt_of_not_ge hB).le⟩)
      refine ⟨r,hr,r,fun q hq => ⟨le_rfl,?_⟩⟩
      rcases le_total r q with hrq|hqr
      · have h := hGrowth r hr q hq hrq
        rw [hZero] at h
        rw [abs_of_nonneg (sub_nonneg.mpr hrq)]
        linarith only [h,le_abs_self (Y q)]
      · have h := hGrowth q hq r hr hqr
        rw [hZero] at h
        rw [abs_of_nonpos (sub_nonpos.mpr hqr)]
        linarith only [h,neg_le_abs (Y q)]

theorem exists_monotone_graph_planar_pole_majorant {a b : ℝ} (hab : a ≤ b)
    (X Y : ℝ → ℝ) (hY : ContinuousOn Y (Icc a b))
    (hX : ∀ q ∈ Icc a b,∀ r ∈ Icc a b,|X q-X r| ≤ 2*|q-r|)
    (hGrowth : ∀ r ∈ Icc a b,∀ q ∈ Icc a b,r ≤ q → (q-r)/4 ≤ Y q-Y r) :
    ∃ α β : ℝ,∀ p : ℝ,∀ q ∈ Icc a b,
      Real.sqrt ((p-α)^2+(q-β)^2) ≤
        13*‖(p:ℂ)-((X q:ℂ)+(Y q:ℂ)*I)‖ := by
  obtain ⟨r,hr,β,hRef⟩ := exists_monotone_graph_zero_reference hab Y hY hGrowth
  refine ⟨X r,β,fun p q hq => ?_⟩
  obtain ⟨hProj,hHeight⟩ := hRef q hq
  have hHorizontal : |X q-X r| ≤ 8*|Y q| :=
    (hX q hq r hr).trans (by linarith only [hProj,hHeight])
  let z := (p:ℂ)-((X q:ℂ)+(Y q:ℂ)*I)
  have hRe : |p-X q| ≤ ‖z‖ := by simpa only [z,Complex.sub_re,Complex.add_re,
    Complex.mul_I_re,Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero] using Complex.abs_re_le_norm z
  have hIm : |Y q| ≤ ‖z‖ := by simpa only [z,Complex.sub_im,Complex.add_im,
    Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,zero_add,zero_sub,abs_neg] using Complex.abs_im_le_norm z
  have hTri : |p-X r| ≤ |p-X q|+|X q-X r| := by
    calc
      |p-X r|=|(p-X q)+(X q-X r)| := by congr 1;ring
      _ ≤ _ := abs_add_le _ _
  have hSqrt : Real.sqrt ((p-X r)^2+(q-β)^2) ≤ |p-X r|+|q-β| := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨add_nonneg (abs_nonneg _) (abs_nonneg _),?_⟩
    nlinarith only [sq_abs (p-X r),sq_abs (q-β),mul_nonneg (abs_nonneg (p-X r)) (abs_nonneg (q-β))]
  exact hSqrt.trans (by linarith only [hTri,hHorizontal,hHeight,hRe,hIm])

theorem exists_monotone_graph_planar_pole_majorant_of_constants {a b C c : ℝ} (hab : a ≤ b)
    (X Y : ℝ → ℝ) (hY : ContinuousOn Y (Icc a b)) (hC : C ≤ 2) (hc : 1/4 ≤ c)
    (hX : ∀ q ∈ Icc a b,∀ r ∈ Icc a b,|X q-X r| ≤ C*|q-r|)
    (hGrowth : ∀ r ∈ Icc a b,∀ q ∈ Icc a b,r ≤ q → c*(q-r) ≤ Y q-Y r) :
    ∃ α β : ℝ,∀ p : ℝ,∀ q ∈ Icc a b,
      Real.sqrt ((p-α)^2+(q-β)^2) ≤
        13*‖(p:ℂ)-((X q:ℂ)+(Y q:ℂ)*I)‖ := by
  apply exists_monotone_graph_planar_pole_majorant hab X Y hY
  · intro q hq r hr
    exact (hX q hq r hr).trans (mul_le_mul_of_nonneg_right hC (abs_nonneg _))
  · intro r hr q hq hrq
    have h := hGrowth r hr q hq hrq
    have hScale := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hrq)
    linarith only [h,hScale]

end
end AggarwalHuang

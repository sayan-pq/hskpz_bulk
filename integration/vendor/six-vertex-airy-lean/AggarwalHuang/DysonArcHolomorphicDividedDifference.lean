import AggarwalHuang.DysonContourArcs
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Finite path independence of a holomorphic divided difference

The diagonal is included through the actual derivative. No pole-avoidance
condition on the paths is needed.
-/
namespace AggarwalHuang
open Complex Set Metric
noncomputable section

theorem complex_dslope_swap (f : ℂ → ℂ) (u v : ℂ) : dslope f u v=dslope f v u := by
  by_cases h : u=v
  · rw [h]
  · rw [dslope_of_ne _ (Ne.symm h),dslope_of_ne _ h,slope_def_field,slope_def_field]
    field_simp [sub_ne_zero.mpr h,sub_ne_zero.mpr (Ne.symm h)]
    ring

theorem DysonContourArc.integral_dslope_eq_of_same_endpoints_on_ball
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (γ : DysonContourArc a b) (η : DysonContourArc c d)
    {f : ℂ → ℂ} {z₀ v : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball z₀ R)) (hv : v ∈ ball z₀ R)
    (hγ : γ.path '' Icc a b ⊆ ball z₀ R) (hη : η.path '' Icc c d ⊆ ball z₀ R)
    (hStart : γ.path a=η.path c) (hEnd : γ.path b=η.path d) :
    γ.integral (fun u => dslope f u v)=η.integral (fun u => dslope f u v) := by
  have hD : DifferentiableOn ℂ (dslope f v) (ball z₀ R) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hv)).mpr hf
  obtain ⟨P,hP⟩ := hD.isExactOn_ball
  have hγI : γ.integral (fun u => dslope f u v)=P (γ.path b)-P (γ.path a) := by
    apply γ.integral_eq_sub_of_primitive hab
    · intro z hz
      rw [complex_dslope_swap f z v]
      exact hP z (hγ hz)
    · exact (hD.continuousOn.mono hγ).congr (fun z _ => complex_dslope_swap f z v)
  have hηI : η.integral (fun u => dslope f u v)=P (η.path d)-P (η.path c) := by
    apply η.integral_eq_sub_of_primitive hcd
    · intro z hz
      rw [complex_dslope_swap f z v]
      exact hP z (hη hz)
    · exact (hD.continuousOn.mono hη).congr (fun z _ => complex_dslope_swap f z v)
  rw [hγI,hηI,hStart,hEnd]

end
end AggarwalHuang

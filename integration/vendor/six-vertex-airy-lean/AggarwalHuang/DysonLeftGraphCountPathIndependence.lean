import AggarwalHuang.DysonLeftGraphCountHolomorphic
import AggarwalHuang.CompactUpperTangentBall
import Mathlib.Analysis.Complex.HasPrimitives

/-! # Exact native path independence of the left graph-count correction -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000

theorem upper_tangent_ball_subset_upper_left (R : ℝ) :
    ball ((R:ℂ)*I) R ⊆ {z : ℂ | 0 < z.im ∧ z.re < R+1} := by
  intro z hz
  have hN : ‖z-(R:ℂ)*I‖ < R := by simpa only [mem_ball,dist_eq_norm] using hz
  have hRe := Complex.re_le_norm (z-(R:ℂ)*I)
  have hIm := (abs_le.mp (Complex.abs_im_le_norm (z-(R:ℂ)*I))).1
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,sub_zero,mul_one] at hRe hIm
  exact ⟨by linarith only [hN,hIm],by linarith only [hRe,hN]⟩

theorem dyson_left_graph_count_native_path_independence {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hVelocity : ∀ y,‖G.velocity y‖ ≤ M)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (γ : DysonContourArc a b) (η : DysonContourArc c d)
    (hγUpper : ∀ u ∈ Icc a b,0 < (γ.path u).im) (hηUpper : ∀ u ∈ Icc c d,0 < (η.path u).im)
    (hγLeft : ∀ u ∈ Icc a b,(γ.path u).re < (G.path (γ.path u).im).re)
    (hηLeft : ∀ u ∈ Icc c d,(η.path u).re < (G.path (η.path u).im).re)
    (hStart : γ.path a=η.path c) (hEnd : γ.path b=η.path d) :
    γ.integral (dysonGraphCountIntegrand x t E G)=η.integral (dysonGraphCountIntegrand x t E G) := by
  let K := γ.path '' Icc a b ∪ η.path '' Icc c d
  have hK : IsCompact K :=
    (isCompact_Icc.image_of_continuousOn γ.continuousOn_path).union
      (isCompact_Icc.image_of_continuousOn η.continuousOn_path)
  have hUpper (z : ℂ) (hz : z ∈ K) : 0 < z.im := by
    rcases hz with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩
    · exact hγUpper u hu
    · exact hηUpper u hu
  obtain ⟨R,_hR,hBall⟩ := AggarwalHuang.IsCompact.exists_upper_tangent_ball hK hUpper
  let H := fun z => I*dysonVerticalCountKernel x t E (R+1) z
  have hHD : DifferentiableOn ℂ H (ball ((R:ℂ)*I) R) :=
    ((differentiableOn_dysonVerticalCountKernel_upper_left x ht E (R+1)).mono
      (upper_tangent_ball_subset_upper_left R)).const_mul I
  obtain ⟨P,hP⟩ := hHD.isExactOn_ball
  have hγBall : γ.path '' Icc a b ⊆ ball ((R:ℂ)*I) R := fun z hz => hBall (Or.inl hz)
  have hηBall : η.path '' Icc c d ⊆ ball ((R:ℂ)*I) R := fun z hz => hBall (Or.inr hz)
  have hγEq (z : ℂ) (hz : z ∈ γ.path '' Icc a b) : dysonGraphCountIntegrand x t E G z=H z := by
    obtain ⟨u,hu,rfl⟩ := hz
    exact dysonGraphCountIntegrand_eq_verticalKernel_of_left x ht E (R+1) G hBound hVel hVelocity (hγLeft u hu)
      (upper_tangent_ball_subset_upper_left R (hγBall (mem_image_of_mem _ hu))).2
  have hηEq (z : ℂ) (hz : z ∈ η.path '' Icc c d) : dysonGraphCountIntegrand x t E G z=H z := by
    obtain ⟨u,hu,rfl⟩ := hz
    exact dysonGraphCountIntegrand_eq_verticalKernel_of_left x ht E (R+1) G hBound hVel hVelocity (hηLeft u hu)
      (upper_tangent_ball_subset_upper_left R (hηBall (mem_image_of_mem _ hu))).2
  have hγIntegral : γ.integral (dysonGraphCountIntegrand x t E G)=P (γ.path b)-P (γ.path a) := by
    apply γ.integral_eq_sub_of_primitive hab
    · intro z hz
      rw [hγEq z hz]
      exact hP z (hγBall hz)
    · exact (hHD.continuousOn.mono hγBall).congr hγEq
  have hηIntegral : η.integral (dysonGraphCountIntegrand x t E G)=P (η.path d)-P (η.path c) := by
    apply η.integral_eq_sub_of_primitive hcd
    · intro z hz
      rw [hηEq z hz]
      exact hP z (hηBall hz)
    · exact (hHD.continuousOn.mono hηBall).congr hηEq
  rw [hγIntegral,hηIntegral,hStart,hEnd]

end
end AggarwalHuang

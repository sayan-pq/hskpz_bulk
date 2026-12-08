import AggarwalHuang.DeformedDysonCountContour
import AggarwalHuang.DysonLagrangeCircleDoublePole
import AggarwalHuang.DysonArcDoublePoleFubini

/-!
# The exact count mean on any admissible enclosing contour
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory Metric
open scoped Interval

noncomputable section

theorem deformedDysonCountMean_eq_enclosingContour {a b : ℝ} (hab : a<b)
    (Γ : DysonEnclosingContour a b) {n : ℕ} [Nonempty (Fin n)]
    {t r c : ℝ} (ht : 0<t) (hr : 0<r) (hc : max b r<c) {x : Fin n → ℝ}
    (hx : StrictMono x) (hInside : ∀ i, x i∈Ioo a b) (hR : ∀ i, |x i|<r) (y : ℝ) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
    (deformedDysonCountMean t x y:ℂ) =
      ((2*Real.pi:ℝ):ℂ)⁻¹*((2*Real.pi*I:ℂ)⁻¹*
        Γ.integral (fun z => (F z)⁻¹*∫ q : ℝ,
          F ((c:ℂ)+(q:ℂ)*I)/(((c:ℂ)+(q:ℂ)*I)-z)^2)) := by
  intro F
  let P := dysonStartingPolynomial x
  let W (q : ℝ) := (c:ℂ)+(q:ℂ)*I
  let h (z : ℂ) := Complex.exp (-((z-(y:ℂ))^2/((2*t:ℝ):ℂ)))
  have hcB : b<c := (le_max_left _ _).trans_lt hc
  have hcR : r<c := (le_max_right _ _).trans_lt hc
  have hF (z : ℂ) : F z=P.eval z*Complex.exp ((z-(y:ℂ))^2/((2*t:ℝ):ℂ)) := rfl
  have hPoint (w z : ℂ) :
      F w*(F z)⁻¹/(w-z)^2 =
        Complex.exp ((w-(y:ℂ))^2/((2*t:ℝ):ℂ))*(h z*P.eval w/((w-z)^2*P.eval z)) := by
    simp only [hF,h,Complex.exp_neg,mul_inv_rev,div_eq_mul_inv]
    ring
  have hNodeW (q : ℝ) (i : Fin n) : W q≠(x i:ℂ) := by
    intro he
    have hRe : (W q).re=c := by simp [W,Complex.add_re,Complex.mul_re]
    rw [he,Complex.ofReal_re] at hRe
    linarith [(abs_lt.mp (hR i)).2,hcR]
  have hCircle : ∀ i, (x i:ℂ)∈ball (0:ℂ) r := by
    intro i
    simpa only [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using hR i
  have hOutside (q : ℝ) : W q∉closedBall (0:ℂ) r := by
    intro he
    have h := (Complex.re_le_norm (W q)).trans (show ‖W q‖≤r by
      simpa only [mem_closedBall,dist_zero_right] using he)
    simp only [W,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero] at h
    exact hcR.not_ge h
  have hEq (q : ℝ) :
      (∮ z in C((0:ℂ),r), Complex.exp (finiteDysonPhase t y x (W q)-finiteDysonPhase t y x z)/(W q-z)^2) =
      Γ.integral (fun z => F (W q)*(F z)⁻¹/(W q-z)^2) := by
    have hExp {z : ℂ} (hz : z∈sphere (0:ℂ) r) :
        Complex.exp (finiteDysonPhase t y x (W q)-finiteDysonPhase t y x z)=F (W q)*(F z)⁻¹ := by
      have hNodeZ (i : Fin n) : z≠(x i:ℂ) := by
        intro he
        have hn : ‖z‖=r := by simpa only [mem_sphere,dist_zero_right] using hz
        rw [he,Complex.norm_real,Real.norm_eq_abs] at hn
        exact (hR i).ne hn
      rw [Complex.exp_sub,exp_finiteDysonPhase_eq x t y (W q) (hNodeW q),
        exp_finiteDysonPhase_eq x t y z hNodeZ]
      unfold F gaussianInverseHeatIntegrand
      rw [div_eq_mul_inv]
      ring
    have hRw (q : ℝ) : b<(W q).re := by
      simpa only [W,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero] using hcB
    have hDiff : Differentiable ℂ h := by unfold h; fun_prop
    calc
      _ = ∮ z in C((0:ℂ),r), F (W q)*(F z)⁻¹/(W q-z)^2 := by
        apply circleIntegral.integral_congr hr.le
        intro z hz
        dsimp only
        rw [hExp hz]
      _ = Complex.exp ((W q-(y:ℂ))^2/((2*t:ℝ):ℂ))*
          ∮ z in C((0:ℂ),r), h z*P.eval (W q)/((W q-z)^2*P.eval z) := by
        simp_rw [hPoint]
        rw [circleIntegral.integral_const_mul]
      _ = Complex.exp ((W q-(y:ℂ))^2/((2*t:ℝ):ℂ))*
          Γ.integral (fun z => h z*P.eval (W q)/((W q-z)^2*P.eval z)) := by
        rw [← enclosingContour_doublePole_eq_circle hab Γ hx hInside hr hCircle (hOutside q) (hRw q) hDiff]
      _ = _ := by
        rw [← Γ.integral_const_mul]
        apply Γ.integral_congr hab.le <;> intro z _ <;> exact (hPoint (W q) z).symm
  have hLNode (i : Fin n) : (x i:ℂ)∉Γ.lower.path '' Icc a b :=
    realNode_not_mem_arc (hInside i) Γ.lower_start Γ.lower_end
      (fun q hq => (Γ.lower_im_neg q hq).ne)
  have hUNode (i : Fin n) : (x i:ℂ)∉Γ.upper.path '' Icc a b :=
    realNode_not_mem_arc (hInside i) Γ.upper_start Γ.upper_end
      (fun q hq => (Γ.upper_im_pos q hq).ne')
  have hNe {γ : DysonContourArc a b} (hNode : ∀ i, (x i:ℂ)∉γ.path '' Icc a b)
      (s : ℝ) (hs : s∈Icc a b) : F (γ.path s)≠0 :=
    gaussianInverseHeatIntegrand_ne_zero_of_not_start x t y (γ.path s)
      (fun i he => hNode i (he ▸ mem_image_of_mem _ hs))
  obtain ⟨hLI,hLSwap⟩ := Γ.lower.integral_vertical_doublePole_swap_and_integrable hab.le Γ.lower_re_le hcB
    P ht y (hNe hLNode)
  obtain ⟨hUI,hUSwap⟩ := Γ.upper.integral_vertical_doublePole_swap_and_integrable hab.le Γ.upper_re_le hcB
    P ht y (hNe hUNode)
  rw [deformedDysonCountMean_eq_separatedContour ht hr hcR hx hR y]
  change ((2*Real.pi:ℝ):ℂ)⁻¹*((2*Real.pi*I:ℂ)⁻¹*∫ q : ℝ,
    ∮ z in C((0:ℂ),r), Complex.exp (finiteDysonPhase t y x (W q)-finiteDysonPhase t y x z)/(W q-z)^2)=_
  simp_rw [hEq]
  unfold DysonEnclosingContour.integral dysonTwoArcIntegral
  rw [integral_sub hLI hUI,hLSwap,hUSwap]

end
end AggarwalHuang

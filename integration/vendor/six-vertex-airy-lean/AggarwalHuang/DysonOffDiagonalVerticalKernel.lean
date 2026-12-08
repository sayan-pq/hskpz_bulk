import AggarwalHuang.DysonDeformedArcKernel
import AggarwalHuang.DysonArcSimplePoleFubini
import AggarwalHuang.DysonCircularPhaseResidue

/-!
# The actual off-diagonal Dyson kernel with an outer enclosing contour
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory
open scoped Interval

noncomputable section

theorem dysonDeformedKernel_eq_enclosingVertical_simplePole {a b : ℝ} (hab : a < b)
    (Γ : DysonEnclosingContour a b) {n : ℕ} [Nonempty (Fin n)]
    {t c : ℝ} (ht : 0 < t) {x : Fin n → ℝ} (hx : StrictMono x)
    (hInside : ∀ i, x i ∈ Ioo a b) (y z : ℝ) (hc : b < c) :
    let P := dysonStartingPolynomial x
    let Fy := gaussianInverseHeatIntegrand P t y
    let Fz := gaussianInverseHeatIntegrand P t z
    (dysonDeformedKernel t x y z:ℂ) =
      ((2*Real.pi*t:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹*
        Γ.integral (fun ζ => (Fz ζ)⁻¹*∫ q : ℝ,
          Fy (verticalLinePoint c q)/(verticalLinePoint c q-ζ)) := by
  intro P Fy Fz
  let σ := (Real.sqrt (2*Real.pi*t))⁻¹
  let C : ℂ := 2*Real.pi*I
  let V (ζ : ℂ) := (Fz ζ)⁻¹*∫ q : ℝ, Fy (verticalLinePoint c q)/(verticalLinePoint c q-ζ)
  have hFz : Continuous Fz := (differentiable_gaussianInverseHeatIntegrand P t z).continuous
  have hFW : Integrable (fun q : ℝ => Fy (verticalLinePoint c q)) :=
    integrable_gaussianInverseHeatIntegrand_vertical P ht y c
  have hLNode (i : Fin n) : (x i:ℂ) ∉ Γ.lower.path '' Icc a b :=
    realNode_not_mem_arc (hInside i) Γ.lower_start Γ.lower_end (fun q hq => (Γ.lower_im_neg q hq).ne)
  have hUNode (i : Fin n) : (x i:ℂ) ∉ Γ.upper.path '' Icc a b :=
    realNode_not_mem_arc (hInside i) Γ.upper_start Γ.upper_end (fun q hq => (Γ.upper_im_pos q hq).ne')
  have hCont {δ : DysonContourArc a b} (hNode : ∀ i, (x i:ℂ) ∉ δ.path '' Icc a b) :
      ContinuousOn (fun ζ => (Fz ζ)⁻¹) (δ.path '' Icc a b) := by
    apply hFz.continuousOn.inv₀
    rintro ζ ⟨q,hq,rfl⟩
    exact gaussianInverseHeatIntegrand_ne_zero_of_not_start x t z (δ.path q)
      (fun i he => hNode i (he ▸ mem_image_of_mem _ hq))
  have hLS := Γ.lower.integral_vertical_simplePole_swap_all hab.le Γ.lower_re_le hc
    Fy (fun ζ => (Fz ζ)⁻¹) (hCont hLNode) hFW
  have hUS := Γ.upper.integral_vertical_simplePole_swap_all hab.le Γ.upper_re_le hc
    Fy (fun ζ => (Fz ζ)⁻¹) (hCont hUNode) hFW
  have hSwap : (∫ q : ℝ, Γ.integral (fun ζ => Fy (verticalLinePoint c q)*(Fz ζ)⁻¹/
      (verticalLinePoint c q-ζ))) = Γ.integral V := by
    unfold DysonEnclosingContour.integral dysonTwoArcIntegral
    rw [integral_sub hLS.1 hUS.1,hLS.2.1,hUS.2.1]
  have hHeat (ζ : ℂ) : complexHeatDensity t ((z:ℂ)-ζ) =
      (σ:ℂ)*(Complex.exp ((ζ-(z:ℂ))^2/((2*t:ℝ):ℂ)))⁻¹ := by
    unfold complexHeatDensity
    rw [← Complex.exp_neg]
    congr 1
    congr 1
    push_cast
    ring
  have hInner (q : ℝ) :
      (Γ.integral (fun ζ => complexHeatDensity t ((z:ℂ)-ζ)*P.eval (verticalLinePoint c q)/
        ((verticalLinePoint c q-ζ)*P.eval ζ)))*
          Complex.exp ((verticalLinePoint c q-(y:ℂ))^2/((2*t:ℝ):ℂ)) =
      (σ:ℂ)*Γ.integral (fun ζ => Fy (verticalLinePoint c q)*(Fz ζ)⁻¹/(verticalLinePoint c q-ζ)) := by
    have hPoint (ζ : ℂ) :
        Complex.exp ((verticalLinePoint c q-(y:ℂ))^2/((2*t:ℝ):ℂ))*
          (complexHeatDensity t ((z:ℂ)-ζ)*P.eval (verticalLinePoint c q)/
            ((verticalLinePoint c q-ζ)*P.eval ζ)) =
        (σ:ℂ)*(Fy (verticalLinePoint c q)*(Fz ζ)⁻¹/(verticalLinePoint c q-ζ)) := by
      rw [hHeat]
      dsimp only [Fy,Fz,gaussianInverseHeatIntegrand]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    rw [mul_comm (Γ.integral _),← Γ.integral_const_mul,← Γ.integral_const_mul]
    exact Γ.integral_congr hab.le (fun ζ _ => hPoint ζ) (fun ζ _ => hPoint ζ)
  have hσ : (σ:ℂ)*(σ:ℂ) = ((2*Real.pi*t:ℝ):ℂ)⁻¹ := by
    have h : σ*σ = (2*Real.pi*t)⁻¹ := by
      dsimp only [σ]
      rw [← pow_two,inv_pow,Real.sq_sqrt (by positivity)]
    exact_mod_cast h
  rw [dysonDeformedKernel_eq_shiftedVertical_enclosingContour hab Γ ht hx hInside y z c hc]
  change (σ:ℝ) • (C⁻¹*(∫ q : ℝ,
    (Γ.integral (fun ζ => complexHeatDensity t ((z:ℂ)-ζ)*P.eval (verticalLinePoint c q)/
      ((verticalLinePoint c q-ζ)*P.eval ζ)))*
        Complex.exp ((verticalLinePoint c q-(y:ℂ))^2/((2*t:ℝ):ℂ)))) = _
  simp_rw [hInner]
  rw [integral_const_mul,hSwap,Complex.real_smul]
  change (σ:ℂ)*(C⁻¹*((σ:ℂ)*Γ.integral V)) = _
  calc
    _ = ((σ:ℂ)*(σ:ℂ))*C⁻¹*Γ.integral V := by ring
    _ = _ := by rw [hσ]

end
end AggarwalHuang

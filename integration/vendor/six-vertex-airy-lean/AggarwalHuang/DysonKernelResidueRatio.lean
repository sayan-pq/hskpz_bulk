import AggarwalHuang.DysonTiltedKernelResidue
import AggarwalHuang.DysonCircularPhaseResidue
import AggarwalHuang.DysonDeformedArcKernel

/-!
# Cancelling the polynomial in the off-diagonal crossing residue
-/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped ComplexConjugate

noncomputable section

theorem gaussianInverseHeatIntegrand_ratio_eq_exp {p : Polynomial ℂ} {t : ℝ}
    (ht : t≠0) (y z : ℝ) {w : ℂ} (hp : p.eval w≠0) :
    gaussianInverseHeatIntegrand p t y w / gaussianInverseHeatIntegrand p t z w =
      Complex.exp ((((z-y)/t:ℝ):ℂ)*w+(((y^2-z^2)/(2*t):ℝ):ℂ)) := by
  calc
    _ = Complex.exp ((w-(y:ℂ))^2/((2*t:ℝ):ℂ)-(w-(z:ℂ))^2/((2*t:ℝ):ℂ)) := by
      rw [Complex.exp_sub]
      unfold gaussianInverseHeatIntegrand
      field_simp [hp,Complex.exp_ne_zero]
    _ = _ := by
      congr 1
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr ht]
      ring

theorem gaussianInverseHeatIntegrand_gauged_ratio {p : Polynomial ℂ} {t : ℝ}
    (ht : t≠0) (y z u : ℝ) {w : ℂ} (hp : p.eval w≠0) :
    Complex.exp (-((((z-y)/t:ℝ):ℂ)*(u:ℂ))-(((y^2-z^2)/(2*t):ℝ):ℂ))*
        (gaussianInverseHeatIntegrand p t y w / gaussianInverseHeatIntegrand p t z w) =
      Complex.exp ((((z-y)/t:ℝ):ℂ)*(w-(u:ℂ))) := by
  rw [gaussianInverseHeatIntegrand_ratio_eq_exp ht y z hp,← Complex.exp_add]
  congr 1
  ring

/-- After the usual real gauge, the actual Gaussian-polynomial residue
is exactly the elementary exponential crossing residue. -/
theorem dysonTiltedContour_gauged_kernelResidue_eq_exp {a u v t : ℝ}
    (ht : t≠0) (hv : 0<v) (hv' : v<(1/16:ℝ)) (ha : a<u-1/16+v/2)
    (Γ : DysonEnclosingContour a (u+v/2))
    {n : ℕ} (x : Fin n → ℝ) (hInside : ∀ i, x i∈Ioo a (u+v/2)) (y z : ℝ) :
    let P := dysonStartingPolynomial x
    let Fy := gaussianInverseHeatIntegrand P t y
    let Fz := gaussianInverseHeatIntegrand P t z
    Complex.exp (-((((z-y)/t:ℝ):ℂ)*(u:ℂ))-(((y^2-z^2)/(2*t):ℝ):ℂ))*
        Γ.integral (fun w => if dysonPairDescentReal u v w.im<w.re then Fy w/Fz w else 0) =
      Γ.integral (fun w => if dysonPairDescentReal u v w.im<w.re then
        Complex.exp ((((z-y)/t:ℝ):ℂ)*(w-(u:ℂ))) else 0) := by
  intro P Fy Fz
  have hab : a<u+v/2 := by linarith only [ha,hv']
  have hNoL (i : Fin n) : (x i:ℂ)∉Γ.lower.path '' Icc a (u+v/2) :=
    realNode_not_mem_arc (hInside i) Γ.lower_start Γ.lower_end
      (fun q hq => (Γ.lower_im_neg q hq).ne)
  have hNoU (i : Fin n) : (x i:ℂ)∉Γ.upper.path '' Icc a (u+v/2) :=
    realNode_not_mem_arc (hInside i) Γ.upper_start Γ.upper_end
      (fun q hq => (Γ.upper_im_pos q hq).ne')
  have hEq {S : Set ℂ} (hNo : ∀ i, (x i:ℂ)∉S) (w : ℂ) (hw : w∈S) :
      Complex.exp (-((((z-y)/t:ℝ):ℂ)*(u:ℂ))-(((y^2-z^2)/(2*t):ℝ):ℂ))*
          (if dysonPairDescentReal u v w.im<w.re then Fy w/Fz w else 0) =
        (if dysonPairDescentReal u v w.im<w.re then
          Complex.exp ((((z-y)/t:ℝ):ℂ)*(w-(u:ℂ))) else 0) := by
    split_ifs
    · apply gaussianInverseHeatIntegrand_gauged_ratio ht y z u
      unfold P dysonStartingPolynomial
      exact Lagrange.eval_nodal_not_at_node fun i _ he => hNo i (he ▸ hw)
    · simp only [mul_zero]
  rw [← Γ.integral_const_mul]
  exact Γ.integral_congr hab.le (hEq hNoL) (hEq hNoU)

/-- The true off-diagonal residue, with its polynomial factors and
Gaussian gauge, obeys both the density and inverse-distance bounds. -/
theorem norm_dysonTiltedContour_gauged_kernelResidue_le {a u v t : ℝ}
    (ht : 0<t) (hv : 0<v) (hv' : v<(1/16:ℝ)) (ha : a<u-1/16+v/2)
    (Γ : DysonEnclosingContour a (u+v/2))
    (hLeft : ∀ q∈Icc a (u-1/16+v/2), (Γ.upper.path q).re≤u-1/16+v/2)
    (hRight : ∀ q∈Icc (u-1/16+v/2) (u+v/2),
      Γ.upper.path q=(q:ℂ)+((2*(u+v/2-q):ℝ):ℂ)*I)
    (hConj : ∀ q, Γ.lower.path q=conj (Γ.upper.path q))
    {n : ℕ} (x : Fin n → ℝ) (hInside : ∀ i, x i∈Ioo a (u+v/2)) (y z : ℝ) :
    let P := dysonStartingPolynomial x
    let Fy := gaussianInverseHeatIntegrand P t y
    let Fz := gaussianInverseHeatIntegrand P t z
    let R := Complex.exp (-((((z-y)/t:ℝ):ℂ)*(u:ℂ))-(((y^2-z^2)/(2*t):ℝ):ℂ))*
      Γ.integral (fun w => if dysonPairDescentReal u v w.im<w.re then Fy w/Fz w else 0)
    ‖R‖≤2*v ∧ (y≠z → ‖R‖≤2*t/|z-y|) := by
  intro P Fy Fz R
  have hEq := dysonTiltedContour_gauged_kernelResidue_eq_exp ht.ne' hv hv' ha Γ x hInside y z
  dsimp only at hEq
  change R=_ at hEq
  rw [hEq]
  have hB := norm_dysonTiltedContour_crossing_exp_integral_le hv hv' ha Γ hLeft hRight hConj
    (β:=(z-y)/t)
  dsimp only at hB
  refine ⟨hB.1,fun hyz => (hB.2 (div_ne_zero (sub_ne_zero.mpr hyz.symm) ht.ne')).trans_eq ?_⟩
  rw [abs_div,abs_of_pos ht]
  field_simp [ht.ne',abs_ne_zero.mpr (sub_ne_zero.mpr hyz.symm)]

end
end AggarwalHuang

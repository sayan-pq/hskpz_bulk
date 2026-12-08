import AggarwalHuang.DysonContourArcs
import AggarwalHuang.DysonVerticalContourShift

/-!
# The deformed kernel on an enclosing contour

The rational part is the same finite Lagrange interpolation identity
on the circle and on the enclosing upper and lower arcs.
-/

namespace AggarwalHuang

open Complex Finset MeasureTheory Metric Polynomial Set
open SixVertexJams.Dyson
open scoped BigOperators

noncomputable section

theorem realNode_not_mem_arc {a b q : ℝ} (hq : q ∈ Ioo a b)
    {γ : DysonContourArc a b} (hA : γ.path a = (a:ℂ)) (hB : γ.path b = (b:ℂ))
    (hInt : ∀ u ∈ Ioo a b, (γ.path u).im ≠ 0) :
    (q:ℂ) ∉ γ.path '' Icc a b := by
  rintro ⟨u,hu,he⟩
  rcases hu.1.eq_or_lt with rfl | hL
  · exact hq.1.ne (Complex.ofReal_injective (hA.symm.trans he))
  rcases hu.2.eq_or_lt with rfl | hR
  · exact hq.2.ne' (Complex.ofReal_injective (hB.symm.trans he))
  apply hInt u ⟨hL,hR⟩
  rw [he,Complex.ofReal_im]

theorem enclosingContour_lagrangeInterpolation {a b : ℝ} (hab : a < b)
    (Γ : DysonEnclosingContour a b) {n : ℕ} [Nonempty (Fin n)]
    {x : Fin n → ℝ} (hx : StrictMono x) (hInside : ∀ i, x i ∈ Ioo a b)
    {w : ℂ} (hw : b < w.re) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Γ.integral (fun z => f z*(dysonStartingPolynomial x).eval w /
      ((w-z)*(dysonStartingPolynomial x).eval z)) =
      (2*Real.pi*I:ℂ)*∑ i : Fin n,
        (Lagrange.basis Finset.univ (fun j => (x j:ℂ)) i).eval w * f (x i) := by
  let v (i : Fin n) := (x i:ℂ)
  let P := dysonStartingPolynomial x
  let B (i : Fin n) := (Lagrange.basis Finset.univ v i).eval w
  have hW (i : Fin n) : w ≠ v i := by
    intro he
    have h := congrArg Complex.re he
    simp only [v,Complex.ofReal_re] at h
    linarith [(hInside i).2]
  have hL (i : Fin n) : v i ∉ Γ.lower.path '' Icc a b :=
    realNode_not_mem_arc (hInside i) Γ.lower_start Γ.lower_end
      (fun u hu => (Γ.lower_im_neg u hu).ne)
  have hU (i : Fin n) : v i ∉ Γ.upper.path '' Icc a b :=
    realNode_not_mem_arc (hInside i) Γ.upper_start Γ.upper_end
      (fun u hu => (Γ.upper_im_pos u hu).ne')
  have hWL : w ∉ Γ.lower.path '' Icc a b := by
    rintro ⟨u,hu,he⟩
    exact hw.not_ge ((congrArg Complex.re he) ▸ Γ.lower_re_le u hu)
  have hWU : w ∉ Γ.upper.path '' Icc a b := by
    rintro ⟨u,hu,he⟩
    exact hw.not_ge ((congrArg Complex.re he) ▸ Γ.upper_re_le u hu)
  let g (z : ℂ) := f z/(w-z)
  let dj (i : Fin n) (z : ℂ) := B i*(f z/(z-v i))
  have hEq {S : Set ℂ} (hW' : w ∉ S) (hV' : ∀ i, v i ∉ S) :
      EqOn (fun z => f z*P.eval w/((w-z)*P.eval z))
        (fun z => g z+∑ i, dj i z) S := by
    intro z hz
    have hzW : w ≠ z := fun he => hW' (he.symm ▸ hz)
    have hzV (i : Fin n) : z ≠ v i := fun he => hV' i (he ▸ hz)
    change f z*(Lagrange.nodal Finset.univ v).eval w/((w-z)*
      (Lagrange.nodal Finset.univ v).eval z) = _
    rw [mul_div_assoc,lagrange_partial_fraction (x := v)
      (Complex.ofReal_injective.comp hx.injective) hW hzV hzW,mul_add,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp [dj,B]
    ring
  have hContG {S : Set ℂ} (h : w ∉ S) : ContinuousOn g S :=
    hf.continuous.continuousOn.div (continuousOn_const.sub continuousOn_id)
      (fun z hz => sub_ne_zero.mpr fun he => h (he.symm ▸ hz))
  have hContD {S : Set ℂ} (i : Fin n) (h : v i ∉ S) : ContinuousOn (dj i) S :=
    continuousOn_const.mul (hf.continuous.continuousOn.div (continuousOn_id.sub continuousOn_const)
      (fun z hz => sub_ne_zero.mpr fun he => h (he ▸ hz)))
  have hZero : Γ.integral g = 0 := by
    have hPoint (z : ℂ) : g z = (-1:ℂ)*(f z/(z-w)) := by
      dsimp [g]
      rw [show w-z = -(z-w) by ring,div_neg,neg_one_mul]
    rw [Γ.integral_congr hab.le (fun z _ => hPoint z) (fun z _ => hPoint z),
      Γ.integral_const_mul,Γ.integral_numerator_pole hab.le hf w hWL hWU,
      Γ.integral_simplePole_right hab.le hw,mul_zero,mul_zero]
  rw [Γ.integral_congr hab.le (hEq hWL hL) (hEq hWU hU),
    Γ.integral_add hab.le (hContG hWL) (continuousOn_finsetSum _ fun i _ => hContD i (hL i))
      (hContG hWU) (continuousOn_finsetSum _ fun i _ => hContD i (hU i)),
    hZero,zero_add,Γ.integral_finset_sum hab.le Finset.univ dj
      (fun i _ => hContD i (hL i)) (fun i _ => hContD i (hU i)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show dj i = (fun z => B i*(f z/(z-v i))) from rfl,Γ.integral_const_mul,
    Γ.integral_numerator_pole hab.le hf (v i) (hL i) (hU i),
    show Γ.integral (fun z => (z-v i)⁻¹) = (2*Real.pi*I:ℂ) from
      Γ.integral_simplePole_inside (hInside i)]
  dsimp [B,v]
  ring

theorem dysonDeformedKernel_eq_shiftedVertical_enclosingContour {a b : ℝ} (hab : a < b)
    (Γ : DysonEnclosingContour a b) {n : ℕ} [Nonempty (Fin n)]
    {t : ℝ} (ht : 0 < t) {x : Fin n → ℝ} (hx : StrictMono x)
    (hInside : ∀ i, x i ∈ Ioo a b) (y z c : ℝ) (hc : b < c) :
    (dysonDeformedKernel t x y z : ℂ) =
      ((Real.sqrt (2*Real.pi*t))⁻¹:ℝ) • ((2*Real.pi*I:ℂ)⁻¹ * ∫ v : ℝ,
        let w := (c:ℂ)+(v:ℂ)*I
        (Γ.integral (fun q => complexHeatDensity t ((z:ℂ)-q) *
          (dysonStartingPolynomial x).eval w / ((w-q)*(dysonStartingPolynomial x).eval q))) *
          Complex.exp ((w-(y:ℂ))^2/((2*t:ℝ):ℂ))) := by
  let d : ℂ := (((a+b)/2:ℝ):ℂ)
  let r := (b-a)/2
  have hr : 0 < r := half_pos (sub_pos.mpr hab)
  have hR : d.re+r < c := by
    simp only [d,r,Complex.ofReal_re]
    linarith
  have hPoint (i : Fin n) : (x i:ℂ) ∈ ball d r := by
    rw [mem_ball,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    have hi := hInside i
    refine ⟨?_,?_⟩
    · dsimp only [r]; linarith [hi.1]
    · dsimp only [r]; linarith [hi.2]
  rw [dysonDeformedKernel_eq_shiftedVertical_circleIntegral ht hx y z c hr hPoint hR]
  let f (q : ℂ) := complexHeatDensity t ((z:ℂ)-q)
  have hf : Differentiable ℂ f :=
    (differentiable_complexHeatDensity t).comp (differentiable_id.const_sub (z:ℂ))
  have hEq (v : ℝ) :
      let w := (c:ℂ)+(v:ℂ)*I
      (∮ q in C(d,r), f q * (dysonStartingPolynomial x).eval w /
        ((w-q)*(dysonStartingPolynomial x).eval q)) =
        Γ.integral (fun q => f q * (dysonStartingPolynomial x).eval w /
          ((w-q)*(dysonStartingPolynomial x).eval q)) := by
    let w := (c:ℂ)+(v:ℂ)*I
    have hRe : w.re = c := by simp [w,Complex.add_re,Complex.mul_re]
    have hw : w ∉ closedBall d r := by
      intro hV
      have hN := mem_closedBall.mp hV
      rw [dist_eq_norm] at hN
      have hB := (Complex.re_le_norm (w-d)).trans hN
      rw [Complex.sub_re,hRe] at hB
      linarith
    dsimp only
    rw [enclosingContour_lagrangeInterpolation hab Γ hx hInside (hRe.symm ▸ hc) hf]
    unfold dysonStartingPolynomial
    exact circleIntegral_lagrangeInterpolation (x := fun i => (x i:ℂ))
      (Complex.ofReal_injective.comp hx.injective) hr hPoint hw hf
  have hInt : (∫ v : ℝ,
      let w := (c:ℂ)+(v:ℂ)*I
      (∮ q in C(d,r), f q * (dysonStartingPolynomial x).eval w /
        ((w-q)*(dysonStartingPolynomial x).eval q)) * Complex.exp ((w-(y:ℂ))^2/((2*t:ℝ):ℂ))) =
      ∫ v : ℝ,
        let w := (c:ℂ)+(v:ℂ)*I
        Γ.integral (fun q => f q * (dysonStartingPolynomial x).eval w /
          ((w-q)*(dysonStartingPolynomial x).eval q)) * Complex.exp ((w-(y:ℂ))^2/((2*t:ℝ):ℂ)) := by
    apply integral_congr_ae
    exact ae_of_all _ fun v => congrArg (fun Z => Z*Complex.exp
      (((c:ℂ)+(v:ℂ)*I-(y:ℂ))^2/((2*t:ℝ):ℂ))) (hEq v)
  exact congrArg (fun Z : ℂ => ((Real.sqrt (2*Real.pi*t))⁻¹:ℝ) • ((2*Real.pi*I:ℂ)⁻¹*Z)) hInt

end

end AggarwalHuang

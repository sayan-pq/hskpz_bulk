import AggarwalHuang.DysonDeformedArcKernel
import AggarwalHuang.DysonLagrangeContour

/-! # Lagrange contour transfer with an exterior pole on the left -/
namespace AggarwalHuang
open Complex Finset MeasureTheory Metric Polynomial Set
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 700000

theorem DysonEnclosingContour.integral_simplePole_left {a b : ℝ}
    (hab : a ≤ b) (Γ : DysonEnclosingContour a b) {w : ℂ}
    (hLeftL : ∀ u ∈ Icc a b,w.re < (Γ.lower.path u).re)
    (hLeftU : ∀ u ∈ Icc a b,w.re < (Γ.upper.path u).re) :
    Γ.integral (fun z => (z-w)⁻¹)=0 := by
  have hSlit (γ : DysonContourArc a b) (hLeft : ∀ u ∈ Icc a b,w.re < (γ.path u).re)
      (u : ℝ) (hu : u ∈ Icc a b) : (1:ℂ)*(γ.path u-w) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa only [one_mul,Complex.sub_re] using sub_pos.mpr (hLeft u hu)
  unfold DysonEnclosingContour.integral dysonTwoArcIntegral
  rw [Γ.lower.integral_simplePole_of_slit hab w 1 one_ne_zero (hSlit Γ.lower hLeftL),
    Γ.upper.integral_simplePole_of_slit hab w 1 one_ne_zero (hSlit Γ.upper hLeftU),
    Γ.lower_start,Γ.lower_end,Γ.upper_start,Γ.upper_end,sub_self]

theorem enclosingContour_lagrangeInterpolation_left {a b : ℝ} (hab : a < b)
    (Γ : DysonEnclosingContour a b) {n : ℕ} [Nonempty (Fin n)]
    {x : Fin n → ℝ} (hx : StrictMono x) (hInside : ∀ i, x i ∈ Ioo a b)
    {w : ℂ}
    (hLeftL : ∀ u ∈ Icc a b,w.re < (Γ.lower.path u).re)
    (hLeftU : ∀ u ∈ Icc a b,w.re < (Γ.upper.path u).re) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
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
    have hWA := hLeftL a ⟨le_rfl,hab.le⟩
    rw [Γ.lower_start,Complex.ofReal_re] at hWA
    linarith [(hInside i).1]
  have hL (i : Fin n) : v i ∉ Γ.lower.path '' Icc a b :=
    realNode_not_mem_arc (hInside i) Γ.lower_start Γ.lower_end
      (fun u hu => (Γ.lower_im_neg u hu).ne)
  have hU (i : Fin n) : v i ∉ Γ.upper.path '' Icc a b :=
    realNode_not_mem_arc (hInside i) Γ.upper_start Γ.upper_end
      (fun u hu => (Γ.upper_im_pos u hu).ne')
  have hWL : w ∉ Γ.lower.path '' Icc a b := by
    rintro ⟨u,hu,he⟩
    exact (hLeftL u hu).ne (congrArg Complex.re he).symm
  have hWU : w ∉ Γ.upper.path '' Icc a b := by
    rintro ⟨u,hu,he⟩
    exact (hLeftU u hu).ne (congrArg Complex.re he).symm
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
      Γ.integral_simplePole_left hab.le hLeftL hLeftU,mul_zero,mul_zero]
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

end
end AggarwalHuang

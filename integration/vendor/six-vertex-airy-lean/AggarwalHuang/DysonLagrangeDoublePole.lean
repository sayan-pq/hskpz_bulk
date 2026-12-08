import AggarwalHuang.DysonDeformedArcKernel
import AggarwalHuang.DysonContourDoublePole

/-!
# Squared resolvent interpolation on enclosing contours
-/

namespace AggarwalHuang

open Set Filter Complex Polynomial Lagrange
open scoped Interval Topology

noncomputable section

/-- Differentiating the finite Lagrange resolvent identity introduces
the squared pole and derivatives of the interpolation basis. -/
theorem lagrange_doublePole_partial_fraction {n : ℕ} [Nonempty (Fin n)]
    {x : Fin n → ℂ} (hx : Function.Injective x) {w z : ℂ}
    (hw : ∀ i, w≠x i) (hz : ∀ i, z≠x i) (hwz : w≠z) :
    let P := Lagrange.nodal Finset.univ x
    P.eval w/((w-z)^2*P.eval z) =
      P.derivative.eval w/((w-z)*P.eval z)+((w-z)^2)⁻¹-
        ∑ i : Fin n, (Lagrange.basis Finset.univ x i).derivative.eval w/(z-x i) := by
  intro P
  have hZ : P.eval z≠0 := Lagrange.eval_nodal_not_at_node (fun i _ => hz i)
  have hWz : w-z≠0 := sub_ne_zero.mpr hwz
  have hNear : ∀ᶠ q in 𝓝 w, (∀ i, q≠x i) ∧ q≠z := by
    have hA : ∀ᶠ q in 𝓝 w, ∀ i, q≠x i := by
      rw [Filter.eventually_all]
      intro i
      exact isOpen_compl_singleton.mem_nhds (hw i)
    exact hA.and (isOpen_compl_singleton.mem_nhds hwz)
  have hEq : (fun q : ℂ => P.eval q/((q-z)*P.eval z)) =ᶠ[𝓝 w]
      (fun q : ℂ => (q-z)⁻¹+∑ i : Fin n, (Lagrange.basis Finset.univ x i).eval q/(z-x i)) :=
    hNear.mono (fun _ h => lagrange_partial_fraction hx h.1 hz h.2)
  have hLeft := (P.hasDerivAt w).div (((hasDerivAt_id w).sub_const z).mul_const (P.eval z))
    (mul_ne_zero hWz hZ)
  have hInv := ((hasDerivAt_id w).sub_const z).inv hWz
  have hSum := HasDerivAt.fun_sum (fun i (_ : i∈Finset.univ) =>
    ((Lagrange.basis Finset.univ x i).hasDerivAt w).div_const (z-x i))
  have hRight := hInv.add hSum
  have hDer := (hLeft.congr_of_eventuallyEq hEq.symm).unique hRight
  simp only [id_eq] at hDer
  field_simp [hWz,hZ] at hDer ⊢
  linear_combination -hDer

/-- The squared-pole resolvent integral is independent of the shape of
the enclosing contour. The residue coefficients are basis derivatives. -/
theorem enclosingContour_lagrangeInterpolation_doublePole {a b : ℝ} (hab : a<b)
    (Γ : DysonEnclosingContour a b) {n : ℕ} [Nonempty (Fin n)]
    {x : Fin n → ℝ} (hx : StrictMono x) (hInside : ∀ i, x i∈Ioo a b)
    {w : ℂ} (hw : b<w.re) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Γ.integral (fun z => f z*(dysonStartingPolynomial x).eval w/
      ((w-z)^2*(dysonStartingPolynomial x).eval z)) =
      (2*Real.pi*I:ℂ)*∑ i : Fin n,
        (((dysonStartingPolynomial x).derivative.eval w/(dysonStartingPolynomial x).eval w)*
          (Lagrange.basis Finset.univ (fun j => (x j:ℂ)) i).eval w-
          (Lagrange.basis Finset.univ (fun j => (x j:ℂ)) i).derivative.eval w)*f (x i) := by
  let P := dysonStartingPolynomial x
  let A := P.derivative.eval w/P.eval w
  let v (i : Fin n) := (x i:ℂ)
  have hWN (i : Fin n) : w≠v i := by
    intro he
    have hr := congrArg Complex.re he
    simp only [v,Complex.ofReal_re] at hr
    linarith [(hInside i).2]
  have hPW : P.eval w≠0 := Lagrange.eval_nodal_not_at_node (fun i _ => hWN i)
  have hWL : w∉Γ.lower.path '' Icc a b := by
    rintro ⟨u,hu,he⟩
    exact hw.not_ge (he ▸ Γ.lower_re_le u hu)
  have hWU : w∉Γ.upper.path '' Icc a b := by
    rintro ⟨u,hu,he⟩
    exact hw.not_ge (he ▸ Γ.upper_re_le u hu)
  have hL (i : Fin n) : v i∉Γ.lower.path '' Icc a b :=
    realNode_not_mem_arc (hInside i) Γ.lower_start Γ.lower_end
      (fun u hu => (Γ.lower_im_neg u hu).ne)
  have hU (i : Fin n) : v i∉Γ.upper.path '' Icc a b :=
    realNode_not_mem_arc (hInside i) Γ.upper_start Γ.upper_end
      (fun u hu => (Γ.upper_im_pos u hu).ne')
  let B (i : Fin n) := (Lagrange.basis Finset.univ v i).derivative.eval w
  let H (z : ℂ) := f z*P.eval w/((w-z)*P.eval z)
  let Q (z : ℂ) := f z/(w-z)^2
  let S (z : ℂ) := ∑ i : Fin n, B i*(f z/(z-v i))
  have hEq {T : Set ℂ} (hWN' : w∉T) (hNode : ∀ i, v i∉T) :
      EqOn (fun z => f z*P.eval w/((w-z)^2*P.eval z)) (fun z => A*H z+Q z-S z) T := by
    intro z hz
    have hZ (i : Fin n) : z≠v i := fun he => hNode i (he ▸ hz)
    have hZW : w≠z := fun he => hWN' (he.symm ▸ hz)
    have hPZ : P.eval z≠0 := Lagrange.eval_nodal_not_at_node (fun i _ => hZ i)
    have h := lagrange_doublePole_partial_fraction (Complex.ofReal_injective.comp hx.injective)
      hWN hZ hZW
    change P.eval w/((w-z)^2*P.eval z) =
      P.derivative.eval w/((w-z)*P.eval z)+((w-z)^2)⁻¹-
        ∑ i : Fin n, B i/(z-v i) at h
    have hA : A*P.eval w=P.derivative.eval w := by
      unfold A
      exact div_mul_cancel₀ _ hPW
    change f z*P.eval w/((w-z)^2*P.eval z) =
      A*(f z*P.eval w/((w-z)*P.eval z))+f z/(w-z)^2-
        ∑ i, B i*(f z/(z-v i))
    calc
      _ = f z*(P.eval w/((w-z)^2*P.eval z)) := by ring
      _ = f z*(A*P.eval w/((w-z)*P.eval z)+((w-z)^2)⁻¹-∑ i, B i/(z-v i)) := by rw [h,← hA]
      _ = _ := by
        simp only [mul_sub,mul_add,Finset.mul_sum,div_eq_mul_inv]
        congr 1
        · ring
        · apply Finset.sum_congr rfl
          intro i _
          ring
  have hContH {T : Set ℂ} (hWT : w∉T) (hNT : ∀ i, v i∉T) : ContinuousOn H T := by
    unfold H
    refine (hf.continuous.continuousOn.mul continuousOn_const).div
      ((continuousOn_const.sub continuousOn_id).mul P.continuous.continuousOn) ?_
    intro z hz
    exact mul_ne_zero (sub_ne_zero.mpr (fun he => hWT (he.symm ▸ hz)))
      (Lagrange.eval_nodal_not_at_node (fun i _ he => by
        change z=v i at he
        exact hNT i (he ▸ hz)))
  have hContQ {T : Set ℂ} (hWT : w∉T) : ContinuousOn Q T :=
    hf.continuous.continuousOn.div ((continuousOn_const.sub continuousOn_id).pow 2)
      (fun z hz => pow_ne_zero _ (sub_ne_zero.mpr (fun he => hWT (he.symm ▸ hz))))
  have hContB {T : Set ℂ} (i : Fin n) (hNT : v i∉T) :
      ContinuousOn (fun z => B i*(f z/(z-v i))) T :=
    continuousOn_const.mul (hf.continuous.continuousOn.div (continuousOn_id.sub continuousOn_const)
      (fun z hz => sub_ne_zero.mpr (fun he => hNT (he ▸ hz))))
  have hContS {T : Set ℂ} (hNT : ∀ i, v i∉T) : ContinuousOn S T :=
    continuousOn_finsetSum _ (fun i _ => hContB i (hNT i))
  have hSub : Γ.integral (fun z => A*H z+Q z-S z) =
      A*Γ.integral H+Γ.integral Q-Γ.integral S := by
    have hNeg : (fun z => A*H z+Q z-S z)=(fun z => (A*H z+Q z)+(-1)*S z) := by
      funext z
      ring
    let F (z : ℂ) := A * H z + Q z
    let G (z : ℂ) := (-1 : ℂ) * S z
    have hFL : ContinuousOn F (Γ.lower.path '' Icc a b) :=
      (continuousOn_const.mul (hContH hWL hL)).add (hContQ hWL)
    have hFU : ContinuousOn F (Γ.upper.path '' Icc a b) :=
      (continuousOn_const.mul (hContH hWU hU)).add (hContQ hWU)
    have hGL : ContinuousOn G (Γ.lower.path '' Icc a b) :=
      continuousOn_const.mul (hContS hL)
    have hGU : ContinuousOn G (Γ.upper.path '' Icc a b) :=
      continuousOn_const.mul (hContS hU)
    rw [hNeg, Γ.integral_add hab.le hFL hGL hFU hGU]
    let H' (z : ℂ) := A * H z
    have hHL : ContinuousOn H' (Γ.lower.path '' Icc a b) :=
      continuousOn_const.mul (hContH hWL hL)
    have hHU : ContinuousOn H' (Γ.upper.path '' Icc a b) :=
      continuousOn_const.mul (hContH hWU hU)
    have hSplit : Γ.integral F = Γ.integral H' + Γ.integral Q :=
      Γ.integral_add hab.le hHL (hContQ hWL) hHU (hContQ hWU)
    rw [hSplit]
    have hH' : Γ.integral H' = A * Γ.integral H := Γ.integral_const_mul A H
    have hG' : Γ.integral G = (-1 : ℂ) * Γ.integral S := Γ.integral_const_mul (-1) S
    rw [hH', hG']
    ring
  rw [Γ.integral_congr hab.le (hEq hWL hL) (hEq hWU hU),hSub,
    show Γ.integral H=(2*Real.pi*I:ℂ)*∑ i : Fin n,
      (Lagrange.basis Finset.univ v i).eval w*f (x i) from
        enclosingContour_lagrangeInterpolation hab Γ hx hInside hw hf,
    show Γ.integral Q=0 from Γ.integral_numerator_doublePole_right hab.le hf hw,add_zero,
    Γ.integral_finset_sum hab.le Finset.univ _ (fun i _ => hContB i (hL i))
      (fun i _ => hContB i (hU i))]
  have hPole (i : Fin n) :
      Γ.integral (fun z => B i*(f z/(z-v i))) = B i*(2*Real.pi*I)*f (x i) := by
    rw [Γ.integral_const_mul,Γ.integral_numerator_pole hab.le hf (v i) (hL i) (hU i),
      Γ.integral_simplePole_inside (hInside i)]
    ring
  simp_rw [hPole]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change A*((2*Real.pi*I)*((Lagrange.basis Finset.univ v i).eval w*f (x i)))-
    B i*(2*Real.pi*I)*f (x i) =
    (2*Real.pi*I)*((A*(Lagrange.basis Finset.univ v i).eval w-B i)*f (x i))
  ring

end
end AggarwalHuang

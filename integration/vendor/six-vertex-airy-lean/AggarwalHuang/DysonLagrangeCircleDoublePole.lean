import AggarwalHuang.DysonLagrangeDoublePole

/-!
# The squared-pole interpolation formula on a circle
-/

namespace AggarwalHuang

open Set Filter Complex Polynomial MeasureTheory Metric
open scoped Interval Topology

noncomputable section

theorem circleIntegral_lagrangeInterpolation_doublePole {n : ℕ} [Nonempty (Fin n)]
    {x : Fin n → ℂ} (hx : Function.Injective x) {w c : ℂ} {r : ℝ} (hr : 0<r)
    (hInside : ∀ i, x i∈ball c r) (hOutside : w∉closedBall c r)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    let P := Lagrange.nodal Finset.univ x
    (∮ z in C(c,r), f z*P.eval w/((w-z)^2*P.eval z)) =
      (2*Real.pi*I:ℂ)*∑ i : Fin n,
        ((P.derivative.eval w/P.eval w)*(Lagrange.basis Finset.univ x i).eval w-
          (Lagrange.basis Finset.univ x i).derivative.eval w)*f (x i) := by
  intro P
  let A := P.derivative.eval w/P.eval w
  let B (i : Fin n) := (Lagrange.basis Finset.univ x i).derivative.eval w
  let H (z : ℂ) := f z*P.eval w/((w-z)*P.eval z)
  let Q (z : ℂ) := f z/(w-z)^2
  let S (z : ℂ) := ∑ i : Fin n, B i*(f z/(z-x i))
  have hw (i : Fin n) : w≠x i := fun he => hOutside (he ▸ ball_subset_closedBall (hInside i))
  have hPW : P.eval w≠0 := Lagrange.eval_nodal_not_at_node (fun i _ => hw i)
  have hNode {z : ℂ} (hz : z∈sphere c r) (i : Fin n) : z≠x i := by
    intro he
    have hI := ne_of_lt (mem_ball.mp (hInside i))
    exact hI (he ▸ mem_sphere.mp hz)
  have hWz {z : ℂ} (hz : z∈closedBall c r) : w≠z := fun he => hOutside (he.symm ▸ hz)
  have hEq : EqOn (fun z => f z*P.eval w/((w-z)^2*P.eval z))
      (fun z => A*H z+Q z-S z) (sphere c r) := by
    intro z hz
    have h := lagrange_doublePole_partial_fraction hx hw (hNode hz) (hWz (sphere_subset_closedBall hz))
    change P.eval w/((w-z)^2*P.eval z) =
      P.derivative.eval w/((w-z)*P.eval z)+((w-z)^2)⁻¹-∑ i : Fin n, B i/(z-x i) at h
    have hA : A*P.eval w=P.derivative.eval w := div_mul_cancel₀ _ hPW
    change f z*P.eval w/((w-z)^2*P.eval z) =
      A*(f z*P.eval w/((w-z)*P.eval z))+f z/(w-z)^2-∑ i, B i*(f z/(z-x i))
    calc
      _ = f z*(P.eval w/((w-z)^2*P.eval z)) := by ring
      _ = f z*(A*P.eval w/((w-z)*P.eval z)+((w-z)^2)⁻¹-∑ i, B i/(z-x i)) := by rw [h,← hA]
      _ = _ := by
        simp only [mul_sub,mul_add,Finset.mul_sum,div_eq_mul_inv]
        congr 1
        · ring
        · apply Finset.sum_congr rfl
          intro i _
          ring
  have hContH : ContinuousOn H (sphere c r) := by
    apply (hf.continuous.continuousOn.mul continuousOn_const).div
      ((continuousOn_const.sub continuousOn_id).mul P.continuous.continuousOn)
    intro z hz
    exact mul_ne_zero (sub_ne_zero.mpr (hWz (sphere_subset_closedBall hz)))
      (Lagrange.eval_nodal_not_at_node (fun i _ => hNode hz i))
  have hContQ : ContinuousOn Q (sphere c r) :=
    hf.continuous.continuousOn.div ((continuousOn_const.sub continuousOn_id).pow 2)
      (fun z hz => pow_ne_zero _ (sub_ne_zero.mpr (hWz (sphere_subset_closedBall hz))))
  have hContB (i : Fin n) : ContinuousOn (fun z => B i*(f z/(z-x i))) (sphere c r) :=
    continuousOn_const.mul (hf.continuous.continuousOn.div (continuousOn_id.sub continuousOn_const)
      (fun z hz => sub_ne_zero.mpr (hNode hz i)))
  have hContS : ContinuousOn S (sphere c r) := continuousOn_finsetSum _ (fun i _ => hContB i)
  have hQ0 : (∮ z in C(c,r), Q z)=0 := by
    have hDQ : DifferentiableOn ℂ Q (closedBall c r) :=
      hf.differentiableOn.div ((differentiable_id.const_sub w).pow 2).differentiableOn
        (fun z hz => pow_ne_zero _ (sub_ne_zero.mpr (hWz hz)))
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
      hDQ.continuousOn (fun z hz =>
        (hDQ.mono ball_subset_closedBall).differentiableAt (isOpen_ball.mem_nhds hz.1))
  have hS : (∮ z in C(c,r), S z)=
      ∑ i : Fin n, B i*((2*Real.pi*I)*f (x i)) := by
    unfold S circleIntegral
    simp only [Finset.smul_sum]
    rw [intervalIntegral.integral_finsetSum
      (fun i (_ : i∈Finset.univ) => ((hContB i).circleIntegrable hr.le).out)]
    apply Finset.sum_congr rfl
    intro i _
    change (∮ z in C(c,r), B i*(f z/(z-x i)))=_
    rw [circleIntegral.integral_const_mul,
      Complex.circleIntegral_div_sub_of_differentiable_on_off_countable countable_empty
        (hInside i) hf.continuous.continuousOn (fun z _ => hf z)]
  have hAH : ContinuousOn (fun z => A * H z) (sphere c r) := continuousOn_const.mul hContH
  have hAHQ : ContinuousOn (fun z => A * H z + Q z) (sphere c r) := hAH.add hContQ
  rw [circleIntegral.integral_congr hr.le hEq,
    circleIntegral.integral_sub (hAHQ.circleIntegrable hr.le) (hContS.circleIntegrable hr.le),
    circleIntegral.integral_add (hAH.circleIntegrable hr.le) (hContQ.circleIntegrable hr.le),
    circleIntegral.integral_const_mul,hQ0,add_zero,hS,
    show (∮ z in C(c,r), H z)=(2*Real.pi*I:ℂ)*∑ i : Fin n,
      (Lagrange.basis Finset.univ x i).eval w*f (x i) from
        circleIntegral_lagrangeInterpolation hx hr hInside hOutside hf]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change A*((2*Real.pi*I)*((Lagrange.basis Finset.univ x i).eval w*f (x i)))-
    B i*((2*Real.pi*I)*f (x i)) =
      (2*Real.pi*I)*((A*(Lagrange.basis Finset.univ x i).eval w-B i)*f (x i))
  ring

/-- The squared-pole resolvent integral agrees on every admissible
enclosing contour and circle. -/
theorem enclosingContour_doublePole_eq_circle {a b : ℝ} (hab : a<b)
    (Γ : DysonEnclosingContour a b) {n : ℕ} [Nonempty (Fin n)]
    {x : Fin n → ℝ} (hx : StrictMono x) (hInside : ∀ i, x i∈Ioo a b)
    {c w : ℂ} {r : ℝ} (hr : 0<r) (hCircle : ∀ i, (x i:ℂ)∈ball c r)
    (hOutside : w∉closedBall c r) (hw : b<w.re) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Γ.integral (fun z => f z*(dysonStartingPolynomial x).eval w/
      ((w-z)^2*(dysonStartingPolynomial x).eval z)) =
    ∮ z in C(c,r), f z*(dysonStartingPolynomial x).eval w/
      ((w-z)^2*(dysonStartingPolynomial x).eval z) := by
  rw [enclosingContour_lagrangeInterpolation_doublePole hab Γ hx hInside hw hf]
  have h := circleIntegral_lagrangeInterpolation_doublePole
    (Complex.ofReal_injective.comp hx.injective) hr hCircle hOutside hf
  exact h.symm

end
end AggarwalHuang

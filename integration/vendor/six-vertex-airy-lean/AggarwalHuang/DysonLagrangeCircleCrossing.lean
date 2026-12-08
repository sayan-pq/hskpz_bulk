import AggarwalHuang.DysonLagrangeContour

/-!
# The extra residue when the vertical coordinate enters the circle
-/

namespace AggarwalHuang

open Complex Polynomial Metric Set

noncomputable section

/-- The interior vertical point adds the negative residue of the
numerator at that point. -/
theorem circleIntegral_lagrangeInterpolation_inside {n : ℕ} [Nonempty (Fin n)]
    {x : Fin n → ℂ} (hx : Function.Injective x) {w c : ℂ} {r : ℝ} (hr : 0 < r)
    (hInside : ∀ i, x i ∈ ball c r) (hw : w ∈ ball c r) (hwNode : ∀ i, w ≠ x i)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    (∮ z in C(c,r), f z * (Lagrange.nodal Finset.univ x).eval w /
      ((w-z)*(Lagrange.nodal Finset.univ x).eval z)) =
      (2*Real.pi*I:ℂ)*((∑ i : Fin n, (Lagrange.basis Finset.univ x i).eval w*f (x i))-f w) := by
  let b (i : Fin n) := (Lagrange.basis Finset.univ x i).eval w
  let G (i : Fin n) (z : ℂ) := b i*(f z/(z-x i))
  have hAway {p : ℂ} (hp : p ∈ ball c r) {z : ℂ} (hz : z ∈ sphere c r) : z ≠ p := by
    intro h
    exact (mem_ball.mp hp).ne (h ▸ mem_sphere.mp hz)
  have hEq : EqOn (fun z => f z*(Lagrange.nodal Finset.univ x).eval w/
      ((w-z)*(Lagrange.nodal Finset.univ x).eval z))
      (fun z => -(f z/(z-w))+∑ i : Fin n, G i z) (sphere c r) := by
    intro z hz
    change f z*(Lagrange.nodal Finset.univ x).eval w/((w-z)*(Lagrange.nodal Finset.univ x).eval z) =
      -(f z/(z-w))+∑ i, G i z
    rw [mul_div_assoc,lagrange_partial_fraction hx hwNode (fun i => hAway (hInside i) hz)
      (hAway hw hz).symm,mul_add,Finset.mul_sum]
    congr 1
    · rw [show w-z = -(z-w) by ring,inv_neg,div_eq_mul_inv]
      ring
    · apply Finset.sum_congr rfl
      intro i _
      unfold G
      ring
  have hCont (p : ℂ) (hp : p ∈ ball c r) : ContinuousOn (fun z => f z/(z-p)) (sphere c r) :=
    hf.continuous.continuousOn.div (continuousOn_id.sub continuousOn_const)
      (fun z hz => sub_ne_zero.mpr (hAway hp hz))
  have hG (i : Fin n) : ContinuousOn (G i) (sphere c r) := continuousOn_const.mul (hCont (x i) (hInside i))
  have hGS : CircleIntegrable (fun z => ∑ i, G i z) c r :=
    (continuousOn_finset_sum _ fun i _ => hG i).circleIntegrable hr.le
  have hInt : (∮ z in C(c,r), ∑ i, G i z) = ∑ i, ∮ z in C(c,r), G i z := by
    unfold circleIntegral
    simp only [Finset.smul_sum]
    exact intervalIntegral.integral_finset_sum fun i _ => ((hG i).circleIntegrable hr.le).out
  have hF (p : ℂ) (hp : p ∈ ball c r) : (∮ z in C(c,r), f z/(z-p)) = (2*Real.pi*I:ℂ)*f p :=
    Complex.circleIntegral_div_sub_of_differentiable_on_off_countable Set.countable_empty hp
      hf.continuous.continuousOn (fun z _ => hf z)
  rw [circleIntegral.integral_congr hr.le hEq,
    circleIntegral.integral_add ((hCont w hw).neg.circleIntegrable hr.le) hGS]
  have hNeg : (∮ z in C(c,r), -(f z/(z-w))) = -((2*Real.pi*I:ℂ)*f w) := by
    have hEq : (fun z => -(f z/(z-w))) = fun z => (-1:ℂ)*(f z/(z-w)) := by
      funext z
      rw [neg_one_mul]
    rw [hEq,circleIntegral.integral_const_mul,hF w hw,neg_one_mul]
  rw [hNeg,hInt,mul_sub,add_comm,sub_eq_add_neg]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold G
  rw [circleIntegral.integral_const_mul,hF (x i) (hInside i)]
  ring

open scoped Classical in
/-- The crossing formula on either side of the closed circle. -/
theorem circleIntegral_lagrangeInterpolation_off_circle {n : ℕ} [Nonempty (Fin n)]
    {x : Fin n → ℂ} (hx : Function.Injective x) {w c : ℂ} {r : ℝ} (hr : 0 < r)
    (hInside : ∀ i, x i ∈ ball c r) (hw : w ∉ sphere c r) (hwNode : ∀ i, w ≠ x i)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    (∮ z in C(c,r), f z * (Lagrange.nodal Finset.univ x).eval w /
      ((w-z)*(Lagrange.nodal Finset.univ x).eval z)) =
      (2*Real.pi*I:ℂ)*((∑ i : Fin n, (Lagrange.basis Finset.univ x i).eval w*f (x i))-
        if w ∈ ball c r then f w else 0) := by
  by_cases hB : w ∈ ball c r
  · rw [if_pos hB,circleIntegral_lagrangeInterpolation_inside hx hr hInside hB hwNode hf]
  · rw [if_neg hB,sub_zero]
    apply circleIntegral_lagrangeInterpolation hx hr hInside _ hf
    intro hC
    exact hw (mem_sphere.mpr (le_antisymm (mem_closedBall.mp hC) (not_lt.mp (fun h => hB (mem_ball.mpr h)))))

end
end AggarwalHuang

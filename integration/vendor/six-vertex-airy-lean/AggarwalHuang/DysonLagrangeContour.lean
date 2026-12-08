import AggarwalHuang.DeformedDysonLagrange
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# A Cauchy integral for the deformed kernel

On a circle enclosing the starting points, the residue at each starting
point gives one term of Lagrange interpolation.
-/

namespace AggarwalHuang

open Complex Finset Metric Polynomial Set
open scoped BigOperators

noncomputable section

private theorem sum_nodalWeight_div_linear {n : ℕ} [Nonempty (Fin n)]
    {x : Fin n → ℂ} (hx : Function.Injective x) {z : ℂ} (hz : ∀ i, z ≠ x i) :
    ∑ i : Fin n, Lagrange.nodalWeight Finset.univ x i/(z-x i) =
      ((Lagrange.nodal Finset.univ x).eval z)⁻¹ := by
  have hEval : (∑ i : Fin n, (Lagrange.basis Finset.univ x i).eval z) = 1 := by
    rw [← eval_finsetSum,Lagrange.sum_basis hx.injOn Finset.univ_nonempty,eval_one]
  simp_rw [Lagrange.eval_basis_not_at_node (Finset.mem_univ _) (hz _),← div_eq_mul_inv] at hEval
  rw [← Finset.mul_sum] at hEval
  exact eq_inv_of_mul_eq_one_right hEval

theorem lagrange_partial_fraction {n : ℕ} [Nonempty (Fin n)]
    {x : Fin n → ℂ} (hx : Function.Injective x) {w z : ℂ}
    (hw : ∀ i, w ≠ x i) (hz : ∀ i, z ≠ x i) (hwz : w ≠ z) :
    (Lagrange.nodal Finset.univ x).eval w /
        ((w-z)*(Lagrange.nodal Finset.univ x).eval z) =
      (w-z)⁻¹+∑ i : Fin n, (Lagrange.basis Finset.univ x i).eval w/(z-x i) := by
  let P := Lagrange.nodal Finset.univ x
  let c (i : Fin n) := Lagrange.nodalWeight Finset.univ x i
  have hW : P.eval w ≠ 0 :=
    Lagrange.eval_nodal_not_at_node (s := Finset.univ) (fun i _ => hw i)
  have hZ : P.eval z ≠ 0 :=
    Lagrange.eval_nodal_not_at_node (s := Finset.univ) (fun i _ => hz i)
  have hSum :
      (∑ i : Fin n, (Lagrange.basis Finset.univ x i).eval w/(z-x i)) =
        P.eval w*((P.eval z)⁻¹-(P.eval w)⁻¹)/(w-z) := calc
    _ = ∑ i : Fin n, P.eval w*(c i/(z-x i)-c i/(w-x i))/(w-z) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Lagrange.eval_basis_not_at_node (Finset.mem_univ i) (hw i)]
      change P.eval w*(c i*(w-x i)⁻¹)/(z-x i) = _
      field_simp [sub_ne_zero.mpr (hz i),sub_ne_zero.mpr (hw i),sub_ne_zero.mpr hwz]
      ring
    _ = _ := by
      rw [← Finset.sum_div,← Finset.mul_sum,Finset.sum_sub_distrib]
      rw [sum_nodalWeight_div_linear hx hz,sum_nodalWeight_div_linear hx hw]
  change P.eval w/((w-z)*P.eval z) = _
  rw [hSum]
  field_simp [hW,hZ,sub_ne_zero.mpr hwz]
  ring

private theorem circleIntegral_finset_sum {ι : Type*} {s : Finset ι}
    {f : ι → ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hf : ∀ i ∈ s, CircleIntegrable (f i) c r) :
    (∮ z in C(c,r), ∑ i ∈ s, f i z) =
      ∑ i ∈ s, ∮ z in C(c,r), f i z := by
  unfold circleIntegral
  simp only [Finset.smul_sum]
  exact intervalIntegral.integral_finsetSum fun i hi => (hf i hi).out

theorem circleIntegral_lagrangeInterpolation {n : ℕ} [Nonempty (Fin n)]
    {x : Fin n → ℂ} (hx : Function.Injective x) {w c : ℂ} {r : ℝ} (hr : 0 < r)
    (hInside : ∀ i, x i ∈ ball c r) (hOutside : w ∉ closedBall c r)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    (∮ z in C(c,r), f z * (Lagrange.nodal Finset.univ x).eval w /
      ((w-z)*(Lagrange.nodal Finset.univ x).eval z)) =
      (2 * Real.pi * I : ℂ) *
        ∑ i : Fin n, (Lagrange.basis Finset.univ x i).eval w*f (x i) := by
  let b (i : Fin n) := (Lagrange.basis Finset.univ x i).eval w
  have hNode (i : Fin n) : w ≠ x i := fun h =>
    hOutside (h.symm ▸ ball_subset_closedBall (hInside i))
  have hEq : EqOn (fun z => f z*(Lagrange.nodal Finset.univ x).eval w/
      ((w-z)*(Lagrange.nodal Finset.univ x).eval z))
    (fun z => f z/(w-z)+∑ i : Fin n, b i*(f z/(z-x i))) (sphere c r) := by
    intro z hz
    have hz₁ (i : Fin n) : z ≠ x i := fun h => by
      have hdist := mem_sphere.mp hz
      rw [h] at hdist
      exact (ne_of_lt (mem_ball.mp (hInside i))) hdist
    have hz₂ : w ≠ z := fun h => hOutside (h.symm ▸ sphere_subset_closedBall hz)
    change f z*(Lagrange.nodal Finset.univ x).eval w/
        ((w-z)*(Lagrange.nodal Finset.univ x).eval z) =
      f z/(w-z)+∑ i : Fin n, b i*(f z/(z-x i))
    rw [mul_div_assoc,lagrange_partial_fraction hx hNode hz₁ hz₂,mul_add,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change f z*(b i/(z-x i)) = _
    ring
  have hOutsideDiff : DifferentiableOn ℂ (fun z => f z/(w-z)) (closedBall c r) :=
    hf.differentiableOn.div (differentiable_id.const_sub w).differentiableOn
      (fun z hz => sub_ne_zero.mpr (fun h => hOutside (h.symm ▸ hz)))
  have hZero : (∮ z in C(c,r), f z/(w-z)) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le Set.countable_empty
      hOutsideDiff.continuousOn fun z hz =>
        (hOutsideDiff.mono ball_subset_closedBall).differentiableAt (isOpen_ball.mem_nhds hz.1)
  have hCont (i : Fin n) : ContinuousOn (fun z => b i*(f z/(z-x i))) (sphere c r) := by
    refine continuousOn_const.mul (hf.continuous.continuousOn.div
      (continuousOn_id.sub continuousOn_const) ?_)
    intro z hz
    exact sub_ne_zero.mpr fun h => (ne_of_lt (mem_ball.mp (hInside i))) (h ▸ mem_sphere.mp hz)
  have hInt (i : Fin n) : CircleIntegrable (fun z => b i*(f z/(z-x i))) c r :=
    (hCont i).circleIntegrable hr.le
  have hSumInt : CircleIntegrable (fun z => ∑ i : Fin n, b i*(f z/(z-x i))) c r :=
    (continuousOn_finsetSum _ fun i _ => hCont i).circleIntegrable hr.le
  rw [circleIntegral.integral_congr hr.le hEq,circleIntegral.integral_add
    (hOutsideDiff.continuousOn.mono sphere_subset_closedBall |>.circleIntegrable hr.le)
    hSumInt,hZero,zero_add,circleIntegral_finset_sum (fun i _ => hInt i)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [circleIntegral.integral_const_mul,Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
    Set.countable_empty (hInside i) hf.continuous.continuousOn (fun z _ => hf z)]
  ring

end

end AggarwalHuang

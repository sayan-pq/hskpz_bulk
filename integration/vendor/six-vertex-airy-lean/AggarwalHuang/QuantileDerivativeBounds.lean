import AggarwalHuang.SmoothQuantileFromDensity
import AggarwalHuang.UniformInverseDensityBounds
import AggarwalHuang.AutonomousDerivativeBounds

/-!
# Uniform smooth quantiles from uniform bounds on a positive density
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

/-- The higher derivatives of an inverse tail function are controlled
uniformly by the density derivatives and its positive lower bound. -/
theorem exists_uniform_quantile_derivative_bound (n : ℕ) {B η : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ C > 0, ∀ {ρ F γ : ℝ → ℝ} {a b c d : ℝ},
      HasBoundedDerivatives n B ρ (Ioo a b) →
      (∀ x ∈ Ioo a b, η ≤ ρ x) →
      (∀ x ∈ Ioo a b, HasDerivAt F (-ρ x) x) →
      MapsTo γ (Ioo c d) (Ioo a b) →
      (∀ y ∈ Ioo c d, F (γ y) = y) →
      ContDiffOn ℝ ((n:WithTop ℕ∞)+1) γ (Ioo c d) ∧
      ∀ j ≤ n, ∀ y ∈ Ioo c d, |iteratedDeriv (j+1) γ y| ≤ C := by
  let V := inverseDensityDerivativeBound B η n
  have hV : 0 ≤ V := inverseDensityDerivativeBound_nonneg B hη n
  let M := ∑ j ∈ Finset.range (n+1), autonomousDerivativeBound V j 0
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => autonomousDerivativeBound_nonneg hV j 0
  refine ⟨1+M,by linarith only [hM],?_⟩
  intro ρ F γ a b c d hρ hLower hD hMap hInv
  have hF : ContDiffOn ℝ ((n:WithTop ℕ∞)+1) F (Ioo a b) := by
    apply (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr
    refine ⟨fun x hx => (hD x hx).differentiableAt.differentiableWithinAt,
      fun h => by simp at h,?_⟩
    exact hρ.1.neg.congr (fun x hx => (hD x hx).deriv)
  have hk : (1:WithTop ℕ∞) ≤ (n:WithTop ℕ∞)+1 :=
    le_add_of_nonneg_left (by positivity)
  have hρPos (x : ℝ) (hx : x ∈ Ioo a b) : 0 < ρ x := hη.trans_le (hLower x hx)
  have hγ := contDiffOn_quantile_of_positive_density hk hF hD hρPos hMap hInv
  have hEq (y : ℝ) (hy : y ∈ Ioo c d) : deriv γ y = -(ρ (γ y))⁻¹ :=
    deriv_quantile_of_positive_density hk hF hD hρPos hMap hInv hy
  have hSD := hasBoundedDerivatives_neg_inv hB hη isOpen_Ioo hLower hρ
  refine ⟨hγ,?_⟩
  intro j hj y hy
  have hDiff (x : ℝ) (hx : x ∈ Ioo c d) : DifferentiableAt ℝ γ x :=
    (hγ.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (ne_of_gt (zero_lt_one.trans_le hk))
  have hBD := abs_iteratedDeriv_of_autonomous_ode_le hV isOpen_Ioo isOpen_Ioo
    (hSD.mono_order hj) hMap hDiff hEq y hy
  have hTerm : autonomousDerivativeBound V j 0 ≤ M :=
    Finset.single_le_sum (fun i _ => autonomousDerivativeBound_nonneg hV i 0)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact hBD.trans (hTerm.trans (le_add_of_nonneg_left zero_le_one))

/-- Centering by any point of a compact subinterval gives a bound also
for the zeroth derivative. -/
theorem abs_centered_iteratedDeriv_le {n : ℕ} {γ : ℝ → ℝ} {a b c d o C : ℝ}
    (hC : 0 ≤ C) (hsub : Icc c d ⊆ Ioo a b) (ho : o ∈ Icc c d)
    (hγ : ContDiffOn ℝ ((n:WithTop ℕ∞)+1) γ (Ioo a b))
    (h : ∀ j ≤ n, ∀ y ∈ Ioo a b, |iteratedDeriv (j+1) γ y| ≤ C) :
    ∀ j ≤ n+1, ∀ y ∈ Icc c d,
      |iteratedDeriv j (fun x => γ x-γ o) y| ≤ C*(1+(d-c)) := by
  have hcd : c ≤ d := ho.1.trans ho.2
  have hk : (1:WithTop ℕ∞) ≤ (n:WithTop ℕ∞)+1 :=
    le_add_of_nonneg_left (by positivity)
  intro j hj y hy
  cases j with
  | zero =>
    rw [iteratedDeriv_zero]
    have hDiff (x : ℝ) (hx : x ∈ Icc c d) : DifferentiableAt ℝ γ x :=
      (hγ.contDiffAt (isOpen_Ioo.mem_nhds (hsub hx))).differentiableAt (ne_of_gt (zero_lt_one.trans_le hk))
    have hD (x : ℝ) (hx : x ∈ Icc c d) : ‖deriv γ x‖ ≤ C := by
      simpa only [Real.norm_eq_abs,zero_add,iteratedDeriv_one] using h 0 (Nat.zero_le _) x (hsub hx)
    have hB := (convex_Icc c d).norm_image_sub_le_of_norm_deriv_le hDiff hD ho hy
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at hB
    refine hB.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [abs_le]
    exact ⟨by linarith only [hy.1,ho.2],by linarith only [hy.2,ho.1]⟩
  | succ j =>
    have he : (fun x => γ x-γ o) = (fun x => -(γ o)+γ x) := by
      funext x
      ring
    rw [he,iteratedDeriv_const_add (Nat.succ_pos j)]
    exact (h j (Nat.le_of_succ_le_succ hj) y (hsub hy)).trans
      (le_mul_of_one_le_right hC (by linarith only [hcd]))

end

end AggarwalHuang

import AggarwalHuang.UniformDerivativeBounds

/-!
# Derivative bounds for solutions of an autonomous scalar equation
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

/-- Composing this recursively differentiated function with a solution
of `x' = f x` gives the successive derivatives of the solution. -/
def autonomousDerivative (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n+1 => deriv (autonomousDerivative f n)*f

def autonomousDerivativeBound (B : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => B
  | n+1, m => (2:ℝ)^m*autonomousDerivativeBound B n (m+1)*B

theorem autonomousDerivativeBound_nonneg {B : ℝ} (hB : 0 ≤ B) (n m : ℕ) :
    0 ≤ autonomousDerivativeBound B n m := by
  induction n generalizing m with
  | zero => exact hB
  | succ n ih =>
    simp only [autonomousDerivativeBound]
    exact mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (ih _)) hB

theorem hasBoundedDerivatives_autonomousDerivative
    {B : ℝ} (hB : 0 ≤ B) {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    {n m : ℕ} (h : HasBoundedDerivatives (n+m) B f s) :
    HasBoundedDerivatives m (autonomousDerivativeBound B n m) (autonomousDerivative f n) s := by
  induction n generalizing m with
  | zero => simpa only [autonomousDerivative,autonomousDerivativeBound,zero_add] using h
  | succ n ih =>
    have h₀ : n+(m+1) = n+1+m := by omega
    have hPrev := ih (m := m+1) (h₀ ▸ h)
    exact (hPrev.deriv hs).mul hs (autonomousDerivativeBound_nonneg hB _ _) hB
      (h.mono_order (by omega : m ≤ n+1+m))

theorem iteratedDeriv_of_autonomous_ode
    {f γ : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) {s t : Set ℝ}
    (hs : IsOpen s) (ht : IsOpen t) {n : ℕ}
    (hf : HasBoundedDerivatives n B f t) (hMap : MapsTo γ s t)
    (hγ : ∀ x ∈ s, DifferentiableAt ℝ γ x)
    (hEq : ∀ x ∈ s, deriv γ x = f (γ x)) :
    EqOn (iteratedDeriv (n+1) γ) (autonomousDerivative f n ∘ γ) s := by
  induction n with
  | zero =>
    intro x hx
    simpa only [Nat.zero_add,iteratedDeriv_one,autonomousDerivative,Function.comp_apply] using hEq x hx
  | succ n ih =>
    intro x hx
    have hPrev := ih (hf.mono_order (Nat.le_succ _))
    have hEq' : deriv (iteratedDeriv (n+1) γ) x =
        deriv (autonomousDerivative f n ∘ γ) x := by
      have hN : ∀ᶠ y in 𝓝 x, y ∈ s := hs.mem_nhds hx
      have he : iteratedDeriv (n+1) γ =ᶠ[𝓝 x] autonomousDerivative f n ∘ γ :=
        hN.mono fun y hy => hPrev hy
      exact he.deriv_eq
    change iteratedDeriv ((n+1)+1) γ x = _
    rw [iteratedDeriv_succ,hEq']
    have hF := hasBoundedDerivatives_autonomousDerivative hB ht (n := n) (m := 1) hf
    have hDiff := (hF.1.contDiffAt (ht.mem_nhds (hMap hx))).differentiableAt (by norm_num)
    rw [deriv_comp x hDiff (hγ x hx),hEq x hx]
    rfl

theorem abs_iteratedDeriv_of_autonomous_ode_le
    {f γ : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) {s t : Set ℝ}
    (hs : IsOpen s) (ht : IsOpen t) {n : ℕ}
    (hf : HasBoundedDerivatives n B f t) (hMap : MapsTo γ s t)
    (hγ : ∀ x ∈ s, DifferentiableAt ℝ γ x)
    (hEq : ∀ x ∈ s, deriv γ x = f (γ x)) :
    ∀ x ∈ s, |iteratedDeriv (n+1) γ x| ≤ autonomousDerivativeBound B n 0 := by
  intro x hx
  rw [iteratedDeriv_of_autonomous_ode hB hs ht hf hMap hγ hEq hx]
  have hF := hasBoundedDerivatives_autonomousDerivative hB ht (n := n) (m := 0)
    (by simpa only [Nat.add_zero] using hf)
  exact_mod_cast (show |autonomousDerivative f n (γ x)| ≤ autonomousDerivativeBound B n 0
    from by simpa only [iteratedDeriv_zero] using hF.2 0 le_rfl (γ x) (hMap hx))

end

end AggarwalHuang

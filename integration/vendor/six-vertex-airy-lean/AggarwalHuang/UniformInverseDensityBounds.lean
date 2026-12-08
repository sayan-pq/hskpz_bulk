import AggarwalHuang.UniformDerivativeBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Uniform derivative bounds for the reciprocal of a positive density
-/

namespace AggarwalHuang

open Set
open scoped Topology

noncomputable section

/-- Constants depend only on the derivative bound and the lower density
bound. The recursion follows from `(-1 / ρ)' = (-1 / ρ)^2 * ρ'`. -/
def inverseDensityDerivativeBound (B η : ℝ) : ℕ → ℝ
  | 0 => η⁻¹
  | n+1 =>
    let C := inverseDensityDerivativeBound B η n
    max η⁻¹ ((2:ℝ)^n*((2:ℝ)^n*C*C)*B)

theorem inverseDensityDerivativeBound_nonneg (B : ℝ) {η : ℝ} (hη : 0 < η) (n : ℕ) :
    0 ≤ inverseDensityDerivativeBound B η n := by
  cases n with
  | zero => exact inv_nonneg.mpr hη.le
  | succ n => exact (inv_nonneg.mpr hη.le).trans (le_max_left _ _)

theorem hasBoundedDerivatives_neg_inv {n : ℕ} {B η : ℝ} (hB : 0 ≤ B) (hη : 0 < η)
    {ρ : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (hρ : ∀ x ∈ s, η ≤ ρ x)
    (h : HasBoundedDerivatives n B ρ s) :
    HasBoundedDerivatives n (inverseDensityDerivativeBound B η n) (fun x => -(ρ x)⁻¹) s := by
  let f (x : ℝ) := -(ρ x)⁻¹
  have hρ₀ (x : ℝ) (hx : x ∈ s) : 0 < ρ x := hη.trans_le (hρ x hx)
  have hVal (x : ℝ) (hx : x ∈ s) : |f x| ≤ η⁻¹ := by
    dsimp only [f]
    rw [abs_neg,abs_of_nonneg (inv_nonneg.mpr (hρ₀ x hx).le)]
    exact (inv_le_inv₀ (hρ₀ x hx) hη).mpr (hρ x hx)
  have hSmooth {d : ℕ} (hd : ContDiffOn ℝ d ρ s) : ContDiffOn ℝ d f s :=
    (hd.inv fun x hx => (hρ₀ x hx).ne').neg
  induction n with
  | zero =>
    refine ⟨hSmooth h.1,?_⟩
    intro k hk x hx
    have hk' : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    simpa only [iteratedDeriv_zero,inverseDensityDerivativeBound] using hVal x hx
  | succ n ih =>
    let C := inverseDensityDerivativeBound B η n
    have hC : 0 ≤ C := inverseDensityDerivativeBound_nonneg B hη n
    have hPrev : HasBoundedDerivatives n C f s := ih (h.mono_order (Nat.le_succ _))
    have hProduct := ((hPrev.mul hs hC hC hPrev).mul hs (by positivity) hB (h.deriv hs))
    have hEq : EqOn (f*f*deriv ρ) (deriv f) s := by
      intro x hx
      have hOne : (1:WithTop ℕ∞) ≤ ((n+1:ℕ):WithTop ℕ∞) := by exact_mod_cast Nat.succ_pos n
      have hd := ((h.1.contDiffAt (hs.mem_nhds hx)).differentiableAt (ne_of_gt (zero_lt_one.trans_le hOne))).hasDerivAt
      have hD := (hd.fun_inv (hρ₀ x hx).ne').neg
      change f x*f x*deriv ρ x = deriv f x
      have he : deriv f x = -(-deriv ρ x/ρ x^2) := hD.deriv
      rw [he]
      dsimp only [f]
      field_simp [(hρ₀ x hx).ne']
    have hDeriv := hProduct.congr hs hEq
    refine ⟨hSmooth h.1,?_⟩
    intro k hk x hx
    change |iteratedDeriv k f x| ≤ max η⁻¹ ((2:ℝ)^n*((2:ℝ)^n*C*C)*B)
    cases k with
    | zero =>
      rw [iteratedDeriv_zero]
      exact (hVal x hx).trans (le_max_left _ _)
    | succ k =>
      rw [iteratedDeriv_succ']
      exact (hDeriv.2 k (Nat.le_of_succ_le_succ hk) x hx).trans (le_max_right _ _)

end

end AggarwalHuang

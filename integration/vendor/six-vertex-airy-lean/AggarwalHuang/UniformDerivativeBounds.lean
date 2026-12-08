import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Bounds under differentiation and multiplication on an open interval
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

/-- Bounds all derivatives of orders zero through n on the same set. -/
def HasBoundedDerivatives (n : ℕ) (B : ℝ) (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ContDiffOn ℝ n f s ∧ ∀ k ≤ n, ∀ x ∈ s, |iteratedDeriv k f x| ≤ B

namespace HasBoundedDerivatives

theorem mono_order {n m : ℕ} {B : ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    (h : HasBoundedDerivatives n B f s) (hm : m ≤ n) :
    HasBoundedDerivatives m B f s :=
  ⟨h.1.of_le (by exact_mod_cast hm),fun k hk => h.2 k (hk.trans hm)⟩

theorem mono_const {n : ℕ} {A B : ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    (h : HasBoundedDerivatives n A f s) (hA : A ≤ B) :
    HasBoundedDerivatives n B f s :=
  ⟨h.1,fun k hk x hx => (h.2 k hk x hx).trans hA⟩

theorem deriv {n : ℕ} {B : ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (h : HasBoundedDerivatives (n+1) B f s) :
    HasBoundedDerivatives n B (deriv f) s := by
  refine ⟨h.1.deriv_of_isOpen hs (by exact_mod_cast (show n+1≤n+1 from le_rfl)),?_⟩
  intro k hk x hx
  rw [← iteratedDeriv_succ']
  exact h.2 (k+1) (Nat.succ_le_succ hk) x hx

theorem iteratedDeriv_eqOn_of_eqOn (hs : IsOpen s) {f g : ℝ → ℝ} (h : EqOn f g s) (n : ℕ) :
    EqOn (iteratedDeriv n f) (iteratedDeriv n g) s := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    have he : iteratedDeriv n f =ᶠ[𝓝 x] iteratedDeriv n g := by
      have hn : ∀ᶠ y in 𝓝 x, y ∈ s := hs.mem_nhds hx
      exact hn.mono fun y hy => ih hy
    exact he.deriv_eq

theorem congr {n : ℕ} {B : ℝ} {f g : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (h : HasBoundedDerivatives n B f s) (he : EqOn f g s) :
    HasBoundedDerivatives n B g s := by
  refine ⟨h.1.congr fun x hx => (he hx).symm,?_⟩
  intro k hk x hx
  rw [← iteratedDeriv_eqOn_of_eqOn hs he k hx]
  exact h.2 k hk x hx

theorem add {n : ℕ} {A B : ℝ} {f g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : HasBoundedDerivatives n A f s) (hg : HasBoundedDerivatives n B g s) :
    HasBoundedDerivatives n (A+B) (f+g) s := by
  refine ⟨hf.1.add hg.1,?_⟩
  intro k hk x hx
  have hF := (hf.mono_order hk).1.contDiffAt (hs.mem_nhds hx)
  have hG := (hg.mono_order hk).1.contDiffAt (hs.mem_nhds hx)
  rw [iteratedDeriv_add hF hG]
  exact (abs_add_le _ _).trans (add_le_add (hf.2 k hk x hx) (hg.2 k hk x hx))

theorem mul {n : ℕ} {A B : ℝ} {f g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : HasBoundedDerivatives n A f s) (hg : HasBoundedDerivatives n B g s) :
    HasBoundedDerivatives n ((2:ℝ)^n*A*B) (f*g) s := by
  induction n generalizing f g with
  | zero =>
    refine ⟨hf.1.mul hg.1,?_⟩
    intro k hk x hx
    have hk' : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    simp only [iteratedDeriv_zero,Pi.mul_apply,abs_mul,pow_zero,one_mul]
    exact mul_le_mul
      (by simpa only [iteratedDeriv_zero] using hf.2 0 le_rfl x hx)
      (by simpa only [iteratedDeriv_zero] using hg.2 0 le_rfl x hx)
      (abs_nonneg _) hA
  | succ n ih =>
    have hf₀ := hf.mono_order (Nat.le_succ n)
    have hg₀ := hg.mono_order (Nat.le_succ n)
    have hn : (1:WithTop ℕ∞) ≤ ((n+1:ℕ):WithTop ℕ∞) := by exact_mod_cast Nat.succ_pos n
    have hEq : EqOn (_root_.deriv f*g+f*_root_.deriv g) (_root_.deriv (f*g)) s := by
      intro x hx
      have hF := (hf.1.contDiffAt (hs.mem_nhds hx)).differentiableAt (ne_of_gt (zero_lt_one.trans_le hn))
      have hG := (hg.1.contDiffAt (hs.mem_nhds hx)).differentiableAt (ne_of_gt (zero_lt_one.trans_le hn))
      exact (deriv_mul hF hG).symm
    have hDeriv := (HasBoundedDerivatives.add hs
      (ih (hf.deriv hs) hg₀) (ih hf₀ (hg.deriv hs))).congr hs hEq
    refine ⟨hf.1.mul hg.1,?_⟩
    intro k hk x hx
    cases k with
    | zero =>
      simp only [iteratedDeriv_zero,Pi.mul_apply,abs_mul]
      have hF : |f x| ≤ A := by simpa only [iteratedDeriv_zero] using hf.2 0 (Nat.zero_le _) x hx
      have hG : |g x| ≤ B := by simpa only [iteratedDeriv_zero] using hg.2 0 (Nat.zero_le _) x hx
      rw [mul_assoc]
      exact (mul_le_mul hF hG (abs_nonneg _) hA).trans
        (le_mul_of_one_le_left (mul_nonneg hA hB) (one_le_pow₀ (by norm_num)))
    | succ k =>
      rw [iteratedDeriv_succ']
      have hBound := hDeriv.2 k (Nat.le_of_succ_le_succ hk) x hx
      refine hBound.trans_eq ?_
      rw [pow_succ]
      ring

end HasBoundedDerivatives

end AggarwalHuang

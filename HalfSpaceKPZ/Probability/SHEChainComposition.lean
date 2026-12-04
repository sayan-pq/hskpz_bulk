module

public import HalfSpaceKPZ.Probability.SHEChaos
public import HalfSpaceKPZ.Heat.Semigroup
public import HalfSpaceKPZ.Heat.RobinSemigroup
import Mathlib.Tactic.Ring

/-! # Inserting a deterministic space integral at a cut of a heat-kernel chain -/

public section

open MeasureTheory Set
open scoped NNReal

namespace HalfSpaceKPZ

/-- Chapman–Kolmogorov for a kernel given in time-gap coordinates. -/
@[expose] def HasHeatSemigroup (p : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ s t x y : ℝ, 0 < s → 0 < t →
    (∫ z, p s x z * p t z y) = p (s + t) x y

theorem hasHeatSemigroup_fullChainKernel : HasHeatSemigroup fullChainKernel := by
  intro s t x y hs ht
  simp only [fullChainKernel]
  rw [integral_heatKernel_between (Real.toNNReal_pos.mpr hs).ne' (Real.toNNReal_pos.mpr ht).ne',
    Real.toNNReal_add hs.le ht.le]

theorem HasHeatSemigroup.of_halfLine {p : ℝ≥0 → ℝ≥0 → ℝ≥0 → ℝ}
    (h : ∀ s t x y : ℝ≥0, s ≠ 0 → t ≠ 0 →
      (∫ z in Ioi (0 : ℝ), p s x z.toNNReal * p t z.toNNReal y) = p (s + t) x y) :
    HasHeatSemigroup (halfLineChainKernel p) := by
  intro s t x y hs ht
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · let F (z : ℝ) := p s.toNNReal x.toNNReal z.toNNReal * p t.toNNReal z.toNNReal y.toNNReal
      have hF : (fun z ↦ halfLineChainKernel p s x z * halfLineChainKernel p t z y) =
          (Ici (0 : ℝ)).indicator F := by
        funext z
        by_cases hz : 0 ≤ z
        · simp only [halfLineChainKernel, hx, hy, hz, ite_true, and_self, F,
            indicator_of_mem (show z ∈ Ici (0 : ℝ) from hz)]
        · simp only [halfLineChainKernel, hx, hy, hz, true_and, ite_false, and_true, mul_zero,
            indicator_of_notMem (show z ∉ Ici (0 : ℝ) from hz)]
      rw [hF, integral_indicator measurableSet_Ici, ← restrict_Ioi_eq_restrict_Ici]
      change (∫ z in Ioi (0 : ℝ), F z) = _
      rw [show (∫ z in Ioi (0 : ℝ), F z) =
          p (s.toNNReal + t.toNNReal) x.toNNReal y.toNNReal from
        h _ _ _ _ (Real.toNNReal_pos.mpr hs).ne' (Real.toNNReal_pos.mpr ht).ne']
      simp [halfLineChainKernel, hx, hy, Real.toNNReal_add hs.le ht.le]
    · simp [halfLineChainKernel, hy]
  · simp [halfLineChainKernel, hx]

theorem hasHeatSemigroup_dirichletChainKernel :
    HasHeatSemigroup (halfLineChainKernel dirichletHeatKernel) :=
  HasHeatSemigroup.of_halfLine fun _ _ x y hs ht ↦ integral_dirichletHeatKernel_mul hs ht x y

theorem hasHeatSemigroup_robinChainKernel (α : ℝ) :
    HasHeatSemigroup (halfLineChainKernel (robinHeatKernel α)) :=
  HasHeatSemigroup.of_halfLine fun _ _ x y hs ht ↦ integral_robinHeatKernel_mul hs ht α x y

private theorem kernelChain_cast (p : ℝ → ℝ → ℝ → ℝ) {m n : ℕ} (h : m = n)
    (a b : ℝ × ℝ) (z : Fin n → ℝ × ℝ) :
    kernelChain p m a b (z ∘ Fin.cast h) = kernelChain p n a b z := by
  subst n
  rfl

/-- The two deterministic chains on either side of an intermediate time can be
integrated in their common position using the heat semigroup. -/
theorem integral_kernelChain_append_of_separated {p : ℝ → ℝ → ℝ → ℝ} (hp : HasHeatSemigroup p)
    {r : ℝ} {m n : ℕ} (a b : ℝ × ℝ) (har : a.2 < r) (hrb : r < b.2)
    (x : Fin m → ℝ × ℝ) (y : Fin n → ℝ × ℝ)
    (hx : ∀ i, (x i).2 < r) (hy : ∀ j, r < (y j).2) :
    (∫ w, kernelChain p m a (w, r) x * kernelChain p n (w, r) b y) =
      kernelChain p (m + n) a b (Fin.append x y) := by
  induction m generalizing a with
  | zero =>
    rw [Fin.append_left_nil _ _ rfl, kernelChain_cast]
    cases n with
    | zero =>
      simp only [kernelChain]
      rw [hp _ _ _ _ (sub_pos.mpr har) (sub_pos.mpr hrb)]
      rw [show (r - a.2) + (b.2 - r) = b.2 - a.2 by ring]
    | succ n =>
      by_cases h : (y 0).2 < b.2
      · have h₁ : (y 0).2 ∈ Ioo r b.2 := ⟨hy 0, h⟩
        have h₂ : (y 0).2 ∈ Ioo a.2 b.2 := ⟨har.trans (hy 0), h⟩
        simp only [kernelChain, ite_eq_left h₁, ite_eq_left h₂]
        simp_rw [← mul_assoc]
        rw [integral_mul_const, hp _ _ _ _ (sub_pos.mpr har) (sub_pos.mpr (hy 0))]
        rw [show (r - a.2) + ((y 0).2 - r) = (y 0).2 - a.2 by ring]
      · have h₁ : (y 0).2 ∉ Ioo r b.2 := fun hh ↦ h hh.2
        have h₂ : (y 0).2 ∉ Ioo a.2 b.2 := fun hh ↦ h hh.2
        simp only [kernelChain, ite_eq_right h₁, ite_eq_right h₂, mul_zero, integral_zero]
  | succ m ih =>
    have hx0 : (x 0).2 < r := hx 0
    have hX : Fin.append x y = Fin.cons (x 0) (Fin.append (Fin.tail x) y) ∘
        Fin.cast (Nat.add_right_comm m 1 n) := by
      conv_lhs => rw [← Fin.cons_self_tail x]
      exact Fin.append_cons _ _ _
    rw [hX, kernelChain_cast]
    have hTail : Fin.cons (x 0) (Fin.append (Fin.tail x) y) ∘ Fin.succ =
        Fin.append (Fin.tail x) y := by
      funext i
      exact Fin.cons_succ _ _ _
    by_cases hz : a.2 < (x 0).2
    · have h₁ : (x 0).2 ∈ Ioo a.2 r := ⟨hz, hx0⟩
      have h₂ : (x 0).2 ∈ Ioo a.2 b.2 := ⟨hz, hx0.trans hrb⟩
      simp only [kernelChain, Fin.cons_zero, hTail, ite_eq_left h₁, ite_eq_left h₂]
      simp_rw [mul_assoc]
      rw [integral_const_mul]
      exact congrArg (p ((x 0).2 - a.2) a.1 (x 0).1 * ·)
        (ih (x 0) hx0 (Fin.tail x) (fun i ↦ hx i.succ))
    · have h₁ : (x 0).2 ∉ Ioo a.2 r := fun h ↦ hz h.1
      have h₂ : (x 0).2 ∉ Ioo a.2 b.2 := fun h ↦ hz h.1
      simp only [kernelChain, Fin.cons_zero, ite_eq_right h₁, ite_eq_right h₂, zero_mul, integral_zero]

end HalfSpaceKPZ

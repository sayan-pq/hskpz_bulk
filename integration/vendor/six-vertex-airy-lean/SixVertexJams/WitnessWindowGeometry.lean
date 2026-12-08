import SixVertexJams.StoppedWindow
import SixVertexJams.TangentEnvelopeGeometry

namespace SixVertexJams

open Set

noncomputable section

namespace Probe

open Spectral

/-- Moving the point of tangency differentiates only the slope term. -/
theorem hasDerivAt_graphTangentAt_center (P : Parameters) (r : ℝ)
    {y : ℝ} (hy : y ∈ arcticHeightRange P) :
    HasDerivAt (fun w => graphTangentAt P w r)
      (deriv (deriv (arcticGraph P)) y * (r - y)) y := by
  have hG := (hasDerivAt_arcticGraph P hy).differentiableAt.hasDerivAt
  have hD := (hasDerivAt_deriv_arcticGraph P hy).differentiableAt.hasDerivAt
  have hR := (hasDerivAt_const y r).sub (hasDerivAt_id' y)
  convert hG.add (hD.mul hR) using 1
  simp only [Pi.sub_apply, zero_sub, mul_neg, mul_one]
  ring

theorem exists_uniform_abs_arcticGraph_second_derivative (P : Parameters) {A B : ℝ}
    (hAB : A ≤ B) (hI : Icc A B ⊆ arcticHeightRange P) :
    ∃ K > 0, ∀ y ∈ Icc A B, |deriv (deriv (arcticGraph P)) y| ≤ K := by
  have hC : ContinuousOn (fun y => |deriv (deriv (arcticGraph P)) y|) (Icc A B) :=
    continuous_abs.comp_continuousOn
      (fun y hy => (analyticAt_arcticGraph P (hI hy)).deriv.deriv.continuousAt.continuousWithinAt)
  obtain ⟨y, hy, hMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hAB) hC
  refine ⟨|deriv (deriv (arcticGraph P)) y| + 1, by positivity, fun r hr => ?_⟩
  exact (hMax hr).trans (le_add_of_nonneg_right zero_le_one)

/-- A uniform bound on the difference of nearby tangent lines, evaluated
within a specified radius of the second point of tangency. -/
theorem graphTangentAt_nearby_abs_le (P : Parameters) {A B K y w r d : ℝ}
    (hI : Icc A B ⊆ arcticHeightRange P)
    (hK : ∀ t ∈ Icc A B, |deriv (deriv (arcticGraph P)) t| ≤ K)
    (hK0 : 0 ≤ K) (hd : 0 ≤ d) (hy : y ∈ Icc A B) (hw : w ∈ Icc A B)
    (hSep : |w - y| ≤ 3 * d) (hRow : |r - w| ≤ d) :
    |graphTangentAt P w r - graphTangentAt P y r| ≤ 12 * K * d ^ 2 := by
  have hSub := uIcc_subset_Icc hy hw
  have hBound (t : ℝ) (ht : t ∈ uIcc y w) :
      ‖deriv (deriv (arcticGraph P)) t * (r - t)‖ ≤ K * (4 * d) := by
    rw [Real.norm_eq_abs, abs_mul]
    have hTW : |w - t| ≤ |w - y| := by
      rw [abs_sub_comm w t]
      apply (abs_sub_left_of_mem_uIcc _).trans_eq (abs_sub_comm y w)
      rwa [uIcc_comm]
    have hRT : |r - t| ≤ 4 * d := calc
      _ ≤ |r - w| + |w - t| := abs_sub_le _ _ _
      _ ≤ d + 3 * d := add_le_add hRow (hTW.trans hSep)
      _ = _ := by ring
    exact mul_le_mul (hK t (hSub ht)) hRT (abs_nonneg _) hK0
  have hLip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hasDerivAt_graphTangentAt_center P r (hI (hSub ht))).hasDerivWithinAt)
    hBound (convex_uIcc y w) left_mem_uIcc right_mem_uIcc
  simp only [Real.norm_eq_abs] at hLip
  calc
    _ ≤ K * (4 * d) * |w - y| := hLip
    _ ≤ K * (4 * d) * (3 * d) := mul_le_mul_of_nonneg_left hSep (by positivity)
    _ = _ := by ring

end Probe

namespace WindowLowerTail

/-- The integer rows within a real radius of a real center. -/
def windowRows (N : ℕ) (center d : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter fun r => |(r : ℝ) - center| ≤ d

@[simp] theorem mem_windowRows {N r : ℕ} {center d : ℝ} :
    r ∈ windowRows N center d ↔ (1 ≤ r ∧ r ≤ N) ∧ |(r : ℝ) - center| ≤ d := by
  classical
  simp [windowRows]

/-- The two windows with centers displaced by `3*d` from the target height.
The target row differs from its continuum location by at most one lattice step. -/
def offsetWindows (N s : ℕ) (y d : ℝ) (hy : |(s : ℝ) - y| ≤ 1) (hd : 1 ≤ d) :
    WitnessWindows N s where
  left := windowRows N (y - 3 * d) d
  right := windowRows N (y + 3 * d) d
  left_rows := by
    intro r hr
    obtain ⟨⟨h₁, _⟩, h₂⟩ := mem_windowRows.mp hr
    refine ⟨h₁, ?_⟩
    have h : (r : ℝ) < s := by linarith [(abs_le.mp h₂).2, (abs_le.mp hy).1]
    exact_mod_cast h
  right_rows := by
    intro r hr
    obtain ⟨⟨_, h₁⟩, h₂⟩ := mem_windowRows.mp hr
    refine ⟨?_, h₁⟩
    have h : (s : ℝ) < r := by linarith [(abs_le.mp h₂).1, (abs_le.mp hy).2]
    exact_mod_cast h

theorem offsetWindows_length {N s : ℕ} {y d : ℝ} (hy : |(s : ℝ) - y| ≤ 1) (hd : 1 ≤ d)
    {l r : ℕ} (hl : l ∈ (offsetWindows N s y d hy hd).left)
    (hr : r ∈ (offsetWindows N s y d hy hd).right) :
    4 * d ≤ ((r - l : ℕ) : ℝ) ∧ ((r - l : ℕ) : ℝ) ≤ 8 * d := by
  let H := offsetWindows N s y d hy hd
  have hOrder : l ≤ r := (H.left_rows _ hl).2.le.trans (H.right_rows _ hr).1.le
  rw [Nat.cast_sub hOrder]
  have hl' := abs_le.mp (mem_windowRows.mp hl).2
  have hr' := abs_le.mp (mem_windowRows.mp hr).2
  constructor <;> linarith only [hl'.1, hl'.2, hr'.1, hr'.2]

end WindowLowerTail

end

end SixVertexJams

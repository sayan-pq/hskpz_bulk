import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.Compact

/-! # Moving exterior vertical lines can contain any actual finite contour family -/
namespace AggarwalHuang
open Complex Set
noncomputable section

theorem IsCompact.exists_strict_real_exterior_lines {K : Set ℂ} (hK : IsCompact K) (A : ℝ) :
    ∃ cL cR : ℝ,cL < -|A|-1 ∧ |A|+1 < cR ∧
      ∀ z ∈ K,cL < z.re ∧ z.re < cR := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn Complex.continuous_re.continuousOn
  refine ⟨-(|A|+|B|+2),|A|+|B|+2,?_,?_,?_⟩
  · linarith only [abs_nonneg B]
  · linarith only [abs_nonneg B]
  · intro z hz
    have hReal : |z.re| ≤ B := by simpa only [Real.norm_eq_abs] using hB z hz
    have hBound : |z.re| ≤ |B| := hReal.trans (le_abs_self B)
    have h := abs_le.mp hBound
    constructor <;> linarith only [h.1,h.2,abs_nonneg A]

end
end AggarwalHuang

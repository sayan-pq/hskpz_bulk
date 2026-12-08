import AggarwalHuang.DysonNativeExponentialGraphTransfer
import AggarwalHuang.DysonOneSidedOwnCutExpansion
import AggarwalHuang.DysonCovarianceScalarNormalization
import AggarwalHuang.DysonCappedColoredBranchCorrection

/-! # The native cut-error kernel is exactly the original one-sided covariance error -/
namespace AggarwalHuang
open Complex Set
noncomputable section

theorem norm_dysonCovarianceOuterPrefactor_mul_single_residue_le_one {t : ℝ} (ht : 0 < t) :
    ‖dysonCovarianceOuterPrefactor t*((2*Real.pi*I:ℂ)*(t:ℂ)^2)‖ ≤ 1 := by
  have hEq : dysonCovarianceOuterPrefactor t*((2*Real.pi*I:ℂ)*(t:ℂ)^2)=
      -I/(8*(Real.pi:ℂ)^3) := by
    simpa only [dysonCovarianceOuterPrefactor,mul_assoc] using dyson_covariance_branch_coefficient t ht.ne'
  rw [hEq]
  simp only [norm_div,norm_neg,norm_I,norm_mul,norm_ofNat,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  have hPow : 1 ≤ Real.pi^3 := one_le_pow₀ (by linarith only [Real.pi_gt_three])
  exact (div_le_one (by positivity : 0 < 8*Real.pi^3)).mpr (by nlinarith only [hPow])

/-- Own-source/core is the first native parameter.  In the second
covariance sector the original graph/color order is explicitly reversed. -/
def dysonScaledNativeOwnCoreCutDiscrepancy {n : ℕ} (x : Fin n → ℝ) (GA GB : VerticalGraph)
    (t a b : ℝ) (Sa Sb : ℝ → ℂ) (first f g : Bool) (p : ℝ×ℝ) : ℂ :=
  dysonCovarianceOuterPrefactor t*(if first then
    dysonConjugateIf f (deriv Sb p.2)*dysonConjugateIf g (deriv Sa p.1)*
      dysonOneSidedFarCoreCutDiscrepancy x GA GB t a b true
        (dysonConjugateIf f (Sb p.2)) (dysonConjugateIf g (Sa p.1))
    else dysonConjugateIf g (deriv Sa p.1)*dysonConjugateIf f (deriv Sb p.2)*
      dysonOneSidedFarCoreCutDiscrepancy x GB GA t b a false
        (dysonConjugateIf g (Sa p.1)) (dysonConjugateIf f (Sb p.2)))

section
variable {m : ℕ} {x : Fin (m+1) → ℝ} {t u v : ℝ}
  {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}

theorem DysonDescentGraphPhaseData.own_radial_cut_value
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass)
    (S : ℝ → ℂ) (hOwn : ∀ s,(D.graph.path (S s).im).re < (S s).re ↔ 0 < s)
    (f : Bool) (s : ℝ) :
    verticalGraphCutValue D.graph (dysonConjugateIf f (S s))=(if 0 < s then 1 else 0) := by
  have hEven (y : ℝ) : (D.graph.path (-y)).re=(D.graph.path y).re := by
    rw [D.reflection,Complex.conj_re]
  rw [verticalGraphCutValue_dysonConjugateIf D.graph hEven]
  unfold verticalGraphCutValue
  simp only [hOwn]

theorem DysonDescentGraphPhaseData.native_first_core_cut_discrepancy_eq
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass)
    (GB : VerticalGraph) (b : ℝ) (Sa Sb : ℝ → ℂ)
    (hOwn : ∀ s,(D.graph.path (Sa s).im).re < (Sa s).re ↔ 0 < s)
    (f g : Bool) (s r : ℝ) :
    dysonConjugateIf f (deriv Sb r)*dysonConjugateIf g (deriv Sa s)*
      dysonOneSidedFarCoreCutDiscrepancy x D.graph GB t (dysonGraphEdge t x u v) b true
        (dysonConjugateIf f (Sb r)) (dysonConjugateIf g (Sa s))=
      ((2*Real.pi*I:ℂ)*(t:ℂ)^2)*
        dysonNativeExponentialCoreFarGraphKernel x D.graph t (dysonGraphEdge t x u v) b Sa Sb
          (dysonForeignRadialCutDiscrepancy GB Sa g) f g (s,r) := by
  dsimp only [dysonOneSidedFarCoreCutDiscrepancy,dysonNativeExponentialCoreFarGraphKernel,
    dysonForeignRadialCutDiscrepancy]
  rw [D.own_radial_cut_value Sa hOwn g s]
  simp only [↓reduceIte]
  ring

theorem DysonDescentGraphPhaseData.native_second_core_cut_discrepancy_eq_reversed_colors
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass)
    (GB : VerticalGraph) (b : ℝ) (Sa Sb : ℝ → ℂ)
    (hOwn : ∀ s,(D.graph.path (Sa s).im).re < (Sa s).re ↔ 0 < s)
    (f g : Bool) (s r : ℝ) :
    dysonConjugateIf g (deriv Sa s)*dysonConjugateIf f (deriv Sb r)*
      dysonOneSidedFarCoreCutDiscrepancy x GB D.graph t b (dysonGraphEdge t x u v) false
        (dysonConjugateIf g (Sa s)) (dysonConjugateIf f (Sb r))=
      ((2*Real.pi*I:ℂ)*(t:ℂ)^2)*
        dysonNativeExponentialCoreFarGraphKernel x D.graph t (dysonGraphEdge t x u v) b Sa Sb
          (dysonForeignRadialCutDiscrepancy GB Sa g) f g (s,r) := by
  dsimp only [dysonOneSidedFarCoreCutDiscrepancy,dysonNativeExponentialCoreFarGraphKernel,
    dysonForeignRadialCutDiscrepancy]
  rw [D.own_radial_cut_value Sa hOwn g s]
  simp only [Bool.false_eq_true,↓reduceIte]
  ring

theorem DysonDescentGraphPhaseData.scaled_native_own_core_cut_discrepancy_eq
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass)
    (GB : VerticalGraph) (b : ℝ) (Sa Sb : ℝ → ℂ)
    (hOwn : ∀ s,(D.graph.path (Sa s).im).re < (Sa s).re ↔ 0 < s)
    (first f g : Bool) (p : ℝ×ℝ) :
    dysonScaledNativeOwnCoreCutDiscrepancy x D.graph GB t (dysonGraphEdge t x u v) b Sa Sb first f g p=
      (dysonCovarianceOuterPrefactor t*((2*Real.pi*I:ℂ)*(t:ℂ)^2))*
        dysonNativeExponentialCoreFarGraphKernel x D.graph t (dysonGraphEdge t x u v) b Sa Sb
          (dysonForeignRadialCutDiscrepancy GB Sa g) f g p := by
  cases first
  · simp only [dysonScaledNativeOwnCoreCutDiscrepancy,Bool.false_eq_true,↓reduceIte]
    rw [D.native_second_core_cut_discrepancy_eq_reversed_colors GB b Sa Sb hOwn f g p.1 p.2]
    ring
  · simp only [dysonScaledNativeOwnCoreCutDiscrepancy,↓reduceIte]
    rw [D.native_first_core_cut_discrepancy_eq GB b Sa Sb hOwn f g p.1 p.2]
    ring

theorem DysonDescentGraphPhaseData.norm_scaled_native_own_core_cut_discrepancy_le
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass)
    (GB : VerticalGraph) (b : ℝ) (Sa Sb : ℝ → ℂ)
    (hOwn : ∀ s,(D.graph.path (Sa s).im).re < (Sa s).re ↔ 0 < s)
    (first f g : Bool) (p : ℝ×ℝ) :
    ‖dysonScaledNativeOwnCoreCutDiscrepancy x D.graph GB t (dysonGraphEdge t x u v) b Sa Sb first f g p‖ ≤
      ‖dysonNativeExponentialCoreFarGraphKernel x D.graph t (dysonGraphEdge t x u v) b Sa Sb
        (dysonForeignRadialCutDiscrepancy GB Sa g) f g p‖ := by
  rw [D.scaled_native_own_core_cut_discrepancy_eq GB b Sa Sb hOwn first f g p,norm_mul]
  exact (mul_le_mul_of_nonneg_right (norm_dysonCovarianceOuterPrefactor_mul_single_residue_le_one ht)
    (norm_nonneg _)).trans_eq (one_mul _)

end
end
end AggarwalHuang

import AggarwalHuang.DysonBoundaryGlobalPhaseProper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Compact complex phase bands around a half-integer phase

A fixed-width complex neighborhood of a half-integer phase stays away from
all real boundary values of the entire inverse-heat integrand. Its closed
real-phase strips are compact in the upper half-plane.
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

def dysonComplexPhaseBandStrip {n : ℕ} (x : Fin n → ℝ) (t E : ℝ)
    (k : ℕ) (A B : ℝ) : Set ℂ :=
  {w | 0 < w.im ∧
    |(finiteDysonPhase t E x w).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/2 ∧
    A ≤ (finiteDysonPhase t E x w).re ∧ (finiteDysonPhase t E x w).re ≤ B}

theorem half_le_abs_sin_of_near_half_integer {k : ℕ} {y : ℝ}
    (hy : |y-Real.pi*((k:ℝ)+1/2)| ≤ 1/2) : 1/2 ≤ |Real.sin y| := by
  let d := y-Real.pi*((k:ℝ)+1/2)
  have hd : |d| ≤ 1/2 := hy
  have hdSq : d^2 ≤ (1/2:ℝ)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg d) (by norm_num)).mpr hd
  have hCos : 1/2 ≤ Real.cos d := by
    nlinarith only [hdSq,Real.one_sub_sq_div_two_le_cos (x := d)]
  have hEq : y=d+Real.pi/2+(k:ℝ)*Real.pi := by dsimp only [d]; ring
  rw [hEq,Real.sin_add_nat_mul_pi,Real.sin_add,Real.sin_pi_div_two,
    Real.cos_pi_div_two,mul_zero,zero_add,mul_one,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  rw [abs_of_nonneg (show 0 ≤ Real.cos d by linarith only [hCos])]
  exact hCos

theorem exp_phase_re_div_two_le_abs_im_gaussianInverseHeatIntegrand {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (k : ℕ) {w : ℂ} (hw : 0 < w.im)
    (hBand : |(finiteDysonPhase t E x w).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/2) :
    Real.exp (finiteDysonPhase t E x w).re/2 ≤
      |(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E w).im| := by
  have hNode (i : Fin n) : w ≠ (x i:ℂ) := by
    intro he
    exact hw.ne' (by rw [he]; simp)
  have hEq : Complex.exp (finiteDysonPhase t E x w)=
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E w := by
    rw [exp_finiteDysonPhase_eq x t E w hNode]
    unfold gaussianInverseHeatIntegrand
    ring
  rw [←hEq,Complex.exp_im,abs_mul,abs_of_pos (Real.exp_pos _)]
  have h := mul_le_mul_of_nonneg_left (half_le_abs_sin_of_near_half_integer hBand)
    (Real.exp_nonneg (finiteDysonPhase t E x w).re)
  nlinarith only [h]

theorem closure_dysonComplexPhaseBandStrip_subset_upper {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (k : ℕ) (A B : ℝ) :
    closure (dysonComplexPhaseBandStrip x t E k A B) ⊆ {w : ℂ | 0 < w.im} := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  let K := {w : ℂ | 0 ≤ w.im ∧ Real.exp A/2 ≤ |(F w).im|}
  have hF : Continuous F := (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous
  have hK : IsClosed K := (isClosed_le continuous_const Complex.continuous_im).inter
    (isClosed_le continuous_const (Complex.continuous_im.comp hF).abs)
  have hSub : dysonComplexPhaseBandStrip x t E k A B ⊆ K := by
    intro w hw
    refine ⟨hw.1.le,?_⟩
    exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hw.2.2.1) (by norm_num)).trans
      (exp_phase_re_div_two_le_abs_im_gaussianInverseHeatIntegrand x t E k hw.1 hw.2.1)
  have hClosure := closure_minimal hSub hK
  intro w hw
  have hMem := hClosure hw
  have hNZ : w.im ≠ 0 := by
    intro hZero
    have hReal : w=(w.re:ℂ) := by apply Complex.ext <;> simp [hZero]
    have hIm : (F w).im=0 := by
      rw [hReal]
      exact gaussianInverseHeatIntegrand_dyson_ofReal_im x t E w.re
    have hPositive := (div_pos (Real.exp_pos A) (by norm_num : (0:ℝ)<2)).trans_le hMem.2
    rw [hIm,abs_zero] at hPositive
    exact (lt_irrefl 0) hPositive
  exact lt_of_le_of_ne hMem.1 (Ne.symm hNZ)

theorem isClosed_dysonComplexPhaseBandStrip {n : ℕ} (x : Fin n → ℝ) {t : ℝ}
    (ht : 0 < t) (E : ℝ) (k : ℕ) (A B : ℝ) :
    IsClosed (dysonComplexPhaseBandStrip x t E k A B) := by
  let S := dysonComplexPhaseBandStrip x t E k A B
  let T := {z : ℂ | |z.im-Real.pi*((k:ℝ)+1/2)| ≤ 1/2 ∧ A ≤ z.re ∧ z.re ≤ B}
  have hT : IsClosed T :=
    (isClosed_le (Complex.continuous_im.sub continuous_const).abs continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le Complex.continuous_re continuous_const))
  apply isClosed_of_closure_subset
  intro w hw
  have hUpper := closure_dysonComplexPhaseBandStrip_subset_upper x t E k A B hw
  have hSlit (i : Fin n) : w-(x i:ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
    (Or.inr (by simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hUpper.ne'))
  have hCont := (hasDerivAt_finiteDysonPhase x ht E w hSlit).continuousAt.continuousWithinAt (s := S)
  have hMem : finiteDysonPhase t E x w ∈ closure T :=
    hCont.mem_closure hw (fun z hz => hz.2)
  rw [hT.closure_eq] at hMem
  exact ⟨hUpper,hMem⟩

theorem isCompact_dysonComplexPhaseBandStrip {n : ℕ} (x : Fin n → ℝ) {t : ℝ}
    (ht : 0 < t) (E : ℝ) (k : ℕ) (A B : ℝ) :
    IsCompact (dysonComplexPhaseBandStrip x t E k A B) := by
  apply (Metric.isCompact_iff_isClosed_bounded).mpr
  refine ⟨isClosed_dysonComplexPhaseBandStrip x ht E k A B,?_⟩
  apply (isBounded_finiteDysonPhase_norm_sublevel ht E x
    (|A|+|B|+|Real.pi*((k:ℝ)+1/2)|+1/2)).subset
  intro w hw
  have hRe : |(finiteDysonPhase t E x w).re| ≤ |A|+|B| := by
    rw [abs_le]
    constructor <;> linarith only [hw.2.2.1,hw.2.2.2,neg_abs_le A,le_abs_self B,abs_nonneg A,abs_nonneg B]
  have hIm : |(finiteDysonPhase t E x w).im| ≤ |Real.pi*((k:ℝ)+1/2)|+1/2 := by
    have h := abs_add_le ((finiteDysonPhase t E x w).im-Real.pi*((k:ℝ)+1/2))
      (Real.pi*((k:ℝ)+1/2))
    rw [sub_add_cancel] at h
    linarith only [h,hw.2.1]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith only [hRe,hIm])

end
end AggarwalHuang

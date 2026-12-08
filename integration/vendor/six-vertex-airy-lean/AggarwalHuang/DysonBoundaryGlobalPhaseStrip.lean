import AggarwalHuang.DysonCountConjugation
import AggarwalHuang.DysonMidquantileHeight

/-!
# Finite-boundary exclusion for actual half-phase level strips

At half-integer phase the entire inverse-heat integrand is purely imaginary.
A lower bound on the real phase keeps its norm uniformly away from zero.
On the real line this integrand is real. These closed conditions exclude
every real point, including source nodes, from the closure of the strip.
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate

noncomputable section

def dysonHalfPhaseStrip {n : ℕ} (x : Fin n → ℝ) (t E : ℝ) (k : ℕ) (A B : ℝ) : Set ℂ :=
  {w | 0 < w.im ∧ (finiteDysonPhase t E x w).im=Real.pi*((k:ℝ)+1/2) ∧
    A ≤ (finiteDysonPhase t E x w).re ∧ (finiteDysonPhase t E x w).re ≤ B}

theorem gaussianInverseHeatIntegrand_dyson_ofReal_im {n : ℕ}
    (x : Fin n → ℝ) (t E r : ℝ) :
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (r:ℂ)).im=0 := by
  have h := congrArg Complex.im (gaussianInverseHeatIntegrand_dyson_conj x t E (r:ℂ))
  simp only [Complex.conj_ofReal,Complex.conj_im] at h
  linarith only [h]

theorem re_gaussianInverseHeatIntegrand_eq_zero_of_halfPhase {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (k : ℕ) {w : ℂ} (hw : 0 < w.im)
    (hPhase : (finiteDysonPhase t E x w).im=Real.pi*((k:ℝ)+1/2)) :
    (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E w).re=0 := by
  have hNode (i : Fin n) : w ≠ (x i:ℂ) := by
    intro he
    exact hw.ne' (by rw [he]; simp)
  have hEq : Complex.exp (finiteDysonPhase t E x w)=
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E w := by
    rw [exp_finiteDysonPhase_eq x t E w hNode]
    unfold gaussianInverseHeatIntegrand
    ring
  have hCos : Real.cos (Real.pi*((k:ℝ)+1/2))=0 := by
    rw [show Real.pi*((k:ℝ)+1/2)=Real.pi/2+(k:ℝ)*Real.pi by ring,
      Real.cos_add_nat_mul_pi,Real.cos_pi_div_two,mul_zero]
  rw [←hEq,Complex.exp_re,hPhase,hCos,mul_zero]

theorem norm_gaussianInverseHeatIntegrand_eq_exp_phase_re {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) {w : ℂ} (hw : 0 < w.im) :
    ‖gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E w‖=
      Real.exp (finiteDysonPhase t E x w).re := by
  have hNode (i : Fin n) : w ≠ (x i:ℂ) := by
    intro he
    exact hw.ne' (by rw [he]; simp)
  have hEq : Complex.exp (finiteDysonPhase t E x w)=
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E w := by
    rw [exp_finiteDysonPhase_eq x t E w hNode]
    unfold gaussianInverseHeatIntegrand
    ring
  rw [←hEq,Complex.norm_exp]

theorem closure_dysonHalfPhaseStrip_subset_upper {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (k : ℕ) (A B : ℝ) :
    closure (dysonHalfPhaseStrip x t E k A B) ⊆ {w : ℂ | 0 < w.im} := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  let K := {w : ℂ | 0 ≤ w.im ∧ (F w).re=0 ∧ Real.exp A ≤ ‖F w‖}
  have hF : Continuous F := (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous
  have hK : IsClosed K :=
    (isClosed_le continuous_const Complex.continuous_im).inter
      ((isClosed_eq (Complex.continuous_re.comp hF) continuous_const).inter
        (isClosed_le continuous_const hF.norm))
  have hSub : dysonHalfPhaseStrip x t E k A B ⊆ K := by
    intro w hw
    refine ⟨hw.1.le,re_gaussianInverseHeatIntegrand_eq_zero_of_halfPhase x t E k hw.1 hw.2.1,?_⟩
    rw [norm_gaussianInverseHeatIntegrand_eq_exp_phase_re x t E hw.1]
    exact Real.exp_le_exp.mpr hw.2.2.1
  have hClosure := closure_minimal hSub hK
  intro w hw
  have hMem := hClosure hw
  have hNZ : w.im ≠ 0 := by
    intro hZero
    have hReal : w=(w.re:ℂ) := by
      apply Complex.ext <;> simp [hZero]
    have hIm : (F w).im=0 := by
      rw [hReal]
      exact gaussianInverseHeatIntegrand_dyson_ofReal_im x t E w.re
    have hFZero : F w=0 := Complex.ext hMem.2.1 hIm
    have hPositive := (Real.exp_pos A).trans_le hMem.2.2
    rw [hFZero,norm_zero] at hPositive
    exact (lt_irrefl 0) hPositive
  exact lt_of_le_of_ne hMem.1 (Ne.symm hNZ)

theorem isClosed_dysonHalfPhaseStrip {n : ℕ} (x : Fin n → ℝ) {t : ℝ}
    (ht : 0 < t) (E : ℝ) (k : ℕ) (A B : ℝ) :
    IsClosed (dysonHalfPhaseStrip x t E k A B) := by
  let S := dysonHalfPhaseStrip x t E k A B
  let T := {z : ℂ | z.im=Real.pi*((k:ℝ)+1/2) ∧ A ≤ z.re ∧ z.re ≤ B}
  have hT : IsClosed T :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le Complex.continuous_re continuous_const))
  apply isClosed_of_closure_subset
  intro w hw
  have hUpper := closure_dysonHalfPhaseStrip_subset_upper x t E k A B hw
  have hSlit (i : Fin n) : w-(x i:ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
    (Or.inr (by simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hUpper.ne'))
  have hCont := (hasDerivAt_finiteDysonPhase x ht E w hSlit).continuousAt.continuousWithinAt (s := S)
  have hMem : finiteDysonPhase t E x w ∈ closure T :=
    hCont.mem_closure hw (fun z hz => hz.2)
  rw [hT.closure_eq] at hMem
  exact ⟨hUpper,hMem⟩

end
end AggarwalHuang

import AggarwalHuang.DysonMixedResidueStripAlgebra
import AggarwalHuang.SelectedPoleProductFubini
import AggarwalHuang.GaussianCoreReflectedPoleProduct

/-! # Exact three-term mixed residue decomposition with the native complex velocities -/
namespace AggarwalHuang
open Complex Set
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

theorem verticalGraphCutValue_poleStripReflection (G : VerticalGraph)
    (hEven : ∀ y,(G.path (-y)).re=(G.path y).re) (e : Bool) (z : ℂ) :
    verticalGraphCutValue G (poleStripReflection e z)=verticalGraphCutValue G z := by
  cases e
  · rfl
  · simp only [poleStripReflection,↓reduceIte,verticalGraphCutValue,Complex.conj_im,Complex.conj_re,hEven]

theorem poleStripReflection_verticalGraphCutValue (G : VerticalGraph) (e : Bool) (z : ℂ) :
    poleStripReflection e (verticalGraphCutValue G z)=verticalGraphCutValue G z := by
  cases e
  · rfl
  · by_cases h : (G.path z.im).re < z.re <;> simp [poleStripReflection,verticalGraphCutValue,h]

def dysonMixedResidueFirstNativeKernel {n : ℕ} (x : Fin n → ℝ) (GA GB : VerticalGraph)
    (t a b cR cL : ℝ) (X V Z W : ℝ → ℂ) (e : Bool) (p : ℝ × ℝ) : ℂ :=
  poleStripReflection e (V p.1)*W p.2*
    dysonNormalizedFullResidueKernel x GA GB t a b cR cL (Z p.2) (poleStripReflection e (X p.1))

theorem dyson_mixed_residue_first_native_kernel_eq {n : ℕ} (x : Fin n → ℝ)
    (GA GB : VerticalGraph) (hEvenA : ∀ y,(GA.path (-y)).re=(GA.path y).re)
    (hEvenB : ∀ y,(GB.path (-y)).re=(GB.path y).re)
    {t : ℝ} (ht : 0 < t) (a b cR cL : ℝ) (X V Z W : ℝ → ℂ) (left e : Bool) (p : ℝ × ℝ)
    (hRZ : (Z p.2).re < cR) (hRX : (X p.1).re < cR)
    (hLZ : cL < (Z p.2).re) (hLX : cL < (X p.1).re)
    (hNZ : ∀ i,Z p.2 ≠ (x i:ℂ)) (hNX : ∀ i,poleStripReflection e (X p.1) ≠ (x i:ℂ))
    (hGa : (GA.path (Z p.2).im).re < (Z p.2).re ↔ left=false)
    (hGb : (GB.path (Z p.2).im).re < (Z p.2).re ↔ left=false) :
    let δ := (a-b)/t
    let c := fun r => (if left then verticalGraphCutValue GA (X r) else
      1-verticalGraphCutValue GB (X r))*V r
    let τ := fun q : ℝ × ℝ => verticalGraphCutValue GA (X q.1)*(1-verticalGraphCutValue GB (X q.1))
    let Fb := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b
    dysonMixedResidueFirstNativeKernel x GA GB t a b cR cL X V Z W e p=
      (if left then selectedPoleProductKernel 0 1 X Z W c e p else
        selectedPoleProductKernel δ 1 X Z W c e p)-
      gaussianCoreReflectedPoleProduct Fb X V Z W τ e p := by
  intro δ c τ Fb
  have hRe (z : ℂ) : (poleStripReflection e z).re=z.re := by cases e <;> simp [poleStripReflection]
  have h := dyson_normalized_residue_far_first_eq x GA GB ht a b cR cL (Z p.2)
    (poleStripReflection e (X p.1)) hRZ (by simpa only [hRe] using hRX) hLZ
      (by simpa only [hRe] using hLX) hNZ hNX (left=false) hGa hGb
  have hA := verticalGraphCutValue_poleStripReflection GA hEvenA e (X p.1)
  have hB := verticalGraphCutValue_poleStripReflection GB hEvenB e (X p.1)
  have hCoef : (b-a)/t= -δ := by dsimp only [δ];ring
  dsimp only [dysonMixedResidueFirstNativeKernel]
  rw [h,hA,hB,hCoef,Complex.ofReal_neg]
  cases left <;> cases e <;>
    by_cases hCA : (GA.path (X p.1).im).re < (X p.1).re <;>
    by_cases hCB : (GB.path (X p.1).im).re < (X p.1).re <;>
    simp only [c,τ,Fb,selectedPoleProductKernel,gaussianCoreReflectedPoleProduct,poleStripReflection,
      verticalGraphCutValue,hCA,hCB,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,
      mul_one,zero_mul,Complex.ofReal_zero,neg_zero,Complex.exp_zero,map_mul,map_sub,map_one,map_zero] <;> ring

end
end AggarwalHuang

import AggarwalHuang.BridgeCountGeneratingFunction
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The first moment of the actual bridge count
-/

namespace AggarwalHuang

open Set Matrix MeasureTheory ProbabilityTheory Polynomial
open SixVertexJams.Dyson
open scoped Topology

noncomputable section

theorem integrable_exp_gueCountAbove_bridge {n : ℕ} {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (x y : closedChamber n) (s θ : ℝ) :
    Integrable (fun z => Real.exp (θ*(gueCountAbove s z:ℝ))) (dysonBridgeMarginalMeasure t u x y) := by
  let μ := dysonBridgeMarginalMeasure t u x y
  haveI : IsProbabilityMeasure μ := dysonBridgeMarginalMeasure_isProbabilityMeasure ht hu x y
  have hMeas : Measurable (fun z : Fin n → ℝ => Real.exp (θ*(gueCountAbove s z:ℝ))) :=
    Real.continuous_exp.measurable.comp
      (((Measurable.of_discrete (f := fun a : ℕ => (a:ℝ))).comp (measurable_gueCountAbove s)).const_mul θ)
  apply (integrable_const (Real.exp (|θ| *(n:ℝ)))).mono' hMeas.aestronglyMeasurable
  apply ae_of_all
  intro z
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_exp.mpr
  have hCount : (gueCountAbove s z:ℝ) ≤ n := by
    exact_mod_cast (show gueCountAbove s z ≤ n by simpa using gueCountAbove_le_card s z)
  calc
    _ ≤ |θ*(gueCountAbove s z:ℝ)| := le_abs_self _
    _ = |θ| *(gueCountAbove s z:ℝ) := by simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (gueCountAbove s z) : (0:ℝ)≤(gueCountAbove s z:ℝ))]
    _ ≤ _ := mul_le_mul_of_nonneg_left hCount (abs_nonneg θ)

private theorem hasDerivAt_det_one_add_smul_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun r : ℝ => (1+r • M).det) M.trace 0 := by
  let p := (1+(X : Polynomial ℝ) • M.map C).det
  have hEval (r : ℝ) : p.eval r=(1+r • M).det := by
    change (Polynomial.evalRingHom r) ((1+(X : Polynomial ℝ) • M.map C).det)=_
    rw [RingHom.map_det]
    congr 1
    ext i j
    change Polynomial.eval r ((1 : Matrix (Fin n) (Fin n) (Polynomial ℝ)) i j+X*C (M i j)) =
      (1 : Matrix (Fin n) (Fin n) ℝ) i j+r*M i j
    rw [eval_add,eval_mul,eval_X,eval_C]
    have hOne : Polynomial.eval r ((1 : Matrix (Fin n) (Fin n) (Polynomial ℝ)) i j)=
        (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
      by_cases hij : i=j <;> simp only [Matrix.one_apply,hij,ite_true,ite_false,eval_one,eval_zero]
    rw [hOne]

  have hTrace : p.derivative.eval 0=M.trace := Matrix.derivative_det_one_add_X_smul M
  have h := p.hasDerivAt (0:ℝ)
  rw [hTrace] at h
  simpa only [hEval] using h

set_option maxHeartbeats 1000000 in
/-- The trace of the Gaussian pairing half-line compression is the
actual expected number of bridge particles above the threshold. -/
theorem integral_gueCountAbove_bridge_eq_trace
    {n : ℕ} {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y) (s : ℝ) :
    (∫ z,(gueCountAbove s z:ℝ)
      ∂dysonBridgeMarginalMeasure t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩)=
        (heatPairCountCompression t u x y s).trace := by
  let μ := dysonBridgeMarginalMeasure t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩
  let N := fun z : Fin n → ℝ => (gueCountAbove s z:ℝ)
  let M := heatPairCountCompression t u x y s
  have hSet : integrableExpSet N μ=univ := by
    ext θ
    simp only [mem_univ,iff_true,integrableExpSet,mem_setOf_eq]
    exact integrable_exp_gueCountAbove_bridge ht hu _ _ s θ
  have hInterior : (0:ℝ) ∈ interior (integrableExpSet N μ) := by rw [hSet,interior_univ]; trivial
  have hMeanDer : HasDerivAt (mgf N μ) (∫ z,N z ∂μ) 0 := by
    simpa only [zero_mul,Real.exp_zero,mul_one] using hasDerivAt_mgf hInterior
  have hOuter : HasDerivAt (fun r : ℝ => (1+r • M).det) M.trace (Real.exp 0-1) := by
    simpa only [Real.exp_zero,sub_self] using hasDerivAt_det_one_add_smul_zero M
  have hInner : HasDerivAt (fun θ : ℝ => Real.exp θ-1) 1 0 := by
    simpa only [Real.exp_zero] using (Real.hasDerivAt_exp 0).sub_const 1
  have hComp := hOuter.comp 0 hInner
  simp only [mul_one,Function.comp_def] at hComp
  have hMgf : mgf N μ=(fun θ : ℝ => (1+(Real.exp θ-1) • M).det) := by
    funext θ
    exact integral_exp_gueCountAbove_bridge ht hu hx hy s θ
  rw [hMgf] at hMeanDer
  exact hMeanDer.unique hComp

end
end AggarwalHuang

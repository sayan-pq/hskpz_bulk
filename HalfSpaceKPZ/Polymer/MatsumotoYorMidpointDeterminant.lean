module

public import HalfSpaceKPZ.Polymer.MatsumotoYorMidpointVector
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Function.Jacobian

/-! # The triangular Jacobian of the finite midpoint shift -/

noncomputable section
public section

open MeasureTheory Set Real
open scoped Matrix ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem differentiable_matsumotoYorMidpointExtend {n : ℕ} (i : ℕ) :
    Differentiable ℝ (fun z : Fin n → ℝ ↦ matsumotoYorMidpointExtend z i) := by
  unfold matsumotoYorMidpointExtend
  split_ifs
  · exact differentiable_apply _
  · exact differentiable_const _

private theorem differentiable_matsumotoYorMidpointMass {n : ℕ} (d : ℕ → ℝ) (i : ℕ) :
    Differentiable ℝ (fun z : Fin n → ℝ ↦ matsumotoYorMidpointMass d (matsumotoYorMidpointExtend z) i) := by
  intro z
  unfold matsumotoYorMidpointMass
  apply DifferentiableAt.fun_sum
  intro j _
  have h₁ := (differentiable_matsumotoYorMidpointExtend (n := n) j z)
  have h₂ := (differentiable_matsumotoYorMidpointExtend (n := n) (j+1) z)
  exact ((h₁.add h₂).exp).const_mul _

theorem continuous_matsumotoYorMidpointMass_vector {n : ℕ} (d : ℕ → ℝ) (i : ℕ) :
    Continuous (fun z : Fin n → ℝ ↦ matsumotoYorMidpointMass d (matsumotoYorMidpointExtend z) i) :=
  (differentiable_matsumotoYorMidpointMass d i).continuous

private theorem differentiableAt_matsumotoYorMidpointVectorShift_neg {n : ℕ}
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (c : ℝ) (hc : 0 ≤ c)
    {z : Fin n → ℝ} (hz : z ∈ matsumotoYorMidpointDomain d c) :
    DifferentiableAt ℝ (matsumotoYorMidpointVectorShift d (-c)) z := by
  apply differentiableAt_pi.mpr
  intro i
  let k := i.val+1
  have hC : 1 + -c*matsumotoYorMidpointMass d (matsumotoYorMidpointExtend z) k ≠ 0 := by
    rw [neg_mul,←sub_eq_add_neg]
    exact (matsumotoYorMidpointDomain_pos d hd c hc hz _ i.isLt).ne'
  exact (differentiable_matsumotoYorMidpointExtend k z).sub
    (((differentiable_matsumotoYorMidpointMass d k z).const_mul (-c)).const_add 1 |>.log hC)

private theorem matsumotoYorMidpointExtend_update_before {n k : ℕ} (z : Fin n → ℝ)
    (j : Fin n) (w : ℝ) (hk : k ≤ j.val) :
    matsumotoYorMidpointExtend (Function.update z j w) k = matsumotoYorMidpointExtend z k := by
  unfold matsumotoYorMidpointExtend
  split_ifs with h
  · apply Function.update_of_ne
    intro hEq
    have h' := congrArg Fin.val hEq
    simp only at h'
    omega
  · rfl

private theorem matsumotoYorMidpointDerivative_coordinate {n : ℕ} (d : ℕ → ℝ)
    (hd : ∀ i, 0 ≤ d i) (c : ℝ) (hc : 0 ≤ c) {z : Fin n → ℝ}
    (hz : z ∈ matsumotoYorMidpointDomain d c) (i j : Fin n) :
    HasDerivAt (fun w : ℝ ↦ matsumotoYorMidpointVectorShift d (-c) (Function.update z j w) i)
      (fderiv ℝ (matsumotoYorMidpointVectorShift d (-c)) z (Pi.single j 1) i) (z j) := by
  let L (w : ℝ) := z+(w-z j) • Pi.single j (1:ℝ)
  have hL (w : ℝ) : L w = Function.update z j w := by
    funext k
    by_cases h : k = j
    · subst k
      simp [L,Function.update]
    · simp [L,Function.update,h]
  have hLz : L (z j) = z := by rw [hL,Function.update_eq_self]
  have hDu : HasDerivAt L (Pi.single j (1:ℝ)) (z j) := by
    simpa only [L,id_eq,zero_add,one_smul] using
      (hasDerivAt_const (z j) z).fun_add (((hasDerivAt_id (z j)).sub_const (z j)).smul_const (Pi.single j (1:ℝ)))
  have hDer := (differentiableAt_matsumotoYorMidpointVectorShift_neg d hd c hc hz).hasFDerivAt
  have hComp := hDer.comp_hasDerivAt_of_eq (z j) hDu hLz.symm
  have hComp' := (ContinuousLinearMap.proj i).hasFDerivAt.comp_hasDerivAt (z j) hComp
  convert hComp' using 1
  · funext w
    simp only [Function.comp_apply,ContinuousLinearMap.proj_apply,hL]
  · rw [ContinuousLinearMap.proj_apply]

private theorem matsumotoYorMidpointDerivative_upper {n : ℕ} (d : ℕ → ℝ)
    (hd : ∀ i, 0 ≤ d i) (c : ℝ) (hc : 0 ≤ c) {z : Fin n → ℝ}
    (hz : z ∈ matsumotoYorMidpointDomain d c) {i j : Fin n} (hij : i < j) :
    fderiv ℝ (matsumotoYorMidpointVectorShift d (-c)) z (Pi.single j 1) i = 0 := by
  have hEq (w : ℝ) : matsumotoYorMidpointVectorShift d (-c) (Function.update z j w) i =
      matsumotoYorMidpointVectorShift d (-c) z i := by
    have hPrefix : ∀ k ≤ i.val+1,
        matsumotoYorMidpointExtend (Function.update z j w) k = matsumotoYorMidpointExtend z k := by
      intro k hk
      exact matsumotoYorMidpointExtend_update_before z j w (hk.trans hij)
    unfold matsumotoYorMidpointVectorShift matsumotoYorMidpointShift
    rw [hPrefix _ le_rfl,matsumotoYorMidpointMass_congr d _ _ hPrefix]
  exact (matsumotoYorMidpointDerivative_coordinate d hd c hc hz i j).unique (by
    simp only [hEq]
    exact hasDerivAt_const _ _)

private theorem matsumotoYorMidpointDerivative_diagonal {n : ℕ} (d : ℕ → ℝ)
    (hd : ∀ i, 0 ≤ d i) (c : ℝ) (hc : 0 ≤ c) {z : Fin n → ℝ}
    (hz : z ∈ matsumotoYorMidpointDomain d c) (i : Fin n) :
    let H (k : ℕ) := 1-c*matsumotoYorMidpointMass d (matsumotoYorMidpointExtend z) k
    fderiv ℝ (matsumotoYorMidpointVectorShift d (-c)) z (Pi.single i 1) i = H i.val/H (i.val+1) := by
  intro H
  let A := matsumotoYorMidpointExtend z i.val
  let C := H i.val
  let E := c*d i.val*exp A
  have hH : H (i.val+1) = C-E*exp (z i) := by
    unfold H C E A
    rw [matsumotoYorMidpointMass_succ,matsumotoYorMidpointExtend_succ,exp_add]
    ring
  have hEq (w : ℝ) : matsumotoYorMidpointVectorShift d (-c) (Function.update z i w) i =
      w-log (C-E*exp w) := by
    have hPrefix : ∀ k ≤ i.val,
        matsumotoYorMidpointExtend (Function.update z i w) k = matsumotoYorMidpointExtend z k :=
      fun k hk ↦ matsumotoYorMidpointExtend_update_before z i w hk
    unfold matsumotoYorMidpointVectorShift matsumotoYorMidpointShift
    rw [matsumotoYorMidpointExtend_succ,Function.update_self,
      matsumotoYorMidpointMass_succ,hPrefix _ le_rfl,matsumotoYorMidpointExtend_succ,
      Function.update_self,matsumotoYorMidpointMass_congr d _ _ hPrefix,exp_add]
    congr 2
    unfold C E H A
    ring
  have hPos : 0 < C-E*exp (z i) := hH ▸ matsumotoYorMidpointDomain_pos d hd c hc hz _ i.isLt
  have hDer :
      HasDerivAt (fun w : ℝ ↦ w-log (C-E*exp w)) (H i.val/H (i.val+1)) (z i) := by
    rw [hH]
    have hG := (((hasDerivAt_exp (z i)).const_mul E).const_sub C).log hPos.ne'
    convert (hasDerivAt_id (z i)).sub hG using 1
    · rfl
    · change C/(C-E*exp (z i)) = 1-(-(E*exp (z i))/(C-E*exp (z i)))
      field_simp
      ring
  exact (matsumotoYorMidpointDerivative_coordinate d hd c hc hz i i).unique (by simpa only [hEq])

/-- The determinant of the inverse midpoint shift is the reciprocal of
the final inverse denominator. -/
theorem det_fderiv_matsumotoYorMidpointVectorShift_neg {n : ℕ} (d : ℕ → ℝ)
    (hd : ∀ i, 0 ≤ d i) (c : ℝ) (hc : 0 ≤ c) {z : Fin n → ℝ}
    (hz : z ∈ matsumotoYorMidpointDomain d c) :
    LinearMap.det (fderiv ℝ (matsumotoYorMidpointVectorShift d (-c)) z : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ) =
      (1-c*matsumotoYorMidpointMass d (matsumotoYorMidpointExtend z) n)⁻¹ := by
  let H (k : ℕ) := 1-c*matsumotoYorMidpointMass d (matsumotoYorMidpointExtend z) k
  let D := (fderiv ℝ (matsumotoYorMidpointVectorShift d (-c)) z).toLinearMap
  let M := LinearMap.toMatrix' D
  have hTri : M.IsLowerTriangular := by
    intro i j hij
    change LinearMap.toMatrix' D i j = 0
    rw [LinearMap.toMatrix'_apply]
    exact matsumotoYorMidpointDerivative_upper d hd c hc hz hij
  change LinearMap.det D = (H n)⁻¹
  rw [←LinearMap.det_toMatrix' D]
  change Matrix.det M = _
  rw [Matrix.det_of_isLowerTriangular _ hTri]
  have hDiag (i : Fin n) : M i i = H i.val/H (i.val+1) := by
    change LinearMap.toMatrix' D i i = _
    rw [LinearMap.toMatrix'_apply]
    exact matsumotoYorMidpointDerivative_diagonal d hd c hc hz i
  have hProd : ∀ k ≤ n, (∏ i ∈ Finset.range k, H i/H (i+1)) = (H k)⁻¹ := by
    intro k hk
    induction k with
    | zero => simp [H,matsumotoYorMidpointMass]
    | succ k ih =>
      rw [Finset.prod_range_succ,ih (Nat.le_of_succ_le hk)]
      have hPos : 0 < H k := matsumotoYorMidpointDomain_pos d hd c hc hz _ (Nat.le_of_succ_le hk)
      rw [div_eq_mul_inv,←mul_assoc,inv_mul_cancel₀ hPos.ne',one_mul]
  simp_rw [hDiag]
  exact (Fin.prod_univ_eq_prod_range (fun i ↦ H i/H (i+1)) n).trans (hProd n le_rfl)

/-- Exact change of variables for a density on positions with the initial
zero anchor removed. -/
theorem lintegral_matsumotoYorMidpointVectorShift {n : ℕ} (d : ℕ → ℝ)
    (hd : ∀ i, 0 ≤ d i) (c : ℝ) (hc : 0 ≤ c)
    {p f : (Fin n → ℝ) → ℝ≥0∞} (mp : Measurable p) (mf : Measurable f) :
    (∫⁻ z, f (matsumotoYorMidpointVectorShift d c z) ∂volume.withDensity p) =
      ∫⁻ y in matsumotoYorMidpointDomain d c,
        ENNReal.ofReal ((1-c*matsumotoYorMidpointMass d (matsumotoYorMidpointExtend y) n)⁻¹) *
          p (matsumotoYorMidpointVectorShift d (-c) y) * f y := by
  let g := matsumotoYorMidpointVectorShift (n := n) d c
  let G := matsumotoYorMidpointVectorShift (n := n) d (-c)
  let s := matsumotoYorMidpointDomain (n := n) d c
  have hs : MeasurableSet s := measurableSet_lt measurable_const
    ((differentiable_matsumotoYorMidpointMass (n := n) d n).continuous.measurable.const_mul c |>.const_sub 1)
  have hD (z : Fin n → ℝ) (hz : z ∈ s) :=
    (differentiableAt_matsumotoYorMidpointVectorShift_neg d hd c hc hz).hasFDerivAt.hasFDerivWithinAt (s := s)
  have hEq := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hD
    (injOn_matsumotoYorMidpointVectorShift_neg d hd c hc) (fun z ↦ p z*f (g z))
  rw [image_matsumotoYorMidpointVectorShift_neg d hd c hc,Measure.restrict_univ] at hEq
  change (∫⁻ z, (f ∘ g) z ∂volume.withDensity p) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ mp (mf.comp (measurable_matsumotoYorMidpointVectorShift d c))]
  refine hEq.trans (setLIntegral_congr_fun hs fun z hz ↦ ?_)
  change ENNReal.ofReal |LinearMap.det (fderiv ℝ G z).toLinearMap| * (p (G z)*f (g (G z))) = _
  change ENNReal.ofReal |LinearMap.det (fderiv ℝ (matsumotoYorMidpointVectorShift d (-c)) z).toLinearMap| * _ = _
  rw [det_fderiv_matsumotoYorMidpointVectorShift_neg d hd c hc hz,
    abs_of_pos (inv_pos.mpr (show 0 < _ from hz)),mul_assoc]
  have hp : ∀ i ≤ n, 0 < 1 + -c*matsumotoYorMidpointMass d (matsumotoYorMidpointExtend z) i := by
    simpa only [sub_eq_add_neg,neg_mul] using matsumotoYorMidpointDomain_pos d hd c hc hz
  have hInverse : g (G z) = z := by
    simpa only [neg_neg] using matsumotoYorMidpointVectorShift_inverse d (-c) z hp
  exact congrArg (fun x ↦ ENNReal.ofReal
    ((1-c*matsumotoYorMidpointMass d (matsumotoYorMidpointExtend z) n)⁻¹) * (p (G z)* f x)) hInverse

end HalfSpaceKPZ.Polymer

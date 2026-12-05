module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonOccupationMeasurable
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Exact parabolic scaling of the coalescing Gaussian bridge occupation -/

noncomputable section

public section

open Finset MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

private theorem heatKernel_parabolic_scale {d γ : ℝ} (hd : 0 ≤ d) (hγ : 0 < γ) (z : ℝ) :
    heatKernel ((γ^2*d).toNNReal) (γ*z) = γ⁻¹*heatKernel d.toNNReal z := by
  have hg : 0 ≤ γ^2*d := mul_nonneg (sq_nonneg _) hd
  simp only [heatKernel_apply,Real.coe_toNNReal _ hg,Real.coe_toNNReal _ hd]
  have hExp : -(γ*z)^2/(2*(γ^2*d)) = -z^2/(2*d) := by
    rw [show -(γ*z)^2 = γ^2*(-z^2) by ring,
      show 2*(γ^2*d) = γ^2*(2*d) by ring,mul_div_mul_left _ _ (pow_ne_zero _ hγ.ne')]
  rw [hExp,show 2*π*(γ^2*d) = γ^2*(2*π*d) by ring,
    sqrt_mul (sq_nonneg γ),sqrt_sq hγ.le,mul_inv]
  ring

private theorem det_vandermonde_scale {m : ℕ} (γ : ℝ) (z : Fin m → ℝ) :
    (Matrix.vandermonde (fun j ↦ γ*z j)).det =
      (∏ i : Fin m, γ^i.val)*(Matrix.vandermonde z).det := by
  have he : Matrix.vandermonde (fun j ↦ γ*z j) =
      Matrix.of (fun i j ↦ γ^j.val*(Matrix.vandermonde z) i j) := by
    ext i j
    simp only [Matrix.vandermonde,Matrix.of_apply,mul_pow]
  rw [he,Matrix.det_mul_row]

private theorem prod_inv_pow_parabolic_scale (m : ℕ) (γ t : ℝ) :
    (∏ i : Fin m, ((γ^2*t)^i.val)⁻¹) =
      ((∏ i : Fin m, γ^i.val)⁻¹)^2*(∏ i : Fin m, (t^i.val)⁻¹) := by
  have hOne (i : Fin m) : ((γ^2*t)^i.val)⁻¹ = (((γ^i.val)⁻¹)^2)*((t^i.val)⁻¹) := by
    rw [mul_pow,mul_inv,← pow_mul,Nat.mul_comm 2,pow_mul,inv_pow]
  simp only [hOne,prod_mul_distrib,← prod_pow,← prod_inv_distrib]

private theorem prod_heatKernel_parabolic_scale {m : ℕ} {t γ : ℝ} (ht : 0 ≤ t) (hγ : 0 < γ)
    (z : Fin m → ℝ) :
    (∏ j, heatKernel ((γ^2*t).toNNReal) (γ*z j)) =
      (γ⁻¹)^m*(∏ j, heatKernel t.toNNReal (z j)) := by
  simp only [heatKernel_parabolic_scale ht hγ,prod_mul_distrib,Fin.prod_const]

/-- The coalesced entrance has one heat Jacobian per rank and a single
inverse Vandermonde scale. -/
theorem oyGaussianEntranceDensity_parabolic_scale {m : ℕ} {t γ : ℝ}
    (ht : 0 ≤ t) (hγ : 0 < γ) (z : Fin m → ℝ) :
    oyGaussianEntranceDensity (γ^2*t) (fun j ↦ γ*z j) =
      ((γ⁻¹)^m*(∏ i : Fin m, γ^i.val)⁻¹)*oyGaussianEntranceDensity t z := by
  have hV : 0 < ∏ i : Fin m, γ^i.val := prod_pos (fun i _ ↦ pow_pos hγ i.val)
  unfold oyGaussianEntranceDensity
  rw [prod_inv_pow_parabolic_scale,det_vandermonde_scale,prod_heatKernel_parabolic_scale ht hγ]
  field_simp [hV.ne']

/-- The killed Gaussian transition has one inverse spatial Jacobian per
particle rank. -/
theorem oyGaussianTransition_parabolic_scale {m : ℕ} {d γ : ℝ}
    (hd : 0 ≤ d) (hγ : 0 < γ) (z w : Fin m → ℝ) :
    oyGaussianTransition (γ^2*d) (fun j ↦ γ*z j) (fun j ↦ γ*w j) =
      (γ⁻¹)^m*oyGaussianTransition d z w := by
  let A := Matrix.of fun i j : Fin m ↦ heatKernel d.toNNReal (w j-z i)
  have hA : (Matrix.of fun i j : Fin m ↦ heatKernel (γ^2*d).toNNReal (γ*w j-γ*z i)) =
      Matrix.of (fun i j ↦ γ⁻¹*A i j) := by
    ext i j
    change heatKernel (γ^2*d).toNNReal (γ*w j-γ*z i) = γ⁻¹*heatKernel d.toNNReal (w j-z i)
    rw [← mul_sub,heatKernel_parabolic_scale hd hγ]
  unfold oyGaussianTransition
  rw [hA,Matrix.det_mul_column (fun _ ↦ γ⁻¹) A,Fin.prod_const]

/-- The double-pinned deterministic normalizer carries both inverse
Vandermonde factors and one heat Jacobian per particle. -/
theorem oyGaussianConsecutiveNormalizer_parabolic_scale (m : ℕ) {t γ : ℝ}
    (ht : 0 ≤ t) (hγ : 0 < γ) (x : ℝ) :
    oyGaussianConsecutiveNormalizer m (γ^2*t) (γ*x) =
      ((γ⁻¹)^m*((∏ i : Fin m, γ^i.val)⁻¹)^2)*oyGaussianConsecutiveNormalizer m t x := by
  unfold oyGaussianConsecutiveNormalizer
  rw [prod_inv_pow_parabolic_scale,heatKernel_parabolic_scale ht hγ,mul_pow]
  ring

/-- The normalized finite-cut Gaussian cylinder changes by one inverse
spatial Jacobian for every particle coordinate at every cut. -/
theorem oyGaussianCylinderDensity_parabolic_scale {m r : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (u : Fin (r+1) → ℝ) (hu : StrictMono u) (h₀ : 0 < u 0) {t : ℝ} (hT : u (Fin.last r) < t)
    (x : ℝ) (z : Fin (r+1) → Fin m → ℝ) :
    oyGaussianCylinderDensity (fun j ↦ γ^2*u j) (γ^2*t) (γ*x) (fun j i ↦ γ*z j i) =
      ((γ⁻¹)^m)^(r+1)*oyGaussianCylinderDensity u t x z := by
  let A := (γ⁻¹)^m
  let B := (∏ i : Fin m, γ^i.val)⁻¹
  let Q (j : Fin r) := oyGaussianTransition (u j.succ-u j.castSucc) (z j.castSucc) (z j.succ)
  have ht : 0 < t := h₀.trans_le ((hu.monotone (Fin.zero_le _)).trans hT.le)
  have hStrict : (∀ j, StrictMono (fun i ↦ γ*z j i)) ↔ ∀ j, StrictMono (z j) :=
    ⟨fun h j _ _ hij ↦ (mul_lt_mul_iff_of_pos_left hγ).mp (h j hij),
      fun h j _ _ hij ↦ mul_lt_mul_of_pos_left (h j hij) hγ⟩
  by_cases hz : ∀ j, StrictMono (z j)
  · unfold oyGaussianCylinderDensity
    rw [ite_eq_left (hStrict.mpr hz),ite_eq_left hz,
      oyGaussianEntranceDensity_parabolic_scale h₀.le hγ,oyGaussianConsecutiveNormalizer_parabolic_scale m ht.le hγ]
    have hQ : (∏ j : Fin r, oyGaussianTransition (γ^2*u j.succ-γ^2*u j.castSucc)
        (fun i ↦ γ*z j.castSucc i) (fun i ↦ γ*z j.succ i)) = A^r * ∏ j,Q j := by
      simp only [← mul_sub]
      simp_rw [fun j : Fin r ↦ oyGaussianTransition_parabolic_scale
        (sub_nonneg.mpr (hu.monotone j.castSucc_le_succ)) hγ (z j.castSucc) (z j.succ)]
      rw [prod_mul_distrib,Fin.prod_const]
    have hRel : (fun i : Fin m ↦ γ*x-γ*z (Fin.last r) i.rev) =
        fun i ↦ γ*(x-z (Fin.last r) i.rev) := funext fun i ↦ (mul_sub γ x _).symm
    rw [hQ,hRel,← mul_sub,oyGaussianEntranceDensity_parabolic_scale (sub_nonneg.mpr hT.le) hγ]
    have hA : A ≠ 0 := pow_ne_zero _ (inv_ne_zero hγ.ne')
    have hB : B ≠ 0 := inv_ne_zero (prod_pos (fun i _ ↦ pow_pos hγ i.val)).ne'
    have hN := (oyGaussianConsecutiveNormalizer_pos m ht x).ne'
    change (A*B*oyGaussianEntranceDensity (u 0) (z 0))*(A^r*∏ j,Q j)*
        (A*B*oyGaussianEntranceDensity (t-u (Fin.last r)) (fun i ↦ x-z (Fin.last r) i.rev)) /
        (A*B^2*oyGaussianConsecutiveNormalizer m t x) =
      A^(r+1)*(oyGaussianEntranceDensity (u 0) (z 0)*(∏ j,Q j)*
        oyGaussianEntranceDensity (t-u (Fin.last r)) (fun i ↦ x-z (Fin.last r) i.rev) /
        oyGaussianConsecutiveNormalizer m t x)
    field_simp [hA,hB,hN]
    rw [pow_succ]
    ring
  · unfold oyGaussianCylinderDensity
    rw [ite_eq_right (fun h ↦ hz (hStrict.mp h)),ite_eq_right hz,mul_zero]

private theorem finrank_fin_pi_pi_real (m r : ℕ) :
    Module.finrank ℝ (Fin (r+1) → Fin m → ℝ) = m*(r+1) := by
  rw [Module.finrank_pi_fintype]
  simp [Nat.mul_comm]

/-- Integrating the unqueried ranks cancels all but one inverse spatial
Jacobian per cut. -/
theorem oyGaussianBridgeStripOccupation_parabolic_scale (m : ℕ) {r : ℕ}
    {γ : ℝ} (hγ : 0 < γ) (u : Fin (r+1) → ℝ) (hu : StrictMono u)
    (h₀ : 0 < u 0) {t : ℝ} (hT : u (Fin.last r) < t) (x : ℝ) (z : Fin (r+1) → ℝ) :
    oyGaussianBridgeStripOccupation m (fun j ↦ γ^2*u j) (γ^2*t) (γ*x) (fun j ↦ γ*z j) =
      (γ⁻¹)^(r+1)*oyGaussianBridgeStripOccupation m u t x z := by
  unfold oyGaussianBridgeStripOccupation
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  let P := Fin (r+1) → Fin m → ℝ
  let F (p : P) := oyGaussianCylinderDensity (fun j ↦ γ^2*u j) (γ^2*t) (γ*x)
    (oyInsertCutCoordinates i (fun j ↦ -(γ*z j)) p)
  let G (p : P) := oyGaussianCylinderDensity u t x (oyInsertCutCoordinates i (fun j ↦ -z j) p)
  have hP (p : P) : F (γ • p) = ((γ⁻¹)^(m+1))^(r+1)*G p := by
    have he : oyInsertCutCoordinates i (fun j ↦ -(γ*z j)) (γ • p) =
        fun j l ↦ γ*(oyInsertCutCoordinates i (fun j ↦ -z j) p j l) := by
      funext j l
      refine Fin.succAboveCases (i := i j) ?_ (fun a ↦ ?_) l
      · simp only [oyInsertCutCoordinates,Fin.insertNth_apply_same,mul_neg]
      · simp only [oyInsertCutCoordinates,Fin.insertNth_apply_succAbove]
        rfl
    unfold F G
    rw [he,oyGaussianCylinderDensity_parabolic_scale hγ u hu h₀ hT]
  have hScale := Measure.integral_comp_smul_of_nonneg (volume : Measure P) F γ (hR := hγ.le)
  simp_rw [hP] at hScale
  rw [integral_const_mul,finrank_fin_pi_pi_real,smul_eq_mul,← inv_pow,← pow_mul] at hScale
  change (∫ p,F p) = (γ⁻¹)^(r+1)*(∫ p,G p)
  have hn : (γ⁻¹)^(m*(r+1)) ≠ 0 := pow_ne_zero _ (inv_ne_zero hγ.ne')
  apply (mul_left_cancel₀ hn)
  rw [← hScale,← mul_assoc,← pow_add,show m*(r+1)+(r+1) = (m+1)*(r+1) by ring, pow_mul]

end HalfSpaceKPZ.Polymer

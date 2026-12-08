import SixVertexJams.ConfluentPrefactor
import SixVertexJams.ConfluentMoments
import SixVertexJams.OrthogonalMoments

/-!
# Finite partition functions and the moment measure
-/

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace SixVertexJams.Inhomogeneous

open Spectral Confluent FramedHankel

noncomputable section

/-- The Laplace transform of the degree `j` monic orthogonal polynomial. -/
def orthogonalLaplace (P : Parameters) (j : ℕ) (xi : ℝ) : ℝ :=
  ∫ x, (monicOrthogonal P j).eval x * Real.exp (xi * x) ∂momentMeasure P

/-- The finite double Laplace sum of the reproducing kernel. -/
def orthogonalLaplaceSum (P : Parameters) (N : ℕ) (xi zeta : ℝ) : ℝ :=
  ∑ j : Fin N, orthogonalLaplace P j.val xi * orthogonalLaplace P j.val zeta /
    monicOrthogonalNorm P j.val

private theorem basisLaplace_eq_orthogonalLaplace (P : Parameters) {N : ℕ} (xi : ℝ) (j : Fin N) :
    basisLaplace (momentMeasure P) (orthogonalCoefficients P N) xi j =
      orthogonalLaplace P j.val xi := by
  simp only [basisLaplace, orthogonalLaplace, basisEval_orthogonalCoefficients]

private theorem strip_of_positiveShift (P : Parameters) {x : ℝ} (hx : x ∈ Ioo 0 P.gammaMinus) :
    x ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
  ⟨(neg_neg_of_pos P.gammaPlus_pos).trans hx.1, hx.2⟩

/-- The homogeneous partition function is the scaled moment Gram determinant. -/
theorem homogeneous_partition_eq_gram (P : Parameters) (n : ℕ) :
    Configuration.partition (n + 1) P.weights =
      homogeneousScale P (n + 1) * (gram (momentMeasure P) (n + 1)).det := by
  rw [homogeneous_partition_confluent, derivativeHankel_eq_gram]

/-- The exact value on the freezing line follows by deleting the frozen boundary. -/
theorem twoShift_partition_at_freeze (P : Parameters) (N : ℕ) {xi zeta : ℝ}
    (hFreeze : xi + zeta = P.gammaMinus) :
    Deletion.twoShiftPartition N P xi zeta =
      Deletion.deletionNormalizer N P xi zeta * Configuration.partition N P.weights := by
  let u := fun r : Fin (N + 1) => if r = 0 then xi else 0
  let v := fun c : Fin (N + 1) => if c = Fin.last N then zeta else 0
  have h : u 0 + v (Fin.last N) = P.gammaMinus := by simpa only [u, v, if_pos rfl] using hFreeze
  have hU (r : Fin N) : u r.succ = 0 := if_neg r.succ_ne_zero
  have hV (c : Fin N) : v c.castSucc = 0 := if_neg c.castSucc_ne_last
  rw [← partition_twoShift P N xi zeta]
  change partition P u v = _
  rw [partition_freezing_southeast P u v h]
  simp only [hU, hV, partition_homogeneous, freezeFactor, zero_add, add_zero,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Deletion.deletionNormalizer,
    mul_pow, u, v, if_pos rfl]
  ring

private theorem shiftScale_at_freeze (P : Parameters) (N : ℕ) {xi zeta : ℝ}
    (hXi : xi ∈ Ioo 0 P.gammaMinus) (hZeta : zeta ∈ Ioo 0 P.gammaMinus)
    (hFreeze : xi + zeta = P.gammaMinus) :
    shiftScale P N xi zeta = (P.bAt xi * P.bAt zeta) ^ N := by
  have h1 : P.gammaMinus - xi = zeta := by linarith
  have h2 : P.gammaMinus - zeta = xi := by linarith
  rw [shiftScale, Parameters.aAt, Parameters.aAt, h1, h2]
  congr 1
  field_simp [(sine_positive_shift P hXi).ne', (sine_positive_shift P hZeta).ne']

/-- Equation (2.32) for the actual partition functions and orthogonal polynomials,
including the freezing line. -/
theorem twoShift_partitionRatio_eq_orthogonalLaplaceSum (P : Parameters) (n : ℕ) {xi zeta : ℝ}
    (hXi : xi ∈ Ioo 0 P.gammaMinus) (hZeta : zeta ∈ Ioo 0 P.gammaMinus) :
    Deletion.twoShiftPartition (n + 1) P xi zeta / Configuration.partition (n + 1) P.weights =
      shiftScale P (n + 1) xi zeta * (P.c - cellProduct P (xi + zeta) *
        orthogonalLaplaceSum P (n + 1) xi zeta) := by
  by_cases hFreeze : xi + zeta = P.gammaMinus
  · have hCorner : cellProduct P (xi + zeta) = 0 := by
      simp only [hFreeze, cellProduct, Parameters.aAt, sub_self, sine_zero, zero_mul]
    rw [twoShift_partition_at_freeze P (n + 1) hFreeze, hCorner, zero_mul, sub_zero,
      shiftScale_at_freeze P (n + 1) hXi hZeta hFreeze,
      mul_div_cancel_right₀ _ (Configuration.partition_pos _ _).ne', Deletion.deletionNormalizer,
      mul_comm]
  · have hx := strip_of_positiveShift P hXi
    have hy := strip_of_positiveShift P hZeta
    letI := orthogonalCoefficients_invertible P (n + 1)
    have hFrame := twoShift_partition_confluent P n hXi hZeta hFreeze
    rw [framedDerivativeHankel_eq_framed_gram P n hx hy] at hFrame
    simpa only [basisLaplace_eq_orthogonalLaplace, orthogonalLaplaceSum] using!
      partitionRatio_eq_orthogonal_sum P xi zeta
        (Configuration.partition (n + 1) P.weights) (Deletion.twoShiftPartition (n + 1) P xi zeta)
        (momentMeasure P) (orthogonalCoefficients P (n + 1))
        (fun j => monicOrthogonalNorm P j.val)
        (fun j => (monicOrthogonalNorm_pos P j.val).ne')
        (fun i j => integrable_power_product P i.val j.val)
        (orthogonalCoefficients_orthogonality P (n + 1))
        (fun i => integrable_pow_mul_exp_momentMeasure P hx i.val)
        (fun i => integrable_pow_mul_exp_momentMeasure P hy i.val)
        (corner_cellProduct_ne_of_off_freeze P hXi hZeta hFreeze)
        (homogeneous_partition_eq_gram P n) hFrame

/-- Equation (2.33) in its form that is finite on the freezing line. -/
theorem meanRejectionTransform_eq_orthogonalLaplaceSum (P : Parameters) (n : ℕ)
    {lam k : ℝ} (hLam : 0 < lam) (hLamK : 0 < lam + k) :
    let xi := P.inverse (lam + k)
    let zeta := P.gammaMinus - P.inverse lam
    Probe.meanRejectionTransform P.weights n lam k =
      (P.aAt xi * P.aAt zeta / (sine P.regime xi * sine P.regime zeta)) ^ (n + 1) *
        (1 + poleFactor P (xi + zeta - P.gammaMinus) * orthogonalLaplaceSum P (n + 1) xi zeta) := by
  let xi := P.inverse (lam + k)
  let zeta := P.gammaMinus - P.inverse lam
  have hXi := P.inverse_mem_open hLamK
  have hInv := P.inverse_mem_open hLam
  have hZeta : zeta ∈ Ioo 0 P.gammaMinus :=
    ⟨sub_pos.mpr hInv.2, sub_lt_self _ hInv.1⟩
  dsimp only
  rw [← Deletion.twoShiftPartition_eq_meanRejection P hLam hLamK]
  exact normalizedPartitionRatio_eq_poleFactor P (n + 1) xi zeta
    (Configuration.partition (n + 1) P.weights) (Deletion.twoShiftPartition (n + 1) P xi zeta)
    (orthogonalLaplaceSum P (n + 1) xi zeta) (Configuration.partition_pos _ _).ne'
    (P.bAt_pos (strip_of_positiveShift P hXi)).ne' (P.bAt_pos (strip_of_positiveShift P hZeta)).ne'
    (twoShift_partitionRatio_eq_orthogonalLaplaceSum P n hXi hZeta)

/-- The kernel form of (2.33) away from the pole. Its value at the pole is
given by `meanRejectionTransform_eq_orthogonalLaplaceSum`. -/
theorem meanRejectionTransform_eq_laplaceKernel (P : Parameters) (n : ℕ)
    {lam k : ℝ} (hLam : 0 < lam) (hLamK : 0 < lam + k)
    (hOff : P.inverse (lam + k) + (P.gammaMinus - P.inverse lam) ≠ P.gammaMinus) :
    let xi := P.inverse (lam + k)
    let zeta := P.gammaMinus - P.inverse lam
    Probe.meanRejectionTransform P.weights n lam k =
      (P.aAt xi * P.aAt zeta / (sine P.regime xi * sine P.regime zeta)) ^ (n + 1) *
        (-poleFactor P (xi + zeta - P.gammaMinus) *
          (P.kernel (xi + zeta) - orthogonalLaplaceSum P (n + 1) xi zeta)) := by
  let xi := P.inverse (lam + k)
  let zeta := P.gammaMinus - P.inverse lam
  have hXi := P.inverse_mem_open hLamK
  have hInv := P.inverse_mem_open hLam
  have hZeta : zeta ∈ Ioo 0 P.gammaMinus := ⟨sub_pos.mpr hInv.2, sub_lt_self _ hInv.1⟩
  dsimp only
  rw [meanRejectionTransform_eq_orthogonalLaplaceSum P n hLam hLamK,
    poleFactor_eq_kernel_expression P xi zeta _
      (corner_cellProduct_ne_of_off_freeze P hXi hZeta hOff)]

private theorem single_prefactor_ratio (P : Parameters) (n : ℕ) {xi : ℝ}
    (hXi : xi ∈ Ioo 0 P.gammaMinus) (D : ℝ) :
    (cellProduct P xi ^ (n + 2) * (P.a * P.b) ^ ((n + 1) * (n + 2)) /
      (-sine P.regime xi) ^ (n + 1)) *
      ((-1 : ℝ) ^ (n + 1) * D /
        ((∏ i : Fin (n + 1), (i.val.factorial : ℝ)) * ∏ j : Fin (n + 2), (j.val.factorial : ℝ))) =
    homogeneousScale P (n + 2) * singleShiftScale P (n + 1) xi * D := by
  let F := fun m : ℕ => ∏ i : Fin m, (i.val.factorial : ℝ)
  have hProd : F (n + 2) = F (n + 1) * ((n + 1).factorial : ℝ) := by
    exact Fin.prod_univ_castSucc _
  have hF : F (n + 1) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (Nat.factorial_ne_zero i.val)
  have hFac : ((n + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n + 1)
  have hPow : (n + 2) * (n + 2) = (n + 1) * (n + 2) + (n + 2) := by ring
  have hCellRatio : (P.aAt xi / P.a) * (P.bAt xi / P.b) = cellProduct P xi / (P.a * P.b) := by
    rw [cellProduct, div_mul_div_comm]
  rw [singleShiftScale, homogeneousScale, hCellRatio, Finset.prod_pow, hPow,
    pow_add (P.a * P.b) ((n + 1) * (n + 2)) (n + 2), neg_pow, div_pow]
  change (cellProduct P xi ^ (n + 2) * (P.a * P.b) ^ ((n + 1) * (n + 2)) /
      ((-1) ^ (n + 1) * sine P.regime xi ^ (n + 1))) *
        ((-1) ^ (n + 1) * D / (F (n + 1) * F (n + 2))) =
    ((P.a * P.b) ^ ((n + 1) * (n + 2)) * (P.a * P.b) ^ (n + 2) / F (n + 2) ^ 2) *
      (cellProduct P xi ^ (n + 2) / (P.a * P.b) ^ (n + 2) * ((n + 1).factorial : ℝ) /
        sine P.regime xi ^ (n + 1)) * D
  rw [hProd]
  field_simp [hF, hFac, P.a_pos.ne', P.b_pos.ne', (sine_positive_shift P hXi).ne']

/-- The single-shifted partition function after confluence and moving the
shifted row to the end of the moment matrix. -/
theorem bottomShift_partition_eq_gram_updateRow (P : Parameters) (n : ℕ) {xi : ℝ}
    (hXi : xi ∈ Ioo 0 P.gammaMinus) :
    BoundaryTransform.bottomShiftPartition P n xi (strip_of_positiveShift P hXi) =
      homogeneousScale P (n + 1) * singleShiftScale P n xi *
        ((gram (momentMeasure P) (n + 1)).updateRow (Fin.last n)
          (monomialLaplace (momentMeasure P) (n + 1) xi)).det := by
  cases n with
  | zero =>
    have hLap : monomialLaplace (momentMeasure P) 1 xi 0 = P.kernel xi := by
      simpa [monomialLaplace] using (iteratedDeriv_kernel_eq_moment P (strip_of_positiveShift P hXi) 0).symm
    rw [← partition_cons_zero_eq_bottomShiftPartition, partition_singleton, Matrix.det_fin_one]
    rw [show Fin.last 0 = (0 : Fin 1) by rfl, Matrix.updateRow_self, hLap]
    norm_num [homogeneousScale, singleShiftScale, Parameters.kernel, Fin.prod_univ_one]
    field_simp [P.a_pos.ne', P.b_pos.ne', (P.aAt_pos (strip_of_positiveShift P hXi)).ne',
      (P.bAt_pos (strip_of_positiveShift P hXi)).ne']
  | succ n =>
    rw [← partition_cons_zero_eq_bottomShiftPartition, ← singleShiftedRows_eq_cons,
      singleShift_partition_confluent P n hXi, det_singleConfluentKernel,
      det_singleDerivativeHankel_eq_gram_updateRow P n (strip_of_positiveShift P hXi)]
    exact single_prefactor_ratio P n hXi _

/-- Equation (2.34), with the physical boundary generating function and the
actual monic orthogonal polynomial. -/
theorem boundaryMoment_eq_orthogonalLaplace (P : Parameters) (n : ℕ) {xi : ℝ}
    (hXi : xi ∈ Ioo 0 P.gammaMinus) :
    BoundaryTransform.boundaryMoment P.weights n (P.tilt xi) =
      (n.factorial : ℝ) / monicOrthogonalNorm P n * (P.bAt xi / P.b) ^ (n + 2) /
        sine P.regime xi ^ n * orthogonalLaplace P n xi := by
  letI := orthogonalCoefficients_invertible P (n + 1)
  have hx := strip_of_positiveShift P hXi
  simpa only [basisLaplace_eq_orthogonalLaplace, Fin.val_last] using
    boundaryMoment_eq_orthogonal_laplace P xi hx (momentMeasure P) (orthogonalCoefficients P (n + 1))
      (fun j => monicOrthogonalNorm P j.val) (fun j => (monicOrthogonalNorm_pos P j.val).ne')
      (fun i j => integrable_power_product P i.val j.val)
      (orthogonalCoefficients_orthogonality P (n + 1))
      (orthogonalCoefficients_last_column P n)
      (fun i => integrable_pow_mul_exp_momentMeasure P hx i.val)
      (homogeneous_partition_eq_gram P n) (bottomShift_partition_eq_gram_updateRow P n hXi)

theorem boundaryMoment_at_tilt_eq_orthogonalLaplace (P : Parameters) (n : ℕ) {lam : ℝ}
    (hLam : 0 < lam) :
    let xi := P.inverse lam
    BoundaryTransform.boundaryMoment P.weights n lam =
      (n.factorial : ℝ) / monicOrthogonalNorm P n * (P.bAt xi / P.b) ^ (n + 2) /
        sine P.regime xi ^ n * orthogonalLaplace P n xi := by
  simpa only [P.tilt_inverse hLam.le] using boundaryMoment_eq_orthogonalLaplace P n (P.inverse_mem_open hLam)

theorem continuousAt_orthogonalLaplace (P : Parameters) (j : ℕ) {xi : ℝ}
    (hXi : xi ∈ Ioo (-P.gammaPlus) P.gammaMinus) : ContinuousAt (orthogonalLaplace P j) xi := by
  let T := orthogonalCoefficients P (j + 1)
  let F := fun z : ℝ => ∑ i : Fin (j + 1), T (Fin.last j) i * iteratedDeriv i.val P.kernel z
  have hCont : ContinuousAt F xi := by
    exact tendsto_finsetSum _ fun i _ =>
      continuousAt_const.mul ((analyticAt_iteratedDeriv_kernel P hXi i.val).continuousAt)
  apply hCont.congr
  filter_upwards [isOpen_Ioo.eventually_mem hXi] with z hz
  change F z = orthogonalLaplace P (Fin.last j).val z
  rw [← basisLaplace_eq_orthogonalLaplace P z (Fin.last j),
    congrFun (basisLaplace_eq_mulVec (momentMeasure P) T z
      (fun i => integrable_pow_mul_exp_momentMeasure P hz i.val)) (Fin.last j),
    ← kernelDerivatives_eq_monomialLaplace P (j + 1) hz]
  rfl

theorem continuousAt_orthogonalLaplaceSum (P : Parameters) (N : ℕ) {xi zeta : ℝ}
    (hXi : xi ∈ Ioo (-P.gammaPlus) P.gammaMinus) (hZeta : zeta ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    ContinuousAt (fun p : ℝ × ℝ => orthogonalLaplaceSum P N p.1 p.2) (xi, zeta) := by
  unfold orthogonalLaplaceSum
  refine tendsto_finsetSum _ fun j _ => ?_
  have h₁ : ContinuousAt (fun p : ℝ × ℝ => orthogonalLaplace P j.val p.1) (xi, zeta) :=
    ContinuousAt.comp' (f := Prod.fst) (continuousAt_orthogonalLaplace P j.val hXi)
      continuous_fst.continuousAt
  have h₂ : ContinuousAt (fun p : ℝ × ℝ => orthogonalLaplace P j.val p.2) (xi, zeta) :=
    ContinuousAt.comp' (f := Prod.snd) (continuousAt_orthogonalLaplace P j.val hZeta)
      continuous_snd.continuousAt
  exact (h₁.mul h₂).div_const _

/-- The cancellation in the second form of (2.33) gives the same continuous
value on the freezing line, independently of the approach inside the strip. -/
theorem tendsto_poleKernelProduct_at_freeze (P : Parameters) (N : ℕ) {xi zeta : ℝ}
    (hXi : xi ∈ Ioo 0 P.gammaMinus) (hZeta : zeta ∈ Ioo 0 P.gammaMinus)
    (hFreeze : xi + zeta = P.gammaMinus) :
    Tendsto (fun p : ℝ × ℝ => -poleFactor P (p.1 + p.2 - P.gammaMinus) *
      (P.kernel (p.1 + p.2) - orthogonalLaplaceSum P N p.1 p.2))
      (𝓝[{p : ℝ × ℝ | p.1 ∈ Ioo 0 P.gammaMinus ∧ p.2 ∈ Ioo 0 P.gammaMinus ∧
        p.1 + p.2 ≠ P.gammaMinus}] (xi, zeta)) (𝓝 1) := by
  let δ := fun p : ℝ × ℝ => p.1 + p.2 - P.gammaMinus
  have hD : Continuous δ := (continuous_fst.add continuous_snd).sub continuous_const
  have hS := continuousAt_orthogonalLaplaceSum P N
    (strip_of_positiveShift P hXi) (strip_of_positiveShift P hZeta)
  have hPole : Continuous (poleFactor P) := by
    unfold poleFactor
    exact ((continuous_spectralSine P.regime).mul
      ((continuous_spectralSine P.regime).comp (continuous_const.add continuous_id))).div_const _
  have hCont : ContinuousAt (fun p : ℝ × ℝ => 1 + poleFactor P (δ p) *
      orthogonalLaplaceSum P N p.1 p.2) (xi, zeta) :=
    continuousAt_const.add ((hPole.comp hD).continuousAt.mul hS)
  have hCenter : 1 + poleFactor P (δ (xi, zeta)) * orthogonalLaplaceSum P N xi zeta = 1 := by
    simp [δ, hFreeze, poleFactor]
  rw [← hCenter]
  apply (hCont.continuousWithinAt.tendsto).congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact poleFactor_eq_kernel_expression P p.1 p.2 _
    (corner_cellProduct_ne_of_off_freeze P hp.1 hp.2.1 hp.2.2)

end

end SixVertexJams.Inhomogeneous

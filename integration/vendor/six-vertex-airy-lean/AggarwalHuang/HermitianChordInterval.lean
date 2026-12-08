import AggarwalHuang.HermitianChordSpectrum

/-!
# Exact interval confinement of the Hermitian chord spectrum

Every unit-vector Rayleigh value lies between the spectral endpoints.
The Rayleigh value of a matrix chord is a convex combination, so the
same interval confines the entire chord spectrum.
-/

namespace AggarwalHuang

open Matrix Set SixVertexJams.Dyson
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate

noncomputable section

set_option maxHeartbeats 1000000

private def chordIntervalEigenvalueIndex (n : ℕ) : Fin n ≃ Fin n :=
  (finCongr (Fintype.card_fin n).symm).trans
    (Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))))

private theorem finiteIncreasingEigenvalues_eq_chordIntervalIndex {n : ℕ}
    (A : HermitianMatrix (Fin n)) (i : Fin n) :
    finiteIncreasingEigenvalues A i=A.property.eigenvalues (chordIntervalEigenvalueIndex n i) := by
  simp only [finiteIncreasingEigenvalues,increasingEigenvalues,sortedEigenvalues,
    chordIntervalEigenvalueIndex,Matrix.IsHermitian.eigenvalues,Equiv.trans_apply,
    Equiv.symm_apply_apply]
  rfl

theorem hermitianRayleighValue_sum_eigenvalues {n : ℕ} (A : HermitianMatrix (Fin n))
    (v : EuclideanSpace ℂ (Fin n)) :
    hermitianRayleighValue A v=
      ∑ i, A.property.eigenvalues i*‖⟪A.property.eigenvectorBasis i,v⟫_ℂ‖^2 := by
  let b := A.property.eigenvectorBasis
  let T := Matrix.toEuclideanLin A.val
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr A.property
  rw [hermitianRayleighValue_eq_inner]
  change (⟪v,T v⟫_ℂ).re = _
  rw [←b.sum_inner_mul_inner,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hEigen : T (b i)=(A.property.eigenvalues i:ℂ) • b i := by
    apply WithLp.ofLp_injective 2
    exact A.property.mulVec_eigenvectorBasis i
  rw [←hT (b i) v,hEigen,inner_smul_left,Complex.conj_ofReal]
  rw [show ⟪v,b i⟫_ℂ*((A.property.eigenvalues i:ℂ)*⟪b i,v⟫_ℂ)=
      (A.property.eigenvalues i:ℂ)*(⟪v,b i⟫_ℂ*⟪b i,v⟫_ℂ) by ring,
    Complex.re_ofReal_mul]
  congr 1
  change RCLike.re (⟪v,b i⟫_ℂ*⟪b i,v⟫_ℂ)=‖⟪b i,v⟫_ℂ‖^2
  rw [inner_mul_symm_re_eq_norm,norm_mul,←inner_conj_symm v (b i),
    starRingEnd_apply,norm_star,pow_two]

theorem hermitianRayleighValue_mem_Icc_of_increasingEigenvalues {n : ℕ}
    (A : HermitianMatrix (Fin n)) {a b : ℝ}
    (hA : ∀ i, finiteIncreasingEigenvalues A i∈Icc a b)
    (v : EuclideanSpace ℂ (Fin n)) (hv : ‖v‖=1) :
    hermitianRayleighValue A v∈Icc a b := by
  have hRaw (i : Fin n) : A.property.eigenvalues i∈Icc a b := by
    have h := hA ((chordIntervalEigenvalueIndex n).symm i)
    simpa only [finiteIncreasingEigenvalues_eq_chordIntervalIndex,Equiv.apply_symm_apply] using h
  have hSum := A.property.eigenvectorBasis.sum_sq_norm_inner_right v
  rw [hv,one_pow] at hSum
  rw [hermitianRayleighValue_sum_eigenvalues]
  constructor
  · rw [←mul_one a,←hSum,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hRaw i).1 (sq_nonneg _)
  · rw [←mul_one b,←hSum,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hRaw i).2 (sq_nonneg _)

theorem hermitianRayleighValue_coordinate_combination {n : ℕ}
    (X Y : HermitianCoordinates n) (α β : ℝ) (v : EuclideanSpace ℂ (Fin n)) :
    hermitianRayleighValue (hermitianOfCoordinates (α • X+β • Y)) v=
      α*hermitianRayleighValue (hermitianOfCoordinates X) v+
        β*hermitianRayleighValue (hermitianOfCoordinates Y) v := by
  unfold hermitianRayleighValue
  rw [hermitianOfCoordinates_add,hermitianOfCoordinates_smul,hermitianOfCoordinates_smul]
  simp only [Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,
    Complex.add_re,Complex.smul_re,smul_eq_mul]

theorem hermitianChordSpectrum_mem_Icc {n : ℕ} {s t a b : ℝ} (hs : 0 < s) (ht : 0 < t)
    (X z : HermitianCoordinates n)
    (hX : ∀ i, hermitianCoordinateSpectrum X i∈Icc a b)
    (hZ : ∀ i, hermitianCoordinateSpectrum (X+z) i∈Icc a b) (i : Fin n) :
    (hermitianChordSpectrum s t X z).val i∈Icc a b := by
  let α := s/(s+t)
  have hα : 0 ≤ α := div_nonneg hs.le (add_pos hs ht).le
  have hα₁ : α ≤ 1 := (div_le_one (add_pos hs ht)).mpr (le_add_of_nonneg_right ht.le)
  let C := hermitianOfCoordinates (X+α • z)
  let j := chordIntervalEigenvalueIndex n i
  let v := C.property.eigenvectorBasis j
  have hv : ‖v‖=1 := C.property.eigenvectorBasis.orthonormal.norm_eq_one j
  have hAX := hermitianRayleighValue_mem_Icc_of_increasingEigenvalues (hermitianOfCoordinates X) hX v hv
  have hAZ := hermitianRayleighValue_mem_Icc_of_increasingEigenvalues (hermitianOfCoordinates (X+z)) hZ v hv
  have hCoords : X+α • z=(1-α) • X+α • (X+z) := by
    rw [smul_add,←add_assoc,←add_smul,sub_add_cancel,one_smul]
  have hRay : hermitianRayleighValue C v=
      (1-α)*hermitianRayleighValue (hermitianOfCoordinates X) v+
        α*hermitianRayleighValue (hermitianOfCoordinates (X+z)) v := by
    change hermitianRayleighValue (hermitianOfCoordinates (X+α • z)) v=_
    rw [hCoords,hermitianRayleighValue_coordinate_combination]
  have hBounds : hermitianRayleighValue C v∈Icc a b := by
    rw [hRay]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left hAX.1 (sub_nonneg.mpr hα₁),
        mul_le_mul_of_nonneg_left hAZ.1 hα]
    · nlinarith only [mul_le_mul_of_nonneg_left hAX.2 (sub_nonneg.mpr hα₁),
        mul_le_mul_of_nonneg_left hAZ.2 hα]
  rw [hermitianRayleighValue_eigenvector] at hBounds
  change finiteIncreasingEigenvalues C i∈Icc a b
  rw [finiteIncreasingEigenvalues_eq_chordIntervalIndex]
  exact hBounds

theorem hermitianChordSpectrum_mem_Icc_of_terminal_dist_lt {n : ℕ} {s t a b r : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hr : 0 ≤ r) (X z : HermitianCoordinates n) (y : Fin n → ℝ)
    (hX : ∀ i, hermitianCoordinateSpectrum X i∈Icc a b) (hY : ∀ i,y i∈Icc a b)
    (hDist : dist (hermitianCoordinateSpectrum (X+z)) y < r) (i : Fin n) :
    (hermitianChordSpectrum s t X z).val i∈Icc (a-r) (b+r) := by
  have hZ (j : Fin n) : hermitianCoordinateSpectrum (X+z) j∈Icc (a-r) (b+r) := by
    have hCoord : |hermitianCoordinateSpectrum (X+z) j-y j| ≤
        dist (hermitianCoordinateSpectrum (X+z)) y := by
      simpa only [dist_eq_norm,Real.norm_eq_abs,Pi.sub_apply] using
        norm_le_pi_norm (hermitianCoordinateSpectrum (X+z)-y) j
    have hAbs := abs_lt.mp (hCoord.trans_lt hDist)
    exact ⟨by linarith only [(hY j).1,hAbs.1],by linarith only [(hY j).2,hAbs.2]⟩
  exact hermitianChordSpectrum_mem_Icc hs ht X z
    (fun j => ⟨by linarith only [(hX j).1,hr],by linarith only [(hX j).2,hr]⟩) hZ i

end
end AggarwalHuang

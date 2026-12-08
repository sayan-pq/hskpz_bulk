import AggarwalHuang.GaussianUnitDirectionRefresh
import AggarwalHuang.GaussianEndpointRegression

/-! # Independent scalar trace noise in the Hermitian Gaussian law -/

namespace AggarwalHuang

open MeasureTheory ProbabilityTheory
open SixVertexJams.Dyson

noncomputable section

def hermitianUnitTraceDirection (n : ℕ) : HermitianCoordinate n → ℝ :=
  diagonalHermitianCoordinates (fun _ => (Real.sqrt (n:ℝ))⁻¹)

def hermitianTraceFreeCoordinates {n : ℕ} (z : HermitianCoordinate n → ℝ) :
    HermitianCoordinate n → ℝ :=
  z - diagonalHermitianCoordinates (fun _ => (∑ i : Fin n,z (.inl i))/(n:ℝ))

def hermitianTraceRefresh {n : ℕ} (p : (HermitianCoordinate n → ℝ) × ℝ) :
    HermitianCoordinate n → ℝ :=
  hermitianTraceFreeCoordinates p.1 +
    diagonalHermitianCoordinates (fun _ => p.2/Real.sqrt (n:ℝ))

theorem continuous_hermitianTraceFreeCoordinates {n : ℕ} :
    Continuous (@hermitianTraceFreeCoordinates n) := by
  apply continuous_pi
  intro k
  cases k with
  | inl i =>
    change Continuous (fun z : HermitianCoordinate n → ℝ => z (.inl i)-(∑ j : Fin n,z (.inl j))/(n:ℝ))
    fun_prop
  | inr i =>
    change Continuous (fun z : HermitianCoordinate n → ℝ => z (.inr i)-0)
    fun_prop

theorem continuous_hermitianTraceRefresh {n : ℕ} :
    Continuous (@hermitianTraceRefresh n) := by
  apply continuous_pi
  intro k
  cases k with
  | inl i =>
    change Continuous (fun p : (HermitianCoordinate n → ℝ) × ℝ => hermitianTraceFreeCoordinates p.1 (.inl i)+p.2/Real.sqrt (n:ℝ))
    exact (((continuous_apply (.inl i)).comp
      (continuous_hermitianTraceFreeCoordinates.comp continuous_fst)).add
      (continuous_snd.div_const _))
  | inr i =>
    change Continuous (fun p : (HermitianCoordinate n → ℝ) × ℝ => hermitianTraceFreeCoordinates p.1 (.inr i)+0)
    exact (((continuous_apply (.inr i)).comp
      (continuous_hermitianTraceFreeCoordinates.comp (continuous_fst : Continuous (Prod.fst : (HermitianCoordinate n → ℝ) × ℝ → (HermitianCoordinate n → ℝ))))).add continuous_const)

theorem sum_sq_hermitianUnitTraceDirection {n : ℕ} (hn : 0 < n) :
    (∑ i,hermitianUnitTraceDirection n i ^ 2) = 1 := by
  have hN : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hS : Real.sqrt (n:ℝ)^2 = (n:ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  simp only [Fintype.sum_sum_type,hermitianUnitTraceDirection,diagonalHermitianCoordinates,
    Sum.elim_inl,Sum.elim_inr,zero_pow (by norm_num : 2≠0),Finset.sum_const_zero,add_zero,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,inv_pow,hS]
  exact mul_inv_cancel₀ hN

theorem hermitianTraceRefresh_eq_unitDirection {n : ℕ} :
    @hermitianTraceRefresh n = gaussianUnitDirectionRefresh (hermitianUnitTraceDirection n) := by
  have hS2 := Real.sq_sqrt (Nat.cast_nonneg n)
  funext p k
  have hSum : (∑ j,hermitianUnitTraceDirection n j*p.1 j) =
      (Real.sqrt (n:ℝ))⁻¹*(∑ j : Fin n,p.1 (.inl j)) := by
    simp only [Fintype.sum_sum_type,hermitianUnitTraceDirection,diagonalHermitianCoordinates,
      Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,add_zero,Finset.mul_sum]
  change hermitianTraceRefresh p k = p.1 k-(∑ j,hermitianUnitTraceDirection n j*p.1 j)*
    hermitianUnitTraceDirection n k+p.2*hermitianUnitTraceDirection n k
  rw [hSum]
  simp only [hermitianTraceRefresh,
    hermitianTraceFreeCoordinates,Pi.add_apply,Pi.sub_apply,hermitianUnitTraceDirection,
    diagonalHermitianCoordinates]
  cases k with
  | inl i =>
    simp only [Sum.elim_inl]
    have hInv : (Real.sqrt (n:ℝ))⁻¹*(Real.sqrt (n:ℝ))⁻¹ = (n:ℝ)⁻¹ := by
      rw [← mul_inv,← pow_two,hS2]
    simp only [div_eq_mul_inv]
    have hP : (Real.sqrt (n:ℝ))⁻¹*(∑ j : Fin n,p.1 (.inl j))*(Real.sqrt (n:ℝ))⁻¹ =
        (∑ j : Fin n,p.1 (.inl j))*(n:ℝ)⁻¹ := by
      calc
        _ = (∑ j : Fin n,p.1 (.inl j))*((Real.sqrt (n:ℝ))⁻¹*(Real.sqrt (n:ℝ))⁻¹) := by ring
        _ = _ := by rw [hInv]
    rw [hP]
  | inr i => simp

theorem gaussianCoordinateMeasure_prod_map_traceRefresh {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ((gaussianCoordinateMeasure (HermitianCoordinate n) t).prod (gaussianReal 0 t.toNNReal)).map
      hermitianTraceRefresh = gaussianCoordinateMeasure (HermitianCoordinate n) t := by
  rw [hermitianTraceRefresh_eq_unitDirection]
  exact gaussianPi_prod_map_unitDirectionRefresh _ (sum_sq_hermitianUnitTraceDirection hn) _

end
end AggarwalHuang

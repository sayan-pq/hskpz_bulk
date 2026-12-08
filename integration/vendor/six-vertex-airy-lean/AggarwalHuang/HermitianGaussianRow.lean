import AggarwalHuang.GaussianSquareTail
import SixVertexJams.HermitianGaussianCoordinates

/-!
# Separating a Hermitian Gaussian matrix into its first row and lower minor
-/

namespace AggarwalHuang

open MeasureTheory ProbabilityTheory Matrix SixVertexJams.Dyson
open scoped NNReal ENNReal ComplexConjugate

noncomputable section

/-- One real coordinate on the diagonal and two on each off-diagonal entry. -/
abbrev HermitianFirstRowCoordinate (n : ℕ) := Unit ⊕ (Fin n × Bool)

private def firstHermitianCoordinateMap (n : ℕ) :
    HermitianFirstRowCoordinate n ⊕ HermitianCoordinate n → HermitianCoordinate (n + 1)
  | .inl (.inl _) => .inl 0
  | .inl (.inr (i, b)) => .inr (⟨(0, i.succ), Fin.succ_pos i⟩, b)
  | .inr (.inl i) => .inl i.succ
  | .inr (.inr (⟨(i, j), h⟩, b)) => .inr (⟨(i.succ, j.succ), Fin.succ_lt_succ_iff.2 h⟩, b)

private theorem firstHermitianCoordinateMap_bijective (n : ℕ) :
    Function.Bijective (firstHermitianCoordinateMap n) := by
  constructor
  · rintro ((_ | ⟨i,b⟩) | (i | ⟨⟨⟨i,j⟩,h⟩,b⟩)) ((_ | ⟨i',b'⟩) | (i' | ⟨⟨⟨i',j'⟩,h'⟩,b'⟩)) e <;>
      simp_all [firstHermitianCoordinateMap, Fin.succ_ne_zero, eq_comm (a := (0 : Fin (n + 1)))]
  · rintro (i | ⟨⟨⟨i,j⟩,h⟩,b⟩)
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · exact ⟨.inl (.inl ()), rfl⟩
      · exact ⟨.inr (.inl i), rfl⟩
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
      · exact (Fin.not_lt_zero _ h).elim
      · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
        · exact ⟨.inl (.inr (j,b)), rfl⟩
        · exact ⟨.inr (.inr (⟨(i,j), Fin.succ_lt_succ_iff.1 h⟩, b)), rfl⟩

/-- Coordinate bijection identifying the first row and lower principal minor. -/
def firstHermitianCoordinateEquiv (n : ℕ) :
    HermitianFirstRowCoordinate n ⊕ HermitianCoordinate n ≃ HermitianCoordinate (n + 1) :=
  Equiv.ofBijective (firstHermitianCoordinateMap n) (firstHermitianCoordinateMap_bijective n)

@[simp] theorem firstHermitianCoordinateEquiv_diagonal_zero (n : ℕ) :
    firstHermitianCoordinateEquiv n (.inl (.inl ())) = .inl 0 := rfl

@[simp] theorem firstHermitianCoordinateEquiv_first_row {n : ℕ} (i : Fin n) (b : Bool) :
    firstHermitianCoordinateEquiv n (.inl (.inr (i,b))) =
      .inr (⟨(0, i.succ), Fin.succ_pos i⟩, b) := rfl

@[simp] theorem firstHermitianCoordinateEquiv_diagonal_succ {n : ℕ} (i : Fin n) :
    firstHermitianCoordinateEquiv n (.inr (.inl i)) = .inl i.succ := rfl

@[simp] theorem firstHermitianCoordinateEquiv_minor {n : ℕ}
    (i j : Fin n) (h : i < j) (b : Bool) :
    firstHermitianCoordinateEquiv n (.inr (.inr (⟨(i,j),h⟩,b))) =
      .inr (⟨(i.succ,j.succ),Fin.succ_lt_succ_iff.2 h⟩,b) := rfl

/-- The product of independent unit-variance real Gaussian coordinates. -/
def standardGaussianCoordinates (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (standardGaussianCoordinates ι) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : ι => gaussianReal 0 1))

/-- Combining row and minor real coordinates into one full coordinate vector. -/
def joinHermitianCoordinates {n : ℕ}
    (p : (HermitianFirstRowCoordinate n → ℝ) × (HermitianCoordinate n → ℝ)) :
    HermitianCoordinate (n + 1) → ℝ :=
  Sum.elim p.1 p.2 ∘ (firstHermitianCoordinateEquiv n).symm

theorem continuous_joinHermitianCoordinates {n : ℕ} :
    Continuous (joinHermitianCoordinates (n := n)) := by
  apply continuous_pi
  intro i
  cases h : (firstHermitianCoordinateEquiv n).symm i <;>
    simp only [joinHermitianCoordinates, Function.comp_apply, h, Sum.elim_inl, Sum.elim_inr]
  · exact (continuous_apply _).comp continuous_fst
  · exact (continuous_apply _).comp continuous_snd

/-- The first row and lower minor are independent Gaussian coordinate vectors. -/
theorem map_joinHermitianCoordinates {n : ℕ} :
    ((standardGaussianCoordinates (HermitianFirstRowCoordinate n)).prod
      (standardGaussianCoordinates (HermitianCoordinate n))).map joinHermitianCoordinates =
    standardGaussianCoordinates (HermitianCoordinate (n + 1)) := by
  let G := (gaussianReal 0 1 : Measure ℝ)
  have hSum := MeasureTheory.measurePreserving_sumPiEquivProdPi_symm
    (X := fun _ : HermitianFirstRowCoordinate n ⊕ HermitianCoordinate n => ℝ) (fun _ => G)
  have hPerm := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : HermitianCoordinate (n + 1) => G)
    (firstHermitianCoordinateEquiv n)
  have he : joinHermitianCoordinates (n := n) =
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (firstHermitianCoordinateEquiv n)) ∘
        (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)).symm := by
    funext p i
    obtain ⟨k, rfl⟩ := (firstHermitianCoordinateEquiv n).surjective i
    rw [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
    simp only [joinHermitianCoordinates, Function.comp_apply, Equiv.symm_apply_apply,
      MeasurableEquiv.coe_sumPiEquivProdPi_symm]
    cases k <;> rfl
  rw [he]
  exact (hPerm.comp hSum).map_eq

/-- The part of the first column below the diagonal. -/
def lowerFirstHermitianColumn {n : ℕ} (r : HermitianFirstRowCoordinate n → ℝ) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i => conj (((r (.inr (i,false)) : ℂ) +
    Complex.I * (r (.inr (i,true)) : ℂ)) / (Real.sqrt 2 : ℝ))

theorem lowerFirstHermitianColumn_apply {n : ℕ} (r : HermitianFirstRowCoordinate n → ℝ) (i : Fin n) :
    lowerFirstHermitianColumn r i = conj (((r (.inr (i,false)) : ℂ) +
      Complex.I * (r (.inr (i,true)) : ℂ)) / (Real.sqrt 2 : ℝ)) := rfl

theorem joinHermitianCoordinates_first_diagonal {n : ℕ}
    (r : HermitianFirstRowCoordinate n → ℝ) (z : HermitianCoordinate n → ℝ) :
    (hermitianOfCoordinates (joinHermitianCoordinates (r,z))).val 0 0 = r (.inl ()) := by
  simp only [hermitianOfCoordinates, lt_irrefl, dite_false]
  have h := (firstHermitianCoordinateEquiv n).symm_apply_apply (.inl (.inl ()))
  rw [firstHermitianCoordinateEquiv_diagonal_zero] at h
  simp [joinHermitianCoordinates, h]

theorem joinHermitianCoordinates_first_column {n : ℕ}
    (r : HermitianFirstRowCoordinate n → ℝ) (z : HermitianCoordinate n → ℝ) (i : Fin n) :
    (hermitianOfCoordinates (joinHermitianCoordinates (r,z))).val i.succ 0 =
      lowerFirstHermitianColumn r i := by
  have h (b : Bool) := (firstHermitianCoordinateEquiv n).symm_apply_apply (.inl (.inr (i,b)))
  simp only [firstHermitianCoordinateEquiv_first_row] at h
  simp [hermitianOfCoordinates, joinHermitianCoordinates, Fin.succ_pos i,
    not_lt.mpr (Fin.zero_le _), upperHemCoords, h, lowerFirstHermitianColumn_apply]

theorem joinHermitianCoordinates_minor {n : ℕ}
    (r : HermitianFirstRowCoordinate n → ℝ) (z : HermitianCoordinate n → ℝ) (i j : Fin n) :
    (hermitianOfCoordinates (joinHermitianCoordinates (r,z))).val i.succ j.succ =
      (hermitianOfCoordinates z).val i j := by
  have h₁ (i : Fin n) := (firstHermitianCoordinateEquiv n).symm_apply_apply (.inr (.inl i))
  have h₂ (i j : Fin n) (h : i < j) (b : Bool) :=
    (firstHermitianCoordinateEquiv n).symm_apply_apply (.inr (.inr (⟨(i,j),h⟩,b)))
  simp only [firstHermitianCoordinateEquiv_diagonal_succ] at h₁
  simp only [firstHermitianCoordinateEquiv_minor] at h₂
  rcases lt_trichotomy i j with h | rfl | h
  · simp [hermitianOfCoordinates, upperHemCoords, h, Fin.succ_lt_succ_iff,
      joinHermitianCoordinates, h₂]
  · simp [hermitianOfCoordinates, joinHermitianCoordinates, h₁]
  · simp [hermitianOfCoordinates, upperHemCoords, h, Fin.succ_lt_succ_iff,
      not_lt.mpr h.le, joinHermitianCoordinates, h₂]

theorem continuous_lowerFirstHermitianColumn {n : ℕ} :
    Continuous (lowerFirstHermitianColumn (n := n)) := by
  unfold lowerFirstHermitianColumn
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fun_prop

theorem lowerFirstHermitianColumn_norm_sq {n : ℕ}
    (r : HermitianFirstRowCoordinate n → ℝ) :
    ‖lowerFirstHermitianColumn r‖ ^ 2 =
      (∑ k : Fin n × Bool, (r (.inr k)) ^ 2) / 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [lowerFirstHermitianColumn_apply, Complex.norm_conj, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_mul_re, Complex.I_mul_im, neg_zero,
    add_zero, zero_add]
  have hBool : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [hBool, Finset.sum_insert (by decide), Finset.sum_singleton]
  ring_nf
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- The lower tail of the squared norm of the off-diagonal first column. -/
theorem lowerFirstHermitianColumn_sq_lower_tail (n : ℕ) :
    standardGaussianCoordinates (HermitianFirstRowCoordinate n)
      {r | ‖lowerFirstHermitianColumn r‖ ^ 2 ≤ (23 / 25 : ℝ) * n} ≤
      ENNReal.ofReal (Real.exp (-(2 * n : ℝ) / 1000)) := by
  let μ := standardGaussianCoordinates (HermitianFirstRowCoordinate n)
  have hI : iIndepFun (fun (i : HermitianFirstRowCoordinate n) (z : HermitianFirstRowCoordinate n → ℝ) =>
      z i) μ := iIndepFun_pi (X := fun _ => (id : ℝ → ℝ)) (fun _ => aemeasurable_id)
  have hI' := hI.precomp (g := (Sum.inr : Fin n × Bool → HermitianFirstRowCoordinate n))
    Sum.inr_injective
  have h := gaussian_sum_sq_lower_tail
    (fun k => measurable_pi_apply (Sum.inr k : HermitianFirstRowCoordinate n))
    hI'
    (fun k => (measurePreserving_eval (fun _ : HermitianFirstRowCoordinate n => gaussianReal 0 1)
      (Sum.inr k)).map_eq)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat] at h
  rw [mul_comm (n : ℝ) 2] at h
  apply le_trans (measure_mono ?_) h
  intro r hr
  change ‖lowerFirstHermitianColumn r‖ ^ 2 ≤ (23 / 25 : ℝ) * n at hr
  rw [lowerFirstHermitianColumn_norm_sq] at hr
  change (∑ k : Fin n × Bool, r (Sum.inr k) ^ 2) ≤ (23 / 25 : ℝ) * (2 * n)
  linarith

/-- A measure bound for the first diagonal entry. -/
theorem gaussian_firstHermitianDiagonal_lower_tail (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    standardGaussianCoordinates (HermitianFirstRowCoordinate n)
      {r | r (.inl ()) ≤ -R} ≤ ENNReal.ofReal (Real.exp (-(R ^ 2) / 2)) := by
  let μ := standardGaussianCoordinates (HermitianFirstRowCoordinate n)
  have hm := (measurePreserving_eval (fun _ : HermitianFirstRowCoordinate n => gaussianReal 0 1)
    (Sum.inl ())).map_eq
  have hSet : MeasurableSet {x : ℝ | x ≤ -R} :=
    measurableSet_le measurable_id measurable_const
  let f : (HermitianFirstRowCoordinate n → ℝ) → ℝ := fun r => r (Sum.inl ())
  have hf : Measurable f := measurable_pi_apply _
  change μ (f ⁻¹' {x : ℝ | x ≤ -R}) ≤ _
  rw [← Measure.map_apply hf hSet, show μ.map f = gaussianReal 0 1 from hm]
  have h := measure_le_le_exp_mul_mgf (-R) (neg_nonpos.mpr hR)
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-R))
  rw [mgf_fun_id_gaussianReal, ← Real.exp_add] at h
  simp only [zero_mul, NNReal.coe_one, one_mul, zero_add] at h
  have he : - -R * -R + (-R) ^ 2 / 2 = -(R ^ 2) / 2 := by ring
  rw [he] at h
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    using ENNReal.ofReal_le_ofReal h

end
end AggarwalHuang

module

public import HalfSpaceKPZ.Polymer.FredholmFiniteRank
public import HalfSpaceKPZ.Polymer.FredholmGramSeries

/-! # Fredholm series on finite weighted configurations -/

noncomputable section

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Integrating against finite nonnegative atomic weights is the
corresponding weighted sum. -/
theorem integral_finite_atomic {J : Type*} [Fintype J]
    [MeasurableSpace J] [MeasurableSingletonClass J] (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (f : J → ℝ) :
    (∫ x, f x ∂(∑ j : J, ENNReal.ofReal (w j) • Measure.dirac j)) =
      ∑ j, w j * f j := by
  rw [integral_finsetSum_measure (fun _ _ ↦ (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure, ENNReal.toReal_ofReal (hw _)]

/-- The Fredholm series of a finite weighted set equals the determinant
with each column weighted by the mass of the corresponding atom. -/
theorem gramFredholmDet_finite_atomic {J : Type*} [Fintype J] [DecidableEq J]
    [MeasurableSpace J] [MeasurableSingletonClass J] (w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (K : J → J → ℝ) :
    gramFredholmDet (∑ j : J, ENNReal.ofReal (w j) • Measure.dirac j) K =
      (1 - Matrix.of K * Matrix.diagonal w).det := by
  let μ : Measure J := ∑ j : J, ENNReal.ofReal (w j) • Measure.dirac j
  let _ : IsFiniteMeasure μ := ⟨by
    simp [μ, ENNReal.sum_lt_top]⟩
  let f (i x : J) : ℝ := if i = x then 1 else 0
  let g (i y : J) : ℝ := -K i y
  have hK (x y : J) : finiteRankKernel f g x y = -K x y := by
    simp [finiteRankKernel, f, g, ite_mul]
  have hI (i j : J) : Integrable (fun z ↦ f i z * g j z) μ :=
    integrable_finsetSum_measure.mpr fun a _ ↦
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hM : finiteRankMatrix μ f g = -(Matrix.of K * Matrix.diagonal w) := by
    ext i j
    change (∫ z, g i z * f j z ∂μ) = _
    rw [show μ = ∑ a : J, ENNReal.ofReal (w a) • Measure.dirac a from rfl, integral_finite_atomic w hw]
    simp [f, g, mul_ite, Matrix.mul_diagonal, mul_comm]
  have hTerm (n : ℕ) : fredholmPlusTerm μ (finiteRankKernel f g) n =
      fredholmTerm μ K n := by
    unfold fredholmPlusTerm fredholmTerm
    have hA (x : Fin n → J) : (Matrix.of fun i j ↦ finiteRankKernel f g (x i) (x j)) =
        -(Matrix.of fun i j ↦ K (x i) (x j)) := by ext i j; exact hK _ _
    simp_rw [hA, Matrix.det_neg, Fintype.card_fin, integral_const_mul]
    ring
  change gramFredholmDet μ K = _
  calc
    _ = fredholmPlusDet μ (finiteRankKernel f g) := by
      unfold gramFredholmDet fredholmPlusDet
      simp_rw [hTerm]
    _ = _ := by
      rw [fredholmPlusDet_finiteRankKernel μ f g hI, hM, sub_eq_add_neg]

end HalfSpaceKPZ.Polymer

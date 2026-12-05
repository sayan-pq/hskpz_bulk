module

public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Laplace uniqueness for nonnegative partition functions -/

public section

open MeasureTheory Real Set
open scoped NNReal BoundedContinuousFunction

namespace HalfSpaceKPZ.Polymer

private noncomputable def expNegBounded : ℝ≥0 →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ≥0 ↦ exp (-(x : ℝ)))
    (continuous_exp.comp continuous_subtypeVal.neg) 1 fun x ↦ by
      rw [Real.norm_of_nonneg (exp_nonneg _)]
      exact exp_le_one_iff.mpr (neg_nonpos.mpr x.property)

private theorem ext_nnreal_of_integral_exp_neg_natMul {μ ν : Measure ℝ≥0}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, (∫ x, exp (-(n : ℝ) * (x : ℝ)) ∂μ) =
      ∫ x, exp (-(n : ℝ) * (x : ℝ)) ∂ν) : μ = ν := by
  let g := expNegBounded
  let A₀ := (Polynomial.aeval (R := ℝ) g).range
  let A : StarSubalgebra ℝ (ℝ≥0 →ᵇ ℝ) :=
    { toSubalgebra := A₀
      star_mem' := fun {f} hf ↦ by
        have he : star f = f := by
          ext x
          simp only [BoundedContinuousFunction.star_apply, star_trivial]
        rw [he]
        exact hf }
  have hg : g ∈ A := ⟨Polynomial.X, Polynomial.aeval_X g⟩
  have hsep : (A.map (BoundedContinuousFunction.toContinuousMapStarₐ ℝ)).SeparatesPoints := by
    intro x y hxy
    let G := BoundedContinuousFunction.toContinuousMapStarₐ ℝ g
    refine ⟨(G : ℝ≥0 → ℝ), ⟨G, ?_, rfl⟩, ?_⟩
    · exact ⟨g,hg,rfl⟩
    · change exp (-(x : ℝ)) ≠ exp (-(y : ℝ))
      intro hxy'
      apply hxy
      exact NNReal.eq (neg_injective (exp_injective hxy'))
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish hsep ?_
  intro f hf
  obtain ⟨p,hp⟩ : ∃ p : Polynomial ℝ, Polynomial.aeval g p = f := hf
  have hsum (x : ℝ≥0) :
      (Polynomial.aeval g p : ℝ≥0 →ᵇ ℝ) x =
        ∑ n ∈ p.support, p.coeff n * exp (-(n : ℝ) * (x : ℝ)) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum, sum_apply]
    apply Finset.sum_congr rfl
    intro n hn
    change p.coeff n * exp (-(x : ℝ)) ^ n = _
    rw [← exp_natCast_mul, mul_neg, neg_mul]
  have hi (ρ : Measure ℝ≥0) [IsFiniteMeasure ρ] (n : ℕ) :
      Integrable (fun x : ℝ≥0 ↦ p.coeff n * exp (-(n : ℝ) * (x : ℝ))) ρ := by
    convert ((g ^ n).integrable ρ).const_mul (p.coeff n) using 1
    funext x
    change p.coeff n * exp (-(n : ℝ) * (x : ℝ)) = p.coeff n * exp (-(x : ℝ)) ^ n
    rw [← exp_natCast_mul, mul_neg, neg_mul]
  simp_rw [← hp, hsum]
  rw [integral_finsetSum _ (fun n _ ↦ hi μ n), integral_finsetSum _ (fun n _ ↦ hi ν n)]
  apply Finset.sum_congr rfl
  intro n hn
  rw [integral_const_mul, integral_const_mul, h n]

/-- Two nonnegative random variables with the same integer-argument Laplace
transforms have the same law. -/
theorem map_eq_of_integral_exp_neg_natMul {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {X : Ω → ℝ} {Y : Ξ → ℝ} (mX : AEMeasurable X μ) (mY : AEMeasurable Y ν)
    (hX : ∀ᵐ x ∂μ, 0 ≤ X x) (hY : ∀ᵐ y ∂ν, 0 ≤ Y y)
    (h : ∀ n : ℕ, (∫ x, exp (-(n : ℝ) * X x) ∂μ) =
      ∫ y, exp (-(n : ℝ) * Y y) ∂ν) : μ.map X = ν.map Y := by
  let Xpos (x : Ω) := (X x).toNNReal
  let Ypos (y : Ξ) := (Y y).toNNReal
  have mXpos : AEMeasurable Xpos μ := measurable_real_toNNReal.comp_aemeasurable mX
  have mYpos : AEMeasurable Ypos ν := measurable_real_toNNReal.comp_aemeasurable mY
  have hmaps : μ.map Xpos = ν.map Ypos := by
    have := μ.isFiniteMeasure_map Xpos
    have := ν.isFiniteMeasure_map Ypos
    apply ext_nnreal_of_integral_exp_neg_natMul
    intro n
    have m : Measurable (fun x : ℝ≥0 ↦ exp (-(n : ℝ) * (x : ℝ))) :=
      (measurable_subtypeVal.const_mul _).exp
    rw [integral_map mXpos m.aestronglyMeasurable, integral_map mYpos m.aestronglyMeasurable]
    have h₁ : (fun x ↦ exp (-(n : ℝ) * (Xpos x : ℝ))) =ᵐ[μ] fun x ↦ exp (-(n : ℝ) * X x) :=
      hX.mono fun x hx ↦ by
        change exp (-(n : ℝ) * (Xpos x : ℝ)) = _
        rw [show (Xpos x : ℝ) = X x from Real.coe_toNNReal _ hx]
    have h₂ : (fun y ↦ exp (-(n : ℝ) * (Ypos y : ℝ))) =ᵐ[ν] fun y ↦ exp (-(n : ℝ) * Y y) :=
      hY.mono fun y hy ↦ by
        change exp (-(n : ℝ) * (Ypos y : ℝ)) = _
        rw [show (Ypos y : ℝ) = Y y from Real.coe_toNNReal _ hy]
    rw [integral_congr_ae h₁, integral_congr_ae h₂, h n]
  let f : ℝ≥0 → ℝ := Subtype.val
  have mf : Measurable f := measurable_subtypeVal
  have hx : X =ᵐ[μ] f ∘ Xpos :=
    hX.mono fun x hx ↦ (Real.coe_toNNReal _ hx).symm
  have hy : Y =ᵐ[ν] f ∘ Ypos :=
    hY.mono fun y hy ↦ (Real.coe_toNNReal _ hy).symm
  rw [Measure.map_congr hx, Measure.map_congr hy,
    ← AEMeasurable.map_map_of_aemeasurable mf.aemeasurable mXpos,
    ← AEMeasurable.map_map_of_aemeasurable mf.aemeasurable mYpos, hmaps]

end HalfSpaceKPZ.Polymer

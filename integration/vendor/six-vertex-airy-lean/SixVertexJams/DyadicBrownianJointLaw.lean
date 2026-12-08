import AHPortCompat
import SixVertexJams.DyadicBrownianLaw

/-!
# Product law of the full dyadic increment vector

Finite real vector laws are determined by all scalar linear forms.
The computed scalar Gaussian laws identify the increment vector with
the product of independent Gaussians of the dyadic mesh variance.
-/

namespace SixVertexJams.Brownian

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

/-- Equality of the laws of all scalar linear forms determines a finite
real vector measure. -/
theorem finiteRealMeasure_ext_of_linear_combinations {ι : Type*} [Fintype ι]
    {μ ν : Measure (ι → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a : ι → ℝ, μ.map (fun x => ∑ i, a i * x i) =
      ν.map (fun x => ∑ i, a i * x i)) : μ = ν := by
  classical
  apply Measure.ext_of_charFunDual
  funext L
  have hL : (L : (ι → ℝ) → ℝ) = fun x => ∑ i, L (Pi.single i 1) * x i := by
    funext x
    calc
      L x = ∑ i, L (Pi.single i (x i)) := by
        rw [← map_sum, LinearMap.sum_single_apply]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        have he : x i • (Pi.single i (1 : ℝ) : ι → ℝ) = (Pi.single i (x i) : ι → ℝ) := by
          ext j
          by_cases hji : j = i
          · subst j
            simp
          · simp [Pi.single_eq_of_ne hji]
        rw [← he, map_smul, smul_eq_mul, mul_comm]
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, hL, h]

/-- The dyadic increment vector consists of independent centered Gaussian
increments with variance equal to the dyadic mesh. -/
theorem dyadicIncrement_joint_law (n : ℕ) :
    normalProduct.map (fun ω j => dyadicIncrement n j ω) =
      Measure.pi (fun _ : Fin (2 ^ n) => gaussianReal 0 (dyadicVariance n).toNNReal) := by
  let m : Measure (Fin (2 ^ n) → ℝ) :=
    Measure.pi (fun _ : Fin (2 ^ n) => gaussianReal 0 (dyadicVariance n).toNNReal)
  let X : NoiseSpace → (Fin (2 ^ n) → ℝ) := fun ω j => dyadicIncrement n j ω
  have hX : Measurable X := Measurable.of_eval (measurable_dyadicIncrement n)
  haveI : IsProbabilityMeasure (normalProduct.map X) :=
    Measure.isProbabilityMeasure_map hX.aemeasurable
  haveI : IsProbabilityMeasure m := by unfold m; infer_instance
  change normalProduct.map X = m
  apply finiteRealMeasure_ext_of_linear_combinations
  intro a
  let L : (Fin (2 ^ n) → ℝ) → ℝ := fun x => ∑ j, a j * x j
  have hL : Measurable L :=
    Finset.measurable_fun_sum _ (fun j _ => measurable_const.mul (measurable_pi_apply j))
  have hXsum : (L ∘ X) = incrementCombination n a := rfl
  have hind : iIndepFun (fun j (x : Fin (2 ^ n) → ℝ) => x j) m :=
    iIndepFun_pi (μ := fun _ : Fin (2 ^ n) => gaussianReal 0 (dyadicVariance n).toNNReal)
      (X := fun _ (z : ℝ) => z) (fun _ => aemeasurable_id)
  have hMarg (j : Fin (2 ^ n)) :
      m.map (fun x : Fin (2 ^ n) → ℝ => x j) = gaussianReal 0 (dyadicVariance n).toNNReal :=
    (measurePreserving_eval (fun _ : Fin (2 ^ n) => gaussianReal 0 (dyadicVariance n).toNNReal) j).map_eq
  have hR : m.map L = gaussianReal 0 (∑ j, (a j ^ 2).toNNReal * (dyadicVariance n).toNNReal) :=
    gaussianReal_sum_independent_centered hind (fun _ => measurable_pi_apply _) _ hMarg a Finset.univ
  change (normalProduct.map X).map L = m.map L
  rw [Measure.map_map hL hX, hXsum, incrementCombination_gaussian, hR]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_sum, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _),
    Real.coe_toNNReal _ (dyadicVariance_nonneg _),
    Real.coe_toNNReal _ (mul_nonneg (dyadicVariance_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

end

end SixVertexJams.Brownian

module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonExit
public import HalfSpaceKPZ.Polymer.OConnellYorPoissonNonintersecting

/-! # A one-cut local limit for Poisson bridges with consecutive pins -/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped Topology NNReal

namespace HalfSpaceKPZ.Polymer

/-- The consecutive block of particle levels beginning at b. -/
@[expose] def oyConsecutiveParticleConfiguration (m b : ℕ) : OYParticleConfiguration m where
  level i := b+i.val
  strictMono _ _ hij := Nat.add_lt_add_left hij b

/-- The diffusive Poisson entrance density for a consecutive initial block. -/
@[expose] def oyGaussianEntranceDensity {m : ℕ} (t : ℝ) (z : Fin m → ℝ) : ℝ :=
  (∏ i : Fin m, (t^i.val)⁻¹) * (Matrix.vandermonde z).det *
    (∏ j : Fin m, heatKernel t.toNNReal (z j))

/-- The scaling limit of the killed transition between two consecutive blocks. -/
@[expose] def oyGaussianConsecutiveNormalizer (m : ℕ) (t x : ℝ) : ℝ :=
  (∏ i : Fin m, (t^i.val)⁻¹) * (∏ i : Fin m, (i.val.factorial:ℝ)) *
    (heatKernel t.toNNReal x)^m

theorem oyGaussianConsecutiveNormalizer_pos (m : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 < oyGaussianConsecutiveNormalizer m t x := by
  have hHeat := heatKernel_pos (Real.toNNReal_pos.mpr ht).ne' x
  unfold oyGaussianConsecutiveNormalizer
  positivity

/-- The square of the single-end scale is the double-end scale times the
spatial cell-volume normalization. -/
theorem oyPoissonConsecutiveScale_mul_self (m N : ℕ) :
    (∏ i : Fin m, √(N:ℝ)*(√(N:ℝ))^i.val) * (∏ i : Fin m, √(N:ℝ)*(√(N:ℝ))^i.val) =
      (√(N:ℝ))^m * (∏ i : Fin m, √(N:ℝ)*(N:ℝ)^i.val) := by
  simp only [← Fin.prod_const m (√(N:ℝ)),← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have hP : (√(N:ℝ))^i.val*(√(N:ℝ))^i.val = (N:ℝ)^i.val := by
    rw [← mul_pow,Real.mul_self_sqrt (Nat.cast_nonneg N)]
  calc
    _ = √(N:ℝ)*√(N:ℝ)*((√(N:ℝ))^i.val*(√(N:ℝ))^i.val) := by ring
    _ = _ := by rw [hP]; ring

end HalfSpaceKPZ.Polymer

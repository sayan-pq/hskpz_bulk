module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Andréief's determinant integration formula -/

public section

open Filter MeasureTheory Matrix Equiv
open scoped BigOperators

namespace HalfSpaceKPZ.Polymer

variable {X ι 𝕜 : Type*} [MeasurableSpace X] [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

local notation "ε " σ:arg => ((Equiv.Perm.sign σ : ℤ) : 𝕜)

/-- Absolute integrability of every paired entry implies absolute
integrability of the product of the two coordinate determinants. -/
theorem integrable_det_mul_det_pi (μ : Measure X) [SigmaFinite μ]
    (f g : ι → X → 𝕜) (hfg : ∀ i j, Integrable (fun z ↦ f i z * g j z) μ) :
    Integrable (fun x : ι → X ↦ (Matrix.of fun i j ↦ f i (x j)).det *
        (Matrix.of fun i j ↦ g i (x j)).det) (Measure.pi fun _ ↦ μ) := by
  let P (σ τ : Perm ι) (x : ι → X) :=
    (ε σ * ε τ) * ∏ i, (f (σ i) (x i) * g (τ i) (x i))
  have hP (σ τ : Perm ι) : Integrable (P σ τ) (Measure.pi fun _ ↦ μ) :=
    (Integrable.fintype_prod fun i ↦ hfg (σ i) (τ i)).const_mul _
  have hpoint (x : ι → X) :
      (Matrix.of fun i j ↦ f i (x j)).det * (Matrix.of fun i j ↦ g i (x j)).det =
        ∑ σ : Perm ι, ∑ τ : Perm ι, P σ τ x := by
    rw [Matrix.det_apply',Matrix.det_apply',Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    unfold P
    rw [Finset.prod_mul_distrib]
    simp only [Matrix.of_apply]
    ring
  simp_rw [hpoint]
  exact integrable_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦ hP σ τ

/-- Integrating a product of two determinants built from independent
coordinate copies gives the determinant of the integrated products. -/
theorem integral_det_mul_det_pi (μ : Measure X) [SigmaFinite μ]
    (f g : ι → X → 𝕜)
    (hfg : ∀ i j, Integrable (fun z ↦ f i z * g j z) μ) :
    (∫ x : ι → X, (Matrix.of fun i j ↦ f i (x j)).det *
        (Matrix.of fun i j ↦ g i (x j)).det ∂(Measure.pi fun _ ↦ μ)) =
      (Nat.factorial (Fintype.card ι) : 𝕜) * (Matrix.of fun i j ↦ ∫ z, g i z * f j z ∂μ).det := by
  let ν : Measure (ι → X) := Measure.pi fun _ ↦ μ
  let A : Matrix ι ι 𝕜 := Matrix.of fun i j ↦ ∫ z, g i z * f j z ∂μ
  let P (σ τ : Perm ι) (x : ι → X) :=
    (ε σ * ε τ) * ∏ i, (f (σ i) (x i) * g (τ i) (x i))
  have hP (σ τ : Perm ι) : Integrable (P σ τ) ν :=
    (Integrable.fintype_prod fun i ↦ hfg (σ i) (τ i)).const_mul _
  have hpoint (x : ι → X) :
      (Matrix.of fun i j ↦ f i (x j)).det * (Matrix.of fun i j ↦ g i (x j)).det =
        ∑ σ : Perm ι, ∑ τ : Perm ι, P σ τ x := by
    rw [Matrix.det_apply', Matrix.det_apply', Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    unfold P
    rw [Finset.prod_mul_distrib]
    simp only [Matrix.of_apply]
    ring
  have hInt (σ τ : Perm ι) :
      (∫ x, P σ τ x ∂ν) = (ε σ * ε τ) * ∏ i, A (τ i) (σ i) := by
    unfold P
    rw [integral_const_mul]
    have he := integral_fintype_prod_eq_prod (μ := fun _ : ι ↦ μ)
      (fun i z ↦ f (σ i) z * g (τ i) z)
    rw [show (∫ x : ι → X, ∏ i, f (σ i) (x i) * g (τ i) (x i) ∂ν) =
      ∏ i, ∫ z, f (σ i) z * g (τ i) z ∂μ from he]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    simp only [A, Matrix.of_apply, mul_comm]
  have hperm (σ : Perm ι) :
      (∑ τ : Perm ι, (ε σ * ε τ) * ∏ i, A (τ i) (σ i)) = A.det := by
    let e := Equiv.mulRight σ
    rw [← Equiv.sum_comp e, Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro τ _
    have hsign : ε σ * ε (e τ) = ε τ := by
      change ε σ * ε (τ*σ) = ε τ
      rw [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
      have hε : ε σ * ε σ = (1:𝕜) := by
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
      calc
        _ = (ε σ * ε σ) * ε τ := by ring
        _ = _ := by rw [hε,one_mul]
    rw [hsign]
    congr 1
    exact Equiv.prod_comp σ (fun i ↦ A (τ i) i)
  change (∫ x : ι → X, (Matrix.of fun i j ↦ f i (x j)).det *
    (Matrix.of fun i j ↦ g i (x j)).det ∂ν) = (Nat.factorial (Fintype.card ι) : 𝕜) * A.det
  simp_rw [hpoint]
  rw [integral_finsetSum _ (fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦ hP σ τ)]
  simp_rw [integral_finsetSum _ (fun τ _ ↦ hP _ τ), hInt, hperm]
  simp [Finset.sum_const, Fintype.card_perm, nsmul_eq_mul]

end HalfSpaceKPZ.Polymer

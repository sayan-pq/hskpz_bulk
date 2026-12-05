module

public import HalfSpaceKPZ.Polymer.FredholmFiniteRank
public import HalfSpaceKPZ.Polymer.FredholmIntegralProduct
import Mathlib.Topology.Algebra.Group.Matrix

/-! # Interchanging bounded Fredholm kernel factors term by term -/

public section

open Finset MeasureTheory Matrix Equiv

namespace HalfSpaceKPZ.Polymer

/-- The determinant norm is bounded by the factorial times the product
of any pointwise column bounds. -/
theorem norm_det_le_factorial_mul_prod {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (b : Fin n → ℝ)
    (hA : ∀ i j, ‖A i j‖ ≤ b j) :
    ‖A.det‖ ≤ (n.factorial:ℝ)*∏ j, b j := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  have h (σ : Perm (Fin n)) :
      ‖((Equiv.Perm.sign σ : ℤ):𝕜)*∏ i, A (σ i) i‖ ≤ ∏ i, b i := by
    rw [norm_mul,norm_prod]
    have hS : ‖((Equiv.Perm.sign σ : ℤ):𝕜)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hS,one_mul]
    exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hA (σ i) i)
  exact (sum_le_sum fun σ _ ↦ h σ).trans_eq (by simp [Fintype.card_perm,nsmul_eq_mul])

private theorem integrable_det_kernel_product_of_envelope {X Y 𝕜 : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜] {n : ℕ}
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (A : X → Y → 𝕜) (B : Y → X → 𝕜)
    (mA : Measurable (Function.uncurry A)) (mB : Measurable (Function.uncurry B))
    (C : X → ℝ) (D : Y → ℝ) (hC : Integrable C μ) (hD : Integrable D ν)
    (hC₀ : ∀ x, 0 ≤ C x) (hD₀ : ∀ y, 0 ≤ D y)
    {M : ℝ} (hA : ∀ x y, ‖A x y‖ ≤ C x*D y) (hB : ∀ y x, ‖B y x‖ ≤ M) :
    Integrable (fun p : (Fin n → X) × (Fin n → Y) ↦
      (Matrix.of fun i j ↦ A (p.1 i) (p.2 j)).det*(Matrix.of fun i j ↦ B (p.2 j) (p.1 i)).det)
      ((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ ν)) := by
  let T (p : (Fin n → X) × (Fin n → Y)) :=
    (Matrix.of fun i j ↦ A (p.1 i) (p.2 j)).det*(Matrix.of fun i j ↦ B (p.2 j) (p.1 i)).det
  have mT : Measurable T := by
    unfold T
    have m₁ (i j : Fin n) : Measurable (fun p : (Fin n → X) × (Fin n → Y) ↦ A (p.1 i) (p.2 j)) := by
      change Measurable (Function.uncurry A ∘ fun p : (Fin n → X) × (Fin n → Y) ↦ (p.1 i,p.2 j))
      exact mA.comp (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd))
    have m₂ (i j : Fin n) : Measurable (fun p : (Fin n → X) × (Fin n → Y) ↦ B (p.2 j) (p.1 i)) := by
      change Measurable (Function.uncurry B ∘ fun p : (Fin n → X) × (Fin n → Y) ↦ (p.2 j,p.1 i))
      exact mB.comp (((measurable_pi_apply j).comp measurable_snd).prodMk ((measurable_pi_apply i).comp measurable_fst))
    simp only [Matrix.det_apply',Matrix.of_apply]
    exact (Finset.measurable_sum _ fun σ _ ↦
      (Finset.measurable_prod _ fun i _ ↦ m₁ (σ i) i).const_mul _).mul
      (Finset.measurable_sum _ fun σ _ ↦
        (Finset.measurable_prod _ fun i _ ↦ m₂ (σ i) i).const_mul _)
  have hIntX : Integrable (fun x : Fin n → X ↦ ∏ i, C (x i)) (Measure.pi fun _ ↦ μ) :=
    Integrable.fintype_prod fun _ ↦ hC
  have hIntY : Integrable (fun y : Fin n → Y ↦ ∏ i, D (y i)) (Measure.pi fun _ ↦ ν) :=
    Integrable.fintype_prod fun _ ↦ hD
  refine ((hIntX.mul_prod hIntY).const_mul
    ((n.factorial:ℝ)*((n.factorial:ℝ)*M^n))).mono' mT.aestronglyMeasurable (ae_of_all _ fun ⟨x,y⟩ ↦ ?_)
  have h₁ : ‖(Matrix.of fun i j ↦ A (x i) (y j)).det‖ ≤
      (n.factorial:ℝ)*((∏ i, C (x i))*(∏ j, D (y j))) := by
    rw [Matrix.det_apply']
    refine (norm_sum_le _ _).trans ?_
    have hb (σ : Perm (Fin n)) :
        ‖((Equiv.Perm.sign σ : ℤ):𝕜)*∏ i, A (x (σ i)) (y i)‖ ≤
          (∏ i, C (x i))*(∏ j, D (y j)) := by
      rw [norm_mul,norm_prod]
      have hsign : ‖((Equiv.Perm.sign σ : ℤ):𝕜)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsign,one_mul]
      refine (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hA (x (σ i)) (y i))).trans_eq ?_
      rw [prod_mul_distrib,Equiv.prod_comp σ (fun i ↦ C (x i))]
    exact (sum_le_sum fun σ _ ↦ hb σ).trans_eq (by simp [Fintype.card_perm,nsmul_eq_mul])
  have h₂ := norm_det_le_factorial_mul_prod (Matrix.of fun i j ↦ B (y j) (x i))
    (fun _ ↦ M) (fun i j ↦ hB (y j) (x i))
  simp only [prod_const,card_univ,Fintype.card_fin] at h₂
  dsimp only
  rw [norm_mul]
  exact (mul_le_mul h₁ h₂ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (prod_nonneg fun i _ ↦ hC₀ (x i)) (prod_nonneg fun i _ ↦ hD₀ (y i))))).trans_eq (by ring)

/-- Fredholm coefficients interchange two factors between sigma-finite
spaces when one factor has an integrable product envelope and the other
factor is bounded. -/
theorem fredholmPlusTerm_comp_eq_flip_of_integrable_envelopes {X Y 𝕜 : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (A : X → Y → 𝕜) (B : Y → X → 𝕜)
    (mA : Measurable (Function.uncurry A)) (mB : Measurable (Function.uncurry B))
    (C : X → ℝ) (D : Y → ℝ) (hC : Integrable C μ) (hD : Integrable D ν)
    (hC₀ : ∀ x, 0 ≤ C x) (hD₀ : ∀ y, 0 ≤ D y)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ x y, ‖A x y‖ ≤ C x*D y) (hB : ∀ y x, ‖B y x‖ ≤ M) (n : ℕ) :
    fredholmPlusTerm μ (fun x x' ↦ ∫ y, A x y*B y x' ∂ν) n =
      fredholmPlusTerm ν (fun y y' ↦ ∫ x, B y x*A x y' ∂μ) n := by
  have hy (x x' : X) : Integrable (fun y ↦ B y x*A x' y) ν := by
    refine (hD.const_mul (M*C x')).mono' ?_ (ae_of_all _ fun y ↦ ?_)
    · exact ((mB.comp (measurable_id.prodMk measurable_const)).mul
        (mA.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    · rw [norm_mul,mul_assoc]
      exact mul_le_mul (hB _ _) (hA _ _) (norm_nonneg _) hM
  have hx (y y' : Y) : Integrable (fun x ↦ A x y*B y' x) μ := by
    refine (hC.mul_const (D y*M)).mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact ((mA.comp (measurable_id.prodMk measurable_const)).mul
        (mB.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    · rw [norm_mul,← mul_assoc]
      exact mul_le_mul (hA _ _) (hB _ _) (norm_nonneg _) (mul_nonneg (hC₀ _) (hD₀ _))
  unfold fredholmPlusTerm
  congr 1
  exact integral_det_comp_right_eq_integral_det_comp_left μ ν A B hy hx
    (integrable_det_kernel_product_of_envelope μ ν A B mA mB C D hC hD hC₀ hD₀ hA hB)

/-- Each Fredholm coefficient can interchange two kernel factors when one underlying
measure is finite and the factors have an integrable column envelope and
a uniform bound, respectively. -/
theorem fredholmPlusTerm_comp_eq_flip_of_envelope {X Y 𝕜 : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [SigmaFinite ν]
    (A : X → Y → 𝕜) (B : Y → X → 𝕜)
    (mA : Measurable (Function.uncurry A)) (mB : Measurable (Function.uncurry B))
    (D : Y → ℝ) (hD : Integrable D ν) (hD₀ : ∀ y, 0 ≤ D y)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ x y, ‖A x y‖ ≤ D y) (hB : ∀ y x, ‖B y x‖ ≤ M) (n : ℕ) :
    fredholmPlusTerm μ (fun x x' ↦ ∫ y, A x y*B y x' ∂ν) n =
      fredholmPlusTerm ν (fun y y' ↦ ∫ x, B y x*A x y' ∂μ) n := by
  exact fredholmPlusTerm_comp_eq_flip_of_integrable_envelopes μ ν A B mA mB (fun _ ↦ 1) D
    (integrable_const _) hD (fun _ ↦ zero_le_one) hD₀ hM
    (fun x y ↦ by simpa only [one_mul] using hA x y) hB n

/-- The Fredholm series interchanges the two kernel factors with the same
integrability conditions as the individual coefficients. -/
theorem fredholmPlusDet_comp_eq_flip_of_envelope {X Y 𝕜 : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [SigmaFinite ν]
    (A : X → Y → 𝕜) (B : Y → X → 𝕜)
    (mA : Measurable (Function.uncurry A)) (mB : Measurable (Function.uncurry B))
    (D : Y → ℝ) (hD : Integrable D ν) (hD₀ : ∀ y, 0 ≤ D y)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ x y, ‖A x y‖ ≤ D y) (hB : ∀ y x, ‖B y x‖ ≤ M) :
    fredholmPlusDet μ (fun x x' ↦ ∫ y, A x y*B y x' ∂ν) =
      fredholmPlusDet ν (fun y y' ↦ ∫ x, B y x*A x y' ∂μ) := by
  unfold fredholmPlusDet
  congr 1
  funext n
  exact fredholmPlusTerm_comp_eq_flip_of_envelope μ ν A B mA mB D hD hD₀ hM hA hB n

end HalfSpaceKPZ.Polymer

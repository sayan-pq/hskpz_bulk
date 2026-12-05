module

public import HalfSpaceKPZ.Polymer.BrownianBridgeDeterminantGrid
import Mathlib.Algebra.Order.Pi

/-! # Lattice inequality for ordered Gaussian bridge grids -/

noncomputable section

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Pairing two increments after sorting their endpoints cannot increase
the total squared displacement. -/
theorem sortedSub_sq_add_sq_le (a b c d : ℝ) :
    (min c d-min a b)^2+(max c d-max a b)^2 ≤ (c-a)^2+(d-b)^2 := by
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
  · simp only [min_eq_left hab,max_eq_right hab,min_eq_left hcd,max_eq_right hcd]
    exact le_rfl
  · simp only [min_eq_left hab,max_eq_right hab,min_eq_right hcd,max_eq_left hcd]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)]
  · simp only [min_eq_right hab,max_eq_left hab,min_eq_left hcd,max_eq_right hcd]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)]
  · simp only [min_eq_right hab,max_eq_left hab,min_eq_right hcd,max_eq_left hcd,add_comm]
    exact le_rfl

/-- The Gaussian transition factor satisfies the multiplicative lattice
inequality in its two endpoint positions. -/
theorem heatKernel_mul_le_sort (δ : ℝ≥0) (a b c d : ℝ) :
    heatKernel δ (c-a)*heatKernel δ (d-b) ≤
      heatKernel δ (min c d-min a b)*heatKernel δ (max c d-max a b) := by
  simp only [heatKernel_apply]
  rw [mul_mul_mul_comm,mul_mul_mul_comm _ (Real.exp _),← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  apply Real.exp_le_exp.mpr
  rw [← add_div,← add_div,← neg_add,← neg_add]
  exact div_le_div_of_nonneg_right (neg_le_neg (sortedSub_sq_add_sq_le a b c d)) (by positivity)

private theorem augmentBridgeGrid_inf_of_endpoint_le {n : ℕ} {x x' y y' : ℝ}
    (hx : x ≤ x') (hy : y ≤ y') (u v : Fin n → ℝ) :
    augmentBridgeGrid x y (u ⊓ v) = augmentBridgeGrid x y u ⊓ augmentBridgeGrid x' y' v := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [Pi.inf_apply,augmentBridgeGrid_zero,inf_eq_left.mpr hx]
  · refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp only [Pi.inf_apply,augmentBridgeGrid,Fin.cons_succ,Fin.snoc_last,inf_eq_left.mpr hy]
    · simp only [Pi.inf_apply,augmentBridgeGrid_interior]

private theorem augmentBridgeGrid_sup_of_endpoint_le {n : ℕ} {x x' y y' : ℝ}
    (hx : x ≤ x') (hy : y ≤ y') (u v : Fin n → ℝ) :
    augmentBridgeGrid x' y' (u ⊔ v) = augmentBridgeGrid x y u ⊔ augmentBridgeGrid x' y' v := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [Pi.sup_apply,augmentBridgeGrid_zero,sup_eq_right.mpr hx]
  · refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp only [Pi.sup_apply,augmentBridgeGrid,Fin.cons_succ,Fin.snoc_last,sup_eq_right.mpr hy]
    · simp only [Pi.sup_apply,augmentBridgeGrid_interior]

lemma bridgeGridProductDensity_nonneg {m n : ℕ} (T : ℝ≥0) (τ : Fin n → ℝ≥0) (x y : Fin m → ℝ)
    (z : Fin m → Fin n → ℝ) : 0 ≤ bridgeGridProductDensity T τ x y z := by
  unfold bridgeGridProductDensity independentHeatDensity
  exact div_nonneg (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ heatKernel_nonneg _ _)
    (Finset.prod_nonneg fun _ _ ↦ heatKernel_nonneg _ _)

/-- Sorting paired grid configurations with ordered pins preserves their
lower and upper endpoints and yields the mixed Gaussian lattice inequality. -/
theorem bridgeGridProductDensity_mul_le_inf_sup_of_endpoint_le {m n : ℕ}
    (T : ℝ≥0) (τ : Fin n → ℝ≥0) {x y x' y' : Fin m → ℝ}
    (hx : x ≤ x') (hy : y ≤ y') (u v : Fin m → Fin n → ℝ) :
    bridgeGridProductDensity T τ x y u * bridgeGridProductDensity T τ x' y' v ≤
      bridgeGridProductDensity T τ x y (u ⊓ v) * bridgeGridProductDensity T τ x' y' (u ⊔ v) := by
  have hInf i := augmentBridgeGrid_inf_of_endpoint_le (hx i) (hy i) (u i) (v i)
  have hSup i := augmentBridgeGrid_sup_of_endpoint_le (hx i) (hy i) (u i) (v i)
  simp only [bridgeGridProductDensity,independentHeatDensity,div_mul_div_comm, ← Finset.prod_mul_distrib,
    Pi.inf_apply,Pi.sup_apply,hInf,hSup]
  apply div_le_div_of_nonneg_right _
    (Finset.prod_nonneg fun _ _ ↦ mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _))
  apply Finset.prod_le_prod₀
  · exact fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _)
  · intro j _
    exact Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _))
      (fun _ _ ↦ heatKernel_mul_le_sort _ _ _ _ _)

/-- The exact free product-bridge density is log-supermodular in all observed heights. -/
theorem bridgeGridProductDensity_mul_le_inf_sup {m n : ℕ} (T : ℝ≥0) (τ : Fin n → ℝ≥0)
    (x y : Fin m → ℝ) (u v : Fin m → Fin n → ℝ) :
    let W := bridgeGridProductDensity T τ x y
    W u*W v ≤ W (u ⊓ v)*W (u ⊔ v) :=
  bridgeGridProductDensity_mul_le_inf_sup_of_endpoint_le T τ (x := x) (y := y) le_rfl le_rfl u v

/-- Strict decreasing rank order at every observed time. -/
@[expose] def brownianBridgeDescendingGrid (m n : ℕ) : Set (Fin m → Fin n → ℝ) :=
  {z | ∀ j, StrictAnti (fun i ↦ z i j)}

lemma brownianBridgeDescendingGrid_inf {m n : ℕ}
    {u v : Fin m → Fin n → ℝ} (hu : u ∈ brownianBridgeDescendingGrid m n)
    (hv : v ∈ brownianBridgeDescendingGrid m n) : u ⊓ v ∈ brownianBridgeDescendingGrid m n :=
  fun j _ _ h ↦ min_lt_min (hu j h) (hv j h)

lemma brownianBridgeDescendingGrid_sup {m n : ℕ}
    {u v : Fin m → Fin n → ℝ} (hu : u ∈ brownianBridgeDescendingGrid m n)
    (hv : v ∈ brownianBridgeDescendingGrid m n) : u ⊔ v ∈ brownianBridgeDescendingGrid m n :=
  fun j _ _ h ↦ max_lt_max (hu j h) (hv j h)

end HalfSpaceKPZ.Polymer

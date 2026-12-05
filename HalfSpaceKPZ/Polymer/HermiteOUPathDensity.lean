module

public import HalfSpaceKPZ.Polymer.HermiteEnsembleGap
public import HalfSpaceKPZ.Polymer.OrnsteinUhlenbeckFiniteLaws
public import HalfSpaceKPZ.Polymer.CompactChainAndreief

/-! # The determinant density of a finite noncolliding OU trajectory -/

noncomputable section

public section

open Filter MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

/-- The normalizer of the labelled Vandermonde transition at a single time step. -/
@[expose] def ouTransitionNormalizer (n : ℕ) (r : ℝ) : ℝ :=
  (n.factorial : ℝ) * ∏ i : Fin n, r^i.val

theorem ouTransitionNormalizer_pos (n : ℕ) {r : ℝ} (hr : 0 < r) :
    0 < ouTransitionNormalizer n r := by
  unfold ouTransitionNormalizer
  exact mul_pos (by positivity) (Finset.prod_pos fun _ _ ↦ pow_pos hr _)

private theorem det_symmetricMehlerKernel_eq {n : ℕ} (h : ℝ)
    (x y : Fin n → ℝ) :
    (Matrix.of fun i j ↦ symmetricMehlerKernel h (x i) (y j)).det =
      ((∏ i, √(heatKernel 1 (x i))) / ∏ j, √(heatKernel 1 (y j))) *
        (Matrix.of fun i j ↦ ornsteinUhlenbeckKernel (exp (-h)) (x i) (y j)).det := by
  let A : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ ornsteinUhlenbeckKernel (exp (-h)) (x i) (y j)
  let B : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ (√(heatKernel 1 (y j)))⁻¹ * A i j
  have hE : (Matrix.of fun i j ↦ symmetricMehlerKernel h (x i) (y j)) =
      Matrix.of fun i j ↦ √(heatKernel 1 (x i)) * B i j := by
    ext i j
    change √(heatKernel 1 (x i) / heatKernel 1 (y j)) * A i j =
      √(heatKernel 1 (x i)) * ((√(heatKernel 1 (y j)))⁻¹ * A i j)
    rw [sqrt_div (heatKernel_nonneg 1 (x i)), div_eq_mul_inv, mul_assoc]
  rw [hE, Matrix.det_mul_column, Matrix.det_mul_row, Finset.prod_inv_distrib, div_eq_mul_inv, mul_assoc]

/-- A single OU determinant transition cancels the initial Hermite determinant
and transports the endpoint factor to the next slice. -/
theorem hermiteDet_mul_noncollidingOUTransitionDensity {n : ℕ} (h : ℝ)
    (x y : Fin n → ℝ) :
    hermiteDet x * noncollidingOUTransitionDensity (exp (-h)) x y *
      ouTransitionNormalizer n (exp (-h)) =
      (Matrix.of fun i j ↦ symmetricMehlerKernel h (x i) (y j)).det * hermiteDet y := by
  by_cases hx : Function.Injective x
  · have hV : (Matrix.vandermonde x).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hx
    have hy : 0 < ∏ j, √(heatKernel 1 (y j)) :=
      Finset.prod_pos fun _ _ ↦ sqrt_pos.mpr (heatKernel_pos one_ne_zero _)
    have hp : 0 < ∏ j : Fin n, (exp (-h))^j.val :=
      Finset.prod_pos fun _ _ ↦ pow_pos (exp_pos _) _
    have hn : 0 < (n.factorial : ℝ) := by positivity
    rw [det_symmetricMehlerKernel_eq, hermiteDet_eq_vandermonde x, hermiteDet_eq_vandermonde y]
    unfold noncollidingOUTransitionDensity ouTransitionNormalizer
    field_simp
  · have hV : (Matrix.vandermonde x).det = 0 :=
      not_ne_iff.mp (mt Matrix.det_vandermonde_ne_zero_iff.mp hx)
    obtain ⟨i,j,hij,hne⟩ := Matrix.det_vandermonde_eq_zero_iff.mp hV
    have hD : (Matrix.of fun i j ↦ symmetricMehlerKernel h (x i) (y j)).det = 0 := by
      apply Matrix.det_zero_of_row_eq hne
      funext z
      simp only [Matrix.of_apply, hij]
    rw [hD, hermiteDet_eq_vandermonde x, hV]
    simp

/-- The product of the normalized initial density and the consecutive
Vandermonde transition densities on labelled configurations. -/
@[expose] def noncollidingOUPathDensity {n k : ℕ} (r : ℕ → Ioo (0:ℝ) 1)
    (x : Fin (k+1) → Fin n → ℝ) : ℝ :=
  (hermiteDet (x 0) ^ 2 / (n.factorial : ℝ)) *
    ∏ j : Fin k, noncollidingOUTransitionDensity (r j.val) (x j.castSucc) (x j.succ)

/-- The endpoint Hermite determinants and the consecutive symmetric
Mehler determinants give the exact finite OU path density. -/
theorem noncollidingOUPathDensity_eq_mehler {n k : ℕ} (r : ℕ → Ioo (0:ℝ) 1)
    (x : Fin (k+1) → Fin n → ℝ) :
    noncollidingOUPathDensity r x =
      (hermiteDet (x 0) *
        (∏ j : Fin k, (Matrix.of fun a b ↦ symmetricMehlerKernel (-log (r j.val))
          (x j.castSucc a) (x j.succ b)).det) * hermiteDet (x (Fin.last k))) /
        ((n.factorial : ℝ) * ∏ j : Fin k, ouTransitionNormalizer n (r j.val)) := by
  induction k with
  | zero => simp [noncollidingOUPathDensity, pow_two]
  | succ k ih =>
    rw [noncollidingOUPathDensity, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
      Fin.prod_univ_castSucc]
    have h₁ : (hermiteDet (x 0)^2/(n.factorial : ℝ)) *
        (∏ j : Fin k, noncollidingOUTransitionDensity (r j.castSucc.val)
          (x j.castSucc.castSucc) (x j.castSucc.succ)) =
        noncollidingOUPathDensity r (fun i : Fin (k+1) ↦ x i.castSucc) := by
      unfold noncollidingOUPathDensity
      rfl
    rw [← mul_assoc, h₁, ih]
    have hStep := hermiteDet_mul_noncollidingOUTransitionDensity
      (-log (r k)) (x (Fin.last k).castSucc) (x (Fin.last (k+1)))
    rw [neg_neg, exp_log (r k).property.1] at hStep
    have hNZ : (∏ i : Fin k, ouTransitionNormalizer n (r i.val)) ≠ 0 :=
      (Finset.prod_pos fun i _ ↦ ouTransitionNormalizer_pos n (r i.val).property.1).ne'
    have hLast := (ouTransitionNormalizer_pos n (r k).property.1).ne'
    have hFact : (n.factorial : ℝ) ≠ 0 := by positivity
    simp only [Fin.castSucc_zero, Fin.val_castSucc, Fin.val_last, Fin.succ_last, ← Fin.castSucc_succ]
    field_simp
    linear_combination (hermiteDet (x 0) *
      (∏ i : Fin k, (Matrix.of fun a b ↦ symmetricMehlerKernel (-log (r i.val))
        (x i.castSucc.castSucc a) (x i.succ.castSucc b)).det)) * hStep

theorem noncollidingOUPathDensity_snoc {n k : ℕ} (r : ℕ → Ioo (0:ℝ) 1)
    (x : Fin (k+1) → Fin n → ℝ) (y : Fin n → ℝ) :
    noncollidingOUPathDensity r (Fin.snoc x y) =
      noncollidingOUPathDensity r x *
        noncollidingOUTransitionDensity (r k) (x (Fin.last k)) y := by
  unfold noncollidingOUPathDensity
  rw [Fin.prod_univ_castSucc]
  simp only [← Fin.castSucc_zero (n := k+1), Fin.snoc_castSucc, Fin.val_castSucc, Fin.val_last,
    ← Fin.castSucc_succ, Fin.succ_last, Fin.snoc_last, mul_assoc]

theorem noncollidingOUPathDensity_nonneg {n k : ℕ} (r : ℕ → Ioo (0:ℝ) 1)
    (x : Fin (k+1) → Fin n → ℝ) : 0 ≤ noncollidingOUPathDensity r x := by
  unfold noncollidingOUPathDensity
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ ↦
    noncollidingOUTransitionDensity_nonneg (r j.val).property.1 (r j.val).property.2 _ _)

/-- The scalar Mehler propagator for each gap in the correlation schedule. -/
@[expose] def ouMehlerPropagator (r : ℕ → Ioo (0:ℝ) 1) (j : ℕ) : ℝ → ℝ → ℝ :=
  symmetricMehlerKernel (-log (r j))

theorem noncollidingOUPathDensity_eq_chainDeterminantProduct {n k : ℕ} (r : ℕ → Ioo (0:ℝ) 1)
    (x : Fin (k+1) → Fin n → ℝ) :
    noncollidingOUPathDensity r x =
      chainDeterminantProduct (fun i : Fin n ↦ gaussianHermiteFunction i.val)
        (fun i : Fin n ↦ gaussianHermiteFunction i.val) (ouMehlerPropagator r) x /
          ((n.factorial : ℝ) * ∏ j : Fin k, ouTransitionNormalizer n (r j.val)) :=
  noncollidingOUPathDensity_eq_mehler r x

@[fun_prop] theorem continuous_noncollidingOUPathDensity {n k : ℕ} (r : ℕ → Ioo (0:ℝ) 1) :
    Continuous (noncollidingOUPathDensity (n := n) (k := k) r) := by
  rw [show noncollidingOUPathDensity (n := n) (k := k) r = _ from
    funext (noncollidingOUPathDensity_eq_chainDeterminantProduct r)]
  exact (continuous_chainDeterminantProduct (k := k)
    (fun i : Fin n ↦ gaussianHermiteFunction i.val)
    (fun i : Fin n ↦ gaussianHermiteFunction i.val) (ouMehlerPropagator r)
    (fun _ ↦ continuous_gaussianHermiteFunction _) (fun _ ↦ continuous_gaussianHermiteFunction _)
    (fun j ↦ continuous_symmetricMehlerKernel (-log (r j)))).div_const _

theorem measurable_noncollidingOUPathDensity {n k : ℕ} (r : ℕ → Ioo (0:ℝ) 1) :
    Measurable (noncollidingOUPathDensity (n := n) (k := k) r) :=
  (continuous_noncollidingOUPathDensity r).measurable

theorem noncollidingOUPathDensity_eq_zero_of_collision {n k : ℕ} (r : ℕ → Ioo (0:ℝ) 1)
    (x : Fin (k+1) → Fin n → ℝ) (hx : ¬Function.Injective (x (Fin.last k))) :
    noncollidingOUPathDensity r x = 0 := by
  have hV : (Matrix.vandermonde (x (Fin.last k))).det = 0 :=
    not_ne_iff.mp (mt Matrix.det_vandermonde_ne_zero_iff.mp hx)
  rw [noncollidingOUPathDensity_eq_mehler, hermiteDet_eq_vandermonde (x (Fin.last k)), hV]
  simp

end HalfSpaceKPZ.Polymer

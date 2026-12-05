module

public import HalfSpaceKPZ.Polymer.OrnsteinUhlenbeckKernel
public import HalfSpaceKPZ.Polymer.FredholmFiniteAndreief
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Data.Fin.Tuple.Sort

/-! # The finite noncolliding Ornstein–Uhlenbeck transition -/

public section

open MeasureTheory Real
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

private theorem integrable_heatKernel_mul_pow (v : ℝ≥0) (hv : 0 < v) (k : ℕ) :
    Integrable (fun z : ℝ ↦ heatKernel v z * z^k) := by
  have h : (0 : ℝ) < (v:ℝ) := by exact_mod_cast hv
  have H := integrable_rpow_mul_exp_neg_mul_sq (b := (2*(v:ℝ))⁻¹)
    (by positivity) (show (-1:ℝ) < (k:ℝ) from (by norm_num : (-1:ℝ) < 0).trans_le (Nat.cast_nonneg k))
  have hf (z : ℝ) : heatKernel v z * z^k =
      (√(2*Real.pi*(v:ℝ)))⁻¹ * (z^(k:ℝ) * exp (-(2*(v:ℝ))⁻¹*z^2)) := by
    rw [heatKernel_apply, rpow_natCast, div_eq_mul_inv]
    ring_nf
  simpa only [hf] using H.const_mul (√(2*Real.pi*(v:ℝ)))⁻¹

private theorem integrable_heatKernel_mul_add_pow (v : ℝ≥0) (hv : 0 < v) (a : ℝ) (k : ℕ) :
    Integrable (fun z : ℝ ↦ heatKernel v z * (z+a)^k) := by
  have h (z : ℝ) : heatKernel v z * (z+a)^k =
      ∑ i ∈ Finset.range (k+1), (a^i * (k.choose i : ℝ)) * (heatKernel v z * z^(k-i)) := by
    rw [add_comm z a, add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  simp_rw [h]
  exact integrable_finsetSum _ fun i _ ↦ (integrable_heatKernel_mul_pow v hv (k-i)).const_mul _

private theorem integral_heatKernel_mul_add_pow (v : ℝ≥0) (hv : 0 < v) (a : ℝ) (k : ℕ) :
    (∫ z, heatKernel v z * (z+a)^k) =
      ∑ i ∈ Finset.range (k+1), a^i * (k.choose i : ℝ) *
        (∫ z, heatKernel v z * z^(k-i)) := by
  have h (z : ℝ) : heatKernel v z * (z+a)^k =
      ∑ i ∈ Finset.range (k+1), (a^i * (k.choose i : ℝ)) * (heatKernel v z * z^(k-i)) := by
    rw [add_comm z a, add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  simp_rw [h]
  rw [integral_finsetSum _ fun i _ ↦ (integrable_heatKernel_mul_pow v hv (k-i)).const_mul _]
  simp_rw [integral_const_mul]

private theorem variance_pos {r : ℝ} (hr : 0 < r) (hr' : r < 1) : 0 < (1-r^2).toNNReal := by
  apply Real.toNNReal_pos.mpr
  nlinarith only [mul_pos (sub_pos.mpr hr') (show 0 < 1+r by positivity)]

theorem integrable_ornsteinUhlenbeckKernel_mul_pow {r : ℝ} (hr : 0 < r) (hr' : r < 1) (x : ℝ) (k : ℕ) :
    Integrable (fun z : ℝ ↦ ornsteinUhlenbeckKernel r x z * z^k) := by
  simpa only [Function.comp_def, ← sub_eq_add_neg, sub_add_cancel, ornsteinUhlenbeckKernel] using
    (measurePreserving_add_right (volume : Measure ℝ) (-(r*x))).integrable_comp_emb
      (MeasurableEquiv.addRight (-(r*x))).measurableEmbedding
      |>.mpr (integrable_heatKernel_mul_add_pow _ (variance_pos hr hr') (r*x) k)

private theorem integral_ou_mul_pow {r : ℝ} (hr : 0 < r) (hr' : r < 1) (x : ℝ) (k : ℕ) :
    (∫ z, ornsteinUhlenbeckKernel r x z * z^k) =
      ∑ i ∈ Finset.range (k+1), (r*x)^i * (k.choose i : ℝ) *
        (∫ z, heatKernel (1-r^2).toNNReal z * z^(k-i)) := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) (-(r*x))).integral_comp
    (MeasurableEquiv.addRight (-(r*x))).measurableEmbedding
    (fun z ↦ heatKernel (1-r^2).toNNReal z * (z+r*x)^k)
  simpa only [← sub_eq_add_neg, sub_add_cancel, ornsteinUhlenbeckKernel] using
    h.trans (integral_heatKernel_mul_add_pow _ (variance_pos hr hr') (r*x) k)

/-- The determinant of the scalar OU moments acts diagonally on the
Vandermonde determinant after factoring out its common power of `r`. -/
theorem det_ornsteinUhlenbeckKernel_moments {n : ℕ} {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (x : Fin n → ℝ) :
    (Matrix.of fun i (j : Fin n) ↦ ∫ z, ornsteinUhlenbeckKernel r (x i) z * z^j.val).det =
      (Matrix.vandermonde x).det * ∏ j : Fin n, r^j.val := by
  classical
  let m (j : ℕ) := ∫ z, heatKernel (1-r^2).toNNReal z * z^j
  let T : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    if i ≤ j then r^i.val * (j.val.choose i.val : ℝ) * m (j.val-i.val) else 0
  have hEq : (Matrix.of fun i (j : Fin n) ↦ ∫ z, ornsteinUhlenbeckKernel r (x i) z * z^j.val) =
      Matrix.vandermonde x * T := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.vandermonde_apply, T]
    rw [integral_ou_mul_pow hr hr']
    change _ = ∑ k : Fin n,
      (x i)^k.val * (if k.val ≤ j.val then r^k.val * (j.val.choose k.val : ℝ) * m (j.val-k.val) else 0)
    rw [Fin.sum_univ_eq_sum_range (fun k ↦
      (x i)^k * (if k ≤ j.val then r^k * (j.val.choose k : ℝ) * m (j.val-k) else 0))]
    let f (k : ℕ) := (r*x i)^k * (j.val.choose k : ℝ) * m (j.val-k)
    have h₁ : (∑ k ∈ Finset.range n,
        (x i)^k * (if k ≤ j.val then r^k * (j.val.choose k : ℝ) * m (j.val-k) else 0)) =
        ∑ k ∈ Finset.range n, if k ≤ j.val then f k else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      split_ifs
      · simp only [f, mul_pow]
        ring
      · simp
    rw [h₁, ← Finset.sum_filter]
    have hRange : (Finset.range n).filter (· ≤ j.val) = Finset.range (j.val+1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨And.right, fun h ↦ ⟨lt_of_le_of_lt h j.isLt,h⟩⟩
    rw [hRange]
  have hTri : T.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    simp [T, not_le_of_gt hij]
  have hDiag (j : Fin n) : T j j = r^j.val := by
    simp [T, m, integral_heatKernel (variance_pos hr hr').ne']
  rw [hEq, Matrix.det_mul, Matrix.det_of_isUpperTriangular hTri]
  simp only [hDiag]

/-- Integrating the transition determinant times the Vandermonde determinant
over all configurations yields the initial Vandermonde times its eigenvalue. -/
theorem integral_det_ornsteinUhlenbeckKernel_mul_vandermonde {n : ℕ} {r : ℝ}
    (hr : 0 < r) (hr' : r < 1) (x : Fin n → ℝ) :
    (∫ y : Fin n → ℝ, (Matrix.of fun i j ↦ ornsteinUhlenbeckKernel r (x i) (y j)).det *
      (Matrix.vandermonde y).det ∂Measure.pi (fun _ ↦ volume)) =
      (n.factorial : ℝ) * ((Matrix.vandermonde x).det * ∏ j : Fin n, r^j.val) := by
  let f (i : Fin n) (z : ℝ) := ornsteinUhlenbeckKernel r (x i) z
  let g (j : Fin n) (z : ℝ) := z^j.val
  have h y : (Matrix.of fun i j ↦ g i (y j)).det = (Matrix.vandermonde y).det := by
    rw [← Matrix.det_transpose (Matrix.vandermonde y)]
    rfl
  have hA := integral_det_mul_det_pi volume f g
    (fun i j ↦ integrable_ornsteinUhlenbeckKernel_mul_pow hr hr' (x i) j.val)
  simp_rw [h, Fintype.card_fin] at hA
  rw [hA, ← det_ornsteinUhlenbeckKernel_moments hr hr']
  have hM : (Matrix.of fun i j ↦ ∫ z, g i z * f j z) =
      (Matrix.of fun i (j : Fin n) ↦ ∫ z, ornsteinUhlenbeckKernel r (x i) z * z^j.val).transpose := by
    ext i j
    simp [f, g, mul_comm]
  rw [hM, Matrix.det_transpose]

private theorem det_vandermonde_pos {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) :
    0 < (Matrix.vandermonde x).det := by
  rw [Matrix.det_vandermonde]
  exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun _ hj ↦ sub_pos.mpr (hx (Finset.mem_Ioi.mp hj))

private theorem sign_mul_sign {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((σ.sign : ℤ) : ℝ) * ((σ.sign : ℤ) : ℝ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

private theorem ou_vandermonde_product_nonneg {n : ℕ} {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (x y : Fin n → ℝ) : 0 ≤ (Matrix.of fun i j ↦ ornsteinUhlenbeckKernel r (x i) (y j)).det *
      (Matrix.vandermonde y).det * (Matrix.vandermonde x).det := by
  classical
  by_cases hx : Function.Injective x
  · by_cases hy : Function.Injective y
    · let σ := Tuple.sort x
      let τ := Tuple.sort y
      let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ornsteinUhlenbeckKernel r (x i) (y j)
      have hsx : StrictMono (x ∘ σ) :=
        (Tuple.monotone_sort x).strictMono_of_injective (hx.comp σ.injective)
      have hsy : StrictMono (y ∘ τ) :=
        (Tuple.monotone_sort y).strictMono_of_injective (hy.comp τ.injective)
      have hA : (A.submatrix σ τ).det = ((σ.sign : ℤ) : ℝ) * (((τ.sign : ℤ) : ℝ) * A.det) := by
        change ((A.submatrix id τ).submatrix σ id).det = _
        rw [Matrix.det_permute, Matrix.det_permute']
      have hpos := mul_pos (mul_pos (det_ornsteinUhlenbeckKernel_pos hr hr' (x ∘ σ) (y ∘ τ) hsx hsy)
        (det_vandermonde_pos _ hsy)) (det_vandermonde_pos _ hsx)
      change 0 < (A.submatrix σ τ).det * ((Matrix.vandermonde y).submatrix τ id).det *
        ((Matrix.vandermonde x).submatrix σ id).det at hpos
      rw [hA, Matrix.det_permute, Matrix.det_permute] at hpos
      have hEq : ((σ.sign : ℤ) : ℝ) * (((τ.sign : ℤ) : ℝ) * A.det) *
          (((τ.sign : ℤ) : ℝ) * (Matrix.vandermonde y).det) *
          (((σ.sign : ℤ) : ℝ) * (Matrix.vandermonde x).det) =
          A.det * (Matrix.vandermonde y).det * (Matrix.vandermonde x).det := by
        calc
          _ = (((σ.sign : ℤ) : ℝ) * ((σ.sign : ℤ) : ℝ)) * (((τ.sign : ℤ) : ℝ) * ((τ.sign : ℤ) : ℝ)) *
              (A.det * (Matrix.vandermonde y).det * (Matrix.vandermonde x).det) := by ring
          _ = _ := by rw [sign_mul_sign, sign_mul_sign, one_mul, one_mul]
      rw [hEq] at hpos
      exact hpos.le
    · rw [not_ne_iff.mp (mt Matrix.det_vandermonde_ne_zero_iff.mp hy), mul_zero, zero_mul]
  · rw [not_ne_iff.mp (mt Matrix.det_vandermonde_ne_zero_iff.mp hx), mul_zero]

/-- The noncolliding OU transition on labelled configurations, obtained
by the Vandermonde transform of the OU determinant. -/
@[expose] noncomputable def noncollidingOUTransitionDensity {n : ℕ} (r : ℝ)
    (x y : Fin n → ℝ) : ℝ :=
  ((Matrix.of fun i j ↦ ornsteinUhlenbeckKernel r (x i) (y j)).det *
    (Matrix.vandermonde y).det * (Matrix.vandermonde x).det) /
      ((n.factorial : ℝ) * ((Matrix.vandermonde x).det^2 * ∏ j : Fin n, r^j.val))

theorem noncollidingOUTransitionDensity_nonneg {n : ℕ} {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (x y : Fin n → ℝ) : 0 ≤ noncollidingOUTransitionDensity r x y := by
  exact div_nonneg (ou_vandermonde_product_nonneg hr hr' x y)
    (by positivity : 0 ≤ (n.factorial : ℝ) * ((Matrix.vandermonde x).det^2 * ∏ j : Fin n, r^j.val))

theorem integrable_noncollidingOUTransitionDensity {n : ℕ} {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (x : Fin n → ℝ) : Integrable (noncollidingOUTransitionDensity r x) (Measure.pi fun _ ↦ volume) := by
  let f (i : Fin n) (z : ℝ) := ornsteinUhlenbeckKernel r (x i) z
  let g (j : Fin n) (z : ℝ) := z^j.val
  have h y : (Matrix.of fun i j ↦ g i (y j)).det = (Matrix.vandermonde y).det := by
    rw [← Matrix.det_transpose (Matrix.vandermonde y)]
    rfl
  have hA := integrable_det_mul_det_pi volume f g
    (fun i j ↦ integrable_ornsteinUhlenbeckKernel_mul_pow hr hr' (x i) j.val)
  simp_rw [h] at hA
  exact (hA.mul_const _).div_const _

theorem integral_noncollidingOUTransitionDensity {n : ℕ} {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (x : Fin n → ℝ) (hx : Function.Injective x) :
    (∫ y, noncollidingOUTransitionDensity r x y ∂Measure.pi (fun _ ↦ volume)) = 1 := by
  have hdet : (Matrix.vandermonde x).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hx
  have hp : 0 < ∏ j : Fin n, r^j.val := Finset.prod_pos fun _ _ ↦ pow_pos hr _
  have hn : 0 < (n.factorial : ℝ) := by positivity
  simp only [noncollidingOUTransitionDensity, integral_div, integral_mul_const,
    integral_det_ornsteinUhlenbeckKernel_mul_vandermonde hr hr' x]
  field_simp

/-- The probability transition on labelled configurations, away from
initial configurations with collisions. -/
@[expose] noncomputable def noncollidingOUTransition {n : ℕ} (r : ℝ)
    (x : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  (Measure.pi fun _ ↦ volume).withDensity (fun y ↦ ENNReal.ofReal (noncollidingOUTransitionDensity r x y))

theorem isProbabilityMeasure_noncollidingOUTransition {n : ℕ} {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (x : Fin n → ℝ) (hx : Function.Injective x) :
    IsProbabilityMeasure (noncollidingOUTransition r x) := by
  constructor
  rw [noncollidingOUTransition, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_noncollidingOUTransitionDensity hr hr' x)
      (Filter.Eventually.of_forall (noncollidingOUTransitionDensity_nonneg hr hr' x)),
    integral_noncollidingOUTransitionDensity hr hr' x hx, ENNReal.ofReal_one]

/-- The Gaussian unitary eigenvalue weight in the same variance convention
as the noncolliding OU transition. -/
@[expose] noncomputable def noncollidingOUStationaryWeight {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (Matrix.vandermonde x).det^2 * ∏ i, heatKernel 1 (x i)

theorem noncollidingOUStationaryWeight_nonneg {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ noncollidingOUStationaryWeight x :=
  mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ heatKernel_nonneg 1 _)

theorem continuous_noncollidingOUStationaryWeight (n : ℕ) :
    Continuous (noncollidingOUStationaryWeight (n := n)) := by
  have hV : Continuous (fun x : Fin n → ℝ ↦ Matrix.vandermonde x) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous fun x : Fin n → ℝ ↦ (x i)^j.val
    fun_prop
  exact (hV.matrix_det.pow 2).mul (continuous_finsetProd _ fun _ _ ↦ by fun_prop)

theorem integrable_noncollidingOUStationaryWeight (n : ℕ) :
    Integrable (noncollidingOUStationaryWeight (n := n)) (Measure.pi fun _ ↦ volume) := by
  let f (i : Fin n) (z : ℝ) := heatKernel 1 z * z^i.val
  let g (j : Fin n) (z : ℝ) := z^j.val
  have hPair (i j : Fin n) : Integrable (fun z ↦ f i z * g j z) := by
    simpa only [f, g, pow_add, mul_assoc] using integrable_heatKernel_mul_pow 1 one_pos (i.val+j.val)
  have hG (x : Fin n → ℝ) : (Matrix.of fun i j ↦ g i (x j)).det = (Matrix.vandermonde x).det := by
    rw [← Matrix.det_transpose (Matrix.vandermonde x)]
    rfl
  have H (x : Fin n → ℝ) :
      (Matrix.of fun i j ↦ f i (x j)).det * (Matrix.of fun i j ↦ g i (x j)).det =
        noncollidingOUStationaryWeight x := by
    change (Matrix.of fun i j ↦ heatKernel 1 (x j) * (Matrix.of fun i j ↦ g i (x j)) i j).det *
      (Matrix.of fun i j ↦ g i (x j)).det = _
    rw [Matrix.det_mul_row, hG]
    unfold noncollidingOUStationaryWeight
    ring
  simpa only [H] using integrable_det_mul_det_pi volume f g hPair

theorem integral_noncollidingOUStationaryWeight_pos (n : ℕ) :
    0 < ∫ x, noncollidingOUStationaryWeight (n := n) x ∂Measure.pi (fun _ ↦ volume) := by
  rw [integral_pos_iff_support_of_nonneg noncollidingOUStationaryWeight_nonneg
    (integrable_noncollidingOUStationaryWeight n), ← MeasureTheory.volume_pi]
  have hOpen : IsOpen (Function.support (noncollidingOUStationaryWeight (n := n))) :=
    isOpen_ne_fun (continuous_noncollidingOUStationaryWeight n) continuous_const
  refine hOpen.measure_pos _ ⟨fun i ↦ (i.val : ℝ), ?_⟩
  have hMono : StrictMono (fun i : Fin n ↦ (i.val : ℝ)) := by
    intro i j hij
    change (i.val : ℝ) < (j.val : ℝ)
    exact_mod_cast hij
  exact (mul_pos (pow_pos (det_vandermonde_pos _ hMono) 2)
    (Finset.prod_pos fun _ _ ↦ heatKernel_pos one_ne_zero _)).ne'

/-- The normalized finite Gaussian unitary eigenvalue law on labelled configurations. -/
@[expose] noncomputable def noncollidingOUStationaryLaw (n : ℕ) : Measure (Fin n → ℝ) :=
  (Measure.pi fun _ ↦ volume).withDensity fun x ↦ ENNReal.ofReal (noncollidingOUStationaryWeight x /
    (∫ z, noncollidingOUStationaryWeight (n := n) z ∂Measure.pi (fun _ ↦ volume)))

theorem isProbabilityMeasure_noncollidingOUStationaryLaw (n : ℕ) :
    IsProbabilityMeasure (noncollidingOUStationaryLaw n) := by
  constructor
  rw [noncollidingOUStationaryLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((integrable_noncollidingOUStationaryWeight n).div_const _)
      (Filter.Eventually.of_forall fun x ↦ div_nonneg (noncollidingOUStationaryWeight_nonneg x)
        (integral_noncollidingOUStationaryWeight_pos n).le),
    integral_div, div_self (integral_noncollidingOUStationaryWeight_pos n).ne', ENNReal.ofReal_one]

instance (n : ℕ) : IsProbabilityMeasure (noncollidingOUStationaryLaw n) :=
  isProbabilityMeasure_noncollidingOUStationaryLaw n

private theorem det_ornsteinUhlenbeckKernel_detailedBalance {n : ℕ} {r : ℝ} (hr : 0 < r)
    (hr' : r < 1) (x y : Fin n → ℝ) :
    (∏ i, heatKernel 1 (x i)) * (Matrix.of fun i j ↦ ornsteinUhlenbeckKernel r (x i) (y j)).det =
      (∏ i, heatKernel 1 (y i)) * (Matrix.of fun i j ↦ ornsteinUhlenbeckKernel r (y i) (x j)).det := by
  let A (z w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ ornsteinUhlenbeckKernel r (z i) (w j)
  change _ * (A x y).det = _ * (A y x).det
  rw [← Matrix.det_transpose (A y x), ← Matrix.det_mul_column, ← Matrix.det_mul_row]
  congr 1
  ext i j
  exact ornsteinUhlenbeckKernel_detailedBalance hr.le hr' (x i) (y j)

/-- Detailed balance for the labelled noncolliding transition and the
Gaussian unitary eigenvalue weight. -/
theorem noncollidingOUTransitionDensity_detailedBalance {n : ℕ} {r : ℝ}
    (hr : 0 < r) (hr' : r < 1) (x y : Fin n → ℝ) :
    noncollidingOUStationaryWeight x * noncollidingOUTransitionDensity r x y =
      noncollidingOUStationaryWeight y * noncollidingOUTransitionDensity r y x := by
  have h {z w : Fin n → ℝ} (hz : Function.Injective z) :
      noncollidingOUStationaryWeight z * noncollidingOUTransitionDensity r z w =
        ((∏ i, heatKernel 1 (z i)) * (Matrix.of fun i j ↦ ornsteinUhlenbeckKernel r (z i) (w j)).det) *
          ((Matrix.vandermonde z).det * (Matrix.vandermonde w).det) /
          ((n.factorial : ℝ) * ∏ j : Fin n, r^j.val) := by
    have hD := Matrix.det_vandermonde_ne_zero_iff.mpr hz
    have hp : 0 < ∏ j : Fin n, r^j.val := Finset.prod_pos fun _ _ ↦ pow_pos hr _
    have hn : 0 < (n.factorial : ℝ) := by positivity
    unfold noncollidingOUStationaryWeight noncollidingOUTransitionDensity
    field_simp
  by_cases hx : Function.Injective x
  · by_cases hy : Function.Injective y
    · rw [h hx, h hy, det_ornsteinUhlenbeckKernel_detailedBalance hr hr', mul_comm
        (Matrix.vandermonde x).det (Matrix.vandermonde y).det]
    · have hD := not_ne_iff.mp (mt Matrix.det_vandermonde_ne_zero_iff.mp hy)
      simp [noncollidingOUStationaryWeight, noncollidingOUTransitionDensity, hD]
  · have hD := not_ne_iff.mp (mt Matrix.det_vandermonde_ne_zero_iff.mp hx)
    simp [noncollidingOUStationaryWeight, noncollidingOUTransitionDensity, hD]

end HalfSpaceKPZ.Polymer

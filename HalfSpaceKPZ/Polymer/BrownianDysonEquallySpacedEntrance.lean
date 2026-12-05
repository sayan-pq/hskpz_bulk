module

public import HalfSpaceKPZ.Polymer.BrownianDysonRankThreeEntranceBound
public import HalfSpaceKPZ.Polymer.BrownianDysonLamperti

/-! # Collapsing equally spaced Brownian Dyson starts at arbitrary rank -/

noncomputable section
public section

open Filter Finset Matrix Real Set
open scoped ENNReal NNReal Topology Matrix

namespace HalfSpaceKPZ.Polymer

/-- An ordered initial row with every neighboring gap equal to `ε`. -/
@[expose] def brownianDysonEquallySpacedStart {n : ℕ} (ε : ℝ) (i : Fin n) : ℝ := ε*i.val

theorem strictMono_brownianDysonEquallySpacedStart {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    StrictMono (brownianDysonEquallySpacedStart (n := n) ε) := by
  intro i j hij
  exact mul_lt_mul_of_pos_left (by exact_mod_cast (Fin.lt_def.mp hij)) hε

private theorem det_vandermonde_index_eq_factorials (n : ℕ) :
    (Matrix.vandermonde (fun i : Fin n ↦ (i.val:ℝ))).det = ∏ i : Fin n, (i.val.factorial:ℝ) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Matrix.det_vandermonde_id_eq_superFactorial,Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ (i.factorial:ℝ))]
    exact_mod_cast (Nat.prod_range_succ_factorial n).symm

private theorem det_vandermonde_mul (γ : ℝ) {n : ℕ} (y : Fin n → ℝ) :
    (Matrix.vandermonde (fun i ↦ γ*y i)).det = γ^(∑ i : Fin n, i.val)*(Matrix.vandermonde y).det := by
  have he : Matrix.vandermonde (fun i ↦ γ*y i) = Matrix.of (fun i j ↦ γ^j.val*(Matrix.vandermonde y) i j) := by
    ext i j
    simp only [Matrix.vandermonde,Matrix.of_apply,mul_pow]
  rw [he,Matrix.det_mul_row,Finset.prod_pow_eq_pow_sum]

private theorem brownianDeterminantTransition_equallySpaced (T : ℝ≥0) {n : ℕ} (ε : ℝ) (y : Fin n → ℝ) :
    brownianDeterminantTransition T (brownianDysonEquallySpacedStart ε) y =
      (∏ i : Fin n, Real.exp (-(ε*i.val)^2/(2*(T:ℝ)))) *
      (∏ j : Fin n, heatKernel T (y j)) *
      (Matrix.vandermonde (fun j ↦ Real.exp (ε*y j/(T:ℝ)))).det := by
  let A : Matrix (Fin n) (Fin n) ℝ := (Matrix.vandermonde (fun j ↦ Real.exp (ε*y j/(T:ℝ)))).transpose
  let h (j : Fin n) := heatKernel T (y j)
  let e (i : Fin n) := Real.exp (-(ε*i.val)^2/(2*(T:ℝ)))
  have hm : Matrix.of (fun i j : Fin n ↦ heatKernel T (y j-brownianDysonEquallySpacedStart ε i)) =
      Matrix.of (fun i j ↦ e i * (Matrix.of fun i j ↦ h j * A i j) i j) := by
    ext i j
    rw [Matrix.of_apply,heatKernel_sub_factor]
    change e i * (h j * Real.exp (brownianDysonEquallySpacedStart ε i*y j/(T:ℝ))) =
      e i * (h j * (Real.exp (ε*y j/(T:ℝ)))^i.val)
    rw [← Real.exp_natCast_mul]
    congr 3
    unfold brownianDysonEquallySpacedStart
    ring
  unfold brownianDeterminantTransition
  rw [hm,Matrix.det_mul_column,Matrix.det_mul_row]
  unfold A e h
  rw [Matrix.det_transpose]
  ring

/-- At arbitrary rank the actual Doob density factors exactly into the
heat factors and one exponential divided difference per particle pair. -/
theorem brownianDysonTransitionDensity_equallySpaced (T : ℝ≥0) {n : ℕ} (ε : ℝ)
    (y : Fin n → ℝ) :
    brownianDysonTransitionDensity T (brownianDysonEquallySpacedStart ε) y =
      (Matrix.vandermonde y).det/(∏ i : Fin n, (i.val.factorial:ℝ)) *
        (∏ i : Fin n, Real.exp (-(ε*i.val)^2/(2*(T:ℝ)))) *
        (∏ i : Fin n, heatKernel T (y i)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, rankThreeEntranceExpSlope ε (y i/(T:ℝ)) (y j/(T:ℝ))) := by
  let W := (Matrix.vandermonde (fun i : Fin n ↦ Real.exp (ε*y i/(T:ℝ)))).det
  let U := (Matrix.vandermonde (brownianDysonEquallySpacedStart (n := n) ε)).det
  let V := (Matrix.vandermonde y).det
  let S := ∏ i : Fin n, (i.val.factorial:ℝ)
  let E := ∏ i : Fin n, Real.exp (-(ε*i.val)^2/(2*(T:ℝ)))
  let H := ∏ i : Fin n, heatKernel T (y i)
  let P := ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, rankThreeEntranceExpSlope ε (y i/(T:ℝ)) (y j/(T:ℝ))
  have hRatio : W/U = P/S := by
    unfold W U P S
    rw [← det_vandermonde_index_eq_factorials,Matrix.det_vandermonde,Matrix.det_vandermonde,
      Matrix.det_vandermonde,← Finset.prod_div_distrib,← Finset.prod_div_distrib]
    apply prod_congr rfl
    intro i _
    rw [← Finset.prod_div_distrib,← Finset.prod_div_distrib]
    apply prod_congr rfl
    intro j _
    simp only [brownianDysonEquallySpacedStart,rankThreeEntranceExpSlope]
    rw [← mul_sub,div_div]
    simp only [← mul_div_assoc]
  rw [brownianDysonTransitionDensity,brownianDeterminantTransition_equallySpaced]
  change V / U * (E * H * W) = V/S * E * H * P
  calc
    _ = V * E * H * (W/U) := by ring
    _ = _ := by rw [hRatio]; ring

/-- The Lamperti entrance density, restricted to the increasing chamber. -/
@[expose] def brownianDysonOrderedEntranceDensity {n : ℕ} (T : ℝ≥0) (y : Fin n → ℝ) : ℝ≥0∞ :=
  if StrictMono y then ENNReal.ofReal (brownianDysonEntranceDensity T y) else 0

/-- Pointwise convergence of actual strict-start transition densities to
the existing normalized Dyson entrance density, in every finite rank. -/
theorem tendsto_brownianDysonDensity_equallySpaced (T : ℝ≥0) {n : ℕ} (y : Fin n → ℝ) :
    Tendsto (fun ε : ℝ ↦ brownianDysonDensity T (brownianDysonEquallySpacedStart ε) y) (𝓝[>] 0)
      (𝓝 (brownianDysonOrderedEntranceDensity T y)) := by
  by_cases hy : StrictMono y
  · let E (ε : ℝ) := ∏ i : Fin n, Real.exp (-(ε*i.val)^2/(2*(T:ℝ)))
    let H := ∏ i : Fin n, heatKernel T (y i)
    let V := (Matrix.vandermonde y).det
    let S := ∏ i : Fin n, (i.val.factorial:ℝ)
    let D (ε : ℝ) (i j : Fin n) := rankThreeEntranceExpSlope ε (y i/(T:ℝ)) (y j/(T:ℝ))
    let P (ε : ℝ) := ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, D ε i j
    have hE : Tendsto E (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous E := by
        unfold E
        exact continuous_finsetProd _ fun i _ ↦ Real.continuous_exp.comp (by fun_prop)
      have he : E 0 = 1 := by simp [E]
      exact he ▸ hc.continuousAt.continuousWithinAt
    have hD (i j : Fin n) : Tendsto (fun ε ↦ D ε i j) (𝓝[>] 0) (𝓝 (y j/(T:ℝ)-y i/(T:ℝ))) :=
      slope_exp_scaled_diff_limit _ _
    have hP := tendsto_finsetProd (Finset.univ : Finset (Fin n)) fun i _ ↦
      tendsto_finsetProd (Finset.Ioi i) fun j _ ↦ hD i j
    have hPlim : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (y j/(T:ℝ)-y i/(T:ℝ))) =
        ((T:ℝ)^(∑ i : Fin n, i.val))⁻¹*V := by
      rw [← Matrix.det_vandermonde (fun i ↦ y i/(T:ℝ))]
      simp only [div_eq_inv_mul,det_vandermonde_mul,inv_pow,V]
    have hMain : Tendsto (fun ε ↦ V/S * E ε * H * P ε) (𝓝[>] 0)
        (𝓝 (brownianDysonEntranceDensity T y)) := by
      rw [hPlim] at hP
      have hm := (((hE.const_mul (V/S)).mul_const H).mul hP)
      rw [show V/S*1*H*(((T:ℝ)^(∑ i : Fin n, i.val))⁻¹*V) = brownianDysonEntranceDensity T y by
        unfold V S H brownianDysonEntranceDensity
        rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv]
        ring] at hm
      exact hm
    rw [brownianDysonOrderedEntranceDensity,ite_eq_left hy]
    apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hMain).congr'
    apply Eventually.of_forall
    intro ε
    simp only [Function.comp_apply,brownianDysonDensity,ite_eq_left hy]
    exact congrArg ENNReal.ofReal (brownianDysonTransitionDensity_equallySpaced T ε y).symm
  · simpa only [brownianDysonDensity,brownianDysonOrderedEntranceDensity,ite_eq_right hy] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0:ℝ≥0∞)) (𝓝[>] 0) (𝓝 0))

end HalfSpaceKPZ.Polymer

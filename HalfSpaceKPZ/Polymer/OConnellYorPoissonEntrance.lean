module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonIncrement
public import HalfSpaceKPZ.Polymer.OConnellYorPoissonLocalLimit
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix

/-! # Exact Poisson determinant and diffusive normalization for consecutive ranks -/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped Topology NNReal

namespace HalfSpaceKPZ.Polymer

private theorem oyPoissonAtom_sub_natCast_eq_fallingFactorial {r : ℝ≥0} (hr : 0 < r)
    (b i : ℕ) :
    oyPoissonAtom r ((b:ℤ)-(i:ℤ)) =
      ((r:ℝ)^i)⁻¹*(b.descFactorial i:ℝ)*(poissonMeasure r).real {b} := by
  by_cases h : i ≤ b
  · rw [← Int.natCast_sub h,oyPoissonAtom_natCast,poissonMeasure_real_singleton,
      poissonMeasure_real_singleton,pow_sub₀ _ (by exact_mod_cast hr.ne') h]
    have hFact : ((b-i).factorial:ℝ)*(b.descFactorial i:ℝ) = (b.factorial:ℝ) := by
      exact_mod_cast Nat.factorial_mul_descFactorial h
    rw [← hFact]
    have h₁ : ((b-i).factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h₂ : (b.descFactorial i:ℝ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (fun hz ↦ (not_lt_of_ge h) (Nat.descFactorial_eq_zero_iff_lt.mp hz))
    field_simp [h₁,h₂]
  · have hInt : ¬ (0:ℤ) ≤ (b:ℤ)-(i:ℤ) := by omega
    rw [oyPoissonAtom,ite_eq_right hInt,Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge h)]
    simp

/-- A nonintersecting Poisson entrance from consecutive ranks has the
ordinary Vandermonde factor, including the zero extension of backward jumps. -/
theorem det_oyPoissonAtom_consecutiveStart {m : ℕ} {r : ℝ≥0} (hr : 0 < r) (b : Fin m → ℕ) :
    (Matrix.of fun i j : Fin m ↦ oyPoissonAtom r ((b j:ℤ)-(i.val:ℤ))).det =
      (∏ i : Fin m, ((r:ℝ)^i.val)⁻¹) *
        (Matrix.vandermonde fun j : Fin m ↦ (b j:ℝ)).det *
        (∏ j : Fin m, (poissonMeasure r).real {b j}) := by
  let A := Matrix.diagonal fun i : Fin m ↦ ((r:ℝ)^i.val)⁻¹
  let B := Matrix.diagonal fun j : Fin m ↦ (poissonMeasure r).real {b j}
  let K := Matrix.of fun i j : Fin m ↦ (b j |>.descFactorial i.val : ℝ)
  have hMat : (Matrix.of fun i j : Fin m ↦ oyPoissonAtom r ((b j:ℤ)-(i.val:ℤ))) = A*K*B := by
    ext i j
    simp only [A,B,K,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.of_apply]
    exact oyPoissonAtom_sub_natCast_eq_fallingFactorial hr (b j) i
  have hK : K.det = (Matrix.vandermonde fun j : Fin m ↦ (b j:ℝ)).det := by
    rw [← Matrix.det_transpose]
    change (Matrix.of fun i j : Fin m ↦ ((b i).descFactorial j.val:ℝ)).det = _
    simpa only [descPochhammer_eval_eq_descFactorial] using
      (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
        (fun j : Fin m ↦ (b j:ℝ)) (fun i : Fin m ↦ descPochhammer ℝ i.val)
        (fun i ↦ descPochhammer_natDegree ℝ i.val) (fun i ↦ monic_descPochhammer ℝ i.val)).symm
  rw [hMat,Matrix.det_mul,Matrix.det_mul,hK]
  simp only [A,B,Matrix.det_diagonal]

/-- When both sides are consecutive blocks, the Vandermonde is the product
of the factorials of the layer indices. -/
theorem det_oyPoissonAtom_consecutiveBlocks {m : ℕ} {r : ℝ≥0} (hr : 0 < r) (k : ℕ) :
    (Matrix.of fun i j : Fin m ↦ oyPoissonAtom r ((k+j.val:ℕ)-(i.val:ℤ))).det =
      (∏ i : Fin m, ((r:ℝ)^i.val)⁻¹) * (∏ i : Fin m, (i.val.factorial:ℝ)) *
        (∏ j : Fin m, (poissonMeasure r).real {k+j.val}) := by
  rw [det_oyPoissonAtom_consecutiveStart hr (fun j : Fin m ↦ k+j.val)]
  have hV : (Matrix.vandermonde fun j : Fin m ↦ (↑(k+j.val):ℝ)).det = ∏ i : Fin m, (i.val.factorial:ℝ) := by
    rw [show (fun j : Fin m ↦ (↑(k+j.val):ℝ)) = (fun j ↦ (j.val:ℝ)+(k:ℝ)) by funext j; push_cast; ring,
      Matrix.det_vandermonde_add]
    cases m with
    | zero => simp
    | succ n =>
      rw [Matrix.det_vandermonde_id_eq_superFactorial,Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ (i.factorial:ℝ))]
      exact_mod_cast (Nat.prod_range_succ_factorial n).symm
  rw [hV]


/-- The exact nonzero diffusive normalization of the two-consecutive-block
Poisson determinant. The two blocks may be displaced by any fixed diffusive
distance after centering the common Poisson drift. -/
theorem tendsto_det_oyPoissonAtom_consecutiveBlocks {m : ℕ} {t x : ℝ} {k : ℕ → ℕ}
    (ht : 0 < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun N : ℕ ↦
      (∏ i : Fin m, √(N:ℝ)*(N:ℝ)^i.val) *
        (Matrix.of fun i j : Fin m ↦ oyPoissonAtom (((N:ℝ)*t).toNNReal)
          ((k N+j.val:ℕ)-(i.val:ℤ))).det) atTop
      (𝓝 ((∏ i : Fin m, (t^i.val)⁻¹) * (∏ i : Fin m, (i.val.factorial:ℝ)) *
        (heatKernel t.toNNReal x)^m)) := by
  let r (N : ℕ) := ((N:ℝ)*t).toNNReal
  have hN : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hInv := tendsto_inv_atTop_zero.comp hN
  have hInvS := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN)
  have hP (j : Fin m) : Tendsto (fun N : ℕ ↦ √(N:ℝ)*(poissonMeasure (r N)).real {k N+j.val})
      atTop (𝓝 (heatKernel t.toNNReal x)) := by
    have h₁ := hk.add (hInv.const_mul (j.val:ℝ))
    have h₂ := hx.add (hInvS.const_mul (j.val:ℝ))
    apply tendsto_sqrt_mul_poissonMeasure_real_singleton ht
    · simpa only [Function.comp_def,div_eq_mul_inv,← add_mul,Nat.cast_add,mul_zero,add_zero] using h₁
    · simpa only [Function.comp_def,div_eq_mul_inv,← add_mul,add_sub_right_comm,Nat.cast_add,mul_zero,add_zero] using h₂
  have hProd : Tendsto (fun N : ℕ ↦ ∏ j : Fin m, √(N:ℝ)*(poissonMeasure (r N)).real {k N+j.val})
      atTop (𝓝 ((heatKernel t.toNNReal x)^m)) := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using tendsto_finsetProd univ (fun j _ ↦ hP j)
  refine (hProd.const_mul ((∏ i : Fin m, (t^i.val)⁻¹) * (∏ i : Fin m, (i.val.factorial:ℝ)))).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hpos
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hpos
  have hr : 0 < r N := Real.toNNReal_pos.mpr (mul_pos hn ht)
  rw [det_oyPoissonAtom_consecutiveBlocks hr]
  have hScale : (∏ i : Fin m, (N:ℝ)^i.val) * (∏ i : Fin m, ((r N:ℝ)^i.val)⁻¹) =
      ∏ i : Fin m, (t^i.val)⁻¹ := by
    rw [← prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp only [r]
    rw [Real.coe_toNNReal _ (mul_pos hn ht).le,mul_pow,mul_inv,← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hn.ne'),one_mul]
  simp only [Finset.prod_mul_distrib,← hScale]
  ring


private theorem det_vandermonde_center_div {m : ℕ} (v : Fin m → ℝ) (c d : ℝ) :
    (Matrix.vandermonde fun i ↦ (v i-c)/d).det =
      (Matrix.vandermonde v).det*(∏ i : Fin m, (d^i.val)⁻¹) := by
  let D := Matrix.diagonal fun i : Fin m ↦ (d^i.val)⁻¹
  have hM : (Matrix.vandermonde fun i ↦ (v i-c)/d) =
      (Matrix.vandermonde fun i ↦ v i-c)*D := by
    ext i j
    rw [Matrix.mul_diagonal]
    change ((v i-c)/d)^j.val = (v i-c)^j.val*(d^j.val)⁻¹
    rw [div_pow,div_eq_mul_inv]
  rw [hM,Matrix.det_mul,Matrix.det_vandermonde_sub]
  simp only [D,Matrix.det_diagonal]

/-- The entrance determinant for a consecutive microscopic block converges
to a Gaussian product times the Vandermonde of the arbitrary diffusive
terminal coordinates, with its exact one-sided normalization. -/
theorem tendsto_det_oyPoissonAtom_consecutiveStart {m : ℕ} {t : ℝ} {b : ℕ → Fin m → ℕ}
    (ht : 0 < t) (x : Fin m → ℝ)
    (hb : ∀ j, Tendsto (fun N : ℕ ↦ (b N j:ℝ)/N) atTop (𝓝 t))
    (hx : ∀ j, Tendsto (fun N : ℕ ↦ ((b N j:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 (x j))) :
    Tendsto (fun N : ℕ ↦
      (∏ i : Fin m, √(N:ℝ)*(√(N:ℝ))^i.val) *
        (Matrix.of fun i j : Fin m ↦ oyPoissonAtom (((N:ℝ)*t).toNNReal)
          ((b N j:ℤ)-(i.val:ℤ))).det) atTop
      (𝓝 ((∏ i : Fin m, (t^i.val)⁻¹) * (Matrix.vandermonde x).det *
        (∏ j : Fin m, heatKernel t.toNNReal (x j)))) := by
  let r (N : ℕ) := ((N:ℝ)*t).toNNReal
  let z (N : ℕ) (j : Fin m) := ((b N j:ℝ)-(N:ℝ)*t)/√(N:ℝ)
  have hProd : Tendsto (fun N : ℕ ↦ ∏ j : Fin m, √(N:ℝ)*(poissonMeasure (r N)).real {b N j})
      atTop (𝓝 (∏ j : Fin m, heatKernel t.toNNReal (x j))) :=
    tendsto_finsetProd univ fun j _ ↦ tendsto_sqrt_mul_poissonMeasure_real_singleton ht (hb j) (hx j)
  have hC : Continuous (fun v : Fin m → ℝ ↦ (Matrix.vandermonde v).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    exact (continuous_apply i).pow j.val
  have hV : Tendsto (fun N ↦ (Matrix.vandermonde (z N)).det) atTop (𝓝 (Matrix.vandermonde x).det) :=
    hC.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hx)
  refine ((hV.const_mul (∏ i : Fin m, (t^i.val)⁻¹)).mul hProd).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hpos
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hpos
  have hr : 0 < r N := Real.toNNReal_pos.mpr (mul_pos hn ht)
  rw [det_oyPoissonAtom_consecutiveStart hr]
  have hZ : (Matrix.vandermonde (z N)).det =
      (Matrix.vandermonde fun i : Fin m ↦ (b N i:ℝ)).det * (∏ i : Fin m, (((√(N:ℝ))^i.val))⁻¹) :=
    det_vandermonde_center_div (fun i : Fin m ↦ (b N i:ℝ)) _ _
  have hScale : (∏ i : Fin m, (√(N:ℝ))^i.val) * (∏ i : Fin m, ((r N:ℝ)^i.val)⁻¹) =
      (∏ i : Fin m, ((√(N:ℝ))^i.val)⁻¹) * (∏ i : Fin m, (t^i.val)⁻¹) := by
    rw [← prod_mul_distrib,← prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have htN : ((r N:ℝ)^i.val) = (√(N:ℝ))^i.val*((√(N:ℝ))^i.val*t^i.val) := by
      rw [show (r N:ℝ) = (N:ℝ)*t from Real.coe_toNNReal _ (mul_pos hn ht).le]
      calc
        _ = (N:ℝ)^i.val*t^i.val := mul_pow _ _ _
        _ = (√(N:ℝ)*√(N:ℝ))^i.val*t^i.val := by rw [Real.mul_self_sqrt hn.le]
        _ = _ := by rw [mul_pow,mul_assoc]
    simp only [htN,mul_inv,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (sqrt_pos.mpr hn).ne'),one_mul]
  simp only [hZ,Finset.prod_mul_distrib]
  calc
    _ = (∏ i : Fin m, (t^i.val)⁻¹) * (∏ i : Fin m, ((√(N:ℝ))^i.val)⁻¹) *
        (Matrix.vandermonde fun i : Fin m ↦ (b N i:ℝ)).det *
        (∏ i : Fin m, √(N:ℝ)) * (∏ j : Fin m, (poissonMeasure (r N)).real {b N j}) := by ring
    _ = _ := by rw [mul_comm (∏ i : Fin m, (t^i.val)⁻¹),← hScale]; ring

end HalfSpaceKPZ.Polymer

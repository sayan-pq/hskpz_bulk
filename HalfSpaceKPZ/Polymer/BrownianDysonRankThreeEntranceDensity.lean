module

public import HalfSpaceKPZ.Polymer.BrownianDysonKernel
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Explicit rank-three entrance density from collapsing starts -/

noncomputable section
public section

open Filter Finset Matrix Real Set
open scoped ENNReal Matrix NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Equally spaced ordered starting coordinates, collapsing to the origin. -/
@[expose] def brownianDysonRankThreeStart (ε : ℝ) (i : Fin 3) : ℝ := ε*i.val

theorem strictMono_brownianDysonRankThreeStart {ε : ℝ} (hε : 0 < ε) :
    StrictMono (brownianDysonRankThreeStart ε) := by
  intro i j hij
  exact mul_lt_mul_of_pos_left (by exact_mod_cast (Fin.lt_def.mp hij)) hε

theorem det_vandermonde_three (y : Fin 3 → ℝ) :
    (Matrix.vandermonde y).det = (y 1-y 0)*(y 2-y 0)*(y 2-y 1) := by
  rw [Matrix.det_fin_three]
  norm_num [Matrix.vandermonde]
  ring

theorem heatKernel_sub_factor (T : ℝ≥0) (x y : ℝ) :
    heatKernel T (y-x) = Real.exp (-x^2/(2*(T:ℝ))) *
      (heatKernel T y * Real.exp (x*y/(T:ℝ))) := by
  simp only [heatKernel_apply]
  have he : -(y-x)^2/(2*(T:ℝ)) = -x^2/(2*(T:ℝ))+((-y^2/(2*(T:ℝ)))+x*y/(T:ℝ)) := by
    by_cases h : (T:ℝ) = 0
    · simp [h]
    · field_simp
      ring
  rw [he,Real.exp_add,Real.exp_add]
  ring

private theorem brownianDeterminantTransition_rankThreeStart (T : ℝ≥0) (ε : ℝ) (y : Fin 3 → ℝ) :
    brownianDeterminantTransition T (brownianDysonRankThreeStart ε) y =
      (∏ i : Fin 3, Real.exp (-(ε*i.val)^2/(2*(T:ℝ)))) *
      (∏ j : Fin 3, heatKernel T (y j)) *
      (Matrix.vandermonde (fun j ↦ Real.exp (ε*y j/(T:ℝ)))).det := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := (Matrix.vandermonde (fun j ↦ Real.exp (ε*y j/(T:ℝ)))).transpose
  let h (j : Fin 3) := heatKernel T (y j)
  let e (i : Fin 3) := Real.exp (-(ε*i.val)^2/(2*(T:ℝ)))
  have hm : Matrix.of (fun i j : Fin 3 ↦ heatKernel T (y j-brownianDysonRankThreeStart ε i)) =
      Matrix.of (fun i j ↦ e i * (Matrix.of fun i j ↦ h j * A i j) i j) := by
    ext i j
    rw [Matrix.of_apply,heatKernel_sub_factor]
    change e i * (h j * Real.exp (brownianDysonRankThreeStart ε i*y j/(T:ℝ))) =
      e i * (h j * (Real.exp (ε*y j/(T:ℝ)))^i.val)
    rw [← Real.exp_natCast_mul]
    congr 3
    unfold brownianDysonRankThreeStart
    ring
  unfold brownianDeterminantTransition
  rw [hm,Matrix.det_mul_column,Matrix.det_mul_row]
  unfold A e h
  rw [Matrix.det_transpose]
  ring

theorem slope_exp_scaled_diff_limit (u v : ℝ) :
    Tendsto (fun ε : ℝ ↦ (Real.exp (ε*v)-Real.exp (ε*u))/ε) (𝓝[>] 0) (𝓝 (v-u)) := by
  have h (x : ℝ) : HasDerivAt (fun ε : ℝ ↦ Real.exp (ε*x)) x 0 := by
    have he := ((hasDerivAt_id (0:ℝ)).mul_const x).exp
    simpa using he
  have h' := ((h v).sub (h u)).tendsto_slope_zero_right
  simpa [div_eq_mul_inv,mul_comm] using h'

/-- The normalized exponential divided difference in the rank-three transition. -/
@[expose] def rankThreeEntranceExpSlope (ε u v : ℝ) : ℝ :=
  (Real.exp (ε*v)-Real.exp (ε*u))/ε

/-- The Gaussian factors and the three exponential divided differences
give the exact transition density along an equally spaced starting row. -/
theorem brownianDysonTransitionDensity_rankThreeStart (T : ℝ≥0) {ε : ℝ} (hε : ε ≠ 0)
    (y : Fin 3 → ℝ) :
    let D (i j : Fin 3) := rankThreeEntranceExpSlope ε (y i/(T:ℝ)) (y j/(T:ℝ))
    (brownianDysonTransitionDensity T (brownianDysonRankThreeStart ε) y) =
      (Matrix.vandermonde y).det / 2 *
        (∏ i : Fin 3, Real.exp (-(ε*i.val)^2/(2*(T:ℝ)))) *
        (∏ i, heatKernel T (y i)) * (D 0 1 * D 0 2 * D 1 2) := by
  dsimp only [rankThreeEntranceExpSlope]
  rw [brownianDysonTransitionDensity,brownianDeterminantTransition_rankThreeStart]
  rw [det_vandermonde_three (brownianDysonRankThreeStart ε),det_vandermonde_three (fun j ↦ Real.exp (ε*y j/(T:ℝ)))]
  simp only [brownianDysonRankThreeStart,Fin.val_zero,Fin.val_one,Fin.val_two,Nat.cast_zero,Nat.cast_one,
    Nat.cast_ofNat,mul_zero,mul_one,sub_zero]
  simp only [← mul_div_assoc]
  field_simp
  ring

/-- The rank-three zero-row entrance density with respect to Lebesgue
measure on the increasing chamber. -/
@[expose] def brownianDysonRankThreeEntranceDensity (T : ℝ≥0) (y : Fin 3 → ℝ) : ℝ≥0∞ :=
  if StrictMono y then ENNReal.ofReal
    (((Matrix.vandermonde y).det^2 / (2*(T:ℝ)^3)) * ∏ i, heatKernel T (y i)) else 0

/-- Pointwise entrance density obtained from the actual normalized Dyson
transition along the strictly ordered equally spaced start. -/
theorem tendsto_brownianDysonDensity_rankThreeStart {T : ℝ≥0} (hT : 0 < T) (y : Fin 3 → ℝ) :
    Tendsto (fun ε : ℝ ↦ brownianDysonDensity T (brownianDysonRankThreeStart ε) y) (𝓝[>] 0)
      (𝓝 (brownianDysonRankThreeEntranceDensity T y)) := by
  by_cases hy : StrictMono y
  · let E (ε : ℝ) := ∏ i : Fin 3, Real.exp (-(ε*i.val)^2/(2*(T:ℝ)))
    let H := ∏ i, heatKernel T (y i)
    let V := (Matrix.vandermonde y).det
    let D (ε : ℝ) (i j : Fin 3) := rankThreeEntranceExpSlope ε (y i/(T:ℝ)) (y j/(T:ℝ))
    have hE : Tendsto E (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous E := by
        unfold E
        exact continuous_finsetProd _ fun i _ ↦ Real.continuous_exp.comp (by fun_prop)
      have he : E 0 = 1 := by simp [E]
      exact he ▸ hc.continuousAt.continuousWithinAt
    have hD (i j : Fin 3) : Tendsto (fun ε ↦ D ε i j) (𝓝[>] 0) (𝓝 ((y j-y i)/(T:ℝ))) := by
      rw [sub_div]
      exact slope_exp_scaled_diff_limit _ _
    have hMain : Tendsto (fun ε ↦ V/2 * E ε * H * (D ε 0 1*D ε 0 2*D ε 1 2))
        (𝓝[>] 0) (𝓝 (V^2/(2*(T:ℝ)^3)*H)) := by
      have hd := ((hD 0 1).mul (hD 0 2)).mul (hD 1 2)
      have h := (((hE.const_mul (V/2)).mul_const H).mul hd)
      rw [show V/2*1*H * ((y 1-y 0)/(T:ℝ)*((y 2-y 0)/(T:ℝ))*((y 2-y 1)/(T:ℝ))) =
          V^2/(2*(T:ℝ)^3)*H from by
        have hT' : (T:ℝ) ≠ 0 := (NNReal.coe_pos.mpr hT).ne'
        unfold V
        rw [det_vandermonde_three]
        field_simp] at h
      exact h
    rw [brownianDysonRankThreeEntranceDensity,ite_eq_left hy]
    apply ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp hMain).congr' ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : ε ≠ 0 := (show 0 < ε from hε).ne'
      simp only [Function.comp_apply,brownianDysonDensity,ite_eq_left hy]
      congr 1
      exact (brownianDysonTransitionDensity_rankThreeStart T hε' y).symm
  · simp only [brownianDysonDensity,brownianDysonRankThreeEntranceDensity,ite_eq_right hy]
    exact tendsto_const_nhds

end HalfSpaceKPZ.Polymer

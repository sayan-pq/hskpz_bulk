import SixVertexJams.NewtonExponentialPositive
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The normalized Karlin–McGregor heat determinant

The two Vandermonde factors are removed in Newton coordinates, giving
a jointly continuous function even at coordinate collisions.
-/

namespace SixVertexJams.Dyson

open Matrix Set Finset ProbabilityTheory Filter
open scoped BigOperators Topology

noncomputable section

/-- Standard scalar Brownian transition density. -/
def heatDensity (t x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-x ^ 2 / (2 * t))

theorem heatDensity_eq_gaussianPDFReal {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    heatDensity t x = gaussianPDFReal 0 t.toNNReal x := by
  rw [heatDensity, gaussianPDFReal, Real.coe_toNNReal _ ht, sub_zero]

def heatMatrix {n : ℕ} (t : ℝ) (x y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => heatDensity t (y j - x i)

def heatGauge (t x : ℝ) : ℝ := Real.exp (-x ^ 2 / (2 * t))

def heatCommon (t : ℝ) : ℝ := (Real.sqrt (2 * Real.pi * t))⁻¹

/-- Continuous extension of the Gaussian determinant divided by the two Vandermondes. -/
def normalizedHeatKernel {n : ℕ} (t : ℝ) (x y : Fin n → ℝ) : ℝ :=
  (∏ i, heatCommon t * heatGauge t (x i)) *
    (Newton.exponentialMatrix t⁻¹ x y).det * (∏ j, heatGauge t (y j))

theorem heatMatrix_factor {n : ℕ} {t : ℝ} (ht : t ≠ 0) (x y : Fin n → ℝ) :
    heatMatrix t x y = diagonal (fun i => heatCommon t * heatGauge t (x i)) *
      (Matrix.of fun i j => Real.exp (t⁻¹ * x i * y j)) *
      diagonal (fun j => heatGauge t (y j)) := by
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply,
    heatMatrix, heatGauge, heatDensity, heatCommon]
  let A := (Real.sqrt (2 * Real.pi * t))⁻¹
  let p := -x i ^ 2 / (2 * t)
  let q := t⁻¹ * x i * y j
  let r := -y j ^ 2 / (2 * t)
  change A * Real.exp (-(y j - x i) ^ 2 / (2 * t)) = (A * Real.exp p * Real.exp q) * Real.exp r
  rw [show A * Real.exp p * Real.exp q * Real.exp r = A * (Real.exp p * (Real.exp q * Real.exp r)) by ring,
    ← Real.exp_add, ← Real.exp_add]
  apply congrArg (fun z : ℝ => A * Real.exp z)
  unfold p q r
  field_simp [ht]
  ring

theorem det_heatMatrix_eq_vandermonde {n : ℕ} {t : ℝ} (ht : t ≠ 0) (x y : Fin n → ℝ) :
    (heatMatrix t x y).det =
      (Matrix.vandermonde x).det * (Matrix.vandermonde y).det * normalizedHeatKernel t x y := by
  rw [heatMatrix_factor ht, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    ← Newton.det_exponentialMatrix_evaluation]
  unfold normalizedHeatKernel
  ring

theorem normalizedHeatKernel_eq_det_div {n : ℕ} {t : ℝ} (ht : t ≠ 0) {x y : Fin n → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) :
    normalizedHeatKernel t x y =
      (heatMatrix t x y).det / ((Matrix.vandermonde x).det * (Matrix.vandermonde y).det) := by
  have hx' := Matrix.det_vandermonde_ne_zero_iff.mpr hx.injective
  have hy' := Matrix.det_vandermonde_ne_zero_iff.mpr hy.injective
  apply (eq_div_iff (mul_ne_zero hx' hy')).mpr
  rw [det_heatMatrix_eq_vandermonde ht]
  ring

set_option maxHeartbeats 2000000 in
/-- Joint continuity in positive time and all real endpoint vectors. -/
theorem continuousOn_normalizedHeatKernel {n : ℕ} :
    ContinuousOn (fun z : ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
      normalizedHeatKernel z.1 z.2.1 z.2.2) {z | 0 < z.1} := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  unfold normalizedHeatKernel
  have ht : z.1 ≠ 0 := (show 0 < z.1 from hz).ne'
  have h₀ : ContinuousAt (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
      heatCommon p.1) z := by
    unfold heatCommon
    apply ContinuousAt.inv₀
    · fun_prop
    · exact (Real.sqrt_pos.mpr (by have := show 0 < z.1 from hz; positivity)).ne'
  have h₁ (f : (ℝ × (Fin n → ℝ) × (Fin n → ℝ)) → ℝ) (hf : ContinuousAt f z) :
      ContinuousAt (fun p => heatGauge p.1 (f p)) z := by
    have hNumerator : ContinuousAt (fun p => -(f p ^ 2)) z := (hf.fun_pow _).fun_neg
    have hDenominator : ContinuousAt (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => 2 * p.1) z := by
      fun_prop
    exact Real.continuous_exp.continuousAt.comp
      (hNumerator.div hDenominator (mul_ne_zero two_ne_zero ht))
  have hE : ContinuousAt (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
      (Newton.exponentialMatrix p.1⁻¹ p.2.1 p.2.2).det) z := by
    have hD : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => A.det) := continuous_id.matrix_det
    have hP : ContinuousAt (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => (p.1⁻¹, p.2)) z :=
      (continuous_fst.continuousAt.inv₀ ht).prodMk continuous_snd.continuousAt
    let F : (ℝ × (Fin n → ℝ) × (Fin n → ℝ)) → Matrix (Fin n) (Fin n) ℝ :=
      fun w => Newton.exponentialMatrix w.1 w.2.1 w.2.2
    have hF : Continuous F := Newton.continuous_exponentialMatrix
    have hDF : Continuous (fun w => (F w).det) := hD.comp hF
    let P (p : ℝ × (Fin n → ℝ) × (Fin n → ℝ)) := (p.1⁻¹, p.2)
    change ContinuousAt ((fun w => (F w).det) ∘ P) z
    exact (hDF.continuousAt (x := P z)).comp hP
  have hX : ContinuousAt (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
      ∏ i, heatCommon p.1 * heatGauge p.1 (p.2.1 i)) z := by
    have hEval (i : Fin n) : Continuous (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
        p.2.1 i) :=
      (continuous_apply i).comp (continuous_fst.comp continuous_snd)
    have hEach (i : Fin n) : ContinuousAt (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
        heatCommon p.1 * heatGauge p.1 (p.2.1 i)) z :=
      h₀.mul (h₁ _ (hEval i).continuousAt)
    exact tendsto_finsetProd Finset.univ (fun i _ => hEach i)
  have hY : ContinuousAt (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
      ∏ j, heatGauge p.1 (p.2.2 j)) z := by
    have hEval (j : Fin n) : Continuous (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
        p.2.2 j) :=
      (continuous_apply j).comp (continuous_snd.comp continuous_snd)
    have hEach (j : Fin n) : ContinuousAt (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
        heatGauge p.1 (p.2.2 j)) z := h₁ _ (hEval j).continuousAt
    exact tendsto_finsetProd Finset.univ (fun j _ => hEach j)
  exact (hX.mul hE).mul hY

theorem continuous_normalizedHeatKernel_endpoints {n : ℕ} {t : ℝ} (ht : 0 < t) :
    Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) => normalizedHeatKernel t z.1 z.2) := by
  let X := (Fin n → ℝ) × (Fin n → ℝ)
  let G (z : ℝ × X) := normalizedHeatKernel z.1 z.2.1 z.2.2
  have h : ContinuousOn G {z | 0 < z.1} := continuousOn_normalizedHeatKernel (n := n)
  have hOpen : IsOpen {w : ℝ × X | 0 < w.1} := isOpen_lt continuous_const continuous_fst
  apply continuous_iff_continuousAt.mpr
  intro z
  have hz : (t, z) ∈ {w : ℝ × X | 0 < w.1} := ht
  have hC : ContinuousAt G (t, z) := (h (t, z) hz).continuousAt (hOpen.mem_nhds hz)
  have hF : Continuous (fun z : X => (t, z)) := continuous_const.prodMk continuous_id
  exact hC.comp hF.continuousAt

theorem continuous_vandermonde_det {n : ℕ} :
    Continuous (fun z : Fin n → ℝ => (Matrix.vandermonde z).det) := by
  have h : Continuous (fun z : Fin n → ℝ => Matrix.vandermonde z) := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply i).pow j.val
  exact h.matrix_det

theorem tendsto_normalizedHeatKernel_endpoints {n : ℕ} {α : Type*} {l : Filter α}
    {t : ℝ} (ht : 0 < t) {x y : α → Fin n → ℝ} {a b : Fin n → ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) :
    Tendsto (fun k => normalizedHeatKernel t (x k) (y k)) l (𝓝 (normalizedHeatKernel t a b)) := by
  have hC : ContinuousAt (fun z : (Fin n → ℝ) × (Fin n → ℝ) => normalizedHeatKernel t z.1 z.2) (a, b) :=
    (continuous_normalizedHeatKernel_endpoints ht).continuousAt
  have h := hC.tendsto.comp (hx.prodMk_nhds hy)
  exact h

theorem normalizedHeatKernel_nonneg {n : ℕ} {t : ℝ} (ht : 0 < t) (x y : Fin n → ℝ)
    (hx : Monotone x) (hy : Monotone y) : 0 ≤ normalizedHeatKernel t x y := by
  have h := Newton.det_exponentialMatrix_nonneg_of_mono (inv_pos.mpr ht) x y hx hy
  have h₀ : 0 < heatCommon t := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hG (u : ℝ) : 0 < heatGauge t u := Real.exp_pos _
  unfold normalizedHeatKernel
  exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg h₀.le (hG _).le) h)
    (Finset.prod_nonneg fun _ _ => (hG _).le)

theorem normalizedHeatKernel_pos_of_strictMono {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y) :
    0 < normalizedHeatKernel t x y := by
  have h := Newton.det_exponentialMatrix_pos_of_strictMono (inv_pos.mpr ht) x y hx hy
  have h₀ : 0 < heatCommon t := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hG (u : ℝ) : 0 < heatGauge t u := Real.exp_pos _
  unfold normalizedHeatKernel
  exact mul_pos (mul_pos (Finset.prod_pos fun _ _ => mul_pos h₀ (hG _)) h)
    (Finset.prod_pos fun _ _ => hG _)

theorem normalizedHeatKernel_zero_right_pos {n : ℕ} {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) :
    0 < normalizedHeatKernel t x (fun _ => 0) := by
  have h := Newton.det_exponentialMatrix_zero_right_pos (inv_pos.mpr ht) x
  have h₀ : 0 < heatCommon t := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hG (u : ℝ) : 0 < heatGauge t u := Real.exp_pos _
  unfold normalizedHeatKernel
  exact mul_pos (mul_pos (Finset.prod_pos fun _ _ => mul_pos h₀ (hG _)) h)
    (Finset.prod_pos fun _ _ => hG _)

theorem normalizedHeatKernel_swap {n : ℕ} (t : ℝ) (x y : Fin n → ℝ) :
    normalizedHeatKernel t y x = normalizedHeatKernel t x y := by
  unfold normalizedHeatKernel
  rw [Newton.det_exponentialMatrix_swap, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

end

end SixVertexJams.Dyson

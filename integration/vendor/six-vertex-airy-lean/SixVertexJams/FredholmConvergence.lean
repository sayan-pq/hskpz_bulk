import SixVertexJams.AiryFredholmBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dominated convergence for the Fredholm series
-/

namespace SixVertexJams.Airy

open Set Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

def kernelDeterminant {E : Type*} (K : E × E → ℝ) (n : ℕ) (z : Fin n → E) : ℝ :=
  (Matrix.of fun i j : Fin n => K (z i, z j)).det

def fredholmSeries {E : Type*} [MeasurableSpace E] (μ : Measure E) (K : E × E → ℝ) : ℝ :=
  ∑' n : ℕ, (-1 : ℝ) ^ n * ((∫ z, kernelDeterminant K n z
    ∂Measure.pi (fun _ : Fin n => μ)) / (n.factorial : ℝ))

theorem measurable_kernelDeterminant {E : Type*} [MeasurableSpace E] {K : E × E → ℝ}
    (hK : Measurable K) (n : ℕ) : Measurable (kernelDeterminant K n) := by
  unfold kernelDeterminant
  simp only [Matrix.det_apply', Matrix.of_apply]
  apply Finset.measurable_fun_sum
  intro σ _
  apply measurable_const.mul
  apply Finset.measurable_fun_prod
  intro j _
  exact hK.comp ((measurable_pi_apply (σ j)).prodMk (measurable_pi_apply j))

/-- Pointwise kernel convergence under a common square-integrable product
envelope implies convergence of the full Fredholm series. -/
theorem fredholmSeries_tendsto_of_product_bound {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] (K : ℕ → E × E → ℝ) (L : E × E → ℝ)
    (hK : ∀ j, Measurable (K j)) (v : E → ℝ) (hv : Measurable v)
    (hvPos : ∀ x, 0 < v x) (hvSq : Integrable (fun x => v x ^ 2) μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hBd : ∀ j x y, |K j (x, y)| ≤ C * v x * v y)
    (hLim : ∀ x y, Tendsto (fun j => K j (x, y)) atTop (𝓝 (L (x, y)))) :
    Tendsto (fun j => fredholmSeries μ (K j)) atTop (𝓝 (fredholmSeries μ L)) := by
  let W (x : E) := ENNReal.ofReal (v x ^ 2)
  have hW : Measurable W := ENNReal.measurable_ofReal.comp (hv.pow_const _)
  let a := ∫⁻ x, W x ∂μ
  have ha : a < ∞ := by
    have hf := hvSq.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_enorm] at hf
    simpa only [W, Real.enorm_eq_ofReal (sq_nonneg _)] using hf
  let b := C * a.toReal
  have hb : 0 ≤ b := mul_nonneg hC ENNReal.toReal_nonneg
  let B (n : ℕ) (z : Fin n → E) := (Real.sqrt n * C) ^ n * ∏ i, v (z i) ^ 2
  have hBnon (n : ℕ) (z : Fin n → E) : 0 ≤ B n z := by
    exact mul_nonneg (pow_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC) _)
      (Finset.prod_nonneg fun _ _ => sq_nonneg _)
  have hm (n : ℕ) : Measurable (B n) :=
    measurable_const.mul (Finset.measurable_fun_prod _ fun i _ => (hv.comp (measurable_pi_apply i)).pow_const _)
  have hLin (n : ℕ) :
      (∫⁻ z, ENNReal.ofReal (B n z) ∂Measure.pi (fun _ : Fin n => μ)) =
        ENNReal.ofReal ((Real.sqrt n * b) ^ n) := by
    let c := ENNReal.ofReal ((Real.sqrt n * C) ^ n)
    have he (z : Fin n → E) : ENNReal.ofReal (B n z) = c * ∏ i, W (z i) := by
      unfold B c W
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg (fun _ _ => sq_nonneg _)]
    simp_rw [he]
    let F (z : Fin n → E) := ∏ i, W (z i)
    have hF : Measurable F := Finset.measurable_fun_prod _ fun i _ => hW.comp (measurable_pi_apply i)
    change (∫⁻ z, c * F z ∂Measure.pi (fun _ : Fin n => μ)) = _
    rw [lintegral_const_mul c hF]
    change c * (∫⁻ z : Fin n → E, ∏ i, W (z i) ∂Measure.pi (fun _ : Fin n => μ)) = _
    rw [lintegral_pi_fin_prod μ hW n]
    change c * a ^ n = _
    rw [← ENNReal.ofReal_toReal ha.ne, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
    dsimp only [c, b]
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_assoc]
  have hInt (n : ℕ) : Integrable (B n) (Measure.pi (fun _ : Fin n => μ)) := by
    refine ⟨(hm n).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simp_rw [Real.enorm_eq_ofReal (hBnon n _)]
    rw [hLin]
    exact ENNReal.ofReal_lt_top
  have hDom (n j : ℕ) (z : Fin n → E) : ‖kernelDeterminant (K j) n z‖ ≤ B n z := by
    change |(Matrix.of (fun i k : Fin n => K j (z i, z k))).det| ≤ _
    exact abs_det_le_of_product_bound _ (fun i => v (z i)) (fun i => hvPos (z i)) hC
      (fun i k => hBd j (z i) (z k))
  have hIntegralDom (n : ℕ) :
      (∫ z, B n z ∂Measure.pi (fun _ : Fin n => μ)) = (Real.sqrt n * b) ^ n := by
    have h := ofReal_integral_eq_lintegral_ofReal (hInt n) (ae_of_all _ (hBnon n))
    rw [hLin] at h
    have hnon : 0 ≤ ∫ z, B n z ∂Measure.pi (fun _ : Fin n => μ) :=
      integral_nonneg (hBnon n)
    exact (ENNReal.ofReal_eq_ofReal_iff hnon (by positivity)).mp h
  have hTerm (n j : ℕ) :
      ‖(-1 : ℝ) ^ n * ((∫ z, kernelDeterminant (K j) n z
        ∂Measure.pi (fun _ : Fin n => μ)) / (n.factorial : ℝ))‖ ≤
        (Real.sqrt n * b) ^ n / (n.factorial : ℝ) := by
    have hFi : Integrable (kernelDeterminant (K j) n) (Measure.pi (fun _ : Fin n => μ)) :=
      (hInt n).mono' (measurable_kernelDeterminant (hK j) n).aestronglyMeasurable (ae_of_all _ (hDom n j))
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div,
      abs_of_nonneg (Nat.cast_nonneg n.factorial : (0 : ℝ) ≤ n.factorial)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [← Real.norm_eq_abs, ← hIntegralDom n]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono hFi.norm (hInt n) (hDom n j))
  have hConverge (n : ℕ) :
      Tendsto (fun j => ∫ z, kernelDeterminant (K j) n z ∂Measure.pi (fun _ : Fin n => μ)) atTop
        (𝓝 (∫ z, kernelDeterminant L n z ∂Measure.pi (fun _ : Fin n => μ))) := by
    apply tendsto_integral_of_dominated_convergence (B n)
      (fun j => (measurable_kernelDeterminant (hK j) n).aestronglyMeasurable) (hInt n)
      (fun j => ae_of_all _ (hDom n j))
    refine ae_of_all _ fun z => ?_
    have hMat : Tendsto (fun j => Matrix.of (fun i k : Fin n => K j (z i, z k))) atTop
        (𝓝 (Matrix.of (fun i k : Fin n => L (z i, z k)))) :=
      tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => hLim (z i) (z k)
    have hD : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => A.det) := continuous_id.matrix_det
    exact hD.continuousAt.tendsto.comp hMat
  unfold fredholmSeries
  apply tendsto_tsum_of_dominated_convergence (summable_fredholmMajorant hb)
  · intro n
    have h := (hConverge n).div_const (n.factorial : ℝ)
    exact h.const_mul ((-1 : ℝ) ^ n)
  · exact Eventually.of_forall fun j n => hTerm n j

/-- The same convergence criterion when the common envelope holds
eventually along the sequence. -/
theorem fredholmSeries_tendsto_of_eventually_product_bound {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] (K : ℕ → E × E → ℝ) (L : E × E → ℝ)
    (hK : ∀ j, Measurable (K j)) (v : E → ℝ) (hv : Measurable v)
    (hvPos : ∀ x, 0 < v x) (hvSq : Integrable (fun x => v x ^ 2) μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hBd : ∀ᶠ j in atTop, ∀ x y, |K j (x, y)| ≤ C * v x * v y)
    (hLim : ∀ x y, Tendsto (fun j => K j (x, y)) atTop (𝓝 (L (x, y)))) :
    Tendsto (fun j => fredholmSeries μ (K j)) atTop (𝓝 (fredholmSeries μ L)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hBd
  let K' (j : ℕ) : E × E → ℝ := if N ≤ j then K j else 0
  have hK' (j : ℕ) : Measurable (K' j) := by
    by_cases hj : N ≤ j
    · simpa only [K',if_pos hj] using hK j
    · change Measurable (if N ≤ j then K j else 0)
      rw [if_neg hj]
      exact measurable_const
  have hB' (j : ℕ) (x y : E) : |K' j (x,y)| ≤ C*v x*v y := by
    by_cases hj : N ≤ j
    · simpa only [K',if_pos hj] using hN j hj x y
    · simp only [K',if_neg hj,Pi.zero_apply,abs_zero]
      exact mul_nonneg (mul_nonneg hC (hvPos x).le) (hvPos y).le
  have hT (x y : E) : Tendsto (fun j => K' j (x,y)) atTop (𝓝 (L (x,y))) := by
    refine (hLim x y).congr' ?_
    exact (eventually_ge_atTop N).mono fun j hj => by simp [K',hj]
  refine (fredholmSeries_tendsto_of_product_bound μ K' L hK' v hv hvPos hvSq hC hB' hT).congr' ?_
  exact (eventually_ge_atTop N).mono fun j hj => by simp [K',hj]

end

end SixVertexJams.Airy

module

public import HalfSpaceKPZ.Probability.SHEChaos
public import HalfSpaceKPZ.Probability.PositivityUpgrade
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity

/-! # Stability of the coupled SHE under convergence of deterministic kernels -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
variable {p : ι → ℝ → ℝ → ℝ → ℝ} {q : ℝ → ℝ → ℝ → ℝ}

omit [l.IsCountablyGenerated] in
private theorem tendsto_kernelChain_of_pointwise
    (h : ∀ d x y, 0 < d → Tendsto (fun i ↦ p i d x y) l (𝓝 (q d x y)))
    (n : ℕ) (a b : SpaceTime) (hab : a.2 < b.2) (z : Fin n → SpaceTime) :
    Tendsto (fun i ↦ kernelChain (p i) n a b z) l (𝓝 (kernelChain q n a b z)) := by
  induction n generalizing a b with
  | zero => exact h _ _ _ (sub_pos.mpr hab)
  | succ n ih =>
    by_cases hz : (z 0).2 ∈ Ioo a.2 b.2
    · simpa only [kernelChain, ite_eq_left hz] using
        (h ((z 0).2 - a.2) a.1 (z 0).1 (sub_pos.mpr hz.1)).mul
          (ih (z 0) b hz.2 (z ∘ Fin.succ))
    · simpa only [kernelChain, ite_eq_right hz] using tendsto_const_nhds (x := (0 : ℝ))

private def GaussianKernelBound.withConstant {p₀ : ℝ → ℝ → ℝ → ℝ} {T C : ℝ}
    (h : GaussianKernelBound p₀ T) (hC : 0 ≤ C) (h₀ : h.constant ≤ C) : GaussianKernelBound p₀ T :=
  { h with
    constant := C
    constant_nonneg := hC
    le_mul_full := fun d x y hd hdT ↦ (h.le_mul_full d x y hd hdT).trans
      (mul_le_mul_of_nonneg_right h₀ (heatKernel_nonneg _ _)) }

private theorem kernelChain_le_uniform {p₀ : ℝ → ℝ → ℝ → ℝ} {a b : SpaceTime}
    (hab : a.2 < b.2) (h : GaussianKernelBound p₀ (b.2 - a.2)) {C : ℝ}
    (hC : 0 ≤ C) (h₀ : h.constant ≤ C) (n : ℕ) (z : Fin n → SpaceTime) :
    kernelChain p₀ n a b z ≤ C ^ (n + 1) * kernelChain fullChainKernel n a b z := by
  let h' := h.withConstant hC h₀
  exact kernelChain_le_pow_mul_full hC h'.nonneg h'.le_mul_full hab le_rfl z

private theorem tendsto_kernelChainTest_of_pointwise {a b : SpaceTime} (hab : a.2 < b.2)
    (H : ∀ i, GaussianKernelBound (p i) (b.2 - a.2)) (HQ : GaussianKernelBound q (b.2 - a.2))
    {C : ℝ} (hC : 0 ≤ C) (hQ : HQ.constant ≤ C) (hU : ∀ᶠ i in l, (H i).constant ≤ C)
    (h : ∀ d x y, 0 < d → Tendsto (fun i ↦ p i d x y) l (𝓝 (q d x y))) (n : ℕ) :
    Tendsto (fun i ↦ kernelChainTest (H i) hab n) l (𝓝 (kernelChainTest HQ hab n)) := by
  let X (i : ι) := kernelChainTest (H i) hab n
  let Y := kernelChainTest HQ hab n
  let F (i : ι) (z : Fin n → SpaceTime) := kernelChain (p i) n a b z - kernelChain q n a b z
  let K (z : Fin n → SpaceTime) := kernelChain fullChainKernel n a b z
  have hm (i) : Measurable (F i) :=
    (((measurable_kernelChain (H i).measurable n).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).sub
      ((measurable_kernelChain HQ.measurable n).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
  have h₀ (i) : ‖X i - Y‖ ^ 2 = ∫ z, F i z ^ 2 := by
    change ‖(X i).val - Y.val‖ ^ 2 = _
    rw [norm_sq_L2_eq_integral_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (X i).val Y.val, coeFn_kernelChainTest (H i) hab n,
      coeFn_kernelChainTest HQ hab n] with z hz hX hY
    rw [show ((X i).val - Y.val) z = _ from hz]
    exact congrArg (· ^ 2) (congrArg₂ (· - ·) hX hY)
  have hlim : Tendsto (fun i ↦ ∫ z, F i z ^ 2) l (𝓝 0) := by
    have ht := tendsto_integral_filter_of_dominated_convergence (l := l)
      (μ := (volume : Measure (Fin n → SpaceTime))) (f := fun _ ↦ (0 : ℝ))
      (fun z ↦ (2 * C ^ (n + 1)) ^ 2 * K z ^ 2)
      (Eventually.of_forall fun i ↦ ((hm i).pow_const 2).aestronglyMeasurable) ?_
      ((integrable_sq_kernelChain_full n a b hab).1.const_mul _) ?_
    · simpa only [integral_zero] using ht
    · filter_upwards [hU] with i hi
      apply ae_of_all
      intro z
      have hL := kernelChain_le_uniform hab (H i) hC hi n z
      have hR := kernelChain_le_uniform hab HQ hC hQ n z
      have hN₁ := kernelChain_nonneg (H i).nonneg hab z
      have hN₂ := kernelChain_nonneg HQ.nonneg hab z
      have ha : |F i z| ≤ 2 * C ^ (n + 1) * K z := by
        change |kernelChain (p i) n a b z - kernelChain q n a b z| ≤ _
        have hsum := abs_sub (kernelChain (p i) n a b z) (kernelChain q n a b z)
        rw [abs_of_nonneg hN₁, abs_of_nonneg hN₂] at hsum
        refine hsum.trans ((add_le_add hL hR).trans_eq ?_)
        rw [two_mul, add_mul]
      rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow, ← sq_abs (F i z)]
      exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    · apply ae_of_all
      intro z
      have hK := tendsto_kernelChain_of_pointwise h n a b hab z
      simpa only [F, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (hK.sub (tendsto_const_nhds (x := kernelChain q n a b z))).pow 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun i ↦ ‖X i - Y‖ ^ 2) l (𝓝 0) :=
    hlim.congr fun i ↦ (h₀ i).symm
  have hh : Tendsto (fun i ↦ √(‖X i - Y‖ ^ 2)) l (𝓝 √(0 : ℝ)) :=
    (Real.continuous_sqrt.tendsto 0).comp ht
  rw [Real.sqrt_zero] at hh
  exact hh.congr fun i ↦ Real.sqrt_sq (norm_nonneg _)

/-- Pointwise deterministic kernel convergence under a uniform Gaussian bound
gives convergence in (L²) of the full stochastic series on their common noise. -/
theorem tendsto_sheChaosKernel_of_pointwise {a b : SpaceTime} (hab : a.2 < b.2)
    (H : ∀ i, GaussianKernelBound (p i) (b.2 - a.2)) (HQ : GaussianKernelBound q (b.2 - a.2))
    {C : ℝ} (hC : 0 ≤ C) (hQ : HQ.constant ≤ C) (hU : ∀ᶠ i in l, (H i).constant ≤ C)
    (h : ∀ d x y, 0 < d → Tendsto (fun i ↦ p i d x y) l (𝓝 (q d x y))) :
    Tendsto (fun i ↦ sheChaosKernel (H i) hab) l (𝓝 (sheChaosKernel HQ hab)) := by
  simp only [sheChaosKernel_eq_tsum]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_chaosEnvelope C (sub_pos.mpr hab)).mul_right
      (heatKernel (b.2 - a.2).toNNReal (b.1-a.1))) (fun n ↦ ?_) ?_
  · exact ((orderedWienerIntegral n).continuous.tendsto _).comp
      (tendsto_kernelChainTest_of_pointwise hab H HQ hC hQ hU h n)
  · filter_upwards [hU] with i hi n
    let H' := (H i).withConstant hC hi
    have hEq := kernelChainTest_congr_bound (h := H i) (h' := H') hab n
    simpa only [sheChaosTerm, ← hEq, show H'.constant = C from rfl] using (norm_sheChaosTerm_le H' hab n)

/-- A Gaussian bound of constant two for Robin parameters at least one half. -/
@[expose] def robinSHEKernelUniformBound (α T : ℝ) :
    GaussianKernelBound (halfLineChainKernel (robinHeatKernel α)) T :=
  if h : 1 / 2 ≤ α then
    GaussianKernelBound.of_halfLine (measurable_robinHeatKernel α)
      (fun _ x y hd ↦ (robinHeatKernel_pos hd.ne' α x y).le)
      (show 0 ≤ (2 : ℝ) by norm_num)
      (fun d x y _ _ ↦ (robinHeatKernel_le_neumannHeatKernel_of_half_le h d x y).trans
        (neumannHeatKernel_le_two_mul_full d x y))
  else robinSHEKernelBound α T

theorem robinSHEKernelUniformBound_constant {α : ℝ} (hα : 1 / 2 ≤ α) (T : ℝ) :
    (robinSHEKernelUniformBound α T).constant = 2 := by
  rw [robinSHEKernelUniformBound, dite_eq_left hα, GaussianKernelBound.of_halfLine_constant]

/-- The Robin chaos series on the common white noise converges in (L²) to the
Dirichlet chaos series as the boundary parameter tends to positive infinity. -/
theorem tendsto_robinSHEKernel_dirichlet (s t : ℝ) (x y : ℝ≥0) (hst : s < t) :
    Tendsto (fun α ↦ robinSHEKernel α s t x y hst) atTop (𝓝 (dirichletSHEKernel s t x y hst)) := by
  have hU : ∀ᶠ α in atTop, (robinSHEKernelUniformBound α (t - s)).constant ≤ 2 := by
    filter_upwards [eventually_ge_atTop (1 / 2 : ℝ)] with α hα
    rw [robinSHEKernelUniformBound, dite_eq_left hα, GaussianKernelBound.of_halfLine_constant]
  have hD : (dirichletSHEKernelBound (t-s)).constant ≤ 2 := by
    rw [dirichletSHEKernelBound, GaussianKernelBound.of_halfLine_constant]
    norm_num
  have hp (d x y : ℝ) :
      Tendsto (fun α ↦ halfLineChainKernel (robinHeatKernel α) d x y) atTop
        (𝓝 (halfLineChainKernel dirichletHeatKernel d x y)) := by
    by_cases h : 0 ≤ x ∧ 0 ≤ y
    · simpa only [halfLineChainKernel, ite_eq_left h] using
        tendsto_robinHeatKernel_dirichlet d.toNNReal x.toNNReal y.toNNReal
    · simpa only [halfLineChainKernel, ite_eq_right h] using tendsto_const_nhds (x := (0 : ℝ))
  have h := tendsto_sheChaosKernel_of_pointwise (a := ((x : ℝ),s)) (b := ((y : ℝ),t)) hst
    (fun α ↦ robinSHEKernelUniformBound α (t-s)) (dirichletSHEKernelBound (t-s))
    (by norm_num : 0 ≤ (2 : ℝ)) hD hU (fun d u v _ ↦ hp d u v)
  rw [dirichletSHEKernel]
  exact h.congr fun α ↦ by rw [robinSHEKernel, sheChaosKernel_congr_bound hst]

/-- Any uniform inverse-moment bound for large Robin parameters passes to
the Dirichlet kernel on the common noise and gives positivity at the fixed
endpoints when that bound is finite. -/
theorem inversePowerMoment_dirichletSHEKernel_le (s t : ℝ) (x y : ℝ≥0) (hst : s < t)
    (q : ℝ) {B : ℝ≥0∞}
    (hB : ∀ α ≥ 1 / 2, inversePowerMoment whiteNoiseLaw q ⇑(robinSHEKernel α s t x y hst) ≤ B) :
    inversePowerMoment whiteNoiseLaw q ⇑(dirichletSHEKernel s t x y hst) ≤ B := by
  let α (n : ℕ) := (n : ℝ) + 1
  have hα : Tendsto α atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := tendstoInMeasure_of_tendsto_Lp ((tendsto_robinSHEKernel_dirichlet s t x y hst).comp hα)
  exact inversePowerMoment_le_of_tendstoInMeasure q
    (fun n ↦ (Lp.stronglyMeasurable (robinSHEKernel (α n) s t x y hst)).measurable.aemeasurable) h
    (fun n ↦ hB (α n) (by dsimp only [α]; linarith [Nat.cast_nonneg (α := ℝ) n]))

end HalfSpaceKPZ

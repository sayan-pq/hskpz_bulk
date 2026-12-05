module

public import HalfSpaceKPZ.Heat.Kernels
public import HalfSpaceKPZ.Polymer.RobinImage
public import HalfSpaceKPZ.Polymer.RobinImageStep
public import HalfSpaceKPZ.Polymer.RobinImageWeights
public import HalfSpaceKPZ.Polymer.SimpleWalkGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Diffusive image sums for the Robin walk -/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The geometric part of the image sum on cells of width `2/√N`. -/
@[expose] noncomputable def robinImageStepValue (A : ℝ) (N n : ℕ) (z : ℤ) (w : ℝ) : ℝ :=
  let k := ⌊w * Real.sqrt N / 2⌋₊
  robinImageCoefficient A N ^ k *
    ((Real.sqrt N / 2) * simpleWalkMass n (z + 2 * ((k : ℤ) + 1)))

theorem integral_robinImageStepValue {A : ℝ} {N n : ℕ} (hN : 0 < N) {z : ℤ} (hz : 0 ≤ z) :
    (Real.sqrt N / 2) * robinImageTail (robinImageCoefficient A N) n z =
      ((Real.sqrt N / 2) * (robinImageCoefficient A N ^ 2 - 1)) *
        (∫ w in Ici (0 : ℝ), robinImageStepValue A N n z w) := by
  let s := Real.sqrt (N : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hN)
  let r := robinImageCoefficient A N
  let f (k : ℕ) := r ^ k * ((s / 2) * simpleWalkMass n (z + 2 * ((k : ℤ) + 1)))
  have hzero (k : ℕ) (hk : n ≤ k) : f k = 0 := by
    have hgt : (n : ℤ) < z + 2 * ((k : ℤ) + 1) := by omega
    have h := simpleWalkMass_eq_zero_of_outside n _ (hgt.trans_le (le_abs_self _))
    simp [f, h]
  have hint : (∫ w in Ici (0 : ℝ), robinImageStepValue A N n z w) =
      (2 / s) * ∑ k ∈ Finset.range n, f k := by
    simpa only [robinImageStepValue, div_div_eq_mul_div] using
      integral_floor_step_eq_sum (by positivity : 0 < 2 / s) f n hzero
  rw [hint, robinImageTail]
  change (s / 2) * (∑ k ∈ Finset.range n, (r ^ 2 - 1) * r ^ k *
    simpleWalkMass n (z + 2 * ((k : ℤ) + 1))) =
    ((s / 2) * (r ^ 2 - 1)) * ((2 / s) * ∑ k ∈ Finset.range n, f k)
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold f
  field_simp [hs.ne']

theorem tendsto_robinImageStepValue {A : ℝ} {n : ℕ → ℕ} {z : ℕ → ℤ} {t : ℝ≥0} {x w : ℝ}
    (ht : 0 < (t : ℝ)) (hw : 0 ≤ w)
    (hn : Tendsto (fun N : ℕ ↦ (n N : ℝ) / N) atTop (𝓝 (t : ℝ)))
    (hz : Tendsto (fun N : ℕ ↦ (z N : ℝ) / Real.sqrt N) atTop (𝓝 x))
    (hpar : ∀ᶠ N in atTop, Even ((n N : ℤ) + z N)) :
    Tendsto (fun N : ℕ ↦ robinImageStepValue A N (n N) (z N) w) atTop
      (𝓝 (Real.exp (-A * w) * heatKernel t (x + w))) := by
  let k := fun N : ℕ ↦ ⌊w * Real.sqrt N / 2⌋₊
  have hgrid : Tendsto (fun N ↦ 2 * (k N : ℝ) / Real.sqrt N) atTop (𝓝 w) :=
    tendsto_robinImageGrid hw
  have hs : Tendsto (fun N : ℕ ↦ Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hstep : Tendsto (fun N : ℕ ↦ 2 / Real.sqrt N) atTop (𝓝 0) := hs.const_div_atTop 2
  have hdisplacement : Tendsto
      (fun N : ℕ ↦ ((z N + 2 * ((k N : ℤ) + 1) : ℤ) : ℝ) / Real.sqrt N)
      atTop (𝓝 (x + w)) := by
    convert ((hz.add hgrid).add hstep) using 1
    · ext N
      push_cast
      ring
    · simp
  have hpar' : ∀ᶠ N in atTop, Even ((n N : ℤ) + (z N + 2 * ((k N : ℤ) + 1))) := by
    filter_upwards [hpar] with N hN
    obtain ⟨c, hc⟩ := hN
    exact ⟨c + (k N : ℤ) + 1, by omega⟩
  rw [heatKernel_apply]
  exact (tendsto_robinImageCoefficient_pow A hgrid).mul
    (tendsto_simpleWalkMass_diffusive ht hn hdisplacement hpar')

private theorem measurable_robinImageStepValue (A : ℝ) (N n : ℕ) (z : ℤ) :
    Measurable (robinImageStepValue A N n z) := by
  let F (k : ℕ) := robinImageCoefficient A N ^ k *
    ((Real.sqrt N / 2) * simpleWalkMass n (z + 2 * ((k : ℤ) + 1)))
  exact (measurable_of_countable F).comp (Nat.measurable_floor.comp (by fun_prop))

private theorem robinImageStepValue_bound {C A t : ℝ} (hC : 0 < C)
    (hgauss : ∀ (n : ℕ), 0 < n → ∀ j : ℤ,
      simpleWalkMass n j ≤ C / Real.sqrt n * Real.exp (-(j : ℝ) ^ 2 / (4 * n)))
    {N n : ℕ} (hN : 0 < (N : ℝ)) (hlarge : 2 * |A| ≤ Real.sqrt N) (ht : 0 < t)
    (hlo : t / 2 ≤ (n : ℝ) / N) (hhi : (n : ℝ) / N ≤ 2 * t)
    {z : ℤ} (hz : 0 ≤ z) {w : ℝ} (hw : 0 ≤ w) :
    ‖robinImageStepValue A N n z w‖ ≤
      (C / 2 * Real.sqrt (2 / t) * Real.exp (16 * t * |A| ^ 2)) *
        Real.exp (-(z : ℝ) ^ 2 / (4 * n)) *
        Real.exp (-(1 / (16 * t)) * w ^ 2) := by
  let s := Real.sqrt (N : ℝ)
  let k := ⌊w * s / 2⌋₊
  let j := z + 2 * ((k : ℤ) + 1)
  have hs : 0 < s := Real.sqrt_pos.2 hN
  have hsN : s ^ 2 = (N : ℝ) := Real.sq_sqrt hN.le
  have hlow := (le_div_iff₀ hN).mp hlo
  have hhigh := (div_le_iff₀ hN).mp hhi
  have hn : 0 < (n : ℝ) := (mul_pos (by linarith : 0 < t / 2) hN).trans_le hlow
  have hn' : 0 < n := by exact_mod_cast hn
  have hnonneg : 0 ≤ robinImageCoefficient A N :=
    robinImageCoefficient_nonneg (by linarith [abs_nonneg A])
  have hpow : robinImageCoefficient A N ^ k ≤ Real.exp (2 * |A| * w) := by
    refine (robinImageCoefficient_pow_le_exp hN hlarge k).trans (Real.exp_le_exp.mpr ?_)
    change 4 * |A| * (k : ℝ) / s ≤ 2 * |A| * w
    have hk : (k : ℝ) ≤ w * s / 2 := Nat.floor_le (by positivity)
    apply (div_le_iff₀ hs).2
    have h := mul_le_mul_of_nonneg_left hk (show 0 ≤ 4 * |A| by positivity)
    nlinarith only [h]
  have hdist : (z : ℝ) + w * s ≤ (j : ℝ) := by
    have h := Nat.lt_floor_add_one (w * s / 2)
    change (z : ℝ) + w * s ≤ ((z + 2 * ((k : ℤ) + 1) : ℤ) : ℝ)
    push_cast
    change w * s / 2 < (k : ℝ) + 1 at h
    linarith
  have hscale : s / Real.sqrt n ≤ Real.sqrt (2 / t) := by
    rw [← Real.sqrt_div hN.le]
    apply Real.sqrt_le_sqrt
    apply (div_le_div_iff₀ hn ht).2
    linarith
  have hpre : s / 2 * (C / Real.sqrt n) ≤ C / 2 * Real.sqrt (2 / t) := calc
    _ = C / 2 * (s / Real.sqrt n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)
  have hwDecay : w ^ 2 / (8 * t) ≤ (w * s) ^ 2 / (4 * n) := by
    rw [mul_pow, hsN]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have h := mul_le_mul_of_nonneg_left hhigh (sq_nonneg w)
    nlinarith only [h]
  have hzReal : (0 : ℝ) ≤ z := by exact_mod_cast hz
  have hwReal : 0 ≤ w * s := mul_nonneg hw hs.le
  have hsumSq : (z : ℝ) ^ 2 + (w * s) ^ 2 ≤ (j : ℝ) ^ 2 := calc
    _ ≤ ((z : ℝ) + w * s) ^ 2 := by nlinarith [mul_nonneg hzReal hwReal]
    _ ≤ _ := pow_le_pow_left₀ (add_nonneg hzReal hwReal) hdist 2
  have hdecay : (z : ℝ) ^ 2 / (4 * n) + w ^ 2 / (8 * t) ≤ (j : ℝ) ^ 2 / (4 * n) := calc
    _ ≤ (z : ℝ) ^ 2 / (4 * n) + (w * s) ^ 2 / (4 * n) := add_le_add_right hwDecay _
    _ = ((z : ℝ) ^ 2 + (w * s) ^ 2) / (4 * n) := (add_div ..).symm
    _ ≤ _ := div_le_div_of_nonneg_right hsumSq (by positivity)
  have hkernel : s / 2 * simpleWalkMass n j ≤
      (C / 2 * Real.sqrt (2 / t)) * (Real.exp (-(z : ℝ) ^ 2 / (4 * n)) *
        Real.exp (- w ^ 2 / (8 * t))) := calc
    _ ≤ s / 2 * (C / Real.sqrt n * Real.exp (-(j : ℝ) ^ 2 / (4 * n))) :=
      mul_le_mul_of_nonneg_left (hgauss n hn' j) (by positivity)
    _ = (s / 2 * (C / Real.sqrt n)) * Real.exp (-(j : ℝ) ^ 2 / (4 * n)) := by ring
    _ ≤ _ := mul_le_mul hpre (by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by simpa only [neg_div, neg_add] using neg_le_neg hdecay))
      (by positivity) (by positivity)
  have habsorb : 2 * |A| * w - w ^ 2 / (8 * t) ≤ 16 * t * |A| ^ 2 - (1 / (16 * t)) * w ^ 2 := by
    have h : 0 ≤ (w - 16 * t * |A|) ^ 2 / (16 * t) := by positivity
    have he : (w - 16 * t * |A|) ^ 2 / (16 * t) =
        (16 * t * |A| ^ 2 - (1 / (16 * t)) * w ^ 2) - (2 * |A| * w - w ^ 2 / (8 * t)) := by
      field_simp [ht.ne']
      ring
    linarith [h, he]
  change ‖robinImageCoefficient A N ^ k * (s / 2 * simpleWalkMass n j)‖ ≤ _
  have hprod : 0 ≤ robinImageCoefficient A N ^ k * (s / 2 * simpleWalkMass n j) :=
    mul_nonneg (pow_nonneg hnonneg _) (mul_nonneg (by positivity) (simpleWalkMass_nonneg _ _))
  rw [Real.norm_of_nonneg hprod]
  calc
    _ ≤ Real.exp (2 * |A| * w) *
        ((C / 2 * Real.sqrt (2 / t)) * (Real.exp (-(z : ℝ) ^ 2 / (4 * n)) *
          Real.exp (-w ^ 2 / (8 * t)))) :=
      mul_le_mul hpow hkernel (mul_nonneg (by positivity) (simpleWalkMass_nonneg n j)) (by positivity)
    _ = (C / 2 * Real.sqrt (2 / t) * Real.exp (-(z : ℝ) ^ 2 / (4 * n))) *
        Real.exp (2 * |A| * w - w ^ 2 / (8 * t)) := by
      rw [show 2 * |A| * w - w ^ 2 / (8 * t) = 2 * |A| * w + -w ^ 2 / (8 * t) by ring,
        Real.exp_add]
      ring
    _ ≤ (C / 2 * Real.sqrt (2 / t) * Real.exp (-(z : ℝ) ^ 2 / (4 * n))) *
        Real.exp (16 * t * |A| ^ 2 - (1 / (16 * t)) * w ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr habsorb) (by positivity)
    _ = _ := by
      rw [show 16 * t * |A| ^ 2 - (1 / (16 * t)) * w ^ 2 =
        16 * t * |A| ^ 2 + (-(1 / (16 * t))) * w ^ 2 by ring, Real.exp_add]
      ring

theorem tendsto_integral_robinImageStepValue {A : ℝ} {n : ℕ → ℕ} {z : ℕ → ℤ} {t : ℝ≥0} {x : ℝ}
    (ht : 0 < (t : ℝ))
    (hn : Tendsto (fun N : ℕ ↦ (n N : ℝ) / N) atTop (𝓝 (t : ℝ)))
    (hz : Tendsto (fun N : ℕ ↦ (z N : ℝ) / Real.sqrt N) atTop (𝓝 x))
    (hpar : ∀ᶠ N in atTop, Even ((n N : ℤ) + z N)) (hpos : ∀ᶠ N in atTop, 0 ≤ z N) :
    Tendsto (fun N : ℕ ↦ ∫ w in Ici (0 : ℝ), robinImageStepValue A N (n N) (z N) w) atTop
      (𝓝 (∫ w in Ici (0 : ℝ), Real.exp (-A * w) * heatKernel t (x + w))) := by
  obtain ⟨C, hC, hgauss⟩ := simpleWalkMass_le_gaussian
  let M := C / 2 * Real.sqrt (2 / (t : ℝ)) * Real.exp (16 * (t : ℝ) * |A| ^ 2)
  let envelope := fun w : ℝ ↦ M * Real.exp (-(1 / (16 * (t : ℝ))) * w ^ 2)
  have hN : ∀ᶠ N : ℕ in atTop, 0 < (N : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 0
  have hs : Tendsto (fun N : ℕ ↦ Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlo := hn.eventually_const_lt (half_lt_self ht)
  have hhi := hn.eventually_lt_const (show (t : ℝ) < 2 * (t : ℝ) by linarith)
  refine tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure ℝ).restrict (Ici 0)) envelope ?_ ?_ ?_ ?_
  · exact Eventually.of_forall (fun N ↦ (measurable_robinImageStepValue A N (n N) (z N)).aestronglyMeasurable)
  · filter_upwards [hN, hs.eventually_ge_atTop (2 * |A|), hlo, hhi, hpos] with N hN0 hlarge hlow hhigh hz0
    rw [ae_restrict_iff' measurableSet_Ici]
    refine ae_of_all _ fun w hw ↦
      (robinImageStepValue_bound hC hgauss hN0 hlarge ht hlow.le hhigh.le hz0 hw).trans ?_
    change M * Real.exp (- (z N : ℝ) ^ 2 / (4 * (n N : ℝ))) * _ ≤ M * _
    have hfactor : Real.exp (- (z N : ℝ) ^ 2 / (4 * (n N : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hfactor) (by positivity)
  · exact ((integrable_exp_neg_mul_sq (show 0 < 1 / (16 * (t : ℝ)) by positivity)).const_mul M).integrableOn
  · rw [ae_restrict_iff' measurableSet_Ici]
    exact ae_of_all _ fun _ hw ↦ tendsto_robinImageStepValue ht hw hn hz hpar

/-- The integrated images retain a spatial Gaussian factor uniformly for all positive
discrete durations up to `T * N`, including durations small relative to `N`. -/
theorem integral_robinImageStepValue_le (A : ℝ) (T : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {N n : ℕ}, 0 < N → 0 < n → (n : ℝ) ≤ T * N →
      2 * |A| ≤ Real.sqrt N → ∀ {z : ℤ}, 0 ≤ z →
        (∫ w in Ici (0 : ℝ), robinImageStepValue A N n z w) ≤
          K * Real.exp (-(z : ℝ) ^ 2 / (4 * n)) := by
  obtain ⟨C, hC, hgauss⟩ := simpleWalkMass_le_gaussian
  refine ⟨C / 2 * Real.sqrt (32 * Real.pi) * Real.exp (16 * T * |A| ^ 2), by positivity, ?_⟩
  intro N n hN hn hNn hlarge z hz
  let t := (n : ℝ) / N
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have ht : 0 < t := div_pos (by exact_mod_cast hn) hN0
  have hratio : t ≤ T := (div_le_iff₀ hN0).2 hNn
  let K := C / 2 * Real.sqrt (2 / t) * Real.exp (16 * t * |A| ^ 2) *
    Real.exp (-(z : ℝ) ^ 2 / (4 * n))
  let E := fun w : ℝ ↦ K * Real.exp (-(1 / (16 * t)) * w ^ 2)
  have hposCoeff : 0 ≤ robinImageCoefficient A N :=
    robinImageCoefficient_nonneg (by linarith [abs_nonneg A])
  have hint : Integrable E :=
    (integrable_exp_neg_mul_sq (show 0 < 1 / (16 * t) by positivity)).const_mul K
  have hnonneg (w : ℝ) : 0 ≤ robinImageStepValue A N n z w :=
    mul_nonneg (pow_nonneg hposCoeff _) (mul_nonneg (by positivity) (simpleWalkMass_nonneg _ _))
  have hbound : (∫ w in Ici (0 : ℝ), robinImageStepValue A N n z w) ≤ ∫ w in Ici (0 : ℝ), E w := by
    apply integral_mono_of_nonneg (ae_of_all _ hnonneg) hint.integrableOn
    change ∀ᵐ w ∂(volume : Measure ℝ).restrict (Ici 0), robinImageStepValue A N n z w ≤ E w
    rw [ae_restrict_iff' measurableSet_Ici]
    refine ae_of_all _ fun w hw ↦ (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact robinImageStepValue_bound hC hgauss hN0 hlarge ht (by linarith) (by linarith) hz hw
  have hroot : Real.sqrt (2 / t) * Real.sqrt (Real.pi / (1 / (16 * t))) =
      Real.sqrt (32 * Real.pi) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 / t)]
    congr 1
    field_simp [ht.ne']
    ring
  calc
    _ ≤ ∫ w in Ici (0 : ℝ), E w := hbound
    _ ≤ ∫ w : ℝ, E w := setIntegral_le_integral hint (ae_of_all _ fun _ ↦ by unfold E K; positivity)
    _ = K * Real.sqrt (Real.pi / (1 / (16 * t))) := by
      unfold E
      rw [integral_const_mul, integral_gaussian]
    _ = (C / 2 * Real.sqrt (32 * Real.pi) * Real.exp (16 * t * |A| ^ 2)) *
        Real.exp (-(z : ℝ) ^ 2 / (4 * n)) := by
      unfold K
      rw [← hroot]
      ring
    _ ≤ _ := by gcongr

/-- The mean-weight Robin walk converges at moving endpoints with the terminal normalization
in (2.13), including sequences with both zero and positive terminal sites. -/
theorem tendsto_reflectedTiltedTransition_diffusive (α : ℝ) {n : ℕ → ℕ} {i j : ℕ → ℤ}
    {t x y : ℝ≥0} (ht : 0 < (t : ℝ))
    (hn : Tendsto (fun N : ℕ ↦ (n N : ℝ) / N) atTop (𝓝 (t : ℝ)))
    (hi : Tendsto (fun N : ℕ ↦ (i N : ℝ) / Real.sqrt N) atTop (𝓝 (x : ℝ)))
    (hj : Tendsto (fun N : ℕ ↦ (j N : ℝ) / Real.sqrt N) atTop (𝓝 (y : ℝ)))
    (hpar : ∀ᶠ N in atTop, Even ((n N : ℤ) + (j N - i N)))
    (hclosed : ∀ᶠ N in atTop, 0 ≤ i N ∧ 0 ≤ j N) :
    Tendsto (fun N : ℕ ↦ (if j N = 0 then Real.sqrt N else Real.sqrt N / 2) *
      reflectedTiltedTransition (Real.sqrt N / (Real.sqrt N + (α - 1 / 2))) (n N) (i N) (j N))
      atTop (𝓝 (robinHeatKernel α t x y)) := by
  let A := α - 1 / 2
  let r := fun N : ℕ ↦ robinImageCoefficient A N
  let m := fun N : ℕ ↦ Real.sqrt N / (Real.sqrt N + A)
  have hminus : Tendsto (fun N : ℕ ↦ ((j N - i N : ℤ) : ℝ) / Real.sqrt N)
      atTop (𝓝 ((y : ℝ) - x)) := by
    simpa only [Int.cast_sub, sub_div] using hj.sub hi
  have hplus : Tendsto (fun N : ℕ ↦ ((j N + i N : ℤ) : ℝ) / Real.sqrt N)
      atTop (𝓝 ((y : ℝ) + x)) := by
    simpa only [Int.cast_add, add_div] using hj.add hi
  have hpar' : ∀ᶠ N in atTop, Even ((n N : ℤ) + (j N + i N)) := by
    filter_upwards [hpar] with N hN
    obtain ⟨k, hk⟩ := hN
    exact ⟨k + i N, by omega⟩
  have hplus0 : ∀ᶠ N in atTop, 0 ≤ j N + i N := hclosed.mono fun _ h ↦ add_nonneg h.2 h.1
  have hm := tendsto_simpleWalkMass_diffusive ht hn hminus hpar
  have hp := tendsto_simpleWalkMass_diffusive ht hn hplus hpar'
  rw [← heatKernel_apply] at hm hp
  have hs : Tendsto (fun N : ℕ ↦ Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinter := tendsto_integral_robinImageStepValue (A := A) ht hn hplus hpar' hplus0
  have htail : Tendsto (fun N : ℕ ↦ (Real.sqrt N / 2) * robinImageTail (r N) (n N) (j N + i N))
      atTop (𝓝 (-2 * A * ∫ w in Ioi (0 : ℝ), Real.exp (-A * w) * heatKernel t ((y : ℝ) + x + w))) := by
    rw [← integral_Ici_eq_integral_Ioi]
    refine ((tendsto_robinImageTail_coefficient A).mul hinter).congr' ?_
    filter_upwards [hs.eventually_gt_atTop 0, hplus0] with N hN hzN
    have hN0 : 0 < N := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hN
    exact (integral_robinImageStepValue hN0 hzN).symm
  have hraw : Tendsto (fun N : ℕ ↦ (Real.sqrt N / 2) * robinImageKernel (r N) (n N) (i N) (j N))
      atTop (𝓝 (robinHeatKernel α t x y)) := by
    have h := (hm.add ((tendsto_robinImageCoefficient_one A).mul hp)).add htail
    simp only [one_mul] at h
    unfold robinHeatKernel neumannHeatKernel
    have hadd : (y : ℝ) + x = (x : ℝ) + y := add_comm ..
    simp_rw [hadd] at h
    convert h using 1
    · ext N
      unfold robinImageKernel
      ring
    · unfold A
      ring_nf
  have hden : Tendsto (fun N : ℕ ↦ if j N = 0 then m N else 1) atTop (𝓝 1) := by
    have hmean : Tendsto m atTop (𝓝 1) := tendsto_meanWallWeight_one A
    rw [Metric.tendsto_atTop] at hmean ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hmean ε hε
    refine ⟨K, fun N hN ↦ ?_⟩
    by_cases hz : j N = 0
    · simpa only [ite_eq_left hz] using hK N hN
    · simp [hz, hε]
  have hnorm := hraw.div hden one_ne_zero
  change Tendsto (fun N : ℕ ↦ (Real.sqrt N / 2) * robinImageKernel (r N) (n N) (i N) (j N) /
    (if j N = 0 then m N else 1)) atTop (𝓝 (robinHeatKernel α t x y / 1)) at hnorm
  rw [div_one] at hnorm
  refine hnorm.congr' ?_
  filter_upwards [hs.eventually_gt_atTop (|A| + 1), hclosed] with N hN hclose
  have hsN : 0 < Real.sqrt N := by linarith [abs_nonneg A]
  have hsA : 0 < Real.sqrt N + A := by linarith [neg_abs_le A]
  have hm0 : m N ≠ 0 := div_ne_zero hsN.ne' hsA.ne'
  have hr : r N = 2 * m N - 1 := robinImageCoefficient_eq_two_mul_sub_one hsA.ne'
  rw [hr, normalized_reflectedTiltedTransition_eq_robinImageKernel hm0 (n N) hclose.1 hclose.2]
  ring

end HalfSpaceKPZ.Polymer

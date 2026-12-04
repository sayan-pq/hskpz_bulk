module

public import HalfSpaceKPZ.Probability.SHEChaos
public import HalfSpaceKPZ.Heat.InitialLaw

/-! # Weak initial values of the coupled SHE kernels -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ

variable {p : ℝ → ℝ → ℝ → ℝ} (H : ∀ T, GaussianKernelBound p T)

private theorem integrable_heatKernel_sub (t : ℝ≥0) (x : ℝ) :
    Integrable (fun y ↦ heatKernel t (y - x)) := by
  simpa only [Function.comp_def, ← sub_eq_add_neg] using
    ((measurePreserving_add_right (volume : Measure ℝ) (-x)).integrable_comp_emb
      (MeasurableEquiv.addRight (-x)).measurableEmbedding).mpr (integrable_heatKernel t)

private theorem integral_heatKernel_sub {t : ℝ≥0} (ht : t ≠ 0) (x : ℝ) :
    (∫ y, heatKernel t (y - x)) = 1 := by
  calc
    (∫ y, heatKernel t (y - x)) = ∫ y : ℝ, heatKernel t (y + -x) := by simp only [sub_eq_add_neg]
    _ = ∫ y, heatKernel t y := (measurePreserving_add_right (volume : Measure ℝ) (-x)).integral_comp
      (MeasurableEquiv.addRight (-x)).measurableEmbedding (heatKernel t)
    _ = 1 := integral_heatKernel ht

/-- The random part integrated against a bounded test is of order `T ^ (1 / 4)`
in (L²) as the two endpoint times approach each other. -/
theorem norm_integral_sheChaosKernel_sub_mean_le (s x T : ℝ) (hT : 0 < T) (hT₁ : T ≤ 1)
    {f : ℝ → ℝ} {M : ℝ} (hM : ∀ y, |f y| ≤ M) :
    ‖∫ y, f y • (sheChaosKernel (a := (x,s)) (b := (y,s+T))
      (H (s + T - s)) (by linarith) - whiteNoiseConst (p T x y) )‖ ≤
        M * ((∑' n, chaosEnvelope (H 1).constant 1 (n + 1)) * T ^ (1 / 4 : ℝ)) := by
  let C := (H 1).constant
  let A := ∑' n, chaosEnvelope C 1 (n + 1)
  let P := M * (A * T ^ (1 / 4 : ℝ))
  let hB : GaussianKernelBound p (s + T - s) :=
    { H 1 with le_mul_full := fun d x y hd hdT ↦ (H 1).le_mul_full d x y hd (by linarith) }
  have hsum : (∑' n, chaosEnvelope C T (n + 1)) ≤ A * T ^ (1 / 4 : ℝ) := by
    have hS := (summable_nat_add_iff 1).mpr (summable_chaosEnvelope C zero_lt_one)
    rw [← hS.tsum_mul_right]
    refine ((summable_nat_add_iff 1).mpr (summable_chaosEnvelope C hT)).tsum_le_tsum
      (fun n ↦ ?_) (hS.mul_right _)
    rw [chaosEnvelope_eq_mul_rpow C hT]
    have hn : (1 / 4 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / 4 := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hT hT₁ hn)
      (chaosEnvelope_nonneg _ _ _)
  have h := norm_integral_le_of_norm_le ((integrable_heatKernel_sub T.toNNReal x).const_mul P)
    (ae_of_all volume fun y ↦ show ‖f y • (sheChaosKernel (a := (x,s)) (b := (y,s+T))
      (H (s + T - s)) (by linarith) - whiteNoiseConst (p T x y))‖ ≤ P * heatKernel T.toNNReal (y-x) by
      have hnorm := norm_sheChaosKernel_sub_whiteNoiseConst_le (a := (x,s)) (b := (y,s+T)) hB
        (show s < s + T by linarith)
      have hd : s + T - s = T := by ring
      have hnoise : ‖sheChaosKernel (a := (x,s)) (b := (y,s+T)) (H (s+T-s)) (by linarith) -
          whiteNoiseConst (p T x y)‖ ≤ A * T ^ (1 / 4 : ℝ) * heatKernel T.toNNReal (y - x) := by
        rw [sheChaosKernel_congr_bound (h' := hB)]
        simp only [hd] at hnorm
        exact hnorm.trans (mul_le_mul_of_nonneg_right hsum (heatKernel_nonneg _ _))
      change ‖f y • _‖ ≤ (M * (A * T ^ (1 / 4 : ℝ))) * heatKernel T.toNNReal (y - x)
      rw [norm_smul, Real.norm_eq_abs, mul_assoc M]
      exact mul_le_mul (hM y) hnoise (norm_nonneg _) ((abs_nonneg _).trans (hM y)))
  rwa [integral_const_mul, integral_heatKernel_sub (Real.toNNReal_pos.mpr hT).ne', mul_one] at h

private theorem integrable_test_sheChaosKernel (s x T : ℝ) (hT : 0 < T)
    {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) :
    Integrable (fun y ↦ f y • sheChaosKernel (a := (x,s)) (b := (y,s+T))
      (H (s+T-s)) (lt_add_of_pos_right s hT)) := by
  let E (y : ℝ) : DirectedEndpoints := ⟨((x,s),(y,s+T)), lt_add_of_pos_right s hT⟩
  have hm : Measurable E := (measurable_const.prodMk (measurable_id.prodMk measurable_const)).subtype_mk
  have hK := (stronglyMeasurable_sheChaosKernel_family H).comp_measurable hm
  let C := sheKernelEnvelope (H (s+T-s)).constant (s+T-s)
  refine ((integrable_heatKernel_sub (s+T-s).toNNReal x).const_mul (M * C)).mono'
    (hf.stronglyMeasurable.smul hK).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  change ‖f y • sheChaosKernel (a := (x,s)) (b := (y,s+T)) (H (s+T-s)) (by linarith)‖ ≤
    (M * C) * heatKernel (s+T-s).toNNReal (y-x)
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul (hM y)
    (norm_sheChaosKernel_le (a := (x,s)) (b := (y,s+T)) (H (s+T-s)) (by linarith))
    (norm_nonneg _) ((abs_nonneg _).trans (hM y))

include H in
private theorem integrable_test_deterministicKernel (s x T : ℝ) (hT : 0 < T)
    {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) :
    Integrable (fun y ↦ f y * p T x y) := by
  let C := (H (s + T - s)).constant
  have hp : Measurable (fun y ↦ p T x y) :=
    (H (s+T-s)).measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  refine ((integrable_heatKernel_sub T.toNNReal x).const_mul (M * C)).mono'
    (hf.mul hp).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  have hpos := (H (s+T-s)).nonneg T x y hT
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos, mul_assoc]
  exact mul_le_mul (hM y) ((H (s+T-s)).le_mul_full T x y hT (by linarith)) hpos
    ((abs_nonneg _).trans (hM y))

/-- The kernel at positive durations integrated in its terminal position
against the test function `f`. -/
def testedSHEKernel (s x : ℝ) (f : ℝ → ℝ) (T : ℝ≥0) : Lp ℝ 2 whiteNoiseLaw :=
  if h : s < s + (T : ℝ) then
    ∫ y, f y • sheChaosKernel (a := (x,s)) (b := (y,s+(T:ℝ))) (H (s+(T:ℝ)-s)) h
  else 0

/-- A deterministic weak initial limit upgrades to the same limit in (L²)
for the stochastic heat kernel tested in the terminal position. -/
theorem tendsto_testedSHEKernel_of_tendsto_integral (s x : ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) {c : ℝ}
    (hlim : Tendsto (fun T : ℝ≥0 ↦ ∫ y, f y * p (T : ℝ) x y) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (testedSHEKernel H s x f) (𝓝[>] 0) (𝓝 (whiteNoiseConst c)) := by
  let D (T : ℝ≥0) := ∫ y, f y * p (T : ℝ) x y
  let hA := ∑' n, chaosEnvelope (H 1).constant 1 (n + 1)
  have hD : Tendsto (fun T ↦ whiteNoiseConst (D T)) (𝓝[>] 0) (𝓝 (whiteNoiseConst c)) := by
    rw [show (fun T ↦ whiteNoiseConst (D T)) = (fun T ↦ D T • whiteNoiseConst 1) from
      funext fun T ↦ whiteNoiseConst_eq_smul (D T), whiteNoiseConst_eq_smul c]
    exact hlim.smul_const (whiteNoiseConst 1)
  have hPow : Tendsto (fun T : ℝ≥0 ↦ (T : ℝ) ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun T : ℝ≥0 ↦ (T : ℝ) ^ (1 / 4 : ℝ)) :=
      (Real.continuous_rpow_const (q := (1 / 4 : ℝ))).comp NNReal.continuous_coe
    simpa only [NNReal.coe_zero, Real.zero_rpow (show (1 / 4 : ℝ) ≠ 0 by norm_num)] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hErr : Tendsto (fun T ↦ testedSHEKernel H s x f T - whiteNoiseConst (D T))
      (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun T : ℝ≥0 ↦ (M * hA) * (T : ℝ) ^ (1 / 4 : ℝ)) ?_
      (by simpa only [mul_zero] using hPow.const_mul (M * hA))
    have hlt : Iio (1 : ℝ≥0) ∈ 𝓝[>] (0 : ℝ≥0) :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hlt] with T hT hT₁
    have hpos : 0 < (T : ℝ) := NNReal.coe_pos.mpr hT
    have hle : (T : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hT₁.le
    have ht : s < s + (T : ℝ) := by linarith
    have hSto := integrable_test_sheChaosKernel H s x T hpos hf hM
    have hDet := (integrable_test_deterministicKernel H s x T hpos hf hM).smul_const (whiteNoiseConst 1)
    rw [testedSHEKernel, dite_eq_left ht, whiteNoiseConst_eq_smul (D T), ← integral_smul_const,
      ← integral_sub hSto hDet, mul_assoc]
    have hEq (y : ℝ) :
        f y • sheChaosKernel (a := (x,s)) (b := (y,s+(T:ℝ))) (H (s+(T:ℝ)-s)) ht -
          (f y * p (T : ℝ) x y) • whiteNoiseConst 1 =
        f y • (sheChaosKernel (a := (x,s)) (b := (y,s+(T:ℝ))) (H (s+(T:ℝ)-s)) ht -
          whiteNoiseConst (p (T : ℝ) x y)) := by
      rw [smul_sub, whiteNoiseConst_eq_smul (p (T : ℝ) x y), smul_smul]
    simp_rw [hEq]
    exact norm_integral_sheChaosKernel_sub_mean_le H s x T hpos hle hM
  simpa only [sub_add_cancel, zero_add] using hErr.add hD

/-- The full-space kernel starts at the unit point mass in the weak (L²) sense. -/
theorem tendsto_testedFullSHEKernel (s x : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ y, |f y| ≤ M) :
    Tendsto (testedSHEKernel fullSHEKernelBound s x f) (𝓝[>] 0) (𝓝 (whiteNoiseConst (f x))) := by
  apply tendsto_testedSHEKernel_of_tendsto_integral fullSHEKernelBound s x hf.measurable hM
  apply ((tendsto_integral_gaussianReal_of_continuousAt hf.measurable hM
    (x := x) hf.continuousAt).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with T hT
  rw [← integral_heatKernel_mul_eq_integral_gaussianReal (show 0 < T from hT).ne']
  simp only [fullChainKernel, Real.toNNReal_coe, mul_comm]

private theorem integral_test_halfLineChainKernel (K : ℝ≥0 → ℝ≥0 → ℝ≥0 → ℝ)
    (T x : ℝ≥0) (f : ℝ → ℝ) :
    (∫ y, f y * halfLineChainKernel K (T : ℝ) x y) =
      ∫ y in Ioi (0 : ℝ), K T x y.toNNReal * f y := by
  let g (y : ℝ) := K T x y.toNNReal * f y
  have hG : (fun y ↦ f y * halfLineChainKernel K (T : ℝ) x y) = (Ici (0 : ℝ)).indicator g := by
    funext y
    by_cases hy : 0 ≤ y
    · rw [indicator_of_mem (show y ∈ Ici 0 from hy)]
      simp only [halfLineChainKernel, x.coe_nonneg, hy, and_self, ite_true, Real.toNNReal_coe, g, mul_comm]
    · rw [indicator_of_notMem (show y ∉ Ici 0 from hy)]
      simp only [halfLineChainKernel, hy, and_false, ite_false, mul_zero]
  rw [hG, integral_indicator measurableSet_Ici, ← restrict_Ioi_eq_restrict_Ici]

/-- The Dirichlet SHE has the weak unit-delta initial limit from each interior point. -/
theorem tendsto_testedDirichletSHEKernel (s : ℝ) {x : ℝ≥0} (hx : 0 < x)
    {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) :
    Tendsto (testedSHEKernel dirichletSHEKernelBound s x f) (𝓝[>] 0)
      (𝓝 (whiteNoiseConst (f x))) := by
  apply tendsto_testedSHEKernel_of_tendsto_integral dirichletSHEKernelBound s x hf.measurable hM
  simpa only [integral_test_halfLineChainKernel] using tendsto_setIntegral_dirichletHeatKernel hf hM hx

/-- The Robin SHE has the weak unit-delta initial limit, including at the wall. -/
theorem tendsto_testedRobinSHEKernel (α s : ℝ) (x : ℝ≥0)
    {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) :
    Tendsto (testedSHEKernel (robinSHEKernelBound α) s x f) (𝓝[>] 0)
      (𝓝 (whiteNoiseConst (f x))) := by
  apply tendsto_testedSHEKernel_of_tendsto_integral (robinSHEKernelBound α) s x hf.measurable hM
  simpa only [integral_test_halfLineChainKernel] using tendsto_setIntegral_robinHeatKernel hf hM α x

end HalfSpaceKPZ

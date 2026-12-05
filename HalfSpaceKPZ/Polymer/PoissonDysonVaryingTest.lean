module

public import HalfSpaceKPZ.Polymer.PoissonDysonFloorGridLimit

/-! # Diffusive Poisson Dyson transitions with varying backward tests -/

noncomputable section
public section

open Filter MeasureTheory Real
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem poissonDysonCellDensity_ne_top {m : ℕ} (N : ℕ) (rate : ℝ≥0) (s t : ℝ)
    (a : OYParticleConfiguration m) (y : Fin m → ℝ) : poissonDysonCellDensityAtRate N rate s t a y ≠ ∞ := by
  simp only [poissonDysonCellDensityAtRate]
  split
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.zero_ne_top

private theorem brownianDysonDensity_ne_top {m : ℕ} (T : ℝ≥0) (x y : Fin m → ℝ) :
    brownianDysonDensity T x y ≠ ∞ := by
  unfold brownianDysonDensity
  split <;> simp

/-- Moving bounded tests pass through an exact normalized Poisson Dyson
cell-density limit, including the deterministic rounding of each row. -/
theorem tendsto_integral_poissonDysonEndpointMeasure_varying_of_tendsto_atRate {m : ℕ} (hm : 0<m)
    {s t : ℝ} (hst : s≤t) (rate : ℕ → ℝ≥0) (a : ℕ → OYParticleConfiguration m)
    (D : (Fin m → ℝ) → ℝ≥0∞) (mQ : Measurable D) (hQ : (∫⁻ y, D y) = 1) (hDtop : ∀ y, D y ≠ ∞)
    (hDout : ∀ y, ¬StrictMono y → D y = 0)
    (hPD : ∀ y, Tendsto (fun N ↦ poissonDysonCellDensityAtRate N (rate N) s t (a N) y) atTop (𝓝 (D y)))
    (F : ℕ → (Fin m → ℝ) → ℝ) (L : (Fin m → ℝ) → ℝ) (mF : ∀ N, Measurable (F N))
    {C : ℝ} (hF : ∀ N y, ‖F N y‖≤C)
    (hFL : ∀ y, StrictMono y → Tendsto (fun N ↦ F N (poissonDysonRound N t y)) atTop (𝓝 (L y))) :
    Tendsto (fun N ↦ ∫ y, F N y ∂poissonDysonEndpointMeasure_atRate N (rate N) s t (a N)) atTop
      (𝓝 (∫ y, L y ∂volume.withDensity D)) := by
  let P (N : ℕ) (y : Fin m → ℝ) := (poissonDysonCellDensityAtRate N (rate N) s t (a N) y).toReal
  let Q (y : Fin m → ℝ) := (D y).toReal
  let V (N : ℕ) := ∫ y, P N y*F N (poissonDysonRound N t y)
  let W (N : ℕ) := ∫ y, Q y*F N (poissonDysonRound N t y)
  have iQ : Integrable Q := integrable_toReal_of_lintegral_ne_top mQ.aemeasurable (by rw [hQ]; simp)
  have mRound (N : ℕ) : Measurable (fun y ↦ F N (poissonDysonRound N t y)) :=
    (mF N).comp (measurable_poissonDysonRound N t)
  have hW : Tendsto W atTop (𝓝 (∫ y, Q y*L y)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y ↦ C*Q y)
    · exact Eventually.of_forall fun N ↦ (mQ.ennreal_toReal.mul (mRound N)).aestronglyMeasurable
    · exact Eventually.of_forall fun N ↦ ae_of_all _ fun y ↦ by
        rw [norm_mul,Real.norm_of_nonneg (show 0≤Q y from ENNReal.toReal_nonneg),mul_comm C]
        exact mul_le_mul_of_nonneg_left (hF N _) ENNReal.toReal_nonneg
    · exact iQ.const_mul _
    · exact ae_of_all _ fun y ↦ by
        by_cases hy : StrictMono y
        · exact tendsto_const_nhds.mul (hFL y hy)
        · have hz : Q y=0 := by simp only [Q,hDout y hy,ENNReal.toReal_zero]
          simp only [hz,zero_mul,tendsto_const_nhds]
  have hErr : Tendsto (fun N ↦ ‖V N-W N‖) atTop (𝓝 0) := by
    have hL1 := tendsto_integral_abs_poissonDysonCellDensity_sub_of_tendsto_atRate hm hst rate a D mQ hQ hDtop hPD
    have hT : Tendsto (fun N ↦ C*(∫ y, |P N y-Q y|)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hL1.const_mul C
    apply squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) ?_ hT
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have hP := lintegral_poissonDysonCellDensity_le_one_atRate hm hN (rate N) hst (a N)
    have iP : Integrable (P N) := integrable_toReal_of_lintegral_ne_top
      (measurable_poissonDysonCellDensity_atRate hN (rate N) s t (a N)).aemeasurable (lt_of_le_of_lt hP ENNReal.one_lt_top).ne
    have iV := iP.mul_bdd (c := C) (mRound N).aestronglyMeasurable (ae_of_all _ fun _ ↦ hF N _)
    have iW := iQ.mul_bdd (c := C) (mRound N).aestronglyMeasurable (ae_of_all _ fun _ ↦ hF N _)
    change ‖(∫ y, P N y*F N (poissonDysonRound N t y))-(∫ y, Q y*F N (poissonDysonRound N t y))‖≤_
    rw [← integral_sub iV iW,← integral_const_mul]
    apply norm_integral_le_of_norm_le ((iP.sub iQ).abs.const_mul _)
    exact ae_of_all _ fun y ↦ by
      simp only [← sub_mul,norm_mul,Real.norm_eq_abs]
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (hF N _) (abs_nonneg _)
  have hV : Tendsto V atTop (𝓝 (∫ y, Q y*L y)) := by
    have h := (tendsto_zero_iff_norm_tendsto_zero.mpr hErr).add hW
    simpa only [sub_add_cancel,zero_add] using h
  rw [integral_withDensity_eq_integral_toReal_smul mQ
    (ae_of_all _ fun y ↦ (hDtop y).lt_top) L]
  apply hV.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  rw [← map_poissonDysonCellDensity_round_atRate hN (rate N) hst,
    integral_map (measurable_poissonDysonRound N t).aemeasurable (mF N).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (measurable_poissonDysonCellDensity_atRate hN (rate N) s t (a N))
      (ae_of_all _ fun y ↦ lt_top_iff_ne_top.mpr (poissonDysonCellDensity_ne_top _ _ _ _ _ y))]
  rfl

/-- Spatial cell averaging permits moving bounded tests with convergence
along the actual rounded spatial coordinates in the ordered chamber. -/
theorem tendsto_integral_poissonDysonEndpointMeasure_varying_atRate {m : ℕ} (hm : 0<m) {s t : ℝ}
    (hst : s<t) (ht : 0<t) (rate : ℕ → ℝ≥0) {B : ℝ}
    (hr : ∀ᶠ N in atTop, |(rate N:ℝ)*(t-s)-(N:ℝ)*(t-s)|≤B)
    (a : ℕ → OYParticleConfiguration m) (x : Fin m → ℝ) (hx : StrictMono x)
    (ha : Tendsto (fun N ↦ poissonDysonCenter N s (a N)) atTop (𝓝 x))
    (F : ℕ → (Fin m → ℝ) → ℝ) (L : (Fin m → ℝ) → ℝ) (mF : ∀ N, Measurable (F N))
    {C : ℝ} (hF : ∀ N y, ‖F N y‖≤C)
    (hFL : ∀ y, StrictMono y → Tendsto (fun N ↦ F N (poissonDysonRound N t y)) atTop (𝓝 (L y))) :
    Tendsto (fun N ↦ ∫ y, F N y ∂poissonDysonEndpointMeasure_atRate N (rate N) s t (a N)) atTop
      (𝓝 (∫ y, L y ∂brownianDysonKernel (t-s).toNNReal x)) := by
  have hD : 0<(t-s).toNNReal := Real.toNNReal_pos.mpr (sub_pos.mpr hst)
  rw [brownianDysonKernel_apply_of_strictMono _ hx]
  exact tendsto_integral_poissonDysonEndpointMeasure_varying_of_tendsto_atRate hm hst.le rate a
    (brownianDysonDensity (t-s).toNNReal x)
    ((measurable_brownianDysonDensity (t-s).toNNReal).comp (measurable_const.prodMk measurable_id))
    (lintegral_brownianDysonDensity hD hx) (brownianDysonDensity_ne_top _ _)
    (fun y hy ↦ by simp [brownianDysonDensity,hy])
    (tendsto_poissonDysonCellDensity_atRate hst ht rate hr a x hx ha) F L mF hF hFL

end HalfSpaceKPZ.Polymer

module

public import HalfSpaceKPZ.Polymer.PoissonDysonCellMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Weak convergence of the actual diffusive Poisson Dyson endpoint law -/

noncomputable section
public section

open Filter Finset MeasureTheory Real Set
open scoped Classical ENNReal NNReal Topology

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

/-- The normalized pointwise limit of ordered Poisson Dyson cell densities
implies convergence of the densities in `L¹`. -/
theorem tendsto_integral_abs_poissonDysonCellDensity_sub_of_tendsto_atRate {m : ℕ} (hm : 0<m)
    {s t : ℝ} (hst : s≤t) (rate : ℕ → ℝ≥0) (a : ℕ → OYParticleConfiguration m)
    (D : (Fin m → ℝ) → ℝ≥0∞) (mQ : Measurable D) (hQ : (∫⁻ y, D y) = 1) (hDtop : ∀ y, D y ≠ ∞)
    (hPD : ∀ y, Tendsto (fun N ↦ poissonDysonCellDensityAtRate N (rate N) s t (a N) y) atTop (𝓝 (D y))) :
    Tendsto (fun N ↦ ∫ y, |(poissonDysonCellDensityAtRate N (rate N) s t (a N) y).toReal-(D y).toReal|)
      atTop (𝓝 0) := by
  let P (N : ℕ) (y : Fin m → ℝ) := (poissonDysonCellDensityAtRate N (rate N) s t (a N) y).toReal
  let Q (y : Fin m → ℝ) := (D y).toReal
  have iQ : Integrable Q := integrable_toReal_of_lintegral_ne_top mQ.aemeasurable (by rw [hQ]; simp)
  have hQi : (∫ y, Q y)=1 := by
    rw [integral_toReal mQ.aemeasurable
      (ae_of_all _ fun y ↦ lt_top_iff_ne_top.mpr (hDtop y)),hQ]
    exact ENNReal.toReal_one
  have hMlim : Tendsto (fun N ↦ ∫ y, min (P N y) (Q y)) atTop (𝓝 (∫ y, Q y)) := by
    apply tendsto_integral_filter_of_dominated_convergence Q
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
      exact ((measurable_poissonDysonCellDensity_atRate hN (rate N) s t (a N)).ennreal_toReal.min mQ.ennreal_toReal).aestronglyMeasurable
    · exact Eventually.of_forall fun N ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
        exact min_le_right _ _
    · exact iQ
    · exact ae_of_all _ fun y ↦ by
        have h := (ENNReal.tendsto_toReal (hDtop y)).comp
          (hPD y)
        simpa only [Function.comp_apply,min_self,Q,P] using h.min (tendsto_const_nhds (x := Q y))
  change Tendsto (fun N ↦ ∫ y, |P N y-Q y|) atTop (𝓝 0)
  have hUpper : Tendsto (fun N ↦ 2*(1-∫ y, min (P N y) (Q y))) atTop (𝓝 0) := by
    rw [hQi] at hMlim
    simpa only [sub_self,mul_zero] using ((tendsto_const_nhds (x := (1:ℝ))).sub hMlim).const_mul (2:ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hP := lintegral_poissonDysonCellDensity_le_one_atRate hm hN (rate N) hst (a N)
  have mP := measurable_poissonDysonCellDensity_atRate hN (rate N) s t (a N)
  have iP : Integrable (P N) := integrable_toReal_of_lintegral_ne_top mP.aemeasurable
    (lt_of_le_of_lt hP ENNReal.one_lt_top).ne
  have hPi : (∫ y, P N y)≤1 := by
    rw [integral_toReal mP.aemeasurable
      (ae_of_all _ fun y ↦ lt_top_iff_ne_top.mpr (poissonDysonCellDensity_ne_top _ _ _ _ _ y))]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hP
  have iM : Integrable (fun y ↦ min (P N y) (Q y)) := iP.inf iQ
  have hAbs (y : Fin m → ℝ) : |P N y-Q y| = P N y+Q y-2*min (P N y) (Q y) := by
    by_cases h : P N y≤Q y
    · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h)),min_eq_right (le_of_not_ge h)]; ring
  simp_rw [hAbs]
  have iAdd : Integrable (fun y ↦ P N y+Q y) := iP.add iQ
  rw [integral_sub iAdd (iM.const_mul _),integral_add iP iQ,integral_const_mul,hQi]
  linarith only [hPi]

/-- Scheffé's argument for normalized Brownian Dyson cell-density limits.
The approximating mass bound and the exact limiting mass suffice. -/
theorem tendsto_integral_abs_poissonDysonCellDensity_sub_atRate {m : ℕ} (hm : 0<m) {s t : ℝ}
    (hst : s<t) (ht : 0<t) (rate : ℕ → ℝ≥0) {B : ℝ}
    (hr : ∀ᶠ N in atTop, |(rate N:ℝ)*(t-s)-(N:ℝ)*(t-s)|≤B)
    (a : ℕ → OYParticleConfiguration m) (x : Fin m → ℝ) (hx : StrictMono x)
    (ha : Tendsto (fun N ↦ poissonDysonCenter N s (a N)) atTop (𝓝 x)) :
    Tendsto (fun N ↦ ∫ y, |(poissonDysonCellDensityAtRate N (rate N) s t (a N) y).toReal-
      (brownianDysonDensity (t-s).toNNReal x y).toReal|) atTop (𝓝 0) := by
  have hD : 0<(t-s).toNNReal := Real.toNNReal_pos.mpr (sub_pos.mpr hst)
  exact tendsto_integral_abs_poissonDysonCellDensity_sub_of_tendsto_atRate hm hst.le rate a
    (brownianDysonDensity (t-s).toNNReal x)
    ((measurable_brownianDysonDensity (t-s).toNNReal).comp (measurable_const.prodMk measurable_id))
    (lintegral_brownianDysonDensity hD hx) (brownianDysonDensity_ne_top _ _)
    (tendsto_poissonDysonCellDensity_atRate hst ht rate hr a x hx ha)

/-- Integrals of any bounded continuous test of the transformed
Poisson endpoint converge to the Brownian Dyson transition from the
limiting strictly ordered start. -/
theorem tendsto_integral_poissonDysonEndpointMeasure_atRate {m : ℕ} (hm : 0<m) {s t : ℝ}
    (hst : s<t) (ht : 0<t) (rate : ℕ → ℝ≥0) {B : ℝ}
    (hr : ∀ᶠ N in atTop, |(rate N:ℝ)*(t-s)-(N:ℝ)*(t-s)|≤B)
    (a : ℕ → OYParticleConfiguration m) (x : Fin m → ℝ) (hx : StrictMono x)
    (ha : Tendsto (fun N ↦ poissonDysonCenter N s (a N)) atTop (𝓝 x))
    (F : BoundedContinuousFunction (Fin m → ℝ) ℝ) :
    Tendsto (fun N ↦ ∫ y, F y ∂poissonDysonEndpointMeasure_atRate N (rate N) s t (a N)) atTop
      (𝓝 (∫ y, F y ∂brownianDysonKernel (t-s).toNNReal x)) := by
  let P (N : ℕ) (y : Fin m → ℝ) := (poissonDysonCellDensityAtRate N (rate N) s t (a N) y).toReal
  let Q (y : Fin m → ℝ) := (brownianDysonDensity (t-s).toNNReal x y).toReal
  let V (N : ℕ) := ∫ y, P N y*F (poissonDysonRound N t y)
  let W (N : ℕ) := ∫ y, Q y*F (poissonDysonRound N t y)
  have hD : 0<(t-s).toNNReal := Real.toNNReal_pos.mpr (sub_pos.mpr hst)
  have mQ : Measurable (brownianDysonDensity (t-s).toNNReal x) :=
    (measurable_brownianDysonDensity (t-s).toNNReal).comp (measurable_const.prodMk measurable_id)
  have hQ := lintegral_brownianDysonDensity hD hx
  have iQ : Integrable Q := integrable_toReal_of_lintegral_ne_top mQ.aemeasurable (by rw [hQ]; simp)
  have hRound (y : Fin m → ℝ) : Tendsto (fun N ↦ poissonDysonRound N t y) atTop (𝓝 y) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact tendsto_oyPoissonSpatialGridRank_center t (y i)
  have mF (N : ℕ) : Measurable (fun y ↦ F (poissonDysonRound N t y)) :=
    F.continuous.measurable.comp (measurable_poissonDysonRound N t)
  have hW : Tendsto W atTop (𝓝 (∫ y, Q y*F y)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖F‖*Q y)
    · exact Eventually.of_forall fun N ↦ (mQ.ennreal_toReal.mul (mF N)).aestronglyMeasurable
    · exact Eventually.of_forall fun N ↦ ae_of_all _ fun y ↦ by
        rw [norm_mul,Real.norm_of_nonneg (show 0≤Q y from ENNReal.toReal_nonneg),mul_comm ‖F‖]
        exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) ENNReal.toReal_nonneg
    · exact iQ.const_mul _
    · exact ae_of_all _ fun y ↦ tendsto_const_nhds.mul (F.continuous.continuousAt.tendsto.comp (hRound y))
  have hErr : Tendsto (fun N ↦ ‖V N-W N‖) atTop (𝓝 0) := by
    have hL1 := tendsto_integral_abs_poissonDysonCellDensity_sub_atRate hm hst ht rate hr a x hx ha
    have hT : Tendsto (fun N ↦ ‖F‖*(∫ y, |P N y-Q y|)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hL1.const_mul ‖F‖
    apply squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) ?_ hT
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have hP := lintegral_poissonDysonCellDensity_le_one_atRate hm hN (rate N) hst.le (a N)
    have iP : Integrable (P N) := integrable_toReal_of_lintegral_ne_top
      (measurable_poissonDysonCellDensity_atRate hN (rate N) s t (a N)).aemeasurable (lt_of_le_of_lt hP ENNReal.one_lt_top).ne
    have iV := iP.mul_bdd (c := ‖F‖) (mF N).aestronglyMeasurable (ae_of_all _ fun _ ↦ F.norm_coe_le_norm _)
    have iW := iQ.mul_bdd (c := ‖F‖) (mF N).aestronglyMeasurable (ae_of_all _ fun _ ↦ F.norm_coe_le_norm _)
    change ‖(∫ y, P N y*F (poissonDysonRound N t y))-(∫ y, Q y*F (poissonDysonRound N t y))‖≤_
    rw [← integral_sub iV iW,← integral_const_mul]
    apply norm_integral_le_of_norm_le ((iP.sub iQ).abs.const_mul _)
    exact ae_of_all _ fun y ↦ by
      simp only [← sub_mul,norm_mul,Real.norm_eq_abs]
      rw [mul_comm ‖F‖]
      exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (abs_nonneg _)
  have hV : Tendsto V atTop (𝓝 (∫ y, Q y*F y)) := by
    have h := (tendsto_zero_iff_norm_tendsto_zero.mpr hErr).add hW
    simpa only [sub_add_cancel,zero_add] using h
  rw [brownianDysonKernel_apply_of_strictMono _ hx,
    integral_withDensity_eq_integral_toReal_smul mQ
      (ae_of_all _ fun y ↦ lt_top_iff_ne_top.mpr (brownianDysonDensity_ne_top _ _ y)) F]
  apply hV.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  rw [← map_poissonDysonCellDensity_round_atRate hN (rate N) hst.le,
    integral_map (measurable_poissonDysonRound N t).aemeasurable F.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (measurable_poissonDysonCellDensity_atRate hN (rate N) s t (a N))
      (ae_of_all _ fun y ↦ lt_top_iff_ne_top.mpr (poissonDysonCellDensity_ne_top _ _ _ _ _ y))]
  rfl

/-- The Brownian Dyson endpoint transition as a probability measure. -/
def brownianDysonEndpointLaw {m : ℕ} {T : ℝ≥0} (hT : 0<T) (x : Fin m → ℝ) :
    ProbabilityMeasure (Fin m → ℝ) :=
  letI := isMarkovKernel_brownianDysonKernel (n:=m) hT
  (brownianDysonKernel T x).toProbabilityMeasure

@[simp] theorem coe_brownianDysonEndpointLaw {m : ℕ} {T : ℝ≥0} (hT : 0<T) (x : Fin m → ℝ) :
    (brownianDysonEndpointLaw hT x : Measure (Fin m → ℝ)) = brownianDysonKernel T x := by
  unfold brownianDysonEndpointLaw
  rfl

/-- Weak convergence of normalized endpoint laws from moving lattice
starts whose centered limits are strictly ordered. -/
theorem tendsto_poissonDysonEndpointLaw_atRate {m : ℕ} (hm : 0<m) {s t : ℝ}
    (hst : s<t) (ht : 0<t) (rate : ℕ → ℝ≥0) {B : ℝ}
    (hr : ∀ᶠ N in atTop, |(rate N:ℝ)*(t-s)-(N:ℝ)*(t-s)|≤B)
    (a : ℕ → OYParticleConfiguration m) (x : Fin m → ℝ) (hx : StrictMono x)
    (ha : Tendsto (fun N ↦ poissonDysonCenter N s (a N)) atTop (𝓝 x)) :
    Tendsto (fun N ↦ poissonDysonEndpointLaw_atRate hm N (rate N) hst.le (a N)) atTop
      (𝓝 (brownianDysonEndpointLaw (Real.toNNReal_pos.mpr (sub_pos.mpr hst)) x)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  simpa only [coe_poissonDysonEndpointLaw_atRate,coe_brownianDysonEndpointLaw] using
    tendsto_integral_poissonDysonEndpointMeasure_atRate hm hst ht rate hr a x hx ha F

theorem tendsto_integral_abs_poissonDysonCellDensity_sub {m : ℕ} (hm : 0<m) {s t : ℝ}
    (hst : s<t) (ht : 0<t) (a : ℕ → OYParticleConfiguration m) (x : Fin m → ℝ) (hx : StrictMono x)
    (ha : Tendsto (fun N ↦ poissonDysonCenter N s (a N)) atTop (𝓝 x)) :
    Tendsto (fun N ↦ ∫ y, |(poissonDysonCellDensity N s t (a N) y).toReal-
      (brownianDysonDensity (t-s).toNNReal x y).toReal|) atTop (𝓝 0) :=
  tendsto_integral_abs_poissonDysonCellDensity_sub_atRate hm hst ht (fun N ↦ (N:ℝ≥0)) (B:=0)
    (Eventually.of_forall fun N ↦ by simp) a x hx ha

theorem tendsto_integral_poissonDysonEndpointMeasure {m : ℕ} (hm : 0<m) {s t : ℝ}
    (hst : s<t) (ht : 0<t) (a : ℕ → OYParticleConfiguration m) (x : Fin m → ℝ) (hx : StrictMono x)
    (ha : Tendsto (fun N ↦ poissonDysonCenter N s (a N)) atTop (𝓝 x))
    (F : BoundedContinuousFunction (Fin m → ℝ) ℝ) :
    Tendsto (fun N ↦ ∫ y, F y ∂poissonDysonEndpointMeasure N s t (a N)) atTop
      (𝓝 (∫ y, F y ∂brownianDysonKernel (t-s).toNNReal x)) := by
  unfold poissonDysonEndpointMeasure
  exact tendsto_integral_poissonDysonEndpointMeasure_atRate hm hst ht (fun N ↦ (N:ℝ≥0)) (B:=0)
    (Eventually.of_forall fun N ↦ by simp) a x hx ha F

theorem tendsto_poissonDysonEndpointLaw {m : ℕ} (hm : 0<m) {s t : ℝ}
    (hst : s<t) (ht : 0<t) (a : ℕ → OYParticleConfiguration m) (x : Fin m → ℝ) (hx : StrictMono x)
    (ha : Tendsto (fun N ↦ poissonDysonCenter N s (a N)) atTop (𝓝 x)) :
    Tendsto (fun N ↦ poissonDysonEndpointLaw hm N hst.le (a N)) atTop
      (𝓝 (brownianDysonEndpointLaw (Real.toNNReal_pos.mpr (sub_pos.mpr hst)) x)) := by
  unfold poissonDysonEndpointLaw
  exact tendsto_poissonDysonEndpointLaw_atRate hm hst ht (fun N ↦ (N:ℝ≥0)) (B:=0)
    (Eventually.of_forall fun N ↦ by simp) a x hx ha

end HalfSpaceKPZ.Polymer

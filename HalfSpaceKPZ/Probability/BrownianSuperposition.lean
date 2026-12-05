module

public import HalfSpaceKPZ.Probability.BrownianContinuous
public import HalfSpaceKPZ.Probability.SHESpatialSymmetry
public import HalfSpaceKPZ.Probability.L2Tensor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # SHE superposition against independent half-Brownian initial data -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HalfSpaceKPZ

/-- The positive half-line Brownian weight with drift `-α`. -/
@[expose] def brownianInitialWeight (α : ℝ) (y : ℝ≥0) (B : C(ℝ≥0, ℝ)) : ℝ :=
  Real.exp (B y - α * (y : ℝ))

theorem measurable_brownianInitialWeight (α : ℝ) :
    Measurable (Function.uncurry (brownianInitialWeight α)) := by
  have hEval : Continuous (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ z.2 z.1) :=
    continuous_eval.comp continuous_swap
  exact (hEval.measurable.sub (measurable_fst.subtypeVal.const_mul α)).exp

private theorem brownianInitialWeight_sq (α : ℝ) (y : ℝ≥0) (B : C(ℝ≥0, ℝ)) :
    (brownianInitialWeight α y B) ^ 2 =
      Real.exp (-2 * α * y) * Real.exp (2 * B y) := by
  rw [brownianInitialWeight, pow_two, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem memLp_brownianInitialWeight (α : ℝ) (y : ℝ≥0) :
    MemLp (brownianInitialWeight α y) 2 brownianPathLaw := by
  refine (memLp_two_iff_integrable_sq ((measurable_brownianInitialWeight α).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr ?_
  change Integrable (fun B ↦ (brownianInitialWeight α y B) ^ 2) brownianPathLaw
  simp_rw [brownianInitialWeight_sq]
  exact ((isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.hasLaw_eval y).integrable_fun_comp
    (integrable_exp_mul_gaussianReal 2)).const_mul _

/-- The Brownian initial weight as a square-integrable random variable. -/
def brownianInitialL2 (α : ℝ) (y : ℝ≥0) : Lp ℝ 2 brownianPathLaw :=
  (memLp_brownianInitialWeight α y).toLp (brownianInitialWeight α y)

theorem coeFn_brownianInitialL2 (α : ℝ) (y : ℝ≥0) :
    ⇑(brownianInitialL2 α y) =ᵐ[brownianPathLaw] brownianInitialWeight α y :=
  (memLp_brownianInitialWeight α y).coeFn_toLp

theorem norm_brownianInitialL2 (α : ℝ) (y : ℝ≥0) :
    ‖brownianInitialL2 α y‖ = Real.exp ((1 - α) * y) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).mp
  rw [norm_sq_L2_eq_integral_sq,
    integral_congr_ae ((coeFn_brownianInitialL2 α y).mono fun _ h ↦ congrArg (· ^ 2) h)]
  simp_rw [brownianInitialWeight_sq]
  rw [integral_const_mul, ← mgf, mgf_gaussianReal
      (isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.hasLaw_eval y),
    ← Real.exp_add, pow_two (Real.exp ((1 - α) * (y : ℝ))), ← Real.exp_add]
  congr 1
  ring

theorem stronglyMeasurable_brownianInitialL2 (α : ℝ) :
    StronglyMeasurable (brownianInitialL2 α) :=
  stronglyMeasurable_toLp_of_uncurry (measurable_brownianInitialWeight α)
    (memLp_brownianInitialWeight α)

/-- The independent probability space for a Brownian path and the common noise. -/
abbrev brownianNoiseLaw : Measure (C(ℝ≥0, ℝ) × (NoiseTests → ℝ)) :=
  brownianPathLaw.prod whiteNoiseLaw

/-- The endpoints used for superposition, with the initial position varying. -/
def superpositionEndpoints (s t y x : ℝ) (hst : s < t) : DirectedEndpoints :=
  ⟨((y,s), (x,t)), hst⟩

private theorem measurable_superpositionEndpoints (s t x : ℝ) (hst : s < t) :
    Measurable (fun y ↦ superpositionEndpoints s t y x hst) :=
  (measurable_id.prodMk measurable_const |>.prodMk measurable_const).subtype_mk

/-- The integrand of a half-Brownian superposition, on independent path and
noise coordinates. -/
@[expose] def brownianSHEIntegrand {p : ℝ → ℝ → ℝ → ℝ} (H : ∀ T, GaussianKernelBound p T)
    (α s t x : ℝ) (hst : s < t) (y : ℝ) : Lp ℝ 2 brownianNoiseLaw :=
  l2Tensor (brownianInitialL2 α y.toNNReal)
    (sheChaosKernel (a := (y,s)) (b := (x,t)) (H (t - s)) hst)

theorem stronglyMeasurable_brownianSHEIntegrand {p : ℝ → ℝ → ℝ → ℝ} (H : ∀ T, GaussianKernelBound p T)
    (α s t x : ℝ) (hst : s < t) :
    StronglyMeasurable (brownianSHEIntegrand H α s t x hst) := by
  let F := fun y : ℝ ↦ brownianInitialL2 α y.toNNReal
  let G := fun y : ℝ ↦ sheChaosKernel (a := (y,s)) (b := (x,t)) (H (t-s)) hst
  have hF : StronglyMeasurable F :=
    (stronglyMeasurable_brownianInitialL2 α).comp_measurable measurable_real_toNNReal
  have hG : StronglyMeasurable G :=
    (stronglyMeasurable_sheChaosKernel_family H).comp_measurable
      (measurable_superpositionEndpoints s t x hst)
  have hC : Continuous (fun g : Lp ℝ 2 brownianPathLaw × Lp ℝ 2 whiteNoiseLaw ↦ l2TensorCLM g.1 g.2) :=
    (l2TensorCLM.continuous.comp continuous_fst).clm_apply continuous_snd
  change StronglyMeasurable (fun y ↦ l2Tensor (F y) (G y))
  simpa only [l2TensorCLM_apply] using hC.comp_stronglyMeasurable (hF.prodMk hG)

theorem integrableOn_brownianSHEIntegrand {p : ℝ → ℝ → ℝ → ℝ} (H : ∀ T, GaussianKernelBound p T)
    (α s t x : ℝ) (hst : s < t) :
    IntegrableOn (brownianSHEIntegrand H α s t x hst) (Ioi 0) := by
  let T := (t-s).toNNReal
  let C := sheKernelEnvelope (H (t-s)).constant (t-s)
  have hT : T ≠ 0 := (Real.toNNReal_pos.mpr (sub_pos.mpr hst)).ne'
  have h : IntegrableOn (fun y : ℝ ↦ C * (Real.exp (-(α - 1) * y) * heatKernel T (-x + y))) (Ioi 0) :=
    ((integrable_robin_correction hT (α - 1) (-x)).const_mul C).integrableOn
  refine h.mono' (stronglyMeasurable_brownianSHEIntegrand H α s t x hst).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
  have hNorm : ‖brownianSHEIntegrand H α s t x hst y‖ =
      ‖brownianInitialL2 α y.toNNReal‖ *
        ‖sheChaosKernel (a := (y,s)) (b := (x,t)) (H (t-s)) hst‖ :=
    norm_l2Tensor (brownianInitialL2 α y.toNNReal)
      (sheChaosKernel (a := (y,s)) (b := (x,t)) (H (t-s)) hst)
  have hBound : ‖sheChaosKernel (a := (y,s)) (b := (x,t)) (H (t-s)) hst‖ ≤
      C * heatKernel T (x - y) :=
    norm_sheChaosKernel_le (a := (y,s)) (b := (x,t)) (H (t-s)) hst
  rw [hNorm, norm_brownianInitialL2, Real.coe_toNNReal _ (show 0 ≤ y from (show 0 < y from hy).le)]
  calc
    _ ≤ Real.exp ((1 - α) * y) * (C * heatKernel T (x - y)) :=
      mul_le_mul_of_nonneg_left hBound (Real.exp_nonneg _)
    _ = _ := by
      rw [show -x + y = -(x - y) by ring, heatKernel_neg, show -(α - 1) = 1 - α by ring]
      exact mul_left_comm _ _ _

/-- The half-Brownian superposition of the kernel as an (L²) random variable. -/
@[expose] def brownianSHESuperposition {p : ℝ → ℝ → ℝ → ℝ} (H : ∀ T, GaussianKernelBound p T)
    (α s t x : ℝ) (hst : s < t) : Lp ℝ 2 brownianNoiseLaw :=
  ∫ y in Ioi (0 : ℝ), brownianSHEIntegrand H α s t x hst y

/-- Integration of the joint kernel version recovers the Brownian
superposition almost surely. -/
theorem coeFn_brownianSHESuperposition {p : ℝ → ℝ → ℝ → ℝ} (H : ∀ T, GaussianKernelBound p T)
    (α s t x : ℝ) (hst : s < t) {Z : DirectedEndpoints × (NoiseTests → ℝ) → ℝ}
    (hm : Measurable Z)
    (hZ : ∀ e : DirectedEndpoints, (fun ω ↦ Z (e, ω)) =ᵐ[whiteNoiseLaw]
      ⇑(sheChaosKernel (H (e.val.2.2 - e.val.1.2)) e.property)) :
    ⇑(brownianSHESuperposition H α s t x hst) =ᵐ[brownianNoiseLaw] fun z ↦
      ∫ y in Ioi (0 : ℝ), brownianInitialWeight α y.toNNReal z.1 *
        Z (superpositionEndpoints s t y x hst, z.2) := by
  let G (d : ℝ × (C(ℝ≥0, ℝ) × (NoiseTests → ℝ))) :=
    brownianInitialWeight α d.1.toNNReal d.2.1 * Z (superpositionEndpoints s t d.1 x hst, d.2.2)
  have hmG : Measurable G :=
    ((measurable_brownianInitialWeight α).comp
      (measurable_fst.real_toNNReal.prodMk measurable_snd.fst)).mul
      (hm.comp (((measurable_superpositionEndpoints s t x hst).comp measurable_fst).prodMk measurable_snd.snd))
  have hEq (y : ℝ) : (fun z ↦ G (y,z)) =ᵐ[brownianNoiseLaw] ⇑(brownianSHEIntegrand H α s t x hst y) := by
    change _ =ᵐ[brownianPathLaw.prod whiteNoiseLaw] _
    filter_upwards [coeFn_l2Tensor (brownianInitialL2 α y.toNNReal)
      (sheChaosKernel (a := (y,s)) (b := (x,t)) (H (t-s)) hst),
      Measure.quasiMeasurePreserving_fst.ae_eq_comp (coeFn_brownianInitialL2 α y.toNNReal),
      Measure.quasiMeasurePreserving_snd.ae_eq_comp (hZ (superpositionEndpoints s t y x hst))]
      with z hT hB hN
    change G (y,z) = l2Tensor (brownianInitialL2 α y.toNNReal)
      (sheChaosKernel (a := (y,s)) (b := (x,t)) (H (t-s)) hst) z
    rw [hT]
    exact congrArg₂ (· * ·) hB.symm hN
  have : SigmaFinite brownianNoiseLaw := inferInstance
  exact coeFn_integral_L2_eq_integral_pointwise hmG hEq
    (integrableOn_brownianSHEIntegrand H α s t x hst)

private theorem brownianInitialL2_sub (α v : ℝ) (y : ℝ≥0) :
    brownianInitialL2 (α - v) y = Real.exp (v * y) • brownianInitialL2 α y := by
  apply Lp.ext
  filter_upwards [coeFn_brownianInitialL2 (α - v) y, coeFn_brownianInitialL2 α y,
    Lp.coeFn_smul (Real.exp (v * y)) (brownianInitialL2 α y)] with p h₁ h₂ h₃
  rw [h₁, h₃]
  change brownianInitialWeight (α - v) y p = Real.exp (v * y) * brownianInitialL2 α y p
  rw [show brownianInitialL2 α y p = _ from h₂, brownianInitialWeight, brownianInitialWeight,
    ← Real.exp_add]
  congr 1
  ring

/-- The parabolic correction and the change of Brownian drift hold together on
the reindexed common noise, with the Brownian path left fixed. -/
theorem brownianSHESuperposition_full_reindex_shear (α v : ℝ) {t : ℝ} (ht : 0 < t) :
    let he := measurePreserving_spatialAffineOnTime (ε := 1) (by norm_num) v 0
    Lp.compMeasurePreserving _
      ((MeasurePreserving.id brownianPathLaw).prod (measurePreserving_reindexWhiteNoise he))
      (brownianSHESuperposition fullSHEKernelBound α 0 t (v * t) ht) =
    Real.exp (-v ^ 2 * t / 2) • brownianSHESuperposition fullSHEKernelBound (α - v) 0 t 0 ht := by
  intro he
  let P := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ _
    ((MeasurePreserving.id brownianPathLaw).prod (measurePreserving_reindexWhiteNoise he))
  let c := Real.exp (-v ^ 2 * t / 2)
  change P (brownianSHESuperposition fullSHEKernelBound α 0 t (v * t) ht) = _
  rw [brownianSHESuperposition, brownianSHESuperposition, ← P.integral_comp_comm, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
  have hK : Lp.compMeasurePreserving _ (measurePreserving_reindexWhiteNoise he)
      (fullSHEKernel 0 y t (v * t) ht) =
        Real.exp (v * y - v ^ 2 * t / 2) • fullSHEKernel 0 y t 0 ht := by
    have h := fullSHEKernel_spatialAffineOnTime (ε := 1) (by norm_num) v 0 0 y t 0 ht
    simpa [spatialAffineOnTime] using h
  change Lp.compMeasurePreserving _
      ((MeasurePreserving.id brownianPathLaw).prod (measurePreserving_reindexWhiteNoise he))
      (l2Tensor (brownianInitialL2 α y.toNNReal) (fullSHEKernel 0 y t (v * t) ht)) =
    c • l2Tensor (brownianInitialL2 (α - v) y.toNNReal) (fullSHEKernel 0 y t 0 ht)
  rw [compMeasurePreserving_l2Tensor_snd (measurePreserving_reindexWhiteNoise he), hK, brownianInitialL2_sub,
    l2Tensor_smul_left, l2Tensor_smul_right, smul_smul, Real.coe_toNNReal _ hy.le,
    show v * y - v ^ 2 * t / 2 = -v ^ 2 * t / 2 + v * y by ring, Real.exp_add]

/-- The distributional drift-shift formula for the full-space half-Brownian
superposition. A terminal displacement `v * t` shifts the initial drift
parameter from `α` to `α - v`. -/
theorem map_brownianSHESuperposition_full_shear (α v : ℝ) {t : ℝ} (ht : 0 < t) :
    brownianNoiseLaw.map (⇑(brownianSHESuperposition fullSHEKernelBound α 0 t (v * t) ht)) =
      brownianNoiseLaw.map (fun ω ↦ Real.exp (-v ^ 2 * t / 2) *
        brownianSHESuperposition fullSHEKernelBound (α - v) 0 t 0 ht ω) := by
  let he := measurePreserving_spatialAffineOnTime (ε := 1) (by norm_num) v 0
  let hmp := (MeasurePreserving.id brownianPathLaw).prod (measurePreserving_reindexWhiteNoise he)
  let F := brownianSHESuperposition fullSHEKernelBound α 0 t (v * t) ht
  let G := brownianSHESuperposition fullSHEKernelBound (α - v) 0 t 0 ht
  let c := Real.exp (-v ^ 2 * t / 2)
  have h : Lp.compMeasurePreserving _ hmp F = c • G :=
    brownianSHESuperposition_full_reindex_shear α v ht
  have hAe := (Lp.coeFn_compMeasurePreserving F hmp).symm.trans (h ▸ Lp.coeFn_smul c G)
  calc
    _ = (brownianNoiseLaw.map _).map (⇑F) :=
      congrArg (fun μ ↦ μ.map (⇑F)) hmp.map_eq.symm
    _ = _ := by
      rw [Measure.map_map (Lp.stronglyMeasurable F).measurable hmp.measurable]
      exact Measure.map_congr hAe

end HalfSpaceKPZ

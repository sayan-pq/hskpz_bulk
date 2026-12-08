import AHMeasureCompat
import AggarwalHuang.RecenteringHeightComparison
import AggarwalHuang.RecenteringSandwichProfiles
import SixVertexJams.BrownianGibbsTestFunctions

/-!
# Averaging the ordered boundary comparison

An exterior that misses its comparison event contributes at most its
probability to a test with values in the unit interval.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped BoundedContinuousFunction ENNReal Topology

noncomputable section

private theorem integrate_order_except {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → ℝ} {g : Y → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf01 : ∀ᵐ x ∂μ, f x ∈ Icc 0 1) (hg01 : ∀ᵐ y ∂ν, g y ∈ Icc 0 1)
    {E : Set X} {D : Set Y} (hE : MeasurableSet E) (hD : MeasurableSet D)
    (hComp : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, x ∈ E → y ∈ D → f x ≤ g y) :
    (∫ x, f x ∂μ) ≤ (∫ y, g y ∂ν) + μ.real Eᶜ + ν.real Dᶜ := by
  have hBdf : Integrable f μ := (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (hf01.mono fun x hx => by simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2)
  have hBdg : Integrable g ν := (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable
    (hg01.mono fun y hy => by simpa only [Real.norm_eq_abs, abs_of_nonneg hy.1] using hy.2)
  have hI : ∀ᵐ x ∂μ, f x ≤ ((∫ y, g y ∂ν) + ν.real Dᶜ) + Eᶜ.indicator (1 : X → ℝ) x := by
    filter_upwards [hf01, hComp] with x hx hCx
    by_cases hxE : x ∈ E
    · rw [indicator_of_notMem (by simpa using hxE), add_zero]
      have hDiverse : ∀ᵐ y ∂ν, f x ≤ g y + Dᶜ.indicator (1 : Y → ℝ) y := by
        filter_upwards [hg01, hCx] with y hy hCy
        by_cases hyD : y ∈ D
        · rw [indicator_of_notMem (by simpa using hyD), add_zero]
          exact hCy hxE hyD
        · rw [indicator_of_mem (by simpa using hyD), Pi.one_apply]
          linarith only [hx.2, hy.1]
      have hInd : Integrable (Dᶜ.indicator (1 : Y → ℝ)) ν :=
        (integrable_const _).indicator hD.compl
      have h := integral_mono_ae (integrable_const (f x)) (hBdg.add hInd) hDiverse
      simp only [Pi.add_apply] at h
      rwa [integral_const, measureReal_univ_eq_one, one_smul, integral_add hBdg hInd,
        integral_indicator_one hD.compl] at h
    · rw [indicator_of_mem (by simpa using hxE), Pi.one_apply]
      have h0 := integral_nonneg_of_ae (hg01.mono fun _ hy => hy.1)
      linarith only [h0, measureReal_nonneg (μ := ν) (s := Dᶜ), hx.2]
  have hInd : Integrable (Eᶜ.indicator (1 : X → ℝ)) μ :=
    (integrable_const _).indicator hE.compl
  have h := integral_mono_ae hBdf ((integrable_const _).add hInd) hI
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) hInd, integral_const, measureReal_univ_eq_one,
    one_smul, integral_indicator_one hE.compl] at h
  linarith only [h]

def topGibbsTest {k m : ℕ} {T : ℝ} (hT : 0 < T) (sites : Fin k → ℕ × ℝ)
    (hW : SitesInBlock m T sites) (F : (Fin k → ℝ) → ℝ) (L : Ensemble) : ℝ :=
  ∫ Z, F (evalTopBlock hT sites hW Z) ∂(avoidanceBlockMeasure 1 (-T) T 0 m L)

theorem measurable_topGibbsTest {k m : ℕ} {T : ℝ} (hT : 0 < T) (sites : Fin k → ℕ × ℝ)
    (hW : SitesInBlock m T sites) {F : (Fin k → ℝ) → ℝ} (hF : Continuous F) :
    Measurable (topGibbsTest hT sites hW F) := by
  change Measurable (fun L => ∫ Z, F (evalTopBlock hT sites hW Z) ∂avoidanceKernel 1 (-T) T 0 m L)
  exact (hF.comp (evalTopBlock hT sites hW).continuous).measurable.stronglyMeasurable.integral_kernel.measurable

theorem topGibbsTest_mem_Icc {k m : ℕ} {T : ℝ} (hT : 0 < T) (sites : Fin k → ℕ × ℝ)
    (hW : SitesInBlock m T sites) {F : (Fin k → ℝ) → ℝ} (hF : Continuous F)
    (hFI : ∀ z, F z ∈ Icc 0 1) (L : Ensemble) :
    topGibbsTest hT sites hW F L ∈ Icc 0 1 := by
  let ν := avoidanceBlockMeasure 1 (-T) T 0 m L
  letI : IsFiniteMeasure ν :=
    ⟨(avoidanceBlockMeasure_univ_le_one 1 (-T) T 0 m L).trans_lt ENNReal.one_lt_top⟩
  have hTest : Integrable (fun Z => F (evalTopBlock hT sites hW Z)) ν :=
    (integrable_const (1 : ℝ)).mono' (hF.comp (evalTopBlock hT sites hW).continuous).measurable.aestronglyMeasurable
      (ae_of_all _ fun Z => by
        have h := hFI (evalTopBlock hT sites hW Z)
        simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2)
  refine ⟨integral_nonneg fun Z => (hFI _).1, ?_⟩
  have hi := integral_mono hTest (integrable_const 1) (fun Z => (hFI (evalTopBlock hT sites hW Z)).2)
  rw [integral_const, smul_eq_mul, mul_one] at hi
  exact hi.trans (by
    rw [measureReal_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (avoidanceBlockMeasure_univ_le_one 1 (-T) T 0 m L))

/-- Integrating the two ordered kernel laws costs only the two probabilities
of the exceptional exterior events. -/
theorem integral_topGibbsTest_le_of_exterior_order {μ ν : Measure Ensemble}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {k m : ℕ} {T : ℝ} (hT : 0 < T) (sites : Fin k → ℕ × ℝ)
    (hW : SitesInBlock m T sites) {F : (Fin k → ℝ) → ℝ}
    (hF : Continuous F) (hFm : Monotone F) (hFI : ∀ z, F z ∈ Icc 0 1)
    (hμ : ∀ᵐ L ∂μ, 0 < blockBridgeMeasure 1 (-T) T 0 m L {Z | AcceptsBlock (-T) T 0 m L Z})
    (hν : ∀ᵐ U ∂ν, 0 < blockBridgeMeasure 1 (-T) T 0 m U {Z | AcceptsBlock (-T) T 0 m U Z})
    {E D : Set Ensemble} (hE : MeasurableSet E) (hD : MeasurableSet D)
    (hOrder : ∀ᵐ L ∂μ, ∀ᵐ U ∂ν, L ∈ E → U ∈ D →
      (∀ i ≤ m, L i (-T) ≤ U i (-T)) ∧ (∀ i ≤ m, L i T ≤ U i T) ∧
        (∀ t ∈ Icc (-T) T, L (m + 1) t ≤ U (m + 1) t)) :
    (∫ L, topGibbsTest hT sites hW F L ∂μ) ≤
      (∫ U, topGibbsTest hT sites hW F U ∂ν) + μ.real Eᶜ + ν.real Dᶜ := by
  apply integrate_order_except (measurable_topGibbsTest hT sites hW hF)
    (measurable_topGibbsTest hT sites hW hF)
    (ae_of_all _ (topGibbsTest_mem_Icc hT sites hW hF hFI))
    (ae_of_all _ (topGibbsTest_mem_Icc hT sites hW hF hFI)) hE hD
  filter_upwards [hOrder, hμ] with L hL hPL
  filter_upwards [hL, hν] with U hU hPU
  intro hLE hUD
  obtain ⟨ha, hb, hfloor⟩ := hU hLE hUD
  exact avoidanceTopBlock_expectation_compare hT ha hb hfloor hPL hPU sites hW F hF hFm hFI


/-- Express a unit-parameter block as an ensemble on the real line, with
constant extensions at both edges of the time interval. -/
def extendTopBridge {m : ℕ} (T : ℝ) (L : Ensemble) (Z : Block m) : Ensemble :=
  fun i => if hi : i ≤ m then
    (Z ⟨i, Nat.lt_succ_of_le hi⟩).comp
      ⟨fun t => ⟨clipUnit ((t + T) / (2 * T)), clipUnit_nonneg _, clipUnit_le_one _⟩,
        (show Continuous (fun t : ℝ => clipUnit ((t + T) / (2 * T))) by
          unfold clipUnit
          fun_prop).subtype_mk _⟩
  else L i

theorem measurable_extendTopBridge {m : ℕ} (T : ℝ) (L : Ensemble) :
    Measurable (extendTopBridge (m := m) T L) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i ≤ m
  · let j : Fin (m + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    simp only [extendTopBridge, dif_pos hi]
    exact (ContinuousMap.continuous_precomp _).measurable.comp (measurable_pi_apply j)
  · simpa only [extendTopBridge, dif_neg hi] using measurable_const (a := L i)

theorem evalTopBlock_eq_finiteEval_extendTopBridge
    {k m : ℕ} {T : ℝ} (hT : 0 < T)
    (sites : Fin k → ℕ × ℝ) (hW : SitesInBlock m T sites) (L : Ensemble) (Z : Block m) :
    evalTopBlock hT sites hW Z = finiteEval sites (extendTopBridge T L Z) := by
  ext i
  let t := (sites i).2
  have h : (t + T) / (2 * T) ∈ Icc (0 : ℝ) 1 := by
    have hp : 0 < 2 * T := by positivity
    exact ⟨div_nonneg (by linarith only [(hW i).2.1]) hp.le,
      (div_le_one hp).mpr (by linarith only [(hW i).2.2])⟩
  simp only [evalTopBlock, ContinuousMap.coe_mk, finiteEval, extendTopBridge, dif_pos (hW i).1,
    ContinuousMap.comp_apply]
  congr 1
  apply Subtype.ext
  rw [unitTimeOfInterval_val]
  change (t - -T) / (T - -T) = clipUnit ((t + T) / (2 * T))
  rw [clipUnit_of_unit h.1 h.2]
  congr 1 <;> ring

def prop20ExtendedBridgeLaw (n : ℕ) (L : Ensemble)
    (hAcc : 0 < blockBridgeMeasure 1 (-prop20Radius n) (prop20Radius n) 0 (prop20Bottom n) L
      {Z | AcceptsBlock (-prop20Radius n) (prop20Radius n) 0 (prop20Bottom n) L Z}) :
    ProbabilityMeasure Ensemble :=
  let μ : ProbabilityMeasure (Block (prop20Bottom n)) :=
    ⟨_, avoidanceBlockMeasure_isProbability 1 _ _ _ _ L hAcc⟩
  μ.map (extendTopBridge (prop20Radius n) L)

theorem integral_extendedBridgeLaw_test (n : ℕ) (L : Ensemble)
    (hAcc : 0 < blockBridgeMeasure 1 (-prop20Radius n) (prop20Radius n) 0 (prop20Bottom n) L
      {Z | AcceptsBlock (-prop20Radius n) (prop20Radius n) 0 (prop20Bottom n) L Z})
    {k : ℕ} (sites : Fin k → ℕ × ℝ) (hW : SitesInBlock (prop20Bottom n) (prop20Radius n) sites)
    {F : (Fin k → ℝ) → ℝ} (hF : Continuous F) :
    (∫ Z, F (finiteEval sites Z) ∂(prop20ExtendedBridgeLaw n L hAcc : Measure Ensemble)) =
      ∫ Z, F (evalTopBlock (pos_prop20Radius n) sites hW Z)
        ∂(avoidanceBlockMeasure 1 (-prop20Radius n) (prop20Radius n) 0 (prop20Bottom n) L) := by
  change (∫ Z, F (finiteEval sites Z) ∂((avoidanceBlockMeasure 1 (-prop20Radius n)
    (prop20Radius n) 0 (prop20Bottom n) L).map (extendTopBridge (prop20Radius n) L))) = _
  have hM : Measurable (fun Z => F (finiteEval sites Z)) :=
    hF.measurable.comp (measurable_finiteEval sites)
  rw [integral_map (measurable_extendTopBridge _ _).aemeasurable hM.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun Z => congrArg F
    (evalTopBlock_eq_finiteEval_extendTopBridge (pos_prop20Radius n) sites hW L Z).symm)

end

end AggarwalHuang

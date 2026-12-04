module

public import HalfSpaceKPZ.Probability.WickBridgeAverage
import HalfSpaceKPZ.Probability.L2Tensor
import Mathlib.Tactic.Positivity

/-! # Bounded white-noise tests from spatially mollified bridge paths -/

noncomputable section

public section

open MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ

/-- A probability density on the spatial line with finite L² norm. -/
structure SpatialMollifier where
  pdf : ℝ → ℝ
  measurable : Measurable pdf
  nonneg : ∀ x, 0 ≤ pdf x
  integrable : Integrable pdf
  integral_eq_one : (∫ x, pdf x) = 1
  integrable_sq : Integrable (fun x ↦ pdf x ^ 2)

/-- The test obtained by averaging white noise spatially about a path at each
time between the two endpoints. -/
@[expose] def mollifiedPathTest (ρ : SpatialMollifier) (s t : ℝ) (B : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (Ioo s t).indicator (fun u ↦ ρ.pdf (z.1-B u)) z.2

theorem measurable_mollifiedPathTest (ρ : SpatialMollifier) (s t : ℝ)
    {B : ℝ → ℝ} (hB : Measurable B) : Measurable (mollifiedPathTest ρ s t B) := by
  refine (ρ.measurable.comp (measurable_fst.sub (hB.comp measurable_snd))).ite ?_ measurable_const
  exact measurableSet_Ioo.preimage measurable_snd

private theorem integral_sq_spatialMollifier_shift (ρ : SpatialMollifier) (x : ℝ) :
    Integrable (fun y ↦ ρ.pdf (y-x)^2) ∧ (∫ y, ρ.pdf (y-x)^2) = ∫ y, ρ.pdf y^2 := by
  let e := MeasurableEquiv.addRight (-x)
  let h := measurePreserving_add_right (volume : Measure ℝ) (-x)
  refine ⟨?_,?_⟩
  · rw [show (fun y ↦ ρ.pdf (y-x)^2) = (fun y ↦ ρ.pdf y^2) ∘ (· + -x) by rfl]
    exact (h.integrable_comp_emb e.measurableEmbedding).2 ρ.integrable_sq
  · simpa only [← sub_eq_add_neg] using
      h.integral_comp e.measurableEmbedding (fun y ↦ ρ.pdf y^2)

/-- The L² norm of the mollified test depends on the duration and the
mollifier, independently of the path. -/
theorem integrable_sq_mollifiedPathTest (ρ : SpatialMollifier) {s t : ℝ} (hst : s < t)
    {B : ℝ → ℝ} (hB : Measurable B) :
    Integrable (fun z ↦ mollifiedPathTest ρ s t B z ^ 2) ∧
      (∫ z, mollifiedPathTest ρ s t B z ^ 2) = (t-s) * ∫ x, ρ.pdf x ^ 2 := by
  let F (z : ℝ × ℝ) := mollifiedPathTest ρ s t B z ^ 2
  let C := ∫ x, ρ.pdf x^2
  have hm : Measurable F := (measurable_mollifiedPathTest ρ s t hB).pow_const 2
  have hI (u : ℝ) : Integrable (fun x ↦ F (x,u)) := by
    by_cases h : u ∈ Ioo s t
    · simpa only [F,mollifiedPathTest,indicator_of_mem h] using (integral_sq_spatialMollifier_shift ρ (B u)).1
    · simp only [F,mollifiedPathTest,indicator_of_notMem h,zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact integrable_zero _ _ _
  have hInt (u : ℝ) : (∫ x, F (x,u)) = (Ioo s t).indicator (fun _ ↦ C) u := by
    by_cases h : u ∈ Ioo s t
    · simpa only [F,mollifiedPathTest,indicator_of_mem h,C] using (integral_sq_spatialMollifier_shift ρ (B u)).2
    · simp only [F,mollifiedPathTest,indicator_of_notMem h,zero_pow (by decide : (2:ℕ) ≠ 0),integral_zero]
  have hFin : IntegrableOn (fun _ : ℝ ↦ C) (Ioo s t) := by
    refine integrableOn_const ?_ (by simp)
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hi : Integrable F ((volume : Measure ℝ).prod volume) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).2
    refine ⟨ae_of_all _ hI,?_⟩
    simp_rw [show ∀ z, ‖F z‖ = F z from fun _ ↦ Real.norm_of_nonneg (sq_nonneg _),hInt]
    exact (integrable_indicator_iff measurableSet_Ioo).2 hFin
  refine ⟨hi,?_⟩
  change (∫ z, F z ∂((volume : Measure ℝ).prod volume)) = _
  rw [integral_prod_symm F hi]
  simp_rw [hInt]
  rw [integral_indicator measurableSet_Ioo, setIntegral_const, measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hst.le), smul_eq_mul]

/-- The mollified path test as an element of the white-noise test space. -/
def mollifiedPathNoiseTest (ρ : SpatialMollifier) {s t : ℝ} (hst : s < t)
    {B : ℝ → ℝ} (hB : Measurable B) : NoiseTests :=
  ((memLp_two_iff_integrable_sq (measurable_mollifiedPathTest ρ s t hB).aestronglyMeasurable).2
    (integrable_sq_mollifiedPathTest ρ hst hB).1).toLp (mollifiedPathTest ρ s t B)

theorem coeFn_mollifiedPathNoiseTest (ρ : SpatialMollifier) {s t : ℝ} (hst : s < t)
    {B : ℝ → ℝ} (hB : Measurable B) :
    ⇑(mollifiedPathNoiseTest ρ hst hB) =ᵐ[volume] mollifiedPathTest ρ s t B :=
  MemLp.coeFn_toLp _

theorem norm_sq_mollifiedPathNoiseTest (ρ : SpatialMollifier) {s t : ℝ} (hst : s < t)
    {B : ℝ → ℝ} (hB : Measurable B) :
    ‖mollifiedPathNoiseTest ρ hst hB‖ ^ 2 = (t-s) * ∫ x, ρ.pdf x ^ 2 := by
  rw [norm_sq_L2_eq_integral_sq, integral_congr_ae ((coeFn_mollifiedPathNoiseTest ρ hst hB).mono
    fun _ h ↦ congrArg (· ^ 2) h), (integrable_sq_mollifiedPathTest ρ hst hB).2]

/-- A jointly measurable bridge field gives a strongly measurable family of
mollified white-noise tests. -/
theorem stronglyMeasurable_mollifiedPathNoiseTest (ρ : SpatialMollifier) {s t : ℝ} (hst : s < t)
    {D : Type*} [MeasurableSpace D] {B : D → ℝ → ℝ} (hB : Measurable (Function.uncurry B)) :
    StronglyMeasurable (fun d ↦ mollifiedPathNoiseTest ρ hst
      (hB.comp (measurable_const.prodMk measurable_id) : Measurable (B d))) := by
  let V (q : D × (ℝ × ℝ)) := mollifiedPathTest ρ s t (B q.1) q.2
  have hV : Measurable V := by
    refine (ρ.measurable.comp
      (measurable_snd.fst.sub (hB.comp (measurable_fst.prodMk measurable_snd.snd)))).ite ?_ measurable_const
    exact measurableSet_Ioo.preimage measurable_snd.snd
  exact stronglyMeasurable_toLp_of_uncurry (f := fun d ↦ mollifiedPathTest ρ s t (B d)) hV
    (fun d ↦ (memLp_two_iff_integrable_sq
      (measurable_mollifiedPathTest ρ s t (hB.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable).2
      (integrable_sq_mollifiedPathTest ρ hst (hB.comp (measurable_const.prodMk measurable_id))).1)

end HalfSpaceKPZ

import SixVertexJams.DysonZeroBridgeDensity

/-!
# The Dyson transition as a mixture of bridge marginals

The intermediate position at time s can be computed by first sampling
the endpoint at s+t and then using the normalized bridge heat kernel.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

/-- The intermediate density with the terminal coordinate on the
ambient space. On the chamber it is the density of the Dyson bridge. -/
def dysonBridgeDensity {n : ℕ} (s t : ℝ) (x y z : Fin n → ℝ) : ℝ :=
  (normalizedHeatKernel s x y * normalizedHeatKernel t y z *
    (Matrix.vandermonde y).det^2) / normalizedHeatKernel (s+t) x z

theorem measurable_dysonBridgeDensity {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x : Fin n → ℝ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      dysonBridgeDensity s t x p.1 p.2) := by
  let X := Fin n → ℝ
  let l (p : X × X) : X × X := (x,p.1)
  let r (p : X × X) : X × X := (x,p.2)
  have hl : Measurable l := measurable_const.prodMk measurable_fst
  have hr : Measurable r := measurable_const.prodMk measurable_snd
  let K (u : ℝ) (p : X × X) := normalizedHeatKernel u p.1 p.2
  have hK (u : ℝ) (hu : 0 < u) : Measurable (K u) :=
    (continuous_normalizedHeatKernel_endpoints (n := n) hu).measurable
  change Measurable (fun p => K s (l p)*K t p*(Matrix.vandermonde p.1).det^2/K (s+t) (r p))
  exact ((((hK s hs).comp hl).mul (hK t ht)).mul
    ((continuous_vandermonde_det.measurable.comp measurable_fst).pow_const 2)).div
    ((hK (s+t) (add_pos hs ht)).comp hr)

set_option maxHeartbeats 1000000 in
theorem dysonBridgeDensity_apply {n : ℕ} {s t : ℝ} (x z : closedChamber n)
    {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) :
    dysonBridgeMarginalMeasure s t x z E =
      ∫⁻ y in E, ENNReal.ofReal (dysonBridgeDensity s t x.val y z.val)
        ∂((volume : Measure (Fin n → ℝ)).restrict (strictChamber n)) := by
  exact withDensity_apply _ hE

theorem dysonMotion_bridgeMarginal_mixture_rectangle {n : ℕ} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (x : closedChamber n)
    {E F : Set (Fin n → ℝ)} (hF : MeasurableSet F) :
    (∫⁻ z in F, ∫⁻ y in E, ENNReal.ofReal (dysonBridgeDensity s t x.val y z)
        ∂((volume : Measure (Fin n → ℝ)).restrict (strictChamber n))
        ∂dysonMotionMeasure (s+t) x) =
      ∫⁻ y in E, ENNReal.ofReal (chamberHeatDensity s x.val y) *
        (∫⁻ z in F, ENNReal.ofReal (chamberHeatDensity t y z)
          ∂((volume : Measure (Fin n → ℝ)).restrict (strictChamber n)))
        ∂((volume : Measure (Fin n → ℝ)).restrict (strictChamber n)) := by
  let X := Fin n → ℝ
  let μ : Measure X := volume.restrict (strictChamber n)
  let W (u : ℝ) (x z : X) := ENNReal.ofReal (chamberHeatDensity u x z)
  let D (y z : X) := ENNReal.ofReal (dysonBridgeDensity s t x.val y z)
  have hW (y : X) : Measurable (W t y) :=
    (measurable_chamberHeatDensity ht y).ennreal_ofReal
  have hWt : Measurable (fun p : X × X => W t p.1 p.2) :=
    (((continuous_normalizedHeatKernel_endpoints ht).mul
      ((continuous_vandermonde_det.comp continuous_snd).pow _)).measurable.ennreal_ofReal)
  have hD : Measurable (Function.uncurry D) :=
    (measurable_dysonBridgeDensity hs ht x.val).ennreal_ofReal
  have hG : Measurable (fun z => ∫⁻ y in E, D y z ∂μ) := hD.lintegral_prod_left'
  change (∫⁻ z, ∫⁻ y in E, D y z ∂μ ∂((μ.withDensity (W (s+t) x.val)).restrict F)) = _
  rw [restrict_withDensity hF,lintegral_withDensity_eq_lintegral_mul _
    (measurable_chamberHeatDensity (add_pos hs ht) _).ennreal_ofReal hG]
  have hProd : ∀ᵐ z ∂μ, W (s+t) x.val z * (∫⁻ y in E, D y z ∂μ) =
      ∫⁻ y in E, W s x.val y * W t y z ∂μ := by
    filter_upwards [ae_restrict_mem (μ := volume) (isOpen_strictChamber n).measurableSet] with z hz
    have hz' := (show StrictMono z from hz).monotone
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [(ae_restrict_mem (μ := volume) (isOpen_strictChamber n).measurableSet).filter_mono
      (ae_mono Measure.restrict_le_self)] with y hy
    have hy' := (show StrictMono y from hy).monotone
    dsimp only [W,D]
    have hst := normalizedHeatKernel_pos_of_monotone (add_pos hs ht) x.property hz'
    have hS := normalizedHeatKernel_nonneg hs _ _ x.property hy'
    have hT := normalizedHeatKernel_nonneg ht _ _ hy' hz'
    unfold chamberHeatDensity
    rw [← ENNReal.ofReal_mul (mul_nonneg hst.le (sq_nonneg _)),
      ← ENNReal.ofReal_mul (mul_nonneg hS (sq_nonneg _))]
    congr 1
    unfold dysonBridgeDensity
    field_simp [hst.ne']
  change (∫⁻ z in F, W (s+t) x.val z * (∫⁻ y in E, D y z ∂μ) ∂μ) = _
  rw [lintegral_congr_ae (hProd.filter_mono (ae_mono Measure.restrict_le_self))]
  have hM : Measurable (Function.uncurry (fun (y z : X) => W s x.val y * W t y z)) :=
    ((measurable_chamberHeatDensity hs x.val).ennreal_ofReal.comp measurable_fst).mul hWt
  rw [← lintegral_lintegral_swap hM.aemeasurable]
  apply lintegral_congr
  intro y
  exact lintegral_const_mul _ (hW y)

theorem dysonMotion_bridgeMarginal_mixture {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x : closedChamber n) {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) :
    (∫⁻ z, ∫⁻ y in E, ENNReal.ofReal (dysonBridgeDensity s t x.val y z)
        ∂((volume : Measure (Fin n → ℝ)).restrict (strictChamber n))
        ∂dysonMotionMeasure (s+t) x) = dysonMotionMeasure s x E := by
  have h := dysonMotion_bridgeMarginal_mixture_rectangle (E := E) hs ht x MeasurableSet.univ
  simp only [Measure.restrict_univ] at h
  rw [h]
  let μ := (volume : Measure (Fin n → ℝ)).restrict (strictChamber n)
  let W (u : ℝ) (x z : Fin n → ℝ) := ENNReal.ofReal (chamberHeatDensity u x z)
  change (∫⁻ y in E, W s x.val y * (∫⁻ z, W t y z ∂μ) ∂μ) =
    (μ.withDensity (W s x.val)) E
  rw [withDensity_apply _ hE]
  apply lintegral_congr_ae
  filter_upwards [(ae_restrict_mem (μ := volume) (isOpen_strictChamber n).measurableSet).filter_mono
    (ae_mono Measure.restrict_le_self)] with y hy
  have hP : IsProbabilityMeasure (dysonMotionMeasure t
      (⟨y, (show StrictMono y from hy).monotone⟩ : closedChamber n)) :=
    dysonMotionMeasure_isProbability ht _
  have hMass : ∫⁻ z, W t y z ∂μ = 1 := by
    rw [← Measure.restrict_univ (μ := μ), ← withDensity_apply _ MeasurableSet.univ]
    exact hP.measure_univ
  rw [hMass,mul_one]

end

end AggarwalHuang

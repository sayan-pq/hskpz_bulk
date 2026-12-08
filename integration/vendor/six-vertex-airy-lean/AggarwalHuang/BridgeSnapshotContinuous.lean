import AggarwalHuang.NormalizedDensityConvergence
import SixVertexJams.ClosedBridgeMarkov

/-!
# The fixed-time Dyson bridge marginal at every interior time
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal Topology

noncomputable section

private abbrev InteriorTime := Set.Ioo (0:ℝ) 1

private def asUnitTime (u : InteriorTime) : UnitTime :=
  ⟨u.val,u.property.1.le,u.property.2.le⟩

private def dysonTimeDensity {n : ℕ} (x y : closedChamber n)
    (u : InteriorTime) (z : Fin n → ℝ) : ℝ :=
  (normalizedHeatKernel u x.val z * normalizedHeatKernel (1-(u:ℝ)) z y.val *
    (Matrix.vandermonde z).det^2) / normalizedHeatKernel 1 x.val y.val

private theorem dysonTimeDensity_measure {n : ℕ} (x y : closedChamber n) (u : InteriorTime) :
    ((volume : Measure (Fin n → ℝ)).restrict (strictChamber n)).withDensity
      (fun z => ENNReal.ofReal (dysonTimeDensity x y u z)) =
    dysonBridgeMarginalMeasure u (1-(u:ℝ)) x y := by
  unfold dysonTimeDensity dysonBridgeMarginalMeasure
  rw [show (u:ℝ)+(1-(u:ℝ)) = 1 by ring]
  rfl

private theorem continuous_dysonTimeDensity_space {n : ℕ} (x y : closedChamber n) (u : InteriorTime) :
    Continuous (dysonTimeDensity x y u) :=
  (((continuous_normalizedHeatKernel_endpoints u.property.1).comp (continuous_const.prodMk continuous_id)
    |>.mul ((continuous_normalizedHeatKernel_endpoints (sub_pos.mpr u.property.2)).comp
      (continuous_id.prodMk continuous_const))).mul (continuous_vandermonde_det.pow _)).div_const _

private theorem continuous_dysonTimeDensity_time {n : ℕ} (x y : closedChamber n) (z : Fin n → ℝ) :
    Continuous (fun u => dysonTimeDensity x y u z) := by
  let X := Fin n → ℝ
  let F (p : ℝ × X × X) := normalizedHeatKernel p.1 p.2.1 p.2.2
  let a (u : InteriorTime) : ℝ × X × X := (u.val,x.val,z)
  let b (u : InteriorTime) : ℝ × X × X := (1-u.val,z,y.val)
  have hF : ContinuousOn F {p | 0 < p.1} := continuousOn_normalizedHeatKernel (n := n)
  have ha : Continuous a := continuous_subtype_val.prodMk continuous_const
  have hb : Continuous b := (continuous_const.sub continuous_subtype_val).prodMk continuous_const
  have h₁ : Continuous (F ∘ a) := hF.comp_continuous ha (fun u => u.property.1)
  have h₂ : Continuous (F ∘ b) := hF.comp_continuous hb (fun u => sub_pos.mpr u.property.2)
  change Continuous (fun u => F (a u)*F (b u)*(Matrix.vandermonde z).det^2 /
    normalizedHeatKernel 1 x.val y.val)
  exact ((h₁.mul h₂).mul continuous_const).div_const _

private theorem dysonTimeDensity_nonneg {n : ℕ} (x y : closedChamber n) (u : InteriorTime) :
    0 ≤ᵐ[(volume : Measure (Fin n → ℝ)).restrict (strictChamber n)] dysonTimeDensity x y u := by
  filter_upwards [ae_restrict_mem (μ := volume) (isOpen_strictChamber n).measurableSet] with z hz
  have hz' := (show StrictMono z from hz).monotone
  exact div_nonneg (mul_nonneg (mul_nonneg
    (normalizedHeatKernel_nonneg u.property.1 _ _ x.property hz')
    (normalizedHeatKernel_nonneg (sub_pos.mpr u.property.2) _ _ hz' y.property))
    (sq_nonneg _)) (normalizedHeatKernel_nonneg zero_lt_one _ _ x.property y.property)

private theorem dysonTimeDensity_mass {n : ℕ} (x y : closedChamber n) (u : InteriorTime) :
    let μ : Measure (Fin n → ℝ) := volume.restrict (strictChamber n)
    Integrable (dysonTimeDensity x y u) μ ∧ (∫ z, dysonTimeDensity x y u z ∂μ) = 1 := by
  intro μ
  have hMass : ∫⁻ z, ENNReal.ofReal (dysonTimeDensity x y u z) ∂μ = 1 := by
    calc
      _ = (μ.withDensity (fun z => ENNReal.ofReal (dysonTimeDensity x y u z))) univ := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = 1 := by
        dsimp only [μ]
        rw [dysonTimeDensity_measure]
        exact (dysonBridgeMarginalMeasure_isProbabilityMeasure u.property.1
          (sub_pos.mpr u.property.2) x y).measure_univ
  have hMeas := (continuous_dysonTimeDensity_space x y u).measurable.ennreal_ofReal
  have hNonneg := dysonTimeDensity_nonneg x y u
  have hI := integrable_toReal_of_lintegral_ne_top hMeas.aemeasurable (by rw [hMass]; simp)
  have hi : Integrable (dysonTimeDensity x y u) μ :=
    hI.congr (hNonneg.mono fun z hz => ENNReal.toReal_ofReal hz)
  have h := ofReal_integral_eq_lintegral_ofReal hi hNonneg
  rw [hMass] at h
  exact ⟨hi, (ENNReal.ofReal_eq_one).mp h⟩

private theorem continuous_dysonTimeMarginal {n : ℕ} (x y : closedChamber n) :
    Continuous (fun u : InteriorTime => dysonBridgeMarginalLaw u.property.1
      (sub_pos.mpr u.property.2) x y) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let μ : Measure (Fin n → ℝ) := volume.restrict (strictChamber n)
  let w := dysonTimeDensity x y
  have hF (v : InteriorTime) : Integrable (w v) μ := (dysonTimeDensity_mass x y v).1
  have hL := tendsto_integral_abs_sub_of_density hF (hF u)
    (fun v => dysonTimeDensity_nonneg x y v) (dysonTimeDensity_nonneg x y u)
    (fun v => (dysonTimeDensity_mass x y v).2) (dysonTimeDensity_mass x y u).2
    (l := 𝓝 u) (ae_of_all _ fun z => (continuous_dysonTimeDensity_time x y z).tendsto u)
  have hTest (v : InteriorTime) :
      (∫ z, f z ∂dysonBridgeMarginalMeasure v (1-(v:ℝ)) x y) =
        ∫ z, w v z*f z ∂μ := by
    rw [← dysonTimeDensity_measure x y v, integral_withDensity_eq_integral_toReal_smul
      (continuous_dysonTimeDensity_space x y v).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [dysonTimeDensity_nonneg x y v] with z hz
    rw [ENNReal.toReal_ofReal hz, smul_eq_mul]
  change Tendsto (fun v : InteriorTime => ∫ z, f z ∂dysonBridgeMarginalMeasure v (1-(v:ℝ)) x y)
    (𝓝 u) (𝓝 (∫ z, f z ∂dysonBridgeMarginalMeasure u (1-(u:ℝ)) x y))
  simp_rw [hTest]
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) (g := fun v => ‖f‖ * (∫ z, |w v z-w u z| ∂μ))
    ?_ (by simpa only [mul_zero] using hL.const_mul ‖f‖)
  intro v
  have hP (w' : InteriorTime) : Integrable (fun z => w w' z*f z) μ := by
    apply ((hF w').norm.const_mul ‖f‖).mono'
      (((continuous_dysonTimeDensity_space x y w').mul f.continuous).aestronglyMeasurable)
    exact ae_of_all _ fun z => by
      change ‖w w' z * f z‖ ≤ ‖f‖ * ‖w w' z‖
      rw [norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm z) (norm_nonneg _)
  rw [dist_eq_norm, ← integral_sub (hP v) (hP u)]
  change ‖∫ z, w v z*f z-w u z*f z ∂μ‖ ≤ ‖f‖*(∫ z, |w v z-w u z| ∂μ)
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (((hF v).sub (hF u)).norm.const_mul ‖f‖)
  apply ae_of_all
  intro z
  rw [← sub_mul, norm_mul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm z) (abs_nonneg _)

private def bridgeTimeSnapshotLaw {n : ℕ} (μ : ProbabilityMeasure (BridgeFamily n))
    (u : InteriorTime) : ProbabilityMeasure (Fin n → ℝ) :=
  μ.map (observeBridgeFamily (asUnitTime u))

set_option synthInstance.maxHeartbeats 100000 in
private theorem continuous_bridgeTimeSnapshotLaw {n : ℕ} (μ : ProbabilityMeasure (BridgeFamily n)) :
    Continuous (bridgeTimeSnapshotLaw μ) := by
  let E (z : InteriorTime × BridgeFamily n) := observeBridgeFamily (asUnitTime z.1) z.2
  have hU : Continuous asUnitTime := continuous_subtype_val.subtype_mk _
  have hE : Continuous E := by
    apply continuous_pi
    intro i
    exact continuous_eval.comp (((continuous_apply i).comp continuous_snd).prodMk
      (hU.comp continuous_fst))
  have hC : Continuous (fun u : InteriorTime => ((diracProba u).prod μ).map E) :=
    (ProbabilityMeasure.continuous_map hE).comp
      (ProbabilityMeasure.continuous_prod.comp (continuous_diracProba.prodMk continuous_const))
  apply hC.congr
  intro u
  apply Subtype.ext
  change ((Measure.dirac u).prod (μ : Measure (BridgeFamily n))).map E = _
  have hMk : Measurable (Prod.mk u : BridgeFamily n → InteriorTime × BridgeFamily n) :=
    measurable_const.prodMk measurable_id
  rw [Measure.dirac_prod, Measure.map_map hE.measurable hMk]
  rfl

private theorem denseRange_rationalInterior :
    DenseRange (fun q : ℕ × ℕ =>
      (⟨(rationalBridgeTime q.1 q.2 : ℝ),rationalBridgeTime_pos q.1 q.2,
        rationalBridgeTime_lt_one q.1 q.2⟩ : InteriorTime)) := by
  intro u
  rw [closure_subtype, ← range_comp]
  change (u:ℝ) ∈ closure (range (fun q : ℕ × ℕ => (rationalBridgeTime q.1 q.2 : ℝ)))
  have hMap := closure_subset_preimage_closure_image
    (f := fun t : UnitTime => (t:ℝ))
    (s := range (fun q : ℕ × ℕ => rationalBridgeTime q.1 q.2)) continuous_subtype_val
  rw [← range_comp] at hMap
  exact hMap (denseRange_rationalBridgeTimes (asUnitTime u))

/-- The normalized heat-kernel marginal of the actual closed-chamber
bridge, for every real interior time. -/
theorem closedBridge_map_interiorTime {n : ℕ} (x y : closedChamber n)
    (u : UnitTime) (hu : 0 < (u:ℝ)) (hu' : (u:ℝ) < 1) :
    (closedNonintersectingUnitBridgeLaw x y : Measure (BridgeFamily n)).map
      (observeBridgeFamily u) = dysonBridgeMarginalMeasure u (1-(u:ℝ)) x y := by
  have h := denseRange_rationalInterior.equalizer
    (continuous_bridgeTimeSnapshotLaw (closedNonintersectingUnitBridgeLaw x y))
    (continuous_dysonTimeMarginal x y) (by
      funext q
      apply Subtype.ext
      exact closedNonintersectingUnitBridgeLaw_map_rationalTime q.1 q.2 x y)
  exact congrArg Subtype.val (congrFun h (⟨u.val,hu,hu'⟩ : InteriorTime))

end

end AggarwalHuang

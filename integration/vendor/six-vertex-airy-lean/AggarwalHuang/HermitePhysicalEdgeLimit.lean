import AggarwalHuang.HermitePhysicalTransform

/-!
# Weak convergence at the physical diffusion-one scale
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams Brownian Dyson LineEnsemble
open scoped ENNReal Topology

noncomputable section

def physicalEdgeEnsemble (n : ℕ) (p : BridgeFamily n) : Ensemble :=
  physicalEdgeTransform (hermiteEdgeStep n,softEdgeEnsemble n p)

theorem continuous_physicalEdgeEnsemble (n : ℕ) : Continuous (physicalEdgeEnsemble n) :=
  continuous_physicalEdgeTransform.comp (continuous_const.prodMk (continuous_softEdgeEnsemble n))

def physicalEdgeEnsembleLaw (n : ℕ) : ProbabilityMeasure Ensemble :=
  (hermitianBridgeFamilyLaw n).map (physicalEdgeEnsemble n)

private theorem product_transform_eq_physicalEdgeLaw (n : ℕ) :
    (((diracProba (hermiteEdgeStep n)).prod (softEdgeEnsembleLaw n)).map
      physicalEdgeTransform) =
      physicalEdgeEnsembleLaw n := by
  apply Subtype.ext
  let F := physicalEdgeTransform
  let μ := hermitianBridgeFamilyMeasure n
  let G (L : Ensemble) := (hermiteEdgeStep n,L)
  have hG : Measurable G := measurable_const.prodMk measurable_id
  have hF : Measurable F := continuous_physicalEdgeTransform.measurable
  have hS : Measurable (softEdgeEnsemble n) := (continuous_softEdgeEnsemble n).measurable
  change ((Measure.dirac (hermiteEdgeStep n)).prod (softEdgeEnsembleLaw n : Measure Ensemble)).map F =
    μ.map (physicalEdgeEnsemble n)
  rw [Measure.dirac_prod,Measure.map_map hF hG]
  change (μ.map (softEdgeEnsemble n)).map (F ∘ G) = _
  rw [Measure.map_map (hF.comp hG) hS]
  rfl

private theorem product_transform_zero (A : ProbabilityMeasure Ensemble) :
    (((diracProba (0:ℝ)).prod A).map physicalEdgeTransform) =
      A.map scaledParabolicAiry := by
  apply Subtype.ext
  let G (L : Ensemble) := ((0:ℝ),L)
  have hG : Measurable G := measurable_const.prodMk measurable_id
  change ((Measure.dirac (0:ℝ)).prod (A : Measure Ensemble)).map physicalEdgeTransform =
    (A : Measure Ensemble).map scaledParabolicAiry
  rw [Measure.dirac_prod,Measure.map_map continuous_physicalEdgeTransform.measurable hG]
  congr 1
  funext L
  exact physicalEdgeTransform_zero L

theorem tendsto_physicalEdgeEnsembleLaw_of_tendsto_softEdge
    {A : ProbabilityMeasure Ensemble} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hWeak : Tendsto (softEdgeEnsembleLaw ∘ φ) atTop (𝓝 A)) :
    Tendsto (physicalEdgeEnsembleLaw ∘ φ) atTop
      (𝓝 (A.map scaledParabolicAiry)) := by
  have h : Tendsto (hermiteEdgeStep ∘ φ) atTop (𝓝 0) :=
    (tendsto_hermiteEdgeStep.mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop
  have hD := continuous_diracProba.continuousAt.tendsto.comp h
  have hP := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hD.prodMk_nhds hWeak)
  have hC := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP
    continuous_physicalEdgeTransform
  simpa only [Function.comp_def,product_transform_eq_physicalEdgeLaw,product_transform_zero] using hC

theorem physicalBridgeTime_affine {h t : ℝ} (ht : |h*t| ≤ 1/2) :
    (physicalBridgeTime h t : ℝ) = (1+h*t)/2 := by
  change (1+h*physicalClip h t)/2 = _
  rw [physicalClip_eq_self ht]

private theorem bridgeUnitTimeOfStationary_bridgeStationaryTime {u : UnitTime}
    (hu : (u:ℝ) ∈ Ioo (0:ℝ) 1) :
    bridgeUnitTimeOfStationary (bridgeStationaryTime u) = u := by
  apply Subtype.ext
  have hr : 0 < (u:ℝ)/(1-(u:ℝ)) := div_pos hu.1 (sub_pos.mpr hu.2)
  change Real.exp (2*(Real.log ((u:ℝ)/(1-(u:ℝ)))/2))/
    (1+Real.exp (2*(Real.log ((u:ℝ)/(1-(u:ℝ)))/2))) = (u:ℝ)
  rw [show 2*(Real.log ((u:ℝ)/(1-(u:ℝ)))/2) = Real.log ((u:ℝ)/(1-(u:ℝ))) by ring,
    Real.exp_log hr]
  have hD : (1+(u:ℝ)/(1-(u:ℝ))) ≠ 0 := (show 0 < 1+(u:ℝ)/(1-(u:ℝ)) by positivity).ne'
  apply (div_eq_iff hD).mpr
  field_simp [ne_of_gt (sub_pos.mpr hu.2)]
  ring

private theorem physicalEdgeDrift_eq_weight_sub {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    physicalEdgeDrift h t = (2/h^2)*(physicalEdgeWeight h t-1) := by
  let u := physicalClip h t
  let w := physicalEdgeWeight h t
  have hW : 0 ≤ w := Real.sqrt_nonneg _
  have hX : (h*u)^2 ≤ 1 := by
    have hA := abs_mul_physicalClip_le h t
    rw [← sq_abs (h*u)]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hA.trans (show (1/2:ℝ) ≤ 1 by norm_num)) 2).trans_eq (by norm_num)
  have hSq : w^2 = 1-(h*u)^2 := Real.sq_sqrt (sub_nonneg.mpr hX)
  have he : (w-1)*(1+w) = -(h*u)^2 := by nlinarith only [hSq]
  change -2*u^2/(1+w) = (2/h^2)*(w-1)
  apply (div_eq_iff (by positivity : 1+w ≠ 0)).mpr
  rw [mul_assoc,he,mul_pow]
  field_simp

def physicalEdgeHeightScale (n : ℕ) : ℝ :=
  (Real.sqrt 2)⁻¹ * (2*((n:ℝ)^(-(1/6:ℝ)))⁻¹)

def physicalEdgeHeightOffset (n : ℕ) : ℝ :=
  (Real.sqrt 2)⁻¹ * (-2*((n:ℝ)^(-(1/6:ℝ)))⁻¹*Real.sqrt n)

theorem physicalEdgeHeightScale_pos {n : ℕ} (hn : 0 < n) :
    0 < physicalEdgeHeightScale n := by
  have h := Real.rpow_pos_of_pos (by exact_mod_cast hn : (0:ℝ) < n) (-(1/6:ℝ))
  unfold physicalEdgeHeightScale
  positivity

private theorem inv_sq_step_eq_normalization {n : ℕ} (hn : 0 < n) :
    (hermiteEdgeStep n)^2 * (((n:ℝ)^(-(1/6:ℝ)))⁻¹*Real.sqrt n) = 1 := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hA : ((n:ℝ)^(-(1/6:ℝ)))⁻¹ = (n:ℝ)^(1/6:ℝ) := by
    rw [Real.rpow_neg hnR.le,inv_inv]
  rw [hA,Real.sqrt_eq_rpow]
  unfold hermiteEdgeStep
  rw [← Real.rpow_mul_natCast hnR.le,
    ← Real.rpow_add hnR,← Real.rpow_add hnR]
  norm_num

theorem physicalEdgeHeightScale_sq_mul_step {n : ℕ} (hn : 0 < n) :
    (physicalEdgeHeightScale n)^2 * (hermiteEdgeStep n/2) = 1 := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : (((n:ℝ)^(-(1/6:ℝ)))⁻¹)^2*hermiteEdgeStep n = 1 := by
    rw [Real.rpow_neg h.le,inv_inv,← Real.rpow_mul_natCast h.le]
    unfold hermiteEdgeStep
    rw [← Real.rpow_add h]
    norm_num
  unfold physicalEdgeHeightScale
  rw [mul_pow,inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith only [he]

/-- At every retained rank the transformed path is exactly an affine
spatial observation of the original pinned Hermitian bridge. -/
theorem physicalEdgeEnsemble_apply_of_lt {n j : ℕ} (hj : j < n) (p : BridgeFamily n) (t : ℝ) :
    physicalEdgeEnsemble n p j t =
      physicalEdgeHeightScale n * p (Fin.rev ⟨j,hj⟩) (physicalBridgeTime (hermiteEdgeStep n) t) +
      physicalEdgeHeightOffset n := by
  let h := hermiteEdgeStep n
  let w := physicalEdgeWeight h t
  let u := physicalBridgeTime h t
  let i : Fin n := Fin.rev ⟨j,hj⟩
  let α := ((n:ℝ)^(-(1/6:ℝ)))⁻¹
  have hn : 0 < n := (Nat.zero_le j).trans_lt hj
  have hh : 0 < h := hermiteEdgeStep_pos hn
  have hu := physicalBridgeTime_interior h t
  have huScale := bridgeStationaryScale_pos hu
  have hTime : bridgeUnitTimeOfStationary (physicalEdgeTime h t*h) = u := by
    rw [physicalEdgeTime_mul,bridgeUnitTimeOfStationary_bridgeStationaryTime hu]
  have hScale : (2/h^2) = 2*α*Real.sqrt n := by
    apply (div_eq_iff (pow_ne_zero _ hh.ne')).mpr
    have hs := inv_sq_step_eq_normalization hn
    change h^2*(α*Real.sqrt n) = 1 at hs
    calc
      _ = 2*(h^2*(α*Real.sqrt n)) := by rw [hs,mul_one]
      _ = _ := by ring
  have hD : physicalEdgeDrift h t = (2*α*Real.sqrt n)*(w-1) := by
    rw [physicalEdgeDrift_eq_weight_sub hh.ne',hScale]
  change (Real.sqrt 2)⁻¹ *
      (w*softEdgeTopRankObservation n (physicalEdgeTime h t) (j+1) p ⟨j,Nat.lt_succ_self _⟩ +
        physicalEdgeDrift h t) =
    physicalEdgeHeightScale n*p i u+physicalEdgeHeightOffset n
  rw [softEdgeTopRankObservation,dif_pos hj,hD]
  change (Real.sqrt 2)⁻¹ *
    (w*(α*((bridgeStationaryScale (bridgeUnitTimeOfStationary (physicalEdgeTime h t*h)))⁻¹*
      p i (bridgeUnitTimeOfStationary (physicalEdgeTime h t*h))-2*Real.sqrt n)) +
      (2*α*Real.sqrt n)*(w-1)) =
    (Real.sqrt 2)⁻¹*(2*α)*p i u + (Real.sqrt 2)⁻¹*(-2*α*Real.sqrt n)
  rw [hTime]
  have hw : w = 2*bridgeStationaryScale u := physicalEdgeWeight_eq_stationaryScale h t
  rw [hw]
  let v := bridgeStationaryScale u
  have hv : v*v⁻¹ = 1 := mul_inv_cancel₀ huScale.ne'
  have he : (2*v)*(α*(v⁻¹*p i u-2*Real.sqrt n)) = 2*α*p i u-4*v*α*Real.sqrt n := by
    calc
      _ = (v*v⁻¹)*(2*α*p i u)-4*v*α*Real.sqrt n := by ring
      _ = _ := by rw [hv,one_mul]
  rw [he]
  change (Real.sqrt 2)⁻¹ *
    ((2*α*p i u-4*v*α*Real.sqrt n)+(2*α*Real.sqrt n)*(2*v-1)) = _
  ring

end

end AggarwalHuang

import SixVertexJams.AnchoredProbeDecomposition
import SixVertexJams.ProbeBridgeApproxLaw
import SixVertexJams.TwoSidedBrownianWindowLaw

/-!
# Anchored functional central limit theorem on compact intervals
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory ProbabilityTheory Brownian
open scoped Topology ENNReal

noncomputable section

/-- The interpolated, tilted probe observed on a compact time interval. -/
def anchoredProbeWindowLaw (T : ℝ) (W : Weights) {N : ℕ}
    (u k Q H center : ℝ) (a : Fin N) (hu : 0 < u) (huk : 0 < u + k) :
    ProbabilityMeasure C(Icc (-T) T, ℝ) :=
  (anchoredProbePathLaw W u k Q H center a hu huk).map
    (ContinuousMap.continuous_restrict (Icc (-T) T)).measurable.aemeasurable

theorem anchoredProbeWindowLaw_toMeasure (T : ℝ) (W : Weights) {N : ℕ}
    (u k Q H center : ℝ) (a : Fin N) (hu : 0 < u) (huk : 0 < u + k) :
    (anchoredProbeWindowLaw T W u k Q H center a hu huk).toMeasure =
    (inhomogeneousProbeMeasure W (anchorRowTilt a u k) (anchorRowTilt_pos a hu huk)).map
      (fun x => (anchoredProbePath W u Q H center a x).restrict (Icc (-T) T)) := by
  change ((inhomogeneousProbeMeasure W _ _).map (anchoredProbePath W u Q H center a)).map
    (fun p : ContinuousPath => p.restrict (Icc (-T) T)) = _
  exact Measure.map_map (ContinuousMap.continuous_restrict _).measurable (measurable_of_countable _)

/-- Limit of two independent unit Brownian motions, with the left time reversed
and an optional deterministic piecewise linear drift. -/
def gluedBrownianWindowLaw (T S cL cR shift drift : ℝ) : ProbabilityMeasure C(Icc (-T) T, ℝ) :=
  let f (p : UnitPath × UnitPath) :=
    (scaledGlueUnitProbePath S cL cR shift drift p).restrict (Icc (-T) T)
  have h : Continuous f := by
    apply (ContinuousMap.continuous_restrict _).comp
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun z : (UnitPath × UnitPath) × ℝ =>
      cR * z.1.2 (clippedTime ((z.2 + shift) / S)) -
      cL * z.1.1 (clippedTime (-(z.2 + shift) / S)) + drift * max (-(z.2 + shift)) 0
    have hσ : Continuous fun z : (UnitPath × UnitPath) × ℝ => z.2 + shift := continuous_snd.add continuous_const
    have hR := continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_clippedTime.comp (hσ.div_const S)))
    have hL := continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_clippedTime.comp (hσ.neg.div_const S)))
    exact ((continuous_const.mul hR).sub (continuous_const.mul hL)).add
      (continuous_const.mul (hσ.neg.max continuous_const))
  (brownianUnitLaw.prod brownianUnitLaw).map h.measurable.aemeasurable

theorem tendsto_anchoredProbeWindowLaw_of_scales
    (W : Weights) {K : Set ℝ} (hK : IsCompact K) (hPos : K ⊆ Ioi 0)
    (N M : ℕ → ℕ) (a : ∀ j, Fin (N j)) (u k Q H center : ℕ → ℝ)
    (hu : ∀ j, 0 < u j) (huk : ∀ j, 0 < u j + k j)
    (hTilt : ∀ᶠ j in atTop, u j ∈ K ∧ u j + k j ∈ K)
    (hQ : ∀ j, 0 < Q j) (hH : ∀ j, 0 < H j)
    (hL : ∀ j, M j ≤ (a j).val) (hR : ∀ j, (a j).val + M j ≤ N j)
    (hM : Tendsto M atTop atTop)
    {T S cL cR drift : ℝ} (hS₀ : 0 < S)
    (hWin : ∀ᶠ j in atTop, ∀ t ∈ Icc (-T) T,
      |center j + H j * t - (a j).val| ≤ (M j : ℝ))
    (hS : Tendsto (fun j => (M j : ℝ) / H j) atTop (𝓝 S))
    (hcL : Tendsto (fun j => probeBlockScale W (u j + k j) (M j) / Q j) atTop (𝓝 cL))
    (hcR : Tendsto (fun j => probeBlockScale W (u j) (M j) / Q j) atTop (𝓝 cR))
    (hShift : Tendsto (fun j => (center j - (a j).val) / H j) atTop (𝓝 0))
    (hDrift : Tendsto
      (fun j => (stepMean W (u j) - stepMean W (u j + k j)) * H j / Q j) atTop (𝓝 drift)) :
    Tendsto (fun j => anchoredProbeWindowLaw T W (u j) (k j) (Q j) (H j) (center j) (a j) (hu j) (huk j))
      atTop (𝓝 (gluedBrownianWindowLaw T S cL cR 0 drift)) := by
  let s (j : ℕ) : Ioi (0 : ℝ) := ⟨max (S / 2) ((M j : ℝ) / H j),
    (half_pos hS₀).trans_le (le_max_left _ _)⟩
  let params (j : ℕ) : Ioi (0 : ℝ) × ℝ × ℝ × ℝ × ℝ :=
    (s j, probeBlockScale W (u j + k j) (M j) / Q j,
      probeBlockScale W (u j) (M j) / Q j, (center j - (a j).val) / H j,
      (stepMean W (u j) - stepMean W (u j + k j)) * H j / Q j)
  let params₀ : Ioi (0 : ℝ) × ℝ × ℝ × ℝ × ℝ := (⟨S, hS₀⟩, cL, cR, 0, drift)
  have hsNear : ∀ᶠ j in atTop, S / 2 ≤ (M j : ℝ) / H j :=
    hS (Ici_mem_nhds (by linarith only [hS₀]))
  have hs : Tendsto s atTop (𝓝 (⟨S, hS₀⟩ : Ioi (0 : ℝ))) := by
    apply tendsto_subtype_rng.mpr
    apply hS.congr'
    filter_upwards [hsNear] with j hj
    exact (max_eq_right hj).symm
  have hp : Tendsto params atTop (𝓝 params₀) :=
    hs.prodMk_nhds (hcL.prodMk_nhds (hcR.prodMk_nhds (hShift.prodMk_nhds hDrift)))
  let μL (j : ℕ) := scaledProbePathLaw W (huk j) (M j)
  let μR (j : ℕ) := scaledProbePathLaw W (hu j) (M j)
  have hμL : Tendsto μL atTop (𝓝 brownianUnitLaw) :=
    tendsto_scaledProbePathLaw W hK hPos (fun j => u j + k j) M huk
      (hTilt.mono fun _ h => h.2) hM
  have hμR : Tendsto μR atTop (𝓝 brownianUnitLaw) :=
    tendsto_scaledProbePathLaw W hK hPos u M hu (hTilt.mono fun _ h => h.1) hM
  have hμ := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hμL.prodMk_nhds hμR)
  have hP := continuous_pointLaw.continuousAt.tendsto.comp hp
  have hAll := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hP.prodMk_nhds hμ)
  let Z := (Ioi (0 : ℝ) × ℝ × ℝ × ℝ × ℝ) × (UnitPath × UnitPath)
  let Ψ (p : Z) : C(Icc (-T) T, ℝ) :=
    (scaledGlueUnitProbePath p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2).restrict (Icc (-T) T)
  have hΨ : Continuous Ψ := (ContinuousMap.continuous_restrict _).comp continuous_scaledGlueUnitProbePath
  have hLim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hAll hΨ
  change Tendsto (fun j => ((pointLaw (params j)).prod ((μL j).prod (μR j))).map hΨ.measurable.aemeasurable)
    atTop (𝓝 (((pointLaw params₀).prod (brownianUnitLaw.prod brownianUnitLaw)).map
      hΨ.measurable.aemeasurable)) at hLim
  have hLim₀ :
      ((pointLaw params₀).prod (brownianUnitLaw.prod brownianUnitLaw)).map hΨ.measurable.aemeasurable =
        gluedBrownianWindowLaw T S cL cR 0 drift := by
    apply Subtype.ext
    change ((Measure.dirac params₀).prod (brownianUnitMeasure.prod brownianUnitMeasure)).map Ψ = _
    rw [Measure.dirac_prod, Measure.map_map hΨ.measurable measurable_prodMk_left]
    rfl
  rw [hLim₀] at hLim
  apply hLim.congr'
  filter_upwards [hsNear, hWin, hM.eventually_gt_atTop 0] with j hj hjWin hjM
  apply Subtype.ext
  let ν := inhomogeneousProbeMeasure W (anchorRowTilt (a j) (u j) (k j))
    (anchorRowTilt_pos (a j) (hu j) (huk j))
  let F (x : Fin (N j) → ℕ) :=
    (x ∘ leftProbeIndex (a j) (hL j), x ∘ rightProbeIndex (a j) (hR j))
  let f := scaledProbePath W (u j + k j) (n := M j)
  let g := scaledProbePath W (u j) (n := M j)
  change ((Measure.dirac (params j)).prod
    (((probeProductMeasure W (huk j) (M j)).map f).prod
      ((probeProductMeasure W (hu j) (M j)).map g))).map Ψ =
        (anchoredProbeWindowLaw T W (u j) (k j) (Q j) (H j) (center j) (a j) (hu j) (huk j)).toMeasure
  rw [anchoredProbeWindowLaw_toMeasure, Measure.dirac_prod,
    Measure.map_map hΨ.measurable measurable_prodMk_left,
    Measure.map_prod_map _ _ (measurable_of_countable f) (measurable_of_countable g)]
  have hΨ' : Measurable (Ψ ∘ Prod.mk (params j)) := hΨ.measurable.comp measurable_prodMk_left
  rw [Measure.map_map hΨ' ((measurable_of_countable f).prodMap (measurable_of_countable g))]
  change ((probeProductMeasure W (huk j) (M j)).prod (probeProductMeasure W (hu j) (M j))).map
    (Ψ ∘ Prod.mk (params j) ∘ Prod.map f g) = _
  rw [← anchorProbeMeasure_map_blocks W (a j) (hL j) (hR j) (hu j) (huk j),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable F)]
  apply congrArg (Measure.map · ν)
  funext x
  ext t
  change scaledGlueUnitProbePath (max (S / 2) ((M j : ℝ) / H j)) _ _ _ _ _ (t : ℝ) = _
  rw [max_eq_right hj]
  exact (anchoredProbePath_eq_scaledGlue W (a j) (hL j) (hR j) hjM
    (hu j) (huk j) (hH j) (hQ j) x (t : ℝ) (hjWin t t.property)).symm

end

end SixVertexJams.Probe

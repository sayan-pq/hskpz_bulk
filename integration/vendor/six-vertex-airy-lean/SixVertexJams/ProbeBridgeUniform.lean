import SixVertexJams.ProbeBridgeInvariance
import SixVertexJams.BrownianBridgeReversal

/-!
# Uniform invariance for compact bridge endpoint data
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory ProbabilityTheory Brownian
open scoped Topology ENNReal

noncomputable section

private theorem continuous_joint_translateUnitPath :
    Continuous (fun z : ℝ × UnitPath => translateUnitPath z.1 z.2) := by
  unfold translateUnitPath
  apply Continuous.add continuous_snd
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_fst.comp continuous_fst

private theorem tendsto_map_translate {a : ℕ → ℝ} {x : ℝ} (ha : Tendsto a atTop (𝓝 x))
    {μ : ℕ → ProbabilityMeasure UnitPath} {ν : ProbabilityMeasure UnitPath}
    (hμ : Tendsto μ atTop (𝓝 ν)) :
    Tendsto (fun j => (μ j).map (translateUnitPath (a j)))
      atTop (𝓝 (ν.map (translateUnitPath x))) := by
  have hD := continuous_pointLaw.continuousAt.tendsto.comp ha
  have hP := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hD.prodMk_nhds hμ)
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP continuous_joint_translateUnitPath
  have hE (s : ℝ) (ρ : ProbabilityMeasure UnitPath) :
      (((pointLaw s).prod ρ).map (fun z : ℝ × UnitPath => translateUnitPath z.1 z.2)) =
      ρ.map (translateUnitPath s) := by
    apply Subtype.ext
    change ((Measure.dirac s).prod ρ.toMeasure).map
      (fun z : ℝ × UnitPath => translateUnitPath z.1 z.2) = ρ.toMeasure.map (translateUnitPath s)
    rw [Measure.dirac_prod, Measure.map_map continuous_joint_translateUnitPath.measurable measurable_prodMk_left]
    rfl
  change Tendsto (fun j => (((pointLaw (a j)).prod (μ j)).map
    (fun z : ℝ × UnitPath => translateUnitPath z.1 z.2))) atTop
    (𝓝 (((pointLaw x).prod ν).map (fun z : ℝ × UnitPath => translateUnitPath z.1 z.2))) at h
  rw [hE x ν] at h
  exact h.congr (fun j => hE (a j) (μ j))

/-- The law in bridge coordinates with an arbitrary normalized initial value. -/
def shiftedScalarBridgeLaw (W : Weights) {lam : ℝ} (hlam : 0 < lam) {n : ℕ}
    (hn : 0 < n) (d : ℕ) (x : ℝ) : ProbabilityMeasure UnitPath :=
  (scaledScalarBridgeLaw W hlam hn d).map (translateUnitPath x)

def brownianBridgeFromToLaw (x y : ℝ) : ProbabilityMeasure UnitPath :=
  ⟨brownianUnitBridgeFromTo x y, inferInstance⟩

/-- Form of the scalar bridge limit allowing both normalized endpoints to vary. -/
theorem tendsto_shiftedScalarBridgeLaw (W : Weights) {K : Set ℝ}
    (hK : IsCompact K) (hPos : K ⊆ Ioi 0)
    (lam : ℕ → ℝ) (n d : ℕ → ℕ) (hlam : ∀ j, 0 < lam j) (hn : ∀ j, 0 < n j)
    (hLam : ∀ᶠ j in atTop, lam j ∈ K) (hN : Tendsto n atTop atTop)
    (x : ℕ → ℝ) {u v : ℝ} (hX : Tendsto x atTop (𝓝 u))
    (hY : Tendsto (fun j => x j + standardizedEndpoint W (lam j) (n j) (d j)) atTop (𝓝 v)) :
    Tendsto (fun j => shiftedScalarBridgeLaw W (hlam j) (hn j) (d j) (x j))
      atTop (𝓝 (brownianBridgeFromToLaw u v)) := by
  have hB : Tendsto (fun j => standardizedEndpoint W (lam j) (n j) (d j)) atTop (𝓝 (v - u)) :=
    (hY.sub hX).congr fun j => add_sub_cancel_left (x j) _
  have h := tendsto_map_translate hX (tendsto_scaledScalarBridgeLaw W hK hPos lam n d hlam hn hLam hN hB)
  have hE : (brownianBridgeLaw (v - u)).map (translateUnitPath u) =
      brownianBridgeFromToLaw u v := by
    apply Subtype.ext
    exact brownianUnitBridgeFromTo_translate u v
  rwa [hE] at h

/-- Brownian bridge measures vary weakly continuously in both endpoints. -/
theorem continuous_brownianBridgeFromToLaw :
    Continuous (fun z : ℝ × ℝ => brownianBridgeFromToLaw z.1 z.2) := by
  let F (z : (ℝ × ℝ) × UnitPath) := z.2 + unitChord z.1.1 z.1.2
  have hF : Continuous F := by
    unfold F
    apply Continuous.add continuous_snd
    apply ContinuousMap.continuous_of_continuous_uncurry
    simp only [Function.uncurry_def]
    change Continuous fun z : ((ℝ × ℝ) × UnitPath) × UnitTime =>
      z.1.1.1 + (z.1.1.2 - z.1.1.1) * (z.2 : ℝ)
    fun_prop
  let μ : ProbabilityMeasure UnitPath := ⟨brownianUnitBridgeMeasure, inferInstance⟩
  let M (z : ℝ × ℝ) : ProbabilityMeasure ((ℝ × ℝ) × UnitPath) := (pointLaw z).prod μ
  have hM : Continuous M := ProbabilityMeasure.continuous_prod.comp (continuous_pointLaw.prodMk continuous_const)
  have h := (ProbabilityMeasure.continuous_map hF).comp hM
  have hE (z : ℝ × ℝ) : (M z).map F = brownianBridgeFromToLaw z.1 z.2 := by
    apply Subtype.ext
    change ((Measure.dirac z).prod brownianUnitBridgeMeasure).map F =
      brownianUnitBridgeMeasure.map (fun f => f + unitChord z.1 z.2)
    rw [Measure.dirac_prod, Measure.map_map hF.measurable measurable_prodMk_left]
    rfl
  exact h.congr hE

/-- Uniform weak approximation for positive tilts and normalized endpoints in compact sets.
We use the Lévy–Prokhorov distance on the sup-norm path space. -/
theorem uniform_shiftedScalarBridgeLaw (W : Weights) {K : Set ℝ}
    (hK : IsCompact K) (hPos : K ⊆ Ioi 0) {B : Set (ℝ × ℝ)} (hB : IsCompact B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (lam : ℝ) (hLam : lam ∈ K) (hn : 0 < n) (d : ℕ) (x : ℝ),
      (x, x + standardizedEndpoint W lam n d) ∈ B →
      levyProkhorovDist (shiftedScalarBridgeLaw W (hPos hLam) hn d x).toMeasure
        (brownianBridgeFromToLaw x (x + standardizedEndpoint W lam n d)).toMeasure < ε := by
  by_contra! h
  choose n hn lam hLam hN d x hB' hBad using h
  let y (j : ℕ) := x j + standardizedEndpoint W (lam j) (n j) (d j)
  obtain ⟨p, hp, f, hf, hF⟩ := hB.tendsto_subseq (fun j => hB' j)
  have hJ : Tendsto f atTop atTop := hf.tendsto_atTop
  have hX : Tendsto (x ∘ f) atTop (𝓝 p.1) := continuous_fst.continuousAt.tendsto.comp hF
  have hY : Tendsto (y ∘ f) atTop (𝓝 p.2) := continuous_snd.continuousAt.tendsto.comp hF
  have hn₀ : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have hDis := tendsto_shiftedScalarBridgeLaw W hK hPos (lam ∘ f) (n ∘ f) (d ∘ f)
    (fun j => hPos (hLam (f j))) (fun j => hN (f j))
    (Eventually.of_forall fun j => hLam (f j)) (hn₀.comp hJ) (x ∘ f) hX hY
  have hBr := continuous_brownianBridgeFromToLaw.continuousAt.tendsto.comp hF
  let E := LevyProkhorov.probabilityMeasureHomeomorph (Ω := UnitPath)
  have hD := E.continuous.continuousAt.tendsto.comp hDis
  have hB'' := E.continuous.continuousAt.tendsto.comp hBr
  have hDist := hD.dist hB''
  rw [dist_self] at hDist
  have hBetter : ∀ᶠ j in atTop, levyProkhorovDist
      (shiftedScalarBridgeLaw W (hPos (hLam (f j))) (hN (f j)) (d (f j)) (x (f j))).toMeasure
      (brownianBridgeFromToLaw (x (f j)) (y (f j))).toMeasure < ε := hDist (Iio_mem_nhds hε)
  obtain ⟨j, hj⟩ := hBetter.exists
  exact (hBad (f j)).not_gt hj

end

end SixVertexJams.Probe

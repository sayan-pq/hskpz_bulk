import AHPortCompat
import SixVertexJams.ProbeCoarseBlocks
import SixVertexJams.DyadicBrownianJointLaw

/-!
# Finite-grid distributions of the probe walk
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory ProbabilityTheory Brownian
open scoped Topology BigOperators ENNReal

noncomputable section

private theorem blocks_fit (M n : ℕ) : M * (n / M) ≤ n := by
  rw [Nat.mul_comm]
  exact Nat.div_mul_le_self n M

/-- Keep the complete equal-size blocks and interpolate their endpoint values on the fixed mesh. -/
def coarseProbePath (W : Weights) (lam : ℝ) (M : ℕ) {n : ℕ} (x : Fin n → ℕ) : UnitPath :=
  Real.sqrt (completeBlockFraction M n) • walkInterpolation (probeStandardBlocks W lam (blocks_fit M n) x)

def coarseProbeLaw (W : Weights) {lam : ℝ} (hlam : 0 < lam) (M n : ℕ) : ProbabilityMeasure UnitPath :=
  ⟨(probeProductMeasure W hlam n).map (coarseProbePath W lam M),
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩

/-- The law of one of the Brownian mesh interpolations used in the uniform construction. -/
def brownianApproxLaw (m : ℕ) : ProbabilityMeasure UnitPath :=
  ⟨normalProduct.map (brownianApprox m),
    Measure.isProbabilityMeasure_map (measurable_brownianApprox m).aemeasurable⟩

private theorem walkInterpolation_smul {n : ℕ} (c : ℝ) (z : Fin n → ℝ) :
    walkInterpolation (fun i => c * z i) = c • walkInterpolation z := by
  unfold walkInterpolation
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _

private def diracLaw (x : ℝ) : ProbabilityMeasure ℝ := ⟨Measure.dirac x, inferInstance⟩

private theorem continuous_diracLaw : Continuous diracLaw := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
  intro f
  have h (y : ℝ) : (∫⁻ z, (f z : ℝ≥0∞) ∂(diracLaw y).toMeasure) = (f y : ℝ≥0∞) := by
    change (∫⁻ z, (f z : ℝ≥0∞) ∂Measure.dirac y) = _
    exact lintegral_dirac' y (ENNReal.continuous_coe.comp f.continuous).measurable
  simp_rw [h]
  exact (ENNReal.continuous_coe.comp f.continuous).continuousAt

private theorem completeBlockLaw_map_eq_coarse (W : Weights) {lam : ℝ} (hlam : 0 < lam) (M n : ℕ) :
    let c := Real.sqrt (completeBlockFraction M n)
    let μ := ProbabilityMeasure.pi (fun _ : Fin M => probeBlockLaw W hlam (n / M))
    let f (z : ℝ × (Fin M → ℝ)) : UnitPath := z.1 • walkInterpolation z.2
    (coarseProbeLaw W hlam M n).toMeasure = ((diracLaw c).toMeasure.prod μ.toMeasure).map f := by
  let c := Real.sqrt (completeBlockFraction M n)
  let s := probeStandardBlocks W lam (blocks_fit M n)
  let f (z : ℝ × (Fin M → ℝ)) : UnitPath := z.1 • walkInterpolation z.2
  have hf : Continuous f := continuous_fst.smul ((continuous_walkInterpolation M).comp continuous_snd)
  have hC : (coarseProbePath W lam M : (Fin n → ℕ) → UnitPath) = f ∘ (Prod.mk c) ∘ s := rfl
  letI : IsProbabilityMeasure (probeBlockMeasure W lam (n / M)) := (probeBlockLaw W hlam (n / M)).prop
  change (probeProductMeasure W hlam n).map (coarseProbePath W lam M) =
    ((Measure.dirac c).prod (Measure.pi (fun _ : Fin M => probeBlockMeasure W lam (n / M)))).map f
  rw [hC, ← Measure.map_map hf.measurable (measurable_of_countable _),
    ← Measure.map_map measurable_prodMk_left (measurable_of_countable s),
    probeProductMeasure_map_standardBlocks W hlam, Measure.dirac_prod]

private theorem normalMeshLaw_eq_brownianApprox (m : ℕ) :
    let c := Real.sqrt (1 / ((2 ^ m : ℕ) : ℝ))
    let μ := ProbabilityMeasure.pi (fun _ : Fin (2 ^ m) => standardNormalLaw)
    let f (z : ℝ × (Fin (2 ^ m) → ℝ)) : UnitPath := z.1 • walkInterpolation z.2
    ((diracLaw c).toMeasure.prod μ.toMeasure).map f = (brownianApproxLaw m).toMeasure := by
  let M := (2 ^ m : ℕ)
  let c := Real.sqrt (1 / ((2 ^ m : ℕ) : ℝ))
  let f (z : ℝ × (Fin M → ℝ)) : UnitPath := z.1 • walkInterpolation z.2
  have hf : Continuous f := continuous_fst.smul ((continuous_walkInterpolation M).comp continuous_snd)
  have hD : c ^ 2 = dyadicVariance m := by
    unfold c dyadicVariance
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    rw [div_pow, one_pow]
  change ((Measure.dirac c).prod (Measure.pi (fun _ : Fin M => gaussianReal 0 1))).map f =
    normalProduct.map (brownianApprox m)
  rw [Measure.dirac_prod, Measure.map_map hf.measurable measurable_prodMk_left]
  have hEq : f ∘ (Prod.mk c : (Fin M → ℝ) → ℝ × (Fin M → ℝ)) =
      walkInterpolation ∘ (fun z : Fin M → ℝ => fun i => c * z i) := by
    funext z
    exact (walkInterpolation_smul c z).symm
  have hPi := Measure.pi_map_pi (μ := fun _ : Fin M => gaussianReal 0 1)
    (f := fun _ (x : ℝ) => c * x) (fun _ => (measurable_const.mul measurable_id).aemeasurable)
  rw [hEq, ← Measure.map_map (continuous_walkInterpolation M).measurable (by fun_prop), hPi]
  have hG : (gaussianReal 0 1).map (fun x => c * x) = gaussianReal 0 (dyadicVariance m).toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    change c ^ 2 = ((dyadicVariance m).toNNReal : ℝ)
    rwa [Real.coe_toNNReal _ (dyadicVariance_nonneg m)]
  simp_rw [hG]
  rw [← dyadicIncrement_joint_law, Measure.map_map (continuous_walkInterpolation M).measurable
    (Measurable.of_eval (measurable_dyadicIncrement m))]
  congr 1
  funext ω
  unfold walkInterpolation brownianApprox
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply ContinuousMap.ext
  intro t
  simp only [walkInterpolationWeight, interpolationWeightContinuous, ContinuousMap.coe_mk, interpolationWeight,
    M, Nat.cast_pow, Nat.cast_ofNat]

/-- At each fixed dyadic mesh, the actual walk's block interpolation converges to the Gaussian interpolation. -/
theorem tendsto_coarseProbeLaw (W : Weights) {K : Set ℝ} (hK : IsCompact K) (hPos : K ⊆ Ioi 0)
    (lam : ℕ → ℝ) (n : ℕ → ℕ) (hlam : ∀ j, 0 < lam j)
    (hLam : ∀ᶠ j in atTop, lam j ∈ K) (hn : Tendsto n atTop atTop) (m : ℕ) :
    Tendsto (fun j => coarseProbeLaw W (hlam j) (2 ^ m) (n j)) atTop (𝓝 (brownianApproxLaw m)) := by
  let M := (2 ^ m : ℕ)
  have hM : 0 < M := by dsimp [M]; positivity
  let c (j : ℕ) := Real.sqrt (completeBlockFraction M (n j))
  let c₀ := Real.sqrt (1 / (M : ℝ))
  have hc : Tendsto c atTop (𝓝 c₀) := Real.continuous_sqrt.continuousAt.tendsto.comp
    ((tendsto_completeBlockFraction hM).comp hn)
  have hBlock : Tendsto (fun j => n j / M) atTop atTop := by
    have hq : Tendsto (fun j : ℕ => j / M) atTop atTop := by
      rw [Filter.Tendsto, map_div_atTop_eq_nat M hM]
    exact hq.comp hn
  have hN := tendsto_probeBlockLaw W hK hPos lam (fun j => n j / M) hlam hLam hBlock
  let f (j : ℕ) (_ : Fin M) := probeBlockLaw W (hlam j) (n j / M)
  let f₀ (_ : Fin M) := standardNormalLaw
  have hf : Tendsto f atTop (𝓝 f₀) := tendsto_pi_nhds.mpr fun _ => hN
  have hPi := ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp hf
  have hDir := continuous_diracLaw.continuousAt.tendsto.comp hc
  have hProd := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hDir.prodMk_nhds hPi)
  let F (z : ℝ × (Fin M → ℝ)) : UnitPath := z.1 • walkInterpolation z.2
  have hF : Continuous F := continuous_fst.smul ((continuous_walkInterpolation M).comp continuous_snd)
  have h := (ProbabilityMeasure.continuous_map hF).continuousAt.tendsto.comp hProd
  have hEq (j : ℕ) : ((diracLaw (c j)).prod (ProbabilityMeasure.pi (f j))).map F =
      coarseProbeLaw W (hlam j) M (n j) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact (completeBlockLaw_map_eq_coarse W (hlam j) M (n j)).symm
  have hEq₀ : ((diracLaw c₀).prod (ProbabilityMeasure.pi f₀)).map F = brownianApproxLaw m := by
    apply ProbabilityMeasure.toMeasure_injective
    exact normalMeshLaw_eq_brownianApprox m
  rw [← hEq₀]
  refine h.congr fun j => ?_
  exact hEq j

end

end SixVertexJams.Probe

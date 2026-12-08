import SixVertexJams.BrownianBlockAcceptance
import SixVertexJams.BridgeWeightLimits
import Mathlib.Topology.MetricSpace.Pseudo.Pi

namespace SixVertexJams.LineEnsemble

open Set Filter MeasureTheory Brownian
open scoped Topology ENNReal

noncomputable section

def blockBridgeLaw (diffusion a b : ℝ) (k m : ℕ) (L : Ensemble) : ProbabilityMeasure (Block m) :=
  ⟨blockBridgeMeasure diffusion a b k m L, inferInstance⟩

def avoidanceBlockLaw {diffusion a b : ℝ} (hd : 0 < diffusion) (hab : a < b)
    (k m : ℕ) (L : Ensemble) (hL : StrictlyOrdered L) : ProbabilityMeasure (Block m) :=
  ⟨avoidanceBlockMeasure diffusion a b k m L, avoidanceBlockMeasure_isProbability diffusion a b k m L
    (blockBridgeMeasure_acceptance_pos hd hab k m L hL)⟩

/-- The accepted laws of independent bridge draws with discrete interactions
converge to Brownian avoidance under convergence of the draws and sequential
stability of interaction weights on the lattice supports. -/
theorem tendsto_weighted_blockDraws {diffusion a b : ℝ} (hd : 0 < diffusion) (hab : a < b)
    (k m : ℕ) (L : Ensemble) (hL : StrictlyOrdered L)
    (μs : ℕ → ProbabilityMeasure (Block m))
    (hμ : Tendsto μs atTop (𝓝 (blockBridgeLaw diffusion a b k m L)))
    (S : ℕ → Set (Block m)) (w : ℕ → Block m → ℝ≥0∞)
    (hS : ∀ n, ∀ᵐ x ∂(μs n : Measure (Block m)), x ∈ S n)
    (hw : ∀ n, w n ≤ 1)
    (hYes : ∀ x, AcceptsBlock a b k m L x → ∀ (n : ℕ → ℕ) (z : ℕ → Block m),
      Tendsto n atTop atTop → Tendsto z atTop (𝓝 x) →
      (∀ i, z i ∈ S (n i)) → ∀ᶠ i in atTop, w (n i) (z i) = 1)
    (hNo : ∀ x ∈ CrossingBlock a b k m L, ∀ (n : ℕ → ℕ) (z : ℕ → Block m),
      Tendsto n atTop atTop → Tendsto z atTop (𝓝 x) →
      (∀ i, z i ∈ S (n i)) → ∀ᶠ i in atTop, w (n i) (z i) = 0) :
    ∃ ρs : ℕ → FiniteMeasure (Block m),
      (∀ n, (ρs n : Measure (Block m)) = (μs n : Measure (Block m)).withDensity (w n)) ∧
      Tendsto (fun n => (ρs n).normalize) atTop (𝓝 (avoidanceBlockLaw hd hab k m L hL)) := by
  let A : Set (Block m) := {Z | AcceptsBlock a b k m L Z}
  let V := CrossingBlock a b k m L
  let μ := blockBridgeMeasure diffusion a b k m L
  have hA : IsOpen A := isOpen_acceptsBlock a b k m L
  have hV : IsOpen V := isOpen_crossingBlock a b k m L
  have hFull : μ (A ∪ V) = 1 := by
    apply (prob_compl_eq_zero_iff (hA.union hV).measurableSet).mp
    exact mem_ae_iff.mp (ae_acceptsBlock_or_crossingBlock hd hab k m L hL)
  have hCover : μ.real A + μ.real V = 1 := by
    rw [← measureReal_union (disjoint_acceptsBlock_crossingBlock a b k m L) hV.measurableSet]
    change (μ (A ∪ V)).toReal = 1
    rw [hFull, ENNReal.toReal_one]
  have hPos := blockBridgeMeasure_acceptance_pos hd hab k m L hL
  have hPosR : 0 < μ.real A := ENNReal.toReal_pos hPos.ne' (measure_ne_top _ _)
  obtain ⟨ρs, hρs, hρ⟩ := tendsto_weighted_draws_of_local_exact_weights hμ A V hA hV hCover hPosR S w hS hw
    (fun x hx => eventually_exact_weight_of_sequential S w 1 x (hYes x hx))
    (fun x hx => eventually_exact_weight_of_sequential S w 0 x (hNo x hx))
  let ρ : FiniteMeasure (Block m) := ⟨μ.restrict A, inferInstance⟩
  have hρ0 : ρ ≠ 0 := by
    intro h
    have he := congrArg (fun v : FiniteMeasure (Block m) => (v : Measure (Block m)) univ) h
    change μ.restrict A univ = 0 at he
    rw [Measure.restrict_apply_univ] at he
    exact hPos.ne' he
  have hEq : ρ.normalize = avoidanceBlockLaw hd hab k m L hL := by
    apply Subtype.ext
    change (ρ.normalize : Measure (Block m)) = avoidanceBlockMeasure diffusion a b k m L
    rw [ρ.toMeasure_normalize_eq_of_nonzero hρ0, avoidanceBlockMeasure]
    ext1 E _
    rw [Measure.coe_nnreal_smul_apply, Measure.smul_apply, ENNReal.coe_inv (ρ.mass_nonzero_iff.mpr hρ0),
      ρ.ennreal_mass]
    change (μ.restrict A univ)⁻¹ * (μ.restrict A) E = (μ A)⁻¹ * (μ.restrict A) E
    rw [Measure.restrict_apply_univ]
  exact ⟨ρs, hρs, hEq ▸ FiniteMeasure.tendsto_normalize_of_tendsto hρ hρ0⟩

end

end SixVertexJams.LineEnsemble

module

public import HalfSpaceKPZ.Polymer.NarrowWedgeBlockLaplace
public import HalfSpaceKPZ.Probability.WeakConvergenceVaryingMap
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Compact initial-profile rewards of a weak unit-sheet limit -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The initial height plus the unit-sheet slice to one fixed target. -/
@[expose] def landscapeInitialRewardSlice (y : ℝ) (p : C(ℝ,ℝ) × C(ℝ × ℝ,ℝ)) : C(ℝ,ℝ) :=
  p.1 + p.2.comp ⟨fun x ↦ (x,y),continuous_id.prodMk continuous_const⟩

theorem landscapeInitialRewardSlice_apply (y : ℝ) (p : C(ℝ,ℝ) × C(ℝ × ℝ,ℝ)) (x : ℝ) :
    landscapeInitialRewardSlice y p x = p.1 x+p.2 (x,y) := by
  unfold landscapeInitialRewardSlice
  rfl

theorem continuous_landscapeInitialRewardSlice (y : ℝ) : Continuous (landscapeInitialRewardSlice y) :=
  continuous_fst.add ((ContinuousMap.continuous_precomp _).comp continuous_snd)

/-- Compact positive-temperature reward at each target, with every target
using the same initial profile and unit sheet. -/
@[expose] def landscapeCompactInitialLogRewards {ι : Type*} (β : ℝ) (a b y : ι → ℝ)
    (p : C(ℝ,ℝ) × C(ℝ × ℝ,ℝ)) : ι → ℝ :=
  fun i ↦ compactLaplaceValue β (a i) (b i) (landscapeInitialRewardSlice (y i) p)

/-- The corresponding compact maximum variational rewards. -/
@[expose] def landscapeCompactInitialMaxRewards {ι : Type*} (a b y : ι → ℝ)
    (p : C(ℝ,ℝ) × C(ℝ × ℝ,ℝ)) : ι → ℝ :=
  fun i ↦ sSup ((fun x ↦ p.1 x+p.2 (x,y i)) '' Icc (a i) (b i))

theorem measurable_landscapeCompactInitialLogRewards {ι : Type*} [Fintype ι]
    (β : ℝ) (a b y : ι → ℝ) : Measurable (landscapeCompactInitialLogRewards β a b y) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_compactLaplaceValue_paths β (a i) (b i)).comp
    (continuous_landscapeInitialRewardSlice (y i)).measurable

theorem continuous_landscapeCompactInitialMaxRewards {ι : Type*}
    (a b y : ι → ℝ) : Continuous (landscapeCompactInitialMaxRewards a b y) := by
  apply continuous_pi
  intro i
  exact isCompact_Icc.continuous_sSup (f := fun (p : C(ℝ,ℝ) × C(ℝ × ℝ,ℝ)) x ↦ p.1 x+p.2 (x,y i))
    ((continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).add
      (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_snd.prodMk continuous_const))))

/-- The compact rewards converge jointly with the independent initial
profile. The initial law can in particular be two-sided Brownian motion
of variance two with any fixed drift. -/
theorem tendsto_probabilityMeasure_landscapeCompactInitialRewards_joint {ι : Type*} [Fintype ι]
    {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop) (a b y : ι → ℝ) (hab : ∀ i, a i < b i)
    (ν : ProbabilityMeasure C(ℝ,ℝ)) {μs : ℕ → ProbabilityMeasure C(ℝ × ℝ,ℝ)}
    {μ : ProbabilityMeasure C(ℝ × ℝ,ℝ)} (hμ : Tendsto μs atTop (𝓝 μ)) :
    Tendsto (fun n ↦ (ν.prod (μs n)).map (fun p ↦ (p.1,landscapeCompactInitialLogRewards (β n) a b y p)))
      atTop (𝓝 ((ν.prod μ).map (fun p ↦ (p.1,landscapeCompactInitialMaxRewards a b y p)))) := by
  let P := C(ℝ,ℝ) × C(ℝ × ℝ,ℝ)
  have hProd : Tendsto (fun n ↦ ν.prod (μs n)) atTop (𝓝 (ν.prod μ)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hμ)
  apply HalfSpaceKPZ.tendsto_probabilityMeasure_map_of_ae_varying_continuous hProd
    (fun n (p : P) ↦ (p.1,landscapeCompactInitialLogRewards (β n) a b y p))
    (fun p ↦ (p.1,landscapeCompactInitialMaxRewards a b y p))
    (fun n ↦ measurable_fst.prodMk (measurable_landscapeCompactInitialLogRewards _ a b y))
    (measurable_fst.prodMk (continuous_landscapeCompactInitialMaxRewards a b y).measurable)
  apply ae_of_all
  intro p
  apply Tendsto.prodMk_nhds
  · exact continuous_fst.continuousAt.tendsto.comp tendsto_snd
  · apply tendsto_pi_nhds.mpr
    intro i
    have h := tendsto_compactLaplaceValue_paths (hβ.comp (tendsto_fst :
        Tendsto (Prod.fst : ℕ × P → ℕ) (atTop ×ˢ 𝓝 p) atTop))
      ((continuous_landscapeInitialRewardSlice (y i)).continuousAt.tendsto.comp tendsto_snd) (hab i)
    simpa only [landscapeCompactInitialLogRewards,landscapeCompactInitialMaxRewards,landscapeInitialRewardSlice_apply,
      Function.comp_apply] using h

end HalfSpaceKPZ.Polymer

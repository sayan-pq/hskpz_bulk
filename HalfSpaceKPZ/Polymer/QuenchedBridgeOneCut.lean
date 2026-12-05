module

public import HalfSpaceKPZ.Polymer.QuenchedBrownianBridge
public import HalfSpaceKPZ.Probability.ParameterizedBridgePath
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! # Conditional decomposition of a quenched bridge at one cut -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ

theorem strictMono_append_of_lt {α : Type*} [LinearOrder α] {m n : ℕ}
    (x : Fin m → α) (y : Fin n → α) (hx : StrictMono x) (hy : StrictMono y)
    (hxy : ∀ i j, x i < y j) : StrictMono (Fin.append x y) := by
  intro i j hij
  revert hij
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
  · refine Fin.addCases (fun j h ↦ ?_) (fun j _ ↦ ?_) j
    · simpa only [Fin.append_left] using hx (show i.val < j.val from h)
    · simpa only [Fin.append_left, Fin.append_right] using hxy i j
  · refine Fin.addCases (fun j h ↦ ?_) (fun j h ↦ ?_) j
    · have h' : m + i.val < j.val := h
      omega
    · simpa only [Fin.append_right] using hy (Fin.natAdd_lt_natAdd_iff m |>.mp h)

/-- Restriction of a continuous path to a smaller closed time interval. -/
@[expose] def bridgePathRestrict {a b s t : ℝ} (h : Icc s t ⊆ Icc a b)
    (f : C(Icc a b, ℝ)) : C(Icc s t, ℝ) :=
  f.comp ⟨inclusion h,continuous_inclusion h⟩

/-- Read the values of a continuous path on a specified set of interior dates. -/
@[expose] def bridgeSampleValues {s t : ℝ} (S : Set (Ioo s t)) (f : C(Icc s t, ℝ)) (i : S) : ℝ :=
  f (bridgeInteriorTime i.val)

private theorem measurable_bridgeSampleValues {s t : ℝ} (S : Set (Ioo s t)) :
    Measurable (bridgeSampleValues S) := Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _

theorem measurableEmbedding_bridgeSampleValues {s t : ℝ} (hst : s < t)
    {S : Set (Ioo s t)} (hS : S.Countable) (hSd : Dense S) :
    MeasurableEmbedding (bridgeSampleValues S) := by
  let _ : Countable S := hS.to_subtype
  have hd : DenseRange (bridgeInteriorTime ∘ (Subtype.val : S → Ioo s t)) :=
    (denseRange_bridgeInteriorTime hst).comp hSd.denseRange_subtypeVal
      (continuous_subtypeVal.subtype_mk _)
  exact (measurable_bridgeSampleValues S).measurableEmbedding fun f g hfg ↦
    DFunLike.ext' (hd.equalizer f.continuous g.continuous hfg)

end HalfSpaceKPZ

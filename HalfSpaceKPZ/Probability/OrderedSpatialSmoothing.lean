module

public import HalfSpaceKPZ.Probability.OrderedWiener
public import HalfSpaceKPZ.Probability.SHEChaos
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import HalfSpaceKPZ.Probability.NoiseSymmetry
import HalfSpaceKPZ.Probability.L2Versions

/-! # Spatial approximate identities on ordered chaos coefficients -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ

private def shiftOrderedSpace {n : ℕ} (u : Fin n → ℝ) (z : Fin n → ℝ × ℝ) : Fin n → ℝ × ℝ :=
  fun j ↦ ((z j).1 + u j, (z j).2)

private theorem measurePreserving_shiftOrderedSpace {n : ℕ} (u : Fin n → ℝ) :
    MeasurePreserving (shiftOrderedSpace u) volume volume := by
  have h := measurePreserving_pi (fun _ : Fin n ↦ (volume : Measure (ℝ × ℝ)))
    (fun _ ↦ volume) (fun j ↦ measurePreserving_spaceTimeTranslate (u j) 0)
  convert h using 1
  funext z j
  change ((z j).1 + u j, (z j).2) = ((z j).1 + u j, (z j).2 + 0)
  rw [add_zero]

private theorem mem_orderedSimplex_shiftOrderedSpace {n : ℕ} (u : Fin n → ℝ) (z : Fin n → ℝ × ℝ) :
    shiftOrderedSpace u z ∈ orderedSimplex n ↔ z ∈ orderedSimplex n := by
  rfl

/-- Shift each spatial insertion independently without changing its time or
its support on the open time simplex. -/
def shiftOrderedWienerTest {n : ℕ} (u : Fin n → ℝ) (F : OrderedWienerTests n) : OrderedWienerTests n := by
  let h := measurePreserving_shiftOrderedSpace u
  refine ⟨Lp.compMeasurePreserving _ h F.val, (mem_supportedL2_iff volume).mpr ?_⟩
  apply (ae_restrict_iff' (measurableSet_orderedSimplex n).compl).mpr
  have hF := (ae_restrict_iff' (measurableSet_orderedSimplex n).compl).mp
    ((mem_supportedL2_iff volume).mp F.property)
  filter_upwards [Lp.coeFn_compMeasurePreserving F.val h,h.quasiMeasurePreserving.ae hF] with z hz hs hn
  exact hz.trans (hs fun hm ↦ hn ((mem_orderedSimplex_shiftOrderedSpace u z).mp hm))

theorem norm_shiftOrderedWienerTest {n : ℕ} (u : Fin n → ℝ) (F : OrderedWienerTests n) :
    ‖shiftOrderedWienerTest u F‖ = ‖F‖ :=
  Lp.norm_compMeasurePreserving F.val (measurePreserving_shiftOrderedSpace u)

theorem shiftOrderedWienerTest_zero {n : ℕ} (F : OrderedWienerTests n) :
    shiftOrderedWienerTest 0 F = F := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving F.val (measurePreserving_shiftOrderedSpace (0 : Fin n → ℝ))] with z hz
  exact hz.trans (congrArg F.val (by funext j; simp [shiftOrderedSpace]))

/-- Translation is strongly continuous on every ordered coefficient space. -/
theorem continuous_shiftOrderedWienerTest {n : ℕ} (F : OrderedWienerTests n) :
    Continuous (fun u ↦ shiftOrderedWienerTest u F) := by
  let g : C((Fin n → ℝ) × (Fin n → ℝ × ℝ), (Fin n → ℝ × ℝ)) :=
    ⟨fun z ↦ shiftOrderedSpace z.1 z.2,by unfold shiftOrderedSpace; fun_prop⟩
  let G := g.curry
  apply continuous_induced_rng.mpr
  change Continuous (fun u ↦ Lp.compMeasurePreserving (G u) (measurePreserving_shiftOrderedSpace u) F.val)
  exact continuous_const.compMeasurePreservingLp G.continuous measurePreserving_shiftOrderedSpace (by simp)

/-- Spatial smoothing of an ordered test by a probability mixture of
translations. -/
def smoothOrderedWienerTest {n : ℕ} (ν : Measure (Fin n → ℝ)) (F : OrderedWienerTests n) :
    OrderedWienerTests n := ∫ u, shiftOrderedWienerTest u F ∂ν

theorem integrable_shiftOrderedWienerTest {n : ℕ} (ν : Measure (Fin n → ℝ)) [IsFiniteMeasure ν]
    (F : OrderedWienerTests n) : Integrable (fun u ↦ shiftOrderedWienerTest u F) ν := by
  exact (integrable_const ‖F‖).mono' (continuous_shiftOrderedWienerTest F).stronglyMeasurable.aestronglyMeasurable
    (ae_of_all _ fun u ↦ (norm_shiftOrderedWienerTest u F).le)

/-- A jointly measurable representative of a shifted coefficient can be
integrated pointwise to compute its smoothed L² class. -/
theorem coeFn_smoothOrderedWienerTest {n : ℕ} (ν : Measure (Fin n → ℝ)) [IsFiniteMeasure ν]
    (F : OrderedWienerTests n) {f : (Fin n → ℝ × ℝ) → ℝ} (hf : Measurable f)
    (hF : ⇑F.val =ᵐ[volume] f) :
    ⇑(smoothOrderedWienerTest ν F).val =ᵐ[volume] fun z ↦
      ∫ u, f (fun j ↦ ((z j).1 + u j, (z j).2)) ∂ν := by
  let L := (OrderedWienerTests n).subtypeL
  let G (q : (Fin n → ℝ) × (Fin n → ℝ × ℝ)) := f (shiftOrderedSpace q.1 q.2)
  have hG : Measurable G := hf.comp (by unfold shiftOrderedSpace; fun_prop)
  have hI := integrable_shiftOrderedWienerTest ν F
  change ⇑(L (∫ u, shiftOrderedWienerTest u F ∂ν)) =ᵐ[volume] _
  rw [← L.integral_comp_comm hI]
  apply coeFn_integral_L2_eq_integral_pointwise hG ?_ (L.integrable_comp hI)
  intro u
  let h := measurePreserving_shiftOrderedSpace u
  exact ((Lp.coeFn_compMeasurePreserving F.val h).trans (h.quasiMeasurePreserving.ae_eq_comp hF)).symm

/-- Smoothing contracts the L² norm with constant one. -/
theorem norm_smoothOrderedWienerTest_le {n : ℕ} (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν]
    (F : OrderedWienerTests n) : ‖smoothOrderedWienerTest ν F‖ ≤ ‖F‖ := by
  change ‖∫ u, shiftOrderedWienerTest u F ∂ν‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_shiftOrderedWienerTest, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

/-- Probability averages supported on translations tending uniformly to
zero converge in L² to the original ordered test. -/
theorem tendsto_smoothOrderedWienerTest {n : ℕ} {ν : ℕ → Measure (Fin n → ℝ)}
    [∀ k, IsProbabilityMeasure (ν k)] (F : OrderedWienerTests n)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hν : ∀ k, ∀ᵐ u ∂ν k, ‖u‖ ≤ r k) :
    Tendsto (fun k ↦ smoothOrderedWienerTest (ν k) F) atTop (𝓝 F) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hc := (continuous_shiftOrderedWienerTest F).continuousAt (x := 0)
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ,hδ,h⟩ := hc (ε/2) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hr.eventually_lt_const hδ)
  refine ⟨N,fun k hk ↦ ?_⟩
  have hDiff : smoothOrderedWienerTest (ν k) F - F =
      ∫ u, shiftOrderedWienerTest u F - F ∂ν k := by
    rw [integral_sub (integrable_shiftOrderedWienerTest (ν k) F) (integrable_const F)]
    simp only [smoothOrderedWienerTest, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul]
  rw [dist_eq_norm, hDiff]
  refine (norm_integral_le_of_norm_le (integrable_const (ε/2)) ?_).trans_lt ?_
  · filter_upwards [hν k] with u hu
    have hδ' : dist u 0 < δ := by rw [dist_zero_right]; exact hu.trans_lt (hN k hk)
    simpa only [shiftOrderedWienerTest_zero, dist_eq_norm] using (h hδ').le
  · simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    linarith only [hε]

/-- Applying spatial probability smoothing to all the coefficients gives
an L² approximation of the stochastic heat kernel. -/
theorem tendsto_tsum_smooth_sheChaosKernel {p : ℝ → ℝ → ℝ → ℝ} {a b : SpaceTime}
    (h : GaussianKernelBound p (b.2-a.2)) (hab : a.2 < b.2)
    (ν : ∀ n, ℕ → Measure (Fin n → ℝ)) [∀ n k, IsProbabilityMeasure (ν n k)]
    (r : ℕ → ℕ → ℝ) (hr : ∀ n, Tendsto (r n) atTop (𝓝 0))
    (hν : ∀ n k, ∀ᵐ u ∂ν n k, ‖u‖ ≤ r n k) :
    Tendsto (fun k ↦ ∑' n, orderedWienerIntegral n (smoothOrderedWienerTest (ν n k) (kernelChainTest h hab n)))
      atTop (𝓝 (sheChaosKernel h hab)) := by
  rw [sheChaosKernel_eq_tsum]
  refine tendsto_tsum_of_dominated_convergence (summable_norm_sheChaosTerm h hab) (fun n ↦ ?_) ?_
  · exact ((orderedWienerIntegral n).continuous.tendsto _).comp
      (tendsto_smoothOrderedWienerTest (kernelChainTest h hab n) (hr n) (hν n))
  · exact Eventually.of_forall fun k n ↦ by
      simp only [sheChaosTerm, LinearIsometry.norm_map]
      exact norm_smoothOrderedWienerTest_le (ν n k) (kernelChainTest h hab n)

end HalfSpaceKPZ

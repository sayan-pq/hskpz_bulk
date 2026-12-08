import SixVertexJams.TwoSidedBrownianWindowLaw
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Weak convergence on the compact-open path space
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory Brownian
open scoped Topology NNReal ENNReal

noncomputable section

def windowSet (m : ℕ) : Set ℝ := Icc (-(m : ℝ)) m

local instance (m : ℕ) : MeasurableSpace C(windowSet m, ℝ) :=
  (inferInstance : MeasurableSpace C(Icc (-(m : ℝ)) m, ℝ))

local instance (m : ℕ) : BorelSpace C(windowSet m, ℝ) := ⟨rfl⟩

theorem windowSet_subset {i j : ℕ} (h : i ≤ j) : windowSet i ⊆ windowSet j := by
  have hc : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast h
  exact Icc_subset_Icc (neg_le_neg hc) hc

def subWindow {i j : ℕ} (h : i ≤ j) : C(windowSet j, ℝ) → C(windowSet i, ℝ) :=
  fun p => p.comp ⟨Set.inclusion (windowSet_subset h),
    continuous_subtype_val.subtype_mk _⟩

theorem continuous_subWindow {i j : ℕ} (h : i ≤ j) :
    Continuous (subWindow h) :=
  ContinuousMap.continuous_precomp _

theorem windowRestriction_trans {i j : ℕ} (h : i ≤ j) :
    subWindow h ∘ windowRestriction (j : ℝ) = windowRestriction (i : ℝ) := by
  funext p
  ext t
  rfl

private theorem compact_subset_windowSet {K : Set ℝ} (hK : IsCompact K) :
    ∃ m : ℕ, K ⊆ windowSet m := by
  obtain ⟨B, hB⟩ := (hK.image continuous_abs).bddAbove
  obtain ⟨m, hm⟩ := exists_nat_ge B
  exact ⟨m, fun x hx => abs_le.mp ((hB (mem_image_of_mem _ hx)).trans hm)⟩

theorem nhds_eq_iInf_windowRestriction (p : ContinuousPath) :
    𝓝 p = ⨅ m : ℕ, comap (windowRestriction (m : ℝ)) (𝓝 (windowRestriction (m : ℝ) p)) := by
  refine le_antisymm (le_iInf fun m => ?_) ?_
  · exact ((ContinuousMap.continuous_restrict (windowSet m)).continuousAt (x := p)).le_comap
  let L := ⨅ m : ℕ, comap (windowRestriction (m : ℝ)) (𝓝 (windowRestriction (m : ℝ) p))
  change Tendsto id L (𝓝 p)
  apply ContinuousMap.tendsto_nhds_compactOpen.mpr
  intro K hK U hU hP
  obtain ⟨m, hm⟩ := compact_subset_windowSet hK
  let K' : Set (windowSet m) := Subtype.val ⁻¹' K
  have hK' : IsCompact K' := isClosed_Icc.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have hP' : MapsTo (windowRestriction (m : ℝ) p) K' U := fun x hx => hP hx
  let V : Set C(windowSet m, ℝ) := {q | MapsTo q K' U}
  have hV : V ∈ 𝓝 (windowRestriction (m : ℝ) p) :=
    (ContinuousMap.isOpen_setOf_mapsTo hK' hU).mem_nhds hP'
  have hE : ∀ᶠ q in L, windowRestriction (m : ℝ) q ∈ V :=
    mem_iInf_of_mem m (preimage_mem_comap hV)
  filter_upwards [hE] with q hq
  intro t ht
  exact hq (show (⟨t, hm ht⟩ : windowSet m) ∈ K' from ht)

private theorem exists_window_open_subset {O : Set ContinuousPath} (hO : IsOpen O) {p : ContinuousPath}
    (hp : p ∈ O) :
    ∃ (m : ℕ) (V : Set C(windowSet m, ℝ)), IsOpen V ∧
      windowRestriction (m : ℝ) p ∈ V ∧ windowRestriction (m : ℝ) ⁻¹' V ⊆ O := by
  let L (m : ℕ) := comap (windowRestriction (m : ℝ)) (𝓝 (windowRestriction (m : ℝ) p))
  have hL : Antitone L := by
    intro i j hij
    apply tendsto_iff_comap.mp
    rw [← windowRestriction_trans hij]
    have h := (continuous_subWindow hij).continuousAt
      (x := windowRestriction (j : ℝ) p)
    exact h.tendsto.comp tendsto_comap
  have h : O ∈ ⨅ m : ℕ, L m := (nhds_eq_iInf_windowRestriction p) ▸ hO.mem_nhds hp
  obtain ⟨m, hm⟩ := (mem_iInf_of_directed hL.directed_ge O).mp h
  obtain ⟨V, hV, hsub⟩ := mem_comap.mp hm
  obtain ⟨V', hV', hOpen, hp'⟩ := mem_nhds_iff.mp hV
  exact ⟨m, V', hOpen, hp', (preimage_mono hV').trans hsub⟩

/-- Weak limits on all bounded windows determine weak convergence in
the compact-open topology on continuous paths over the real line. -/
theorem tendsto_continuousPathLaw_of_windows {μ : ProbabilityMeasure ContinuousPath}
    {μs : ℕ → ProbabilityMeasure ContinuousPath}
    (h : ∀ m : ℕ,
      Tendsto (fun j => (μs j).map
        (ContinuousMap.continuous_restrict (Icc (-(m : ℝ)) m)).measurable.aemeasurable)
        atTop (𝓝 (μ.map
          (ContinuousMap.continuous_restrict (Icc (-(m : ℝ)) m)).measurable.aemeasurable))) :
    Tendsto μs atTop (𝓝 μ) := by
  apply tendsto_of_forall_isOpen_le_liminf_nat
  intro O hO
  let V (m : ℕ) := ⋃ U : {U : Set C(windowSet m, ℝ) // IsOpen U ∧
      windowRestriction (m : ℝ) ⁻¹' U ⊆ O}, U.val
  let G (m : ℕ) := windowRestriction (m : ℝ) ⁻¹' V m
  have hV (m : ℕ) : IsOpen (V m) := isOpen_iUnion fun U => U.property.1
  have hSub (m : ℕ) : G m ⊆ O := by
    intro x hx
    obtain ⟨U, hU⟩ := mem_iUnion.mp hx
    exact U.property.2 hU
  have hG : Monotone G := by
    intro i j hij q hq
    obtain ⟨U, hU⟩ := mem_iUnion.mp hq
    let U' : Set C(windowSet j, ℝ) := subWindow hij ⁻¹' U.val
    have hO' : IsOpen U' := U.property.1.preimage (continuous_subWindow hij)
    have hsub : windowRestriction (j : ℝ) ⁻¹' U' ⊆ O := by
      change windowRestriction (j : ℝ) ⁻¹' (subWindow hij ⁻¹' U.val) ⊆ O
      rw [← preimage_comp, windowRestriction_trans hij]
      exact U.property.2
    apply mem_iUnion.mpr
    refine ⟨⟨U', hO', hsub⟩, ?_⟩
    exact hU
  have hUnion : (⋃ m, G m) = O := by
    apply Subset.antisymm (iUnion_subset hSub)
    intro q hq
    obtain ⟨m, U, hU, hm, hsub⟩ := exists_window_open_subset hO hq
    exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨⟨U, hU, hsub⟩, hm⟩⟩
  have hM (m : ℕ) : μ.toMeasure (G m) ≤
      atTop.liminf (fun j => (μs j).toMeasure (G m)) := by
    have hM := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (h m) (hV m)
    have hm : Measurable (windowRestriction (m : ℝ)) :=
      (ContinuousMap.continuous_restrict (Icc (-(m : ℝ)) m)).measurable
    have hVs : MeasurableSet (V m : Set C(Icc (-(m : ℝ)) m, ℝ)) :=
      (show IsOpen (V m : Set C(Icc (-(m : ℝ)) m, ℝ)) from hV m).measurableSet
    change (μ.toMeasure.map (windowRestriction (m : ℝ))) (V m) ≤
      atTop.liminf (fun j => ((μs j).toMeasure.map (windowRestriction (m : ℝ))) (V m)) at hM
    simp only [Measure.map_apply hm hVs] at hM
    exact hM
  have hM' (m : ℕ) : μ.toMeasure (G m) ≤ atTop.liminf (fun j => (μs j).toMeasure O) :=
    (hM m).trans (liminf_le_liminf (Eventually.of_forall fun j => measure_mono (hSub m)))
  have hMeasure : μ.toMeasure O ≤ atTop.liminf (fun j => (μs j).toMeasure O) := by
    conv_lhs => rw [← hUnion, hG.measure_iUnion]
    exact iSup_le hM'
  have hL : ENNReal.ofNNReal (atTop.liminf (fun j => μs j O)) =
      atTop.liminf (ENNReal.ofNNReal ∘ fun j => μs j O) := by
    refine Monotone.map_liminf_of_continuousAt ENNReal.coe_mono (μs · O) ?_ ?_ ?_
    · exact ENNReal.continuous_coe.continuousAt
    · exact IsBoundedUnder.isCoboundedUnder_ge ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  apply ENNReal.coe_le_coe.mp
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hL]
  change μ.toMeasure O ≤ atTop.liminf (fun j => ((μs j O : ℝ≥0) : ℝ≥0∞))
  simp only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact hMeasure

end

end SixVertexJams.Probe

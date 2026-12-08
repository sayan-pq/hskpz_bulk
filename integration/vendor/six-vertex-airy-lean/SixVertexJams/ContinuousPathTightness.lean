import SixVertexJams.ContinuousWindowConvergence
import SixVertexJams.EnsembleTightness

/-!
# Tightness on all compact time windows

Restrictions identify the compact-open path space with the closed set of
consistent families of compact paths.
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory Topology Brownian
open scoped Topology ENNReal

noncomputable section

private abbrev WindowFamily := (m : ℕ) → C(windowSet m, ℝ)

local instance (m : ℕ) : MeasurableSpace C(windowSet m, ℝ) :=
  (inferInstance : MeasurableSpace C(Icc (-(m : ℝ)) m, ℝ))

local instance (m : ℕ) : BorelSpace C(windowSet m, ℝ) := ⟨rfl⟩

local instance (m : ℕ) : CompactSpace (windowSet m) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

local instance (m : ℕ) : SecondCountableTopology C(windowSet m, ℝ) := by
  change SecondCountableTopology C(Icc (-(m : ℝ)) m, ℝ)
  infer_instance

private def windowFamily (p : ContinuousPath) : WindowFamily := fun m => windowRestriction m p

private def consistentWindows (w : WindowFamily) : Prop :=
  ∀ (i j : ℕ) (h : i ≤ j), subWindow h (w j) = w i

private theorem isClosed_consistentWindows : IsClosed {w | consistentWindows w} := by
  have he : {w | consistentWindows w} =
      ⋂ i : ℕ, ⋂ j : ℕ, ⋂ (h : i ≤ j), {w : WindowFamily | subWindow h (w j) = w i} := by
    ext w
    simp [consistentWindows]
  rw [he]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun h =>
    isClosed_eq ((continuous_subWindow h).comp (continuous_apply j)) (continuous_apply i)

private theorem range_windowFamily : range windowFamily = {w : WindowFamily | consistentWindows w} := by
  ext w
  constructor
  · rintro ⟨f, rfl⟩
    intro i j h
    exact congrFun (windowRestriction_trans h) f
  · intro hw
    let q (t : ℝ) := ⌊|t|⌋₊ + 1
    have hq (t : ℝ) : t ∈ windowSet (q t) := by
      apply abs_le.mp
      have h := (Nat.lt_floor_add_one |t|).le
      simpa only [q, Nat.cast_add, Nat.cast_one] using h
    let f (t : ℝ) := w (q t) ⟨t, hq t⟩
    have hValue (m : ℕ) (t : windowSet m) : f t = w m t := by
      let j := max m (q t)
      let x : windowSet j := ⟨t, windowSet_subset (le_max_left _ _) t.prop⟩
      have hl := DFunLike.congr_fun (hw (q t) j (le_max_right _ _)) (⟨t, hq t⟩ : windowSet (q t))
      have hr := DFunLike.congr_fun (hw m j (le_max_left _ _)) t
      change w j x = f t at hl
      change w j x = w m t at hr
      exact hl.symm.trans hr
    have hF : Continuous f := by
      apply continuous_iff_continuousAt.mpr
      intro t
      obtain ⟨m, hmt⟩ := exists_nat_gt |t|
      let clip (s : ℝ) : windowSet m :=
        ⟨max (-(m : ℝ)) (min m s),
          le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) m]) (min_le_left _ _)⟩
      have hClip : Continuous clip :=
        (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
      have hEq : ∀ᶠ s in 𝓝 t, w m (clip s) = f s := by
        have hs : ∀ᶠ s in 𝓝 t, |s| < (m : ℝ) :=
          (isOpen_lt continuous_abs continuous_const).mem_nhds hmt
        filter_upwards [hs] with s hs
        have hsi : s ∈ windowSet m := abs_le.mp hs.le
        have hS : clip s = (⟨s, hsi⟩ : windowSet m) := by
          apply Subtype.ext
          change max (-(m : ℝ)) (min m s) = s
          rw [min_eq_right hsi.2, max_eq_right hsi.1]
        rw [hS]
        exact (hValue m ⟨s, hsi⟩).symm
      exact ((w m).continuous.comp hClip).continuousAt.congr hEq
    refine ⟨⟨f, hF⟩, ?_⟩
    funext m
    exact ContinuousMap.ext (hValue m)

private theorem isClosedEmbedding_windowFamily : IsClosedEmbedding windowFamily := by
  have hI : IsInducing windowFamily := by
    apply isInducing_iff_nhds.mpr
    intro p
    rw [nhds_eq_iInf_windowRestriction p, nhds_pi, Filter.pi, Filter.comap_iInf]
    congr 1
    funext m
    rw [Filter.comap_comap]
    rfl
  refine ⟨isEmbedding_iff_isInducing.mpr hI, ?_⟩
  rw [range_windowFamily]
  exact isClosed_consistentWindows

theorem isTightMeasureSet_continuousPath_of_windows {μs : ℕ → ProbabilityMeasure ContinuousPath}
    (h : ∀ m : ℕ, IsTightMeasureSet (range fun n =>
      (μs n : Measure ContinuousPath).map (windowRestriction (m : ℝ)))) :
    IsTightMeasureSet (range fun n => (μs n : Measure ContinuousPath)) := by
  have hE := isClosedEmbedding_windowFamily
  have hM : Measurable windowFamily := hE.continuous.measurable
  let νs (n : ℕ) := (μs n).map hM.aemeasurable
  have hν : IsTightMeasureSet (range fun n => (νs n : Measure WindowFamily)) := by
    apply isTightMeasureSet_pi_of_marginals
    intro m
    have he (n : ℕ) : (νs n : Measure WindowFamily).map (fun w => w m) =
        (μs n : Measure ContinuousPath).map (windowRestriction (m : ℝ)) := by
      change (((μs n : Measure ContinuousPath).map windowFamily).map (fun w => w m)) = _
      rw [Measure.map_map (measurable_pi_apply m) hM]
      rfl
    simpa only [he] using h m
  refine IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  obtain ⟨K, hK, hMν⟩ := IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hν ε hε
  refine ⟨windowFamily ⁻¹' K, hE.isCompact_preimage hK, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hSet : MeasurableSet Kᶜ := hK.isClosed.measurableSet.compl
  rw [← preimage_compl, ← Measure.map_apply hM hSet]
  exact hMν _ (mem_range_self n)

end

end SixVertexJams.Probe

import SixVertexJams.ArcticCornerEnsemble
import SixVertexJams.WeakVaryingMaps

/-!
# The finite path conventions in (1.13)

For an occupied rank the positional path is extended by constants below its
entry row and above the top row. Ranks above the number of paths are padded
by the zero path. The auxiliary paths used in the estimates agree with this
version eventually on each fixed finite set of ranks and compact time window.
-/

namespace SixVertexJams.LineEnsemble

open MeasureTheory Set Filter Probe Spectral WindowLowerTail
open scoped Topology

noncomputable section

/-- Keep the first N ranks in zero-based indexing and pad by zero. -/
def paperRankMask (N : ℕ) (L : Ensemble) : Ensemble :=
  fun j => if j < N then L j else 0

theorem continuous_paperRankMask (N : ℕ) : Continuous (paperRankMask N) := by
  apply continuous_pi
  intro j
  by_cases h : j < N
  · simpa only [paperRankMask, if_pos h] using (continuous_apply j : Continuous (fun L : Ensemble => L j))
  · simpa only [paperRankMask, if_neg h] using (continuous_const : Continuous (fun _ : Ensemble => (0 : ContinuousPath)))

/-- The row variable is clipped to the rows on which the path exists. -/
def paperArcticRow (P : Parameters) (n : ℕ) (u : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  min (n + 1 : ℝ) (max (j + 1 : ℝ) (arcticRowTime P n u t))

private def paperArcticClock (P : Parameters) (n : ℕ) (u : ℝ) (j : ℕ) : ContinuousPath :=
  ⟨fun t => (paperArcticRow P n u j t - probeRowCenter P n u) / probeTimeScale P n u, by
    unfold paperArcticRow arcticRowTime
    fun_prop⟩

private def paperArcticClockCorrection (P : Parameters) (n : ℕ) (u : ℝ) (j : ℕ) : ContinuousPath :=
  ⟨fun t => stepMean P.weights u * probeTimeScale P n u * (paperArcticClock P n u j t - t) /
      probeVerticalScale P n u,
    (continuous_const.mul ((paperArcticClock P n u j).continuous.sub continuous_id)).div_const _⟩

/-- Replace the auxiliary interpolation by the paper's extension, then
pad absent ranks by zero. -/
def paperArcticEnsembleMap (P : Parameters) (n : ℕ) (u : ℝ) (L : Ensemble) : Ensemble :=
  paperRankMask (n+1) (fun j => (L j).comp (paperArcticClock P n u j) + paperArcticClockCorrection P n u j)

theorem continuous_paperArcticEnsembleMap (P : Parameters) (n : ℕ) (u : ℝ) :
    Continuous (paperArcticEnsembleMap P n u) := by
  apply (continuous_paperRankMask (n+1)).comp
  exact continuous_pi fun j =>
    ((ContinuousMap.continuous_precomp (paperArcticClock P n u j)).comp (continuous_apply j)).add continuous_const

theorem measurable_paperArcticEnsembleMap (P : Parameters) (n : ℕ) (u : ℝ) :
    Measurable (paperArcticEnsembleMap P n u) :=
  (continuous_paperArcticEnsembleMap P n u).measurable

def paperArcticEnsemble (P : Parameters) {n : ℕ} (σ : Configuration (n+1)) (u : ℝ) : Ensemble :=
  paperArcticEnsembleMap P n u (arcticEnsemble P σ u)

@[simp] theorem paperArcticEnsemble_of_rank_ge (P : Parameters) {n j : ℕ}
    (σ : Configuration (n+1)) (u : ℝ) (hj : n+1 ≤ j) :
    paperArcticEnsemble P σ u j = 0 := by
  simp [paperArcticEnsemble, paperArcticEnsembleMap, paperRankMask, not_lt_of_ge hj]

/-- Formula (1.13) for a valid rank with the positional path extended
constantly before entrance and after exit. -/
theorem paperArcticEnsemble_apply_of_rank_lt (P : Parameters) {n j : ℕ}
    (σ : Configuration (n+1)) {u : ℝ} (hu : 0 < u) (hj : j < n+1) (t : ℝ) :
    paperArcticEnsemble P σ u j t =
      (rankInterpolation σ j (paperArcticRow P n u j t) - (n+1 : ℝ)*curveAbscissaAtTilt P u -
        stepMean P.weights u*probeTimeScale P n u*t) / probeVerticalScale P n u := by
  have hH : probeTimeScale P n u ≠ 0 := (probeTimeScale_pos P n hu).ne'
  have hClock : probeRowCenter P n u + probeTimeScale P n u*paperArcticClock P n u j t =
      paperArcticRow P n u j t := by
    simp only [paperArcticClock, ContinuousMap.coe_mk]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hH]
    ring
  unfold paperArcticEnsemble paperArcticEnsembleMap paperRankMask
  rw [if_pos hj]
  simp only [ContinuousMap.add_apply, ContinuousMap.comp_apply, arcticEnsemble, ContinuousMap.coe_mk,
    paperArcticClockCorrection]
  rw [hClock]
  ring

/-- On rows where a rank exists the finite auxiliary interpolation is
exactly the paper's positional interpolation. -/
theorem paperArcticEnsembleMap_apply_eq_of_in_rows (P : Parameters) (n : ℕ) {u : ℝ}
    (hu : 0 < u) (L : Ensemble) {j : ℕ} (hj : j < n+1) {t : ℝ}
    (hLo : (j+1 : ℝ) ≤ arcticRowTime P n u t)
    (hHi : arcticRowTime P n u t ≤ n+1) :
    paperArcticEnsembleMap P n u L j t = L j t := by
  have hH : probeTimeScale P n u ≠ 0 := (probeTimeScale_pos P n hu).ne'
  have hClock : paperArcticClock P n u j t = t := by
    simp only [paperArcticClock, ContinuousMap.coe_mk, paperArcticRow]
    rw [max_eq_right hLo, min_eq_right hHi, arcticRowTime, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hH]
  simp [paperArcticEnsembleMap, paperRankMask, hj, paperArcticClockCorrection, hClock]

theorem eventually_paperArcticEnsembleMap_apply_eq (P : Parameters) {a b T : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hT : 0 ≤ T) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc a b, ∀ t : ℝ, |t| ≤ T → ∀ L : Ensemble,
      paperArcticEnsembleMap P n u L j t = L j t := by
  filter_upwards [eventually_arcticRowTime_in_rank_range P ha hab hT j] with n hn
  intro u hu t ht L
  obtain ⟨h₀,h₁,h₂⟩ := hn u hu t ht
  have hj₁ : ((j+1 : ℕ) : ℝ) ≤ arcticRowTime P n u t :=
    (show ((j+1 : ℕ) : ℝ) ≤ ⌊arcticRowTime P n u t⌋₊ from by exact_mod_cast h₁.le).trans (Nat.floor_le h₀)
  have hj : j < n+1 := by
    have h : (j : ℝ) < n+1 := by push_cast at hj₁; linarith
    exact_mod_cast h
  apply paperArcticEnsembleMap_apply_eq_of_in_rows P n (ha.trans_le hu.1) L hj _ h₂.le
  simpa only [Nat.cast_add, Nat.cast_one] using hj₁

def paperArcticEnsembleLaw (P : Parameters) (n : ℕ) (u : ℝ) : ProbabilityMeasure Ensemble :=
  (arcticEnsembleLaw P n u).map (measurable_paperArcticEnsembleMap P n u).aemeasurable

theorem paperArcticEnsembleLaw_eq_map_configuration (P : Parameters) (n : ℕ) (u : ℝ) :
    (paperArcticEnsembleLaw P n u : Measure Ensemble) =
      (Configuration.probabilityMeasure P.weights (n+1)).map (fun σ => paperArcticEnsemble P σ u) := by
  change ((Configuration.probabilityMeasure P.weights (n+1)).map (fun σ => arcticEnsemble P σ u)).map
      (paperArcticEnsembleMap P n u) = _
  rw [Measure.map_map (measurable_paperArcticEnsembleMap P n u) (measurable_of_countable _)]
  rfl

/-- Weak convergence in the auxiliary convention implies weak convergence
for the exact paper convention. -/
theorem tendsto_paperArcticEnsembleLaw_of_arcticEnsembleLaw (P : Parameters)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {u : ℕ → ℝ} {I : Set ℝ}
    (hI : IsCompact I) (hPos : I ⊆ Ioi 0) (hU : ∀ n, u n ∈ I)
    {μ : ProbabilityMeasure Ensemble}
    (hμ : Tendsto (fun n => arcticEnsembleLaw P (N n) (u n)) atTop (𝓝 μ)) :
    Tendsto (fun n => paperArcticEnsembleLaw P (N n) (u n)) atTop (𝓝 μ) := by
  letI : MetricSpace Ensemble := TopologicalSpace.metrizableSpaceMetric Ensemble
  obtain ⟨a,ha,hMin⟩ := hI.exists_isMinOn ⟨u 0,hU 0⟩ continuousOn_id
  obtain ⟨b,hb,hMax⟩ := hI.exists_isMaxOn ⟨u 0,hU 0⟩ continuousOn_id
  have hBox (n : ℕ) : u n ∈ Icc a b := ⟨hMin (hU n),hMax (hU n)⟩
  have hSupp : ∀ n, ∀ᵐ x ∂(arcticEnsembleLaw P (N n) (u n) : Measure Ensemble),
      x ∈ (Set.univ : Set Ensemble) := fun _ => ae_of_all _ fun _ => mem_univ _
  have hApprox : ∀ᵐ L ∂(μ : Measure Ensemble), ∀ M : ℕ → ℕ, Tendsto M atTop atTop →
      ∀ Z : ℕ → Ensemble, (∀ n, Z n ∈ Set.univ) → Tendsto Z atTop (𝓝 L) →
        Tendsto (fun n => paperArcticEnsembleMap P (N (M n)) (u (M n)) (Z n)) atTop (𝓝 (id L)) := by
    apply ae_of_all
    intro L M hM Z _ hZ
    apply tendsto_pi_nhds.mpr
    intro j
    apply ContinuousMap.tendsto_nhds_compactOpen.mpr
    intro K hK V hV hL
    obtain ⟨T,hT⟩ := (hK.image continuous_abs).bddAbove
    let R := max 0 T
    have hEq := (hN.comp hM).eventually (eventually_paperArcticEnsembleMap_apply_eq P
      (hPos ha) (hMax ha) (le_max_left _ _) (T := R) j)
    have hZ' := ContinuousMap.tendsto_nhds_compactOpen.mp (tendsto_pi_nhds.mp hZ j) K hK V hV hL
    filter_upwards [hEq,hZ'] with n hn hz
    intro t ht
    have ht' : |t| ≤ R := (hT (mem_image_of_mem _ ht)).trans (le_max_right _ _)
    have he := hn (u (M n)) (hBox (M n)) t ht' (Z n)
    rw [Function.comp_apply] at he
    rw [he]
    exact hz ht
  have h := tendsto_map_of_supported_sequences hμ (S := fun _ => Set.univ) hSupp
    (fun n => measurable_paperArcticEnsembleMap P (N n) (u n)) measurable_id hApprox
  have hId : μ.map (measurable_id (α := Ensemble)).aemeasurable = μ := by
    apply Subtype.ext
    change (μ : Measure Ensemble).map id = _
    exact Measure.map_id
  rwa [hId] at h

end

end SixVertexJams.LineEnsemble

namespace SixVertexJams.ArcticCorner

open MeasureTheory Set Filter Spectral LineEnsemble WindowLowerTail
open scoped Topology

noncomputable section

/-- The finite law of (1.13) in the selected corner, including reflection
of the configuration and both positional extension conventions. -/
def paperEnsembleLaw (corner : ArcticCorner) (P : Parameters) (n : ℕ) (u : ℝ) :
    ProbabilityMeasure Ensemble :=
  (corner.ensembleLaw P n u).map
    (measurable_paperArcticEnsembleMap (corner.parameters P) n u).aemeasurable

theorem paperEnsembleLaw_eq_oriented (corner : ArcticCorner) (P : Parameters) (n : ℕ) (u : ℝ) :
    corner.paperEnsembleLaw P n u = paperArcticEnsembleLaw (corner.parameters P) n u := by
  apply Subtype.ext
  exact congrArg (fun μ : ProbabilityMeasure Ensemble => (μ : Measure Ensemble).map
    (paperArcticEnsembleMap (corner.parameters P) n u)) (ensembleLaw_eq_oriented corner P n u)

theorem paperEnsembleLaw_eq_map_configuration (corner : ArcticCorner) (P : Parameters) (n : ℕ) (u : ℝ) :
    (corner.paperEnsembleLaw P n u : Measure Ensemble) =
      (Configuration.probabilityMeasure P.weights (n+1)).map
        (fun σ => paperArcticEnsemble (corner.parameters P) (corner.reflection (n+1) σ) u) := by
  change ((Configuration.probabilityMeasure P.weights (n+1)).map
      (fun σ => arcticEnsemble (corner.parameters P) (corner.reflection (n+1) σ) u)).map
        (paperArcticEnsembleMap (corner.parameters P) n u) = _
  rw [Measure.map_map (measurable_paperArcticEnsembleMap (corner.parameters P) n u)
    (measurable_of_countable _)]
  rfl

theorem tendsto_paperEnsembleLaw_of_ensembleLaw (corner : ArcticCorner) (P : Parameters)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {u : ℕ → ℝ} {I : Set ℝ}
    (hI : IsCompact I) (hPos : I ⊆ Ioi 0) (hU : ∀ n, u n ∈ I)
    {μ : ProbabilityMeasure Ensemble}
    (hμ : Tendsto (fun n => corner.ensembleLaw P (N n) (u n)) atTop (𝓝 μ)) :
    Tendsto (fun n => corner.paperEnsembleLaw P (N n) (u n)) atTop (𝓝 μ) := by
  simp_rw [ensembleLaw_eq_oriented] at hμ
  simp_rw [paperEnsembleLaw_eq_oriented]
  exact tendsto_paperArcticEnsembleLaw_of_arcticEnsembleLaw (corner.parameters P) hN hI hPos hU hμ

end

end SixVertexJams.ArcticCorner

module

public import HalfSpaceKPZ.Polymer.BrownianBridgeCoalescingMidpointDensity
public import HalfSpaceKPZ.Polymer.BrownianBridgeChamberPositivity
public import HalfSpaceKPZ.Polymer.BrownianDysonEquallySpacedEntranceLimit

/-! # Coalescing Brownian bridge midpoint laws -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

variable {n : ℕ}

/-- Configuration at time two of the ordered duration-four Brownian bridge. -/
@[expose] def brownianOrderedBridgeMidpointLaw (x y : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  (ProbabilityTheory.cond (Measure.pi fun _ : Fin n ↦ brownianPathLaw)
    (brownianBridgeChamberSurvival 4 x y)).map (fun p i ↦ brownianBridgePath 4 (x i) (y i) (p i) 2)

private theorem measurableSet_strictMono_configuration : MeasurableSet {z : Fin n → ℝ | StrictMono z} := by
  rw [show {z : Fin n → ℝ | StrictMono z} = ⋂ (i : Fin n) (j : Fin n) (_ : i < j), {z | z i < z j} by
    ext z
    simp [StrictMono]]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)

/-- Midpoint density in the original configuration coordinates. -/
@[expose] def brownianOrderedBridgeMidpointDensity (x y z : Fin n → ℝ) : ℝ≥0∞ :=
  if StrictMono z then ENNReal.ofReal (brownianDeterminantTransition 2 x z *
    brownianDeterminantTransition 2 z y / brownianDeterminantTransition 4 x y) else 0

theorem measurable_brownianOrderedBridgeMidpointDensity (x y : Fin n → ℝ) :
    Measurable (brownianOrderedBridgeMidpointDensity x y) := by
  apply Measurable.ite measurableSet_strictMono_configuration _ measurable_const
  simp only [brownianDeterminantTransition,heatKernel_apply]
  fun_prop

private theorem brownianBridgeDeterminantGridProduct_midpoint (x y : Fin n → ℝ)
    (z : Fin n → Fin 1 → ℝ) :
    brownianBridgeDeterminantGridProduct 4 (fun _ : Fin 1 ↦ 2) x y z =
      brownianDeterminantTransition 2 x (fun i ↦ z i 0) *
      brownianDeterminantTransition 2 (fun i ↦ z i 0) y := by
  unfold brownianBridgeDeterminantGridProduct
  rw [Fin.prod_univ_two]
  change brownianDeterminantTransition (2-0) x (fun i ↦ z i 0) *
    brownianDeterminantTransition (4-2) (fun i ↦ z i 0) y = _
  rw [tsub_eq_of_eq_add (by norm_num : (4 : ℝ≥0) = 2 + 2),tsub_zero]

theorem brownianOrderedBridgeMidpointLaw_eq_withDensity (x y : Fin n → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) :
    brownianOrderedBridgeMidpointLaw x y = volume.withDensity (brownianOrderedBridgeMidpointDensity x y) := by
  let E : (Fin n → Fin 1 → ℝ) → Fin n → ℝ := fun z i ↦ z i 0
  let Z : (Fin n → C(ℝ≥0,ℝ)) → Fin n → Fin 1 → ℝ := fun p i _ ↦
    brownianBridgePath 4 (x i) (y i) (p i) 2
  have hp : MeasurePreserving E volume volume :=
    volume_preserving_pi fun _ ↦ volume_preserving_funUnique (Fin 1) ℝ
  have mZ : Measurable Z := Measurable.of_eval fun i ↦ Measurable.of_eval fun _ ↦
    (ContinuousMap.measurable_eval _).comp ((measurable_brownianBridgePath _ _ _).comp (measurable_pi_apply i))
  have hGrid := map_brownianBridgeFamily_interiorGrid_cond_survival_eq_determinant
    (n := n) (T := 4) (by norm_num) (fun _ : Fin 1 ↦ 2)
    (fun i j hij ↦ (hij.ne (Subsingleton.elim i j)).elim) (by intro i; norm_num [Ioo]) x y hx hy
    (brownianBridgeChamberSurvivalProbability_pos (by norm_num) x y hx hy)
  have hDen : (orderedPinGrid n 1).indicator (fun z ↦ ENNReal.ofReal
      (brownianBridgeDeterminantGridProduct 4 (fun _ : Fin 1 ↦ 2) x y z /
        brownianDeterminantTransition 4 x y)) = brownianOrderedBridgeMidpointDensity x y ∘ E := by
    funext z
    have hEq : z ∈ orderedPinGrid n 1 ↔ StrictMono (E z) := by
      change (∀ j : Fin 1, StrictMono (fun i ↦ z i j)) ↔ StrictMono (E z)
      exact ⟨fun h ↦ h 0,fun h j ↦ (Subsingleton.elim (0 : Fin 1) j) ▸ h⟩
    by_cases hz : z ∈ orderedPinGrid n 1
    · simp only [indicator_of_mem hz,Function.comp_apply,brownianOrderedBridgeMidpointDensity,ite_eq_left (hEq.mp hz),
        brownianBridgeDeterminantGridProduct_midpoint,E]
    · simp only [indicator_of_notMem hz,Function.comp_apply,brownianOrderedBridgeMidpointDensity,
        ite_eq_right (fun h ↦ hz (hEq.mpr h))]
  unfold brownianOrderedBridgeMidpointLaw
  rw [show (fun p : Fin n → C(ℝ≥0,ℝ) ↦ fun i ↦ brownianBridgePath 4 (x i) (y i) (p i) 2) = E ∘ Z from rfl,
    ← Measure.map_map hp.measurable mZ,hGrid,hDen]
  ext A mA
  let d := brownianOrderedBridgeMidpointDensity x y
  rw [Measure.map_apply hp.measurable mA,withDensity_apply _ (hp.measurable mA),withDensity_apply _ mA,
    ← lintegral_indicator (hp.measurable mA), ← lintegral_indicator mA, ← hp.map_eq,
    lintegral_map ((measurable_brownianOrderedBridgeMidpointDensity x y).indicator mA) hp.measurable]
  exact lintegral_congr fun z ↦ by
    by_cases hz : E z ∈ A <;> simp [hz,Function.comp_apply]

/-- Coalescing ordered bridge pins give a lower bound on every measurable
midpoint event by the variance-one Dyson entrance law. -/
theorem brownianDysonOrderedEntranceLaw_le_liminf_brownianOrderedBridgeMidpointLaw
    (A : Set (Fin n → ℝ)) (mA : MeasurableSet A) :
    (brownianDysonOrderedEntranceLaw (n := n) (by norm_num : (0:ℝ≥0) < 1) : Measure (Fin n → ℝ)) A ≤
      liminf (fun ε : ℝ ↦ brownianOrderedBridgeMidpointLaw (brownianDysonEquallySpacedStart ε)
        (brownianDysonEquallySpacedStart ε) A) (𝓝[>] 0) := by
  let x (ε : ℝ) := brownianDysonEquallySpacedStart (n := n) ε
  let d (ε : ℝ) := brownianOrderedBridgeMidpointDensity (x ε) (x ε)
  let d₀ := brownianDysonOrderedEntranceDensity (n := n) 1
  have h (z : Fin n → ℝ) : Tendsto (fun ε ↦ d ε z) (𝓝[>] 0) (𝓝 (d₀ z)) := by
    by_cases hz : StrictMono z
    · simpa only [d,d₀,brownianOrderedBridgeMidpointDensity,brownianDysonOrderedEntranceDensity,
        ite_eq_left hz,Function.comp_def,x] using
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_brownianDeterminantBridge_midpoint_coalescing z hz))
    · simpa only [d,d₀,brownianOrderedBridgeMidpointDensity,brownianDysonOrderedEntranceDensity,
        ite_eq_right hz] using (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0:ℝ≥0∞)) (𝓝[>] 0) (𝓝 0))
  have hAE : (fun ε : ℝ ↦ ∫⁻ z in A, d ε z) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ brownianOrderedBridgeMidpointLaw (x ε) (x ε) A) := by
    filter_upwards [show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin] with ε hε
    have hx := strictMono_brownianDysonEquallySpacedStart (n := n) hε
    rw [brownianOrderedBridgeMidpointLaw_eq_withDensity _ _ hx hx,withDensity_apply _ mA]
  have hFatou := lintegral_liminf_le (μ := (volume : Measure (Fin n → ℝ)).restrict A)
    (u := 𝓝[>] (0:ℝ)) (f := d) (fun ε ↦ measurable_brownianOrderedBridgeMidpointDensity _ _)
  simp_rw [(h _).liminf_eq] at hFatou
  rw [liminf_congr hAE] at hFatou
  change (volume.withDensity d₀) A ≤ _
  rw [withDensity_apply _ mA]
  exact hFatou

end HalfSpaceKPZ.Polymer

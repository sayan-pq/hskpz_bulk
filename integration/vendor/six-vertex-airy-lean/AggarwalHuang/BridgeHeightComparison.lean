import AggarwalHuang.BridgeMeshHeightComparison
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Height comparison for avoiding Brownian bridges

Closed positive margins allow the ordered path event to be recovered by
evaluating at increasingly fine meshes. Bounded cylinder expectations
then pass to the continuous bridge measures.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory SixVertexJams.Brownian SixVertexJams.Dyson
open scoped Topology ENNReal

noncomputable section

private def rowMargin {n : ℕ} (δ : ℝ) (l u : EReal) (x : Fin n → ℝ) : Prop :=
  (∀ i j, i < j → x j + δ ≤ x i) ∧
    ∀ i, l ≤ ((x i - δ : ℝ) : EReal) ∧ ((x i + δ : ℝ) : EReal) ≤ u

private theorem isClosed_rowMargin (n : ℕ) (δ : ℝ) :
    IsClosed {z : (Fin n → ℝ) × (EReal × EReal) | rowMargin δ z.2.1 z.2.2 z.1} := by
  let x (i : Fin n) (z : (Fin n → ℝ) × (EReal × EReal)) := z.1 i
  have hx (i : Fin n) : Continuous (x i) := (continuous_apply i).comp continuous_fst
  have hE : {z : (Fin n → ℝ) × (EReal × EReal) | rowMargin δ z.2.1 z.2.2 z.1} =
      (⋂ i, ⋂ j, ⋂ (_ : i < j), {z | x j z + δ ≤ x i z}) ∩
      (⋂ i, {z | z.2.1 ≤ ((x i z - δ : ℝ) : EReal)} ∩
        {z | ((x i z + δ : ℝ) : EReal) ≤ z.2.2}) := by
    ext z
    simp [rowMargin, x]
  rw [hE]
  exact (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le ((hx j).add continuous_const) (hx i)).inter
    (isClosed_iInter fun i => (isClosed_le (continuous_fst.comp continuous_snd)
      (continuous_coe_real_ereal.comp ((hx i).sub continuous_const))).inter
      (isClosed_le (continuous_coe_real_ereal.comp ((hx i).add continuous_const))
        (continuous_snd.comp continuous_snd)))

private theorem rowMargin_inf_sup {n : ℕ} {δ : ℝ} {l l' u u' : EReal} (hl : l ≤ l') (hu : u ≤ u')
    {x y : Fin n → ℝ} (hx : rowMargin δ l u x) (hy : rowMargin δ l' u' y) :
    rowMargin δ l u (x ⊓ y) ∧ rowMargin δ l' u' (x ⊔ y) := by
  have hmin {a b : ℝ} : ((min a b : ℝ) : EReal) = min (a : EReal) (b : EReal) :=
    Monotone.map_min (fun _ _ h => EReal.coe_le_coe_iff.mpr h)
  have hmax {a b : ℝ} : ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) :=
    Monotone.map_max (fun _ _ h => EReal.coe_le_coe_iff.mpr h)
  constructor
  · constructor
    · intro i j hij
      change min (x j) (y j) + δ ≤ min (x i) (y i)
      rw [← min_add_add_right]
      exact min_le_min (hx.1 i j hij) (hy.1 i j hij)
    · intro i
      change l ≤ ((min (x i) (y i) - δ : ℝ) : EReal) ∧ ((min (x i) (y i) + δ : ℝ) : EReal) ≤ u
      rw [← min_sub_sub_right, ← min_add_add_right, hmin, hmin]
      exact ⟨le_min (hx.2 i).1 (hl.trans (hy.2 i).1), (min_le_left _ _).trans (hx.2 i).2⟩
  · constructor
    · intro i j hij
      change max (x j) (y j) + δ ≤ max (x i) (y i)
      rw [← max_add_add_right]
      exact max_le_max (hx.1 i j hij) (hy.1 i j hij)
    · intro i
      change l' ≤ ((max (x i) (y i) - δ : ℝ) : EReal) ∧ ((max (x i) (y i) + δ : ℝ) : EReal) ≤ u'
      rw [← max_sub_sub_right, ← max_add_add_right, hmax, hmax]
      exact ⟨(hy.2 i).1.trans (le_max_right _ _), max_le ((hx.2 i).2.trans hu) (hy.2 i).2⟩

/-- The closed path constraint with a positive safety distance to all
neighbors and walls. An absent wall is represented by its infinite height. -/
def bridgeMarginEvent {n : ℕ} (δ : ℝ) (l u : UnitTime → EReal) : Set (BridgeFamily n) :=
  {p | ∀ t, rowMargin δ (l t) (u t) (fun i => p i t)}

theorem isClosed_bridgeMarginEvent {n : ℕ} (δ : ℝ) (l u : UnitTime → EReal) :
    IsClosed (bridgeMarginEvent (n := n) δ l u) := by
  have he : bridgeMarginEvent (n := n) δ l u =
      ⋂ t : UnitTime, (fun p : BridgeFamily n => ((fun i => p i t), (l t,u t))) ⁻¹'
        {z | rowMargin δ z.2.1 z.2.2 z.1} := by
    ext p
    simp [bridgeMarginEvent]
  rw [he]
  exact isClosed_iInter fun t => (isClosed_rowMargin n δ).preimage
    ((continuous_pi fun i => (continuous_eval_const t).comp (continuous_apply i)).prodMk continuous_const)

private def marginMeshEvent {m n : ℕ} (δ : ℝ) (l u : UnitTime → EReal) :
    Set (Fin m → Fin n → ℝ) :=
  {z | ∀ j, rowMargin δ (l (heatMeshTime (m+1) j.succ.castSucc))
    (u (heatMeshTime (m+1) j.succ.castSucc)) (z j)}

private theorem isClosed_marginMeshEvent {m n : ℕ} (δ : ℝ) (l u : UnitTime → EReal) :
    IsClosed (marginMeshEvent (m := m) (n := n) δ l u) := by
  have he : marginMeshEvent (m := m) (n := n) δ l u =
      ⋂ j : Fin m,
        (fun z : Fin m → Fin n → ℝ => (z j,
          (l (heatMeshTime (m+1) j.succ.castSucc), u (heatMeshTime (m+1) j.succ.castSucc)))) ⁻¹'
          {x | rowMargin δ x.2.1 x.2.2 x.1} := by
    ext z
    simp [marginMeshEvent]
  rw [he]
  exact isClosed_iInter fun j => (isClosed_rowMargin n δ).preimage
    ((continuous_apply j).prodMk continuous_const)

private def interiorMeshIndex (m : ℕ) (t : UnitTime) : Fin (m+1) :=
  ⟨⌊(m : ℝ) * (t : ℝ)⌋₊, Nat.lt_succ_of_le <| by
    have h := (Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) t.property.1)).trans
      (mul_le_of_le_one_right (Nat.cast_nonneg m) t.property.2)
    exact_mod_cast h⟩

private def interiorMeshTime (m : ℕ) (t : UnitTime) :=
  heatMeshTime (m+2) (interiorMeshIndex m t).succ.castSucc

private theorem tendsto_interiorMeshTime (t : UnitTime) :
    Tendsto (fun m => interiorMeshTime m t) atTop (𝓝 t) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hLim : Tendsto (fun m : ℕ => (2 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)) tendsto_natCast_atTop_atTop)
  refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) hLim
  let w := (m : ℝ) * (t : ℝ)
  have h₁ : (⌊w⌋₊ : ℝ) ≤ w := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) t.property.1)
  have h₂ : w < (⌊w⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one w
  have hm : 0 < (m : ℝ) + 2 := by positivity
  change dist (((⌊w⌋₊ : ℕ) + 1 : ℕ) / ((m+2 : ℕ) : ℝ)) (t : ℝ) ≤ 2 / ((m : ℝ) + 2)
  push_cast
  rw [Real.dist_eq, div_sub' hm.ne', abs_div, abs_of_pos hm]
  apply div_le_div_of_nonneg_right _ hm.le
  apply abs_le.mpr
  dsimp only [w] at h₁ h₂
  constructor <;> nlinarith [t.property.1, t.property.2]

private theorem eventually_mem_marginMesh_iff {n : ℕ} (δ : ℝ) {l u : UnitTime → EReal}
    (hl : Continuous l) (hu : Continuous u) (p : BridgeFamily n) :
    ∀ᶠ m in atTop,
      (independentBridgeMeshPositions (m+1) p ∈ marginMeshEvent δ l u ↔
        p ∈ bridgeMarginEvent δ l u) := by
  by_cases h : p ∈ bridgeMarginEvent δ l u
  · exact Eventually.of_forall fun m => iff_of_true (fun j => h _) h
  have h' : ¬ ∀ t, rowMargin δ (l t) (u t) (fun i => p i t) := h
  push_neg at h'
  obtain ⟨t, ht⟩ := h'
  let P (s : UnitTime) := ((fun i => p i s), (l s,u s))
  have hP : Continuous P := (continuous_pi fun i => (p i).continuous).prodMk (hl.prodMk hu)
  have hLim := (hP.tendsto t).comp (tendsto_interiorMeshTime t)
  let E : Set ((Fin n → ℝ) × (EReal × EReal)) := {z | rowMargin δ z.2.1 z.2.2 z.1}
  have hN : Eᶜ ∈ 𝓝 (P t) := (isClosed_rowMargin n δ).isOpen_compl.mem_nhds ht
  filter_upwards [hLim.eventually hN] with m hm
  exact iff_of_false (fun hh => hm (hh (interiorMeshIndex m t))) h

/-- Observe finitely many lines at arbitrary time sites in the unit interval. -/
def bridgeSites {k n : ℕ} (sites : Fin k → Fin n × UnitTime) (p : BridgeFamily n) : Fin k → ℝ :=
  fun i => p (sites i).1 (sites i).2

theorem continuous_bridgeSites {k n : ℕ} (sites : Fin k → Fin n × UnitTime) :
    Continuous (bridgeSites sites) :=
  continuous_pi fun i => (continuous_eval_const (sites i).2).comp (continuous_apply (sites i).1)

private def meshSites {k n : ℕ} (m : ℕ) (sites : Fin k → Fin n × UnitTime)
    (z : Fin (m+1) → Fin n → ℝ) : Fin k → ℝ :=
  fun i => z (interiorMeshIndex m (sites i).2) (sites i).1

private theorem continuous_meshSites {k n : ℕ} (m : ℕ) (sites : Fin k → Fin n × UnitTime) :
    Continuous (meshSites m sites) :=
  continuous_pi fun i => (continuous_apply (sites i).1).comp
    (continuous_apply (interiorMeshIndex m (sites i).2))

private theorem tendsto_meshSites {k n : ℕ} (sites : Fin k → Fin n × UnitTime) (p : BridgeFamily n) :
    Tendsto (fun m => meshSites m sites (independentBridgeMeshPositions (m+1) p))
      atTop (𝓝 (bridgeSites sites p)) := by
  apply tendsto_pi_nhds.mpr
  exact fun i => ((p (sites i).1).continuous.tendsto (sites i).2).comp (tendsto_interiorMeshTime _)

private theorem bridgeMesh_setIntegral_density {m n : ℕ} (hm : 0 < m)
    (a b : Fin n → ℝ) (W : Set (Fin m → Fin n → ℝ)) (hW : MeasurableSet W)
    (f : (Fin m → Fin n → ℝ) → ℝ) (hf : Measurable f) :
    (∫ z in W, f z * independentBridgeMeshDensity a b z) =
      ∫ p in independentBridgeMeshPositions m ⁻¹' W,
        f (independentBridgeMeshPositions m p) ∂independentUnitBridges a b := by
  have hD := measurable_independentBridgeMeshDensity (m := m) a b
  have hD0 (z : Fin m → Fin n → ℝ) : 0 ≤ independentBridgeMeshDensity a b z :=
    Finset.prod_nonneg (fun _ _ => bridgeMeshPositionDensity_nonneg _ _ _)
  have hmap := setIntegral_map (μ := independentUnitBridges a b)
    hW hf.aestronglyMeasurable (measurable_independentBridgeMeshPositions m).aemeasurable
  rw [independentBridgeMeshPositions_law hm a b,
    setIntegral_withDensity_eq_setIntegral_toReal_smul hD.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f hW] at hmap
  simp only [ENNReal.toReal_ofReal (hD0 _), smul_eq_mul, mul_comm] at hmap
  exact hmap

private theorem tendsto_setIntegral_marginMesh {k n : ℕ} (δ : ℝ) {l u : UnitTime → EReal}
    (hl : Continuous l) (hu : Continuous u) (a b : Fin n → ℝ)
    (sites : Fin k → Fin n × UnitTime) (F : (Fin k → ℝ) → ℝ) (hF : Continuous F)
    (hFI : ∀ v, F v ∈ Icc 0 1) :
    Tendsto (fun m => ∫ p in independentBridgeMeshPositions (m+1) ⁻¹' marginMeshEvent δ l u,
      F (meshSites m sites (independentBridgeMeshPositions (m+1) p)) ∂independentUnitBridges a b)
      atTop (𝓝 (∫ p in bridgeMarginEvent δ l u, F (bridgeSites sites p) ∂independentUnitBridges a b)) := by
  let E := bridgeMarginEvent (n := n) δ l u
  let E' (m : ℕ) := independentBridgeMeshPositions (m+1) ⁻¹'
    marginMeshEvent (m := m+1) (n := n) δ l u
  let f (m : ℕ) := F ∘ meshSites m sites ∘ independentBridgeMeshPositions (m+1)
  let f₀ := F ∘ bridgeSites sites
  have hE := (isClosed_bridgeMarginEvent (n := n) δ l u).measurableSet
  have hE' (m : ℕ) : MeasurableSet (E' m) :=
    (isClosed_marginMeshEvent δ l u).measurableSet.preimage
      (measurable_independentBridgeMeshPositions (m+1))
  have hf (m : ℕ) : Measurable (f m) :=
    hF.measurable.comp ((continuous_meshSites m sites).measurable.comp
      (measurable_independentBridgeMeshPositions (m+1)))
  have hL (p : BridgeFamily n) : Tendsto (fun m => f m p) atTop (𝓝 (f₀ p)) :=
    (hF.tendsto _).comp (tendsto_meshSites sites p)
  change Tendsto (fun m => ∫ p in E' m, f m p ∂independentUnitBridges a b)
    atTop (𝓝 (∫ p in E, f₀ p ∂independentUnitBridges a b))
  have hEq : (fun m => ∫ p, (E' m).indicator (f m) p ∂independentUnitBridges a b) =
      fun m => ∫ p in E' m, f m p ∂independentUnitBridges a b :=
    funext fun m => integral_indicator (hE' m)
  have hEq' : (∫ p, E.indicator f₀ p ∂independentUnitBridges a b) =
      ∫ p in E, f₀ p ∂independentUnitBridges a b := integral_indicator hE
  rw [← hEq, ← hEq']
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun m => ((hf m).indicator (hE' m)).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro m
    exact ae_of_all _ fun p => by
      change ‖(E' m).indicator (f m) p‖ ≤ 1
      by_cases h : p ∈ E' m
      · have hz : f m p ∈ Icc 0 1 := hFI _
        rw [indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg hz.1]
        exact hz.2
      · simp [indicator_of_notMem h]
  · apply ae_of_all
    intro p
    have hM := eventually_mem_marginMesh_iff δ hl hu p
    by_cases h : p ∈ E
    · rw [indicator_of_mem h]
      exact (hL p).congr' (hM.mono fun m hm =>
        (indicator_of_mem (show p ∈ E' m from hm.mpr h) (f m)).symm)
    · rw [indicator_of_notMem h]
      exact tendsto_const_nhds.congr' (hM.mono fun m hm =>
        (indicator_of_notMem (show p ∉ E' m from fun h' => h (hm.mp h')) (f m)).symm)

/-- On two avoiding bridge families, increasing any endpoint or wall
increases the expectation of every bounded increasing cylinder test.
In this version the paths stay a prescribed closed distance apart. -/
theorem bridgeMargin_expectation_compare {k n : ℕ} (δ : ℝ) {a a' b b' : Fin n → ℝ}
    (ha : a ≤ a') (hb : b ≤ b') {l l' u u' : UnitTime → EReal}
    (hl : Continuous l) (hl' : Continuous l') (hu : Continuous u) (hu' : Continuous u')
    (hlo : l ≤ l') (hup : u ≤ u') (sites : Fin k → Fin n × UnitTime)
    (F : (Fin k → ℝ) → ℝ) (hF : Continuous F) (hFm : Monotone F)
    (hFI : ∀ z, F z ∈ Icc 0 1) :
    (∫ p in bridgeMarginEvent δ l u, F (bridgeSites sites p) ∂independentUnitBridges a b) *
      (∫ _ in bridgeMarginEvent δ l' u', (1 : ℝ) ∂independentUnitBridges a' b') ≤
    (∫ _ in bridgeMarginEvent δ l u, (1 : ℝ) ∂independentUnitBridges a b) *
      (∫ p in bridgeMarginEvent δ l' u', F (bridgeSites sites p) ∂independentUnitBridges a' b') := by
  have hL := tendsto_setIntegral_marginMesh δ hl hu a b sites F hF hFI
  have hL' := tendsto_setIntegral_marginMesh δ hl hu a b sites (fun _ => 1)
    continuous_const (fun _ => by norm_num)
  have hR := tendsto_setIntegral_marginMesh δ hl' hu' a' b' sites F hF hFI
  have hR' := tendsto_setIntegral_marginMesh δ hl' hu' a' b' sites (fun _ => 1)
    continuous_const (fun _ => by norm_num)
  apply le_of_tendsto_of_tendsto (hL.mul hR') (hL'.mul hR)
  apply Eventually.of_forall
  intro m
  let W := marginMeshEvent (m := m+1) (n := n) δ l u
  let W' := marginMeshEvent (m := m+1) (n := n) δ l' u'
  let f := F ∘ meshSites m sites
  have hf : Measurable f := hF.measurable.comp (continuous_meshSites m sites).measurable
  have hWS : ∀ ⦃x y⦄, x ∈ W → y ∈ W' → x ⊓ y ∈ W ∧ x ⊔ y ∈ W' := by
    intro x y hx hy
    have h (j : Fin (m+1)) := rowMargin_inf_sup (hlo _) (hup _) (hx j) (hy j)
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  have hW : MeasurableSet W := (isClosed_marginMeshEvent δ l u).measurableSet
  have hW' : MeasurableSet W' := (isClosed_marginMeshEvent δ l' u').measurableSet
  have h := bridgeMesh_expectation_compare_of_inf_sup (Nat.succ_pos m)
    ha hb hW hW' hWS f f hf hf (fun _ _ => hFm (fun _ => le_max_left _ _))
      (fun z => hFI (meshSites m sites z)) (fun z => hFI (meshSites m sites z))
  have h₁ := bridgeMesh_setIntegral_density (Nat.succ_pos m) a b W hW f hf
  have h₂ := bridgeMesh_setIntegral_density (Nat.succ_pos m) a' b' W' hW'
    (fun _ => 1) measurable_const
  have h₃ := bridgeMesh_setIntegral_density (Nat.succ_pos m) a b W hW
    (fun _ => 1) measurable_const
  have h₄ := bridgeMesh_setIntegral_density (Nat.succ_pos m) a' b' W' hW' f hf
  rw [h₁] at h
  simp only [one_mul] at h₂ h₃
  rwa [h₂, h₃, h₄] at h

/-- Strict ordering and avoidance at every time, allowing an absent wall. -/
def unitBridgeAvoidanceEvent {n : ℕ} (l u : UnitTime → EReal) : Set (BridgeFamily n) :=
  {p | ∀ t, (∀ i j, i < j → p j t < p i t) ∧
    ∀ i, l t < (p i t : EReal) ∧ (p i t : EReal) < u t}

private def positiveMargin (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

private theorem positiveMargin_pos (m : ℕ) : 0 < positiveMargin m := by
  unfold positiveMargin
  positivity

private theorem positiveMargin_tendsto : Tendsto positiveMargin atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop <|
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

private theorem strictRowMargin_eventually {n : ℕ} {l u : UnitTime → EReal}
    (hl : Continuous l) (hu : Continuous u) {p : BridgeFamily n}
    (hp : p ∈ unitBridgeAvoidanceEvent l u) :
    ∀ᶠ d in 𝓝 (0 : ℝ), p ∈ bridgeMarginEvent d l u := by
  let Good (d : ℝ) (t : UnitTime) :=
    (∀ i j, i < j → p j t + d < p i t) ∧
      ∀ i, l t < ((p i t - d : ℝ) : EReal) ∧ ((p i t + d : ℝ) : EReal) < u t
  let U : Set (ℝ × UnitTime) := {z | Good z.1 z.2}
  have hPos (i : Fin n) : Continuous (fun z : ℝ × UnitTime => p i z.2) :=
    (p i).continuous.comp continuous_snd
  have hU : IsOpen U := by
    have he : U = (⋂ i, ⋂ j, ⋂ (_ : i < j),
        {z : ℝ × UnitTime | p j z.2 + z.1 < p i z.2}) ∩
        (⋂ i, {z : ℝ × UnitTime | l z.2 < ((p i z.2 - z.1 : ℝ) : EReal)} ∩
          {z : ℝ × UnitTime | ((p i z.2 + z.1 : ℝ) : EReal) < u z.2}) := by
      ext z
      simp [U, Good]
    rw [he]
    exact (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt ((hPos j).add continuous_fst) (hPos i)).inter
      (isOpen_iInter_of_finite fun i => (isOpen_lt (hl.comp continuous_snd)
        (continuous_coe_real_ereal.comp ((hPos i).sub continuous_fst))).inter
        (isOpen_lt (continuous_coe_real_ereal.comp ((hPos i).add continuous_fst))
          (hu.comp continuous_snd)))
  have hGood : ∀ t ∈ (univ : Set UnitTime), (0, t) ∈ U := by
    intro t _
    have h := hp t
    simpa [U, Good] using h
  have h := isCompact_univ.eventually_forall_of_forall_eventually
    (x₀ := (0 : ℝ)) (P := Good) (fun t ht => hU.mem_nhds (hGood t ht))
  filter_upwards [h] with d hd
  intro t
  have hr := hd t (mem_univ t)
  exact ⟨fun i j hij => (hr.1 i j hij).le, fun i => ⟨(hr.2 i).1.le,(hr.2 i).2.le⟩⟩

private theorem bridgeMargin_subset_unitBridgeAvoidance {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (l u : UnitTime → EReal) :
    bridgeMarginEvent (n := n) δ l u ⊆ unitBridgeAvoidanceEvent l u := by
  intro p hp t
  have h := hp t
  refine ⟨fun i j hij => (lt_add_of_pos_right _ hδ).trans_le (h.1 i j hij), ?_⟩
  intro i
  exact ⟨(h.2 i).1.trans_lt (EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hδ)),
    (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hδ)).trans_le (h.2 i).2⟩

private theorem iUnion_bridgeMarginEvent {n : ℕ} {l u : UnitTime → EReal}
    (hl : Continuous l) (hu : Continuous u) :
    (⋃ m, bridgeMarginEvent (n := n) (positiveMargin m) l u) = unitBridgeAvoidanceEvent l u := by
  refine le_antisymm (iUnion_subset fun m => bridgeMargin_subset_unitBridgeAvoidance (positiveMargin_pos m) _ _) ?_
  intro p hp
  obtain ⟨m, hm⟩ := (positiveMargin_tendsto.eventually (strictRowMargin_eventually hl hu hp)).exists
  exact mem_iUnion.mpr ⟨m, hm⟩

theorem measurableSet_unitBridgeAvoidanceEvent {n : ℕ} {l u : UnitTime → EReal}
    (hl : Continuous l) (hu : Continuous u) :
    MeasurableSet (unitBridgeAvoidanceEvent (n := n) l u) := by
  rw [← iUnion_bridgeMarginEvent hl hu]
  exact MeasurableSet.iUnion fun m => (isClosed_bridgeMarginEvent _ _ _).measurableSet

private theorem tendsto_setIntegral_positiveMargins {n : ℕ} {l u : UnitTime → EReal}
    (hl : Continuous l) (hu : Continuous u)
    {μ : Measure (BridgeFamily n)} {f : BridgeFamily n → ℝ} (hf : Integrable f μ) :
    Tendsto (fun m => ∫ p in bridgeMarginEvent (positiveMargin m) l u, f p ∂μ)
      atTop (𝓝 (∫ p in unitBridgeAvoidanceEvent l u, f p ∂μ)) := by
  rw [← iUnion_bridgeMarginEvent hl hu]
  apply tendsto_setIntegral_of_monotone
    (fun _ => (isClosed_bridgeMarginEvent _ _ _).measurableSet) _ hf.integrableOn
  intro m m' hmm' p hp t
  have hδ : positiveMargin m' ≤ positiveMargin m :=
    one_div_le_one_div_of_le (by positivity) (add_le_add_left (by exact_mod_cast hmm') 1)
  have h := hp t
  exact ⟨fun i j hij => (add_le_add_right hδ _).trans (h.1 i j hij), fun i =>
    ⟨(h.2 i).1.trans (EReal.coe_le_coe (sub_le_sub_left hδ _)),
      (EReal.coe_le_coe (add_le_add_right hδ _)).trans (h.2 i).2⟩⟩

/-- Height monotonicity for the strict avoiding bridge laws, tested on
bounded continuous increasing cylinders. The unnormalized form also
covers endpoint and wall data of zero acceptance probability. -/
theorem unitBridgeAvoidance_expectation_compare {k n : ℕ} {a a' b b' : Fin n → ℝ}
    (ha : a ≤ a') (hb : b ≤ b') {l l' u u' : UnitTime → EReal}
    (hl : Continuous l) (hl' : Continuous l') (hu : Continuous u) (hu' : Continuous u')
    (hlo : l ≤ l') (hup : u ≤ u') (sites : Fin k → Fin n × UnitTime)
    (F : (Fin k → ℝ) → ℝ) (hF : Continuous F) (hFm : Monotone F)
    (hFI : ∀ z, F z ∈ Icc 0 1) :
    (∫ p in unitBridgeAvoidanceEvent l u, F (bridgeSites sites p) ∂independentUnitBridges a b) *
      (∫ _ in unitBridgeAvoidanceEvent l' u', (1 : ℝ) ∂independentUnitBridges a' b') ≤
    (∫ _ in unitBridgeAvoidanceEvent l u, (1 : ℝ) ∂independentUnitBridges a b) *
      (∫ p in unitBridgeAvoidanceEvent l' u', F (bridgeSites sites p) ∂independentUnitBridges a' b') := by
  have hI (a b : Fin n → ℝ) :
      Integrable (fun p => F (bridgeSites sites p)) (independentUnitBridges a b) :=
    (integrable_const (1 : ℝ)).mono'
      (hF.comp (continuous_bridgeSites sites)).measurable.aestronglyMeasurable
      (ae_of_all _ fun p => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hFI _).1] using (hFI _).2)
  exact le_of_tendsto_of_tendsto
    ((tendsto_setIntegral_positiveMargins hl hu (hI a b)).mul
      (tendsto_setIntegral_positiveMargins hl' hu' (integrable_const _)))
    ((tendsto_setIntegral_positiveMargins hl hu (integrable_const _)).mul
      (tendsto_setIntegral_positiveMargins hl' hu' (hI a' b')))
    (Eventually.of_forall fun m =>
      bridgeMargin_expectation_compare (positiveMargin m) ha hb hl hl' hu hu' hlo hup sites F hF hFm hFI)

end

end AggarwalHuang

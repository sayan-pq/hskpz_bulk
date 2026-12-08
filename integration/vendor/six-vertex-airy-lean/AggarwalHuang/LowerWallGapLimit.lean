import AggarwalHuang.RecenteringGapEstimates
import AggarwalHuang.WeakClosedCouplings
import AggarwalHuang.ObservationCoupling
import SixVertexJams.BrownianBlockWall

/-!
# Passing gap couplings at finite sets of times to Brownian path couplings
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open SixVertexJams.Brownian SixVertexJams.LineEnsemble SixVertexJams.Dyson
open scoped Topology ENNReal ProbabilityTheory

noncomputable section

private theorem integral_cond_of_pos {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : Set X} (f : X → ℝ) :
    ∫ p, f p ∂(μ[|s]) = (∫ p in s, f p ∂μ) / (∫ _ in s, (1 : ℝ) ∂μ) := by
  rw [ProbabilityTheory.cond, integral_smul_measure,
    ENNReal.toReal_inv, smul_eq_mul, integral_const, measureReal_def,
    Measure.restrict_apply_univ, smul_eq_mul, mul_one, div_eq_inv_mul]

theorem tendsto_cond_of_antitone_ae {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {A : ℕ → Set X} {B : Set X}
    (hA : ∀ j, MeasurableSet (A j)) (hAnti : Antitone A)
    (hPos : ∀ j, 0 < μ (A j)) (hBP : 0 < μ B)
    (hEq : (⋂ j, A j) =ᵐ[μ] B) :
    Tendsto (fun j => (⟨μ[|A j], cond_isProbabilityMeasure (hPos j).ne'⟩ :
      ProbabilityMeasure X)) atTop
      (nhds (X := ProbabilityMeasure X) ⟨μ[|B], cond_isProbabilityMeasure hBP.ne'⟩) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hI (g : X → ℝ) (hg : Integrable g μ) :
      Tendsto (fun j => ∫ p in A j, g p ∂μ) atTop (𝓝 (∫ p in B, g p ∂μ)) := by
    have h := tendsto_setIntegral_of_antitone hA hAnti ⟨0, hg.integrableOn⟩
    rw [Measure.restrict_congr_set hEq] at h
    exact h
  have hD : (∫ _ in B, (1 : ℝ) ∂μ) ≠ 0 := by
    rw [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul, mul_one]
    exact (ENNReal.toReal_pos hBP.ne' (measure_ne_top _ _)).ne'
  change Tendsto (fun j => ∫ p, f p ∂(μ[|A j])) atTop (𝓝 (∫ p, f p ∂(μ[|B])))
  simp_rw [integral_cond_of_pos]
  have hf : Integrable (f : X → ℝ) μ := BoundedContinuousFunction.integrable μ f
  have hOne : Integrable (fun _ : X => (1 : ℝ)) μ := integrable_const _
  exact (hI f hf).div (hI _ hOne) hD

/-- The bridge restriction tested at its first `j + 1` mesh times. -/
def blockMeshAllowed {m : ℕ} (times : ℕ → UnitTime) (j : ℕ)
    (floor : Option UnitPath) : Set (Block m) :=
  {Z | ∀ r ≤ j,
    (∀ i : Fin m, Z i.succ (times r) ≤ Z i.castSucc (times r)) ∧
    ∀ f ∈ floor, f (times r) ≤ Z (Fin.last m) (times r)}

theorem isClosed_blockMeshAllowed {m : ℕ} (times : ℕ → UnitTime) (j : ℕ)
    (floor : Option UnitPath) : IsClosed (blockMeshAllowed (m := m) times j floor) := by
  simp only [blockMeshAllowed, setOf_forall, setOf_and]
  apply isClosed_iInter
  intro r
  apply isClosed_iInter
  intro hr
  apply IsClosed.inter
  · exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun f => isClosed_iInter fun hf =>
      isClosed_le continuous_const (by fun_prop)

theorem blockMeshAllowed_antitone {m : ℕ} (times : ℕ → UnitTime) (floor : Option UnitPath) :
    Antitone (fun j => blockMeshAllowed (m := m) times j floor) :=
  fun _ _ hj _ hZ r hr => hZ r (hr.trans hj)

theorem mem_iInter_blockMeshAllowed_iff {m : ℕ} {times : ℕ → UnitTime}
    (hTimes : DenseRange times) {floor : Option UnitPath} {Z : Block m} :
    Z ∈ ⋂ j, blockMeshAllowed times j floor ↔
    (∀ (i : Fin m) (u : UnitTime), Z i.succ u ≤ Z i.castSucc u) ∧
      ∀ f ∈ floor, ∀ u, f u ≤ Z (Fin.last m) u := by
  simp only [Set.mem_iInter, blockMeshAllowed, Set.mem_setOf_eq]
  constructor
  · intro h
    refine ⟨fun i u => ?_, fun f hf u => ?_⟩
    · exact hTimes.induction_on u (isClosed_le (Z i.succ).continuous (Z i.castSucc).continuous)
        (fun r => (h r r le_rfl).1 i)
    · exact hTimes.induction_on u (isClosed_le f.continuous (Z (Fin.last m)).continuous)
        (fun r => (h r r le_rfl).2 f hf)
  · exact fun h _ r _ => ⟨fun i => h.1 i (times r), fun f hf => h.2 f hf (times r)⟩

private theorem strictAnti_ensemble_endpoint {m : ℕ} {L : Ensemble} (hL : StrictlyOrdered L) (a : ℝ) :
    StrictAnti (fun i : Fin (m+1) => L i.val a) :=
  Fin.strictAnti_iff_succ_lt.mpr fun i => hL i.val a

private theorem ae_block_ordered_or_crossing {m : ℕ} {a b : ℝ} (hab : a < b) {L : Ensemble}
    (hO : StrictlyOrdered L) :
    ∀ᵐ Z ∂blockBridgeMeasure 1 a b 0 m L, Z ∈ freeBlockOrdered m ∪ freeBlockCrossing m := by
  let d := Real.sqrt (b-a)
  have hd : 0 < d := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  let x : Fin (m+1) → ℝ := fun i => d⁻¹ * L i.val a
  let y : Fin (m+1) → ℝ := fun i => d⁻¹ * L i.val b
  have hx : StrictAnti x := fun i j h => mul_lt_mul_of_pos_left
    (strictAnti_ensemble_endpoint hO a h) (inv_pos.mpr hd)
  have hy : StrictAnti y := fun i j h => mul_lt_mul_of_pos_left
    (strictAnti_ensemble_endpoint hO b h) (inv_pos.mpr hd)
  let S (Z : Block m) : Block m := d • Z
  have hS : Measurable S := (continuous_id.const_smul d).measurable
  have hm : (independentUnitBridges x y).map S = blockBridgeMeasure 1 a b 0 m L := by
    rw [blockBridgeMeasure_eq_pi, independentUnitBridges]
    change (Measure.pi (fun i => brownianUnitBridgeFromTo (x i) (y i))).map
      (fun Z i => d • Z i) = _
    have hScale (i : Fin (m+1)) :
        AEMeasurable (fun f : UnitPath => d • f) (brownianUnitBridgeFromTo (x i) (y i)) :=
      (continuous_id.const_smul d).measurable.aemeasurable
    rw [Measure.pi_map_pi hScale]
    congr with i
    rw [one_mul, affineUnitBridgeMeasure_eq_scaled hd.ne']
    simp [x, y, div_eq_mul_inv, mul_comm]
  rw [← hm]
  apply (ae_map_iff hS.aemeasurable
    ((isOpen_freeBlockOrdered _).union (isOpen_freeBlockCrossing _)).measurableSet).mpr
  filter_upwards [ae_freeBlockOrdered_or_crossing hx hy] with Z hZ
  rcases hZ with h | ⟨i,t,h⟩
  · exact Or.inl (mem_freeBlockOrdered.mpr fun i t =>
      mul_lt_mul_of_pos_left (mem_freeBlockOrdered.mp h i t) hd)
  · exact Or.inr ⟨i,t,mul_lt_mul_of_pos_left h hd⟩

/-- A dense collection of finite-time lower-wall gap couplings suffices
for the continuum lower-wall comparison. The input couplings are for
the independent path laws conditioned only at the listed times. -/
theorem exists_lowerWallGapCoupling_of_increasingMesh {m : ℕ} {a b : ℝ}
    (hab : a < b) {L : Ensemble} (hO : StrictlyOrdered L)
    (hP : 0 < blockBridgeMeasure 1 a b 0 m L {Z | AcceptsBlock a b 0 m L Z})
    (times : ℕ → UnitTime) (hTimes : DenseRange times)
    (size : ℕ → ℕ) (hSize : Monotone size) (hUnbounded : Tendsto size atTop atTop)
    (hMesh : ∀ j, ∃ π : ProbabilityMeasure (Block m × Block m),
      (π : Measure (Block m × Block m)).fst =
        (blockBridgeMeasure 1 a b 0 m L)[|blockMeshAllowed times (size j)
          (some ((L (m+1)).comp (physicalTime a b)))] ∧
      (π : Measure (Block m × Block m)).snd =
        (blockBridgeMeasure 1 a b 0 m L)[|blockMeshAllowed times (size j) none] ∧
      (∀ᵐ z ∂(π : Measure (Block m × Block m)), ∀ r ≤ size j, ∀ i : Fin m,
        z.1 i.castSucc (times r) - z.1 i.succ (times r) ≤
          z.2 i.castSucc (times r) - z.2 i.succ (times r))) :
    ∃ π : Measure (Block m × Block m),
      π.map Prod.fst = avoidanceBlockMeasure 1 a b 0 m L ∧
      π.map Prod.snd = noWallBlockMeasure a b m L ∧
      (∀ᵐ z ∂π, blockGapsLe z.1 z.2) := by
  let X := Block m
  letI : PolishSpace UnitPath := by infer_instance
  letI : PolishSpace X := by dsimp [X]; infer_instance
  let μ := blockBridgeMeasure 1 a b 0 m L
  let A : Set X := {Z | AcceptsBlock a b 0 m L Z}
  let B : Set X := freeBlockOrdered m
  let f : UnitPath := (L (m+1)).comp (physicalTime a b)
  let Aₙ (j : ℕ) := blockMeshAllowed (m := m) times (size j) (some f)
  let Bₙ (j : ℕ) := blockMeshAllowed (m := m) times (size j) none
  have hA : MeasurableSet A := (isOpen_acceptsBlock _ _ _ _ _).measurableSet
  have hB : MeasurableSet B := (isOpen_freeBlockOrdered _).measurableSet
  have hAB : A ⊆ B := fun Z hZ => mem_freeBlockOrdered.mpr hZ.1
  have hBP : 0 < μ B := hP.trans_le (measure_mono hAB)
  have hAA : ∀ j, A ⊆ Aₙ j := fun j Z hZ r hr =>
    ⟨fun i => (hZ.1 i (times r)).le, fun g hg => by
      have he : f = g := by simpa using hg
      subst g
      simpa [f, ContinuousMap.comp_apply] using (hZ.2.1 (times r)).le⟩
  have hBB : ∀ j, B ⊆ Bₙ j := fun j Z hZ r hr =>
    ⟨fun i => (mem_freeBlockOrdered.mp hZ i (times r)).le, by simp⟩
  have hInter (wall : Option UnitPath) :
      (⋂ j, blockMeshAllowed (m := m) times (size j) wall) =
        ⋂ j, blockMeshAllowed (m := m) times j wall := by
    ext Z
    simp only [mem_iInter]
    constructor
    · intro h j
      obtain ⟨k,hk⟩ := (hUnbounded.eventually_ge_atTop j).exists
      exact blockMeshAllowed_antitone times wall hk (h k)
    · exact fun h k => h (size k)
  have hALim : (⋂ j, Aₙ j) =ᵐ[μ] A := by
    filter_upwards [ae_acceptsBlock_or_crossingBlock (diffusion := 1) (by norm_num) hab 0 m L hO]
      with Z hZ
    constructor
    · intro hz
      rcases hZ with ha | hc
      · exact ha
      · have hz' : Z ∈ ⋂ j, blockMeshAllowed times j (some f) := hInter (some f) ▸ hz
        have h := (mem_iInter_blockMeshAllowed_iff hTimes).mp hz' 
        have hf (t : UnitTime) : L (0 + m + 1) (physicalTime a b t) ≤ Z (Fin.last m) t := by
          simpa [f, ContinuousMap.comp_apply] using h.2 f (by simp) t
        exact (hc ⟨h.1, hf, by simp⟩).elim
    · exact fun hz => mem_iInter.mpr fun j => hAA j hz
  have hBLim : (⋂ j, Bₙ j) =ᵐ[μ] B := by
    filter_upwards [ae_block_ordered_or_crossing hab hO (m := m)] with Z hZ
    constructor
    · intro hz
      rcases hZ with ha | ⟨i,t,hc⟩
      · exact ha
      · have hz' : Z ∈ ⋂ j, blockMeshAllowed times j none := hInter none ▸ hz
        exact (not_lt_of_ge (((mem_iInter_blockMeshAllowed_iff hTimes).mp hz').1 i t) hc).elim
    · exact fun hz => mem_iInter.mpr fun j => hBB j hz
  have hAP (j : ℕ) : 0 < μ (Aₙ j) := hP.trans_le (measure_mono (hAA j))
  have hBnP (j : ℕ) : 0 < μ (Bₙ j) := hBP.trans_le (measure_mono (hBB j))
  have hAt := tendsto_cond_of_antitone_ae
    (fun j => (isClosed_blockMeshAllowed times (size j) (some f)).measurableSet)
    ((blockMeshAllowed_antitone times (some f)).comp_monotone hSize) hAP hP hALim
  have hBt := tendsto_cond_of_antitone_ae
    (fun j => (isClosed_blockMeshAllowed times (size j) none).measurableSet)
    ((blockMeshAllowed_antitone times none).comp_monotone hSize) hBnP hBP hBLim
  choose κ hLeft hRight hOrd using hMesh
  let C (ir : Fin m × ℕ) : Set (X × X) :=
    {z | z.1 ir.1.castSucc (times ir.2) - z.1 ir.1.succ (times ir.2) ≤
      z.2 ir.1.castSucc (times ir.2) - z.2 ir.1.succ (times ir.2)}
  have hC (ir : Fin m × ℕ) : IsClosed (C ir) := isClosed_le (by fun_prop) (by fun_prop)
  have hL : Tendsto (fun j => (κ j).map Prod.fst) atTop
      (nhds (X := ProbabilityMeasure X) ⟨μ[|A], cond_isProbabilityMeasure hP.ne'⟩) := by
    apply hAt.congr
    intro j
    exact Subtype.ext (hLeft j).symm
  have hR : Tendsto (fun j => (κ j).map Prod.snd) atTop
      (nhds (X := ProbabilityMeasure X) ⟨μ[|B], cond_isProbabilityMeasure hBP.ne'⟩) := by
    apply hBt.congr
    intro j
    exact Subtype.ext (hRight j).symm
  have hEv (ir : Fin m × ℕ) :
      ∀ᶠ j in atTop, ∀ᵐ z ∂(κ j : Measure _), z ∈ C ir := by
    filter_upwards [hUnbounded.eventually_ge_atTop ir.2] with j hj
    exact (hOrd j).mono fun z h => h ir.2 hj ir.1
  obtain ⟨ρ,hρL,hρR,hρ⟩ := exists_coupling_of_weak_marginals κ hL hR C hC hEv
  refine ⟨ρ, ?_, ?_, ?_⟩
  · exact congrArg Subtype.val hρL
  · exact congrArg Subtype.val hρR
  filter_upwards [ae_all_iff.mpr hρ] with z hz p q hpq u
  have adj (i : Fin m) : z.1 i.castSucc u - z.1 i.succ u ≤
      z.2 i.castSucc u - z.2 i.succ u :=
    hTimes.induction_on u
      (isClosed_le ((z.1 i.castSucc).continuous.sub (z.1 i.succ).continuous)
        ((z.2 i.castSucc).continuous.sub (z.2 i.succ).continuous))
      (fun j => hz (i,j))
  have hAnti : Antitone (fun i : Fin (m+1) => z.2 i u - z.1 i u) := by
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    linarith only [adj i]
  linarith only [hAnti hpq.le]

/-- Ordered block values at the sampled mesh times, indexed by time first. -/
def blockMeshObservation {m : ℕ} (times : ℕ → UnitTime) (j : ℕ)
    (Z : Block m) : Fin (j+1) → Fin (m+1) → ℝ :=
  fun r i => Z i (times r.val)

theorem continuous_blockMeshObservation {m : ℕ} (times : ℕ → UnitTime) (j : ℕ) :
    Continuous (blockMeshObservation (m := m) times j) :=
  continuous_pi fun r => continuous_pi fun i =>
    (continuous_eval_const (times r.val)).comp (continuous_apply i)

/-- Monotonicity of the adjacent gaps at every sampling site. -/
def finiteBlockGapOrder {m j : ℕ} (x y : Fin (j+1) → Fin (m+1) → ℝ) : Prop :=
  ∀ r (i : Fin m), x r i.castSucc - x r i.succ ≤ y r i.castSucc - y r i.succ

theorem isClosed_finiteBlockGapOrder {m j : ℕ} :
    IsClosed {z : (Fin (j+1) → Fin (m+1) → ℝ) × (Fin (j+1) → Fin (m+1) → ℝ) |
      finiteBlockGapOrder z.1 z.2} := by
  simp only [finiteBlockGapOrder, setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)

/-- The finite-mesh statement that suffices for removing a floor in
Proposition 5.1. Its hypotheses refer only to couplings of real vectors. -/
def HasFiniteLowerWallGapCouplings : Prop :=
  ∀ (m : ℕ) (a b : ℝ), a < b → ∀ L : Ensemble, StrictlyOrdered L →
    0 < blockBridgeMeasure 1 a b 0 m L {Z | AcceptsBlock a b 0 m L Z} →
    ∀ (j : ℕ) (times : ℕ → UnitTime),
      let μ := blockBridgeMeasure 1 a b 0 m L
      let f := (L (m+1)).comp (physicalTime a b)
      let observe := blockMeshObservation (m := m) times j
      ∃ ξ : ProbabilityMeasure
          ((Fin (j+1) → Fin (m+1) → ℝ) × (Fin (j+1) → Fin (m+1) → ℝ)),
        (ξ : Measure ((Fin (j+1) → Fin (m+1) → ℝ) × (Fin (j+1) → Fin (m+1) → ℝ))).fst =
          (μ[|blockMeshAllowed times j (some f)]).map observe ∧
        (ξ : Measure ((Fin (j+1) → Fin (m+1) → ℝ) × (Fin (j+1) → Fin (m+1) → ℝ))).snd =
          (μ[|blockMeshAllowed times j none]).map observe ∧
        (∀ᵐ p ∂ξ.toMeasure, finiteBlockGapOrder p.1 p.2)

/-- A finite observation coupling lifts through the Brownian bridge conditional
laws, and the limit yields the all-time gap comparison required by Section 7. -/
theorem exists_lowerWallGapCoupling_of_finiteObservation
    {m : ℕ} {a b : ℝ} (hab : a < b) {L : Ensemble} (hO : StrictlyOrdered L)
    (hP : 0 < blockBridgeMeasure 1 a b 0 m L {Z | AcceptsBlock a b 0 m L Z})
    (times : ℕ → UnitTime) (hTimes : DenseRange times)
    (size : ℕ → ℕ) (hSize : Monotone size) (hUnbounded : Tendsto size atTop atTop)
    (hFinite : ∀ j,
      let μ := blockBridgeMeasure 1 a b 0 m L
      let f := (L (m+1)).comp (physicalTime a b)
      let observe := blockMeshObservation (m := m) times (size j)
      let V := Fin (size j +1) → Fin (m+1) → ℝ
      ∃ ξ : ProbabilityMeasure (V × V),
        ξ.toMeasure.fst = (μ[|blockMeshAllowed times (size j) (some f)]).map observe ∧
        ξ.toMeasure.snd = (μ[|blockMeshAllowed times (size j) none]).map observe ∧
        ∀ᵐ p ∂ξ.toMeasure, finiteBlockGapOrder p.1 p.2) :
    ∃ π : Measure (Block m × Block m),
      π.map Prod.fst = avoidanceBlockMeasure 1 a b 0 m L ∧
      π.map Prod.snd = noWallBlockMeasure a b m L ∧
      ∀ᵐ z ∂π, blockGapsLe z.1 z.2 := by
  apply exists_lowerWallGapCoupling_of_increasingMesh hab hO hP times hTimes size hSize hUnbounded
  intro j
  let μ := blockBridgeMeasure 1 a b 0 m L
  let A : Set (Block m) := {Z | AcceptsBlock a b 0 m L Z}
  let f := (L (m+1)).comp (physicalTime a b)
  let ν := μ[|blockMeshAllowed times (size j) (some f)]
  let ρ := μ[|blockMeshAllowed times (size j) none]
  let observe := blockMeshObservation (m := m) times (size j)
  obtain ⟨ξ,hL,hR,hRel⟩ := hFinite j
  have hf : Measurable observe := (continuous_blockMeshObservation times (size j)).measurable
  have hPosA : 0 < μ (blockMeshAllowed times (size j) (some f)) := hP.trans_le (measure_mono (by
    intro Z hZ r hr
    refine ⟨fun i => (hZ.1 i (times r)).le, ?_⟩
    intro g hg
    have he : f = g := by simpa using hg
    subst g
    simpa [f, ContinuousMap.comp_apply] using (hZ.2.1 (times r)).le))
  have hPosB : 0 < μ (blockMeshAllowed (m := m) times (size j) none) :=
    hPosA.trans_le (measure_mono fun Z hZ r hr => ⟨(hZ r hr).1, by simp⟩)
  letI : IsProbabilityMeasure ν := cond_isProbabilityMeasure hPosA.ne'
  letI : IsProbabilityMeasure ρ := cond_isProbabilityMeasure hPosB.ne'
  have hRM := (isClosed_finiteBlockGapOrder (m := m) (j := size j)).measurableSet
  obtain ⟨π,hπL,hπR,hπOrd⟩ := exists_lifted_observation_coupling hf hf hL hR hRM hRel
  have hπ : IsProbabilityMeasure π := by
    constructor
    rw [← show π.fst univ = π univ by
      rw [Measure.fst_apply MeasurableSet.univ, preimage_univ],
      show π.fst = ν from hπL]
    exact measure_univ
  refine ⟨⟨π,hπ⟩, hπL, hπR, ?_⟩
  filter_upwards [hπOrd] with z hz r hr i
  exact hz ⟨r, Nat.lt_succ_of_le hr⟩ i


/-- The full finite-observation comparison implies the continuum one-wall comparison. -/
theorem hasLowerWallGapCoupling_of_finite (hFinite : HasFiniteLowerWallGapCouplings) :
    HasLowerWallGapCoupling := by
  intro m a b hab L hO hP
  letI : Nonempty UnitTime := ⟨unitTimeZero⟩
  let times := denseSeq UnitTime
  exact exists_lowerWallGapCoupling_of_finiteObservation hab hO hP times (denseRange_denseSeq _)
    id monotone_id tendsto_id (fun j => hFinite m a b hab L hO hP j times)


end
end AggarwalHuang

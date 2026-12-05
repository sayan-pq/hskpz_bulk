module

public import HalfSpaceKPZ.Polymer.BrownianBridgeLowWallApproximation
import HalfSpaceKPZ.Probability.BrownianBridgeBlockResampling
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Comparison of barrier crossings for ordered Brownian bridges -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ

private theorem measure_exists_pos_le_of_finiteTests
    {X : Type*} {U : Type} [MeasurableSpace X] [TopologicalSpace U] [SeparableSpace U]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (g : U → X → ℝ) (mg : ∀ u, Measurable (g u))
    (cg : ∀ x, Continuous (fun u ↦ g u x))
    (h : ∀ {J : Type} [Fintype J] (t : J → U) (φ : (J → ℝ) → ℝ),
      Continuous φ → Monotone φ → (∀ z, φ z ∈ Icc 0 1) →
      (∫ x, φ (fun j ↦ g (t j) x) ∂μ) ≤ ∫ x, φ (fun j ↦ g (t j) x) ∂ν) :
    μ {x | ∃ u, 0 < g u x} ≤ ν {x | ∃ u, 0 < g u x} := by
  classical
  obtain ⟨D,hD,dD⟩ := TopologicalSpace.exists_countable_dense U
  let : Countable D := hD.to_subtype
  let E (s : Finset D) : Set X := {x | ∃ u : s, 0 < g u.val.val x}
  have hE : {x | ∃ u, 0 < g u x} = ⋃ s : Finset D, E s := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨u,hu⟩
      obtain ⟨v,hpos,hv⟩ := dD.inter_open_nonempty _ (isOpen_lt continuous_const (cg x))
        ⟨u,hu⟩
      exact ⟨{⟨v,hv⟩},⟨⟨⟨v,hv⟩,by simp⟩,hpos⟩⟩
    · rintro ⟨s,u,hu⟩
      exact ⟨u.val.val,hu⟩
  have heMono : Monotone E := by
    intro s t hst x hx
    obtain ⟨u,hu⟩ := hx
    exact ⟨⟨u.val,hst u.property⟩,hu⟩
  have hFinite (s : Finset D) : μ (E s) ≤ ν (E s) := by
    let t (j : s) := j.val.val
    let a (y : s → ℝ) := ∑ j, max 0 (y j)
    have aNonneg (y : s → ℝ) : 0 ≤ a y :=
      Finset.sum_nonneg (fun j _ ↦ le_max_left _ _)
    let φ (n : ℕ) (y : s → ℝ) := min 1 ((n:ℝ)*a y)
    have cφ (n : ℕ) : Continuous (φ n) := by
      unfold φ a
      fun_prop
    have hφ (n : ℕ) : Monotone (φ n) := by
      intro y z hyz
      exact min_le_min_left _ (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ max_le_max_left _ (hyz j)) (Nat.cast_nonneg _))
    have bφ (n : ℕ) (y : s → ℝ) : φ n y ∈ Icc (0:ℝ) 1 :=
      ⟨le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (aNonneg y)),min_le_left _ _⟩
    let F (n : ℕ) (x : X) := φ n (fun j ↦ g (t j) x)
    have mF (n : ℕ) : Measurable (F n) :=
      (cφ n).measurable.comp (Measurable.of_eval fun j ↦ mg (t j))
    have mE : MeasurableSet (E s) := by
      rw [show E s = ⋃ j : s, {x | 0 < g (t j) x} from by ext x; simp [E,t]]
      exact MeasurableSet.iUnion fun j ↦ measurableSet_lt measurable_const (mg (t j))
    have hLim (x : X) : Tendsto (fun n ↦ F n x) atTop (𝓝 ((E s).indicator 1 x : ℝ)) := by
      by_cases hx : x ∈ E s
      · have hx' : ∃ j : s, 0 < g (t j) x := hx
        obtain ⟨j,hj⟩ := hx'
        have hPos : 0 < a (fun j ↦ g (t j) x) := by
          exact hj.trans_le ((le_max_right 0 _).trans
            (Finset.single_le_sum (fun k _ ↦ le_max_left 0 (g (t k) x)) (Finset.mem_univ j)))
        rw [indicator_of_mem hx,Pi.one_apply]
        obtain ⟨N,hN⟩ := exists_nat_gt (1 / a (fun j ↦ g (t j) x))
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop N] with n hn
        have hLe : 1 ≤ (n:ℝ)*a (fun j ↦ g (t j) x) :=
          (div_le_iff₀ hPos).mp (hN.le.trans (by exact_mod_cast hn))
        exact (min_eq_left hLe).symm
      · rw [indicator_of_notMem hx]
        have hZero : a (fun j ↦ g (t j) x) = 0 := by
          unfold a
          apply Finset.sum_eq_zero
          intro j _
          exact max_eq_left (le_of_not_gt (fun hj ↦ hx ⟨j,hj⟩))
        apply tendsto_const_nhds.congr'
        exact Eventually.of_forall fun n ↦ by simp [F,φ,hZero]
    have hInt (ρ : Measure X) [IsFiniteMeasure ρ] :
        Tendsto (fun n ↦ ∫ x, F n x ∂ρ) atTop (𝓝 (ρ.real (E s))) := by
      rw [← integral_indicator_one mE]
      exact tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
        (fun n ↦ (mF n).aestronglyMeasurable) (integrable_const _)
        (fun n ↦ ae_of_all _ fun x ↦ (Real.norm_of_nonneg (bφ n _).1).trans_le (bφ n _).2)
        (ae_of_all _ hLim)
    have hh := le_of_tendsto_of_tendsto' (hInt μ) (hInt ν)
      (fun n ↦ h t (φ n) (cφ n) (hφ n) (bφ n))
    have hh' := ENNReal.ofReal_le_ofReal hh
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _),
      ENNReal.ofReal_toReal (measure_ne_top ν _)] using hh'
  rw [hE,heMono.measure_iUnion,heMono.measure_iUnion]
  exact iSup_mono hFinite

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private theorem measurableSet_compactBridgeCrossesAbove {n : ℕ} {T : ℝ≥0}
    (i : Fin n) (b : C(Iic T,ℝ)) :
    MeasurableSet {z : Fin n → C(Iic T,ℝ) | ∃ s : Iic T, b s < z i s} := by
  rw [show {z : Fin n → C(Iic T,ℝ) | ∃ s : Iic T, b s < z i s} = ⋃ s : Iic T,
    {z | b s < z i s} from by ext z; simp]
  exact (isOpen_iUnion fun s ↦ isOpen_lt continuous_const
    ((continuous_eval_const s).comp (continuous_apply i))).measurableSet

private theorem measurableSet_compactBridgeCrossesBelow {n : ℕ} {T : ℝ≥0}
    (i : Fin n) (b : C(Iic T,ℝ)) :
    MeasurableSet {z : Fin n → C(Iic T,ℝ) | ∃ s : Iic T, z i s < b s} := by
  rw [show {z : Fin n → C(Iic T,ℝ) | ∃ s : Iic T, z i s < b s} = ⋃ s : Iic T,
    {z | z i s < b s} from by ext z; simp]
  exact (isOpen_iUnion fun s ↦ isOpen_lt
    ((continuous_eval_const s).comp (continuous_apply i)) continuous_const).measurableSet

private theorem compactBridge_crossing_comparison {n : ℕ} {T : ℝ≥0}
    (μ ν : Measure (Fin n → C(Iic T,ℝ))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ {J : Type} [Fintype J] (rank : J → Fin n) (t : J → Iic T) (φ : (J → ℝ) → ℝ),
      Continuous φ → Monotone φ → (∀ z, φ z ∈ Icc 0 1) →
      (∫ z, φ (fun j ↦ z (rank j) (t j)) ∂μ) ≤ ∫ z, φ (fun j ↦ z (rank j) (t j)) ∂ν)
    (i : Fin n) (b : C(Iic T,ℝ)) :
    μ {z | ∃ s : Iic T, b s < z i s} ≤ ν {z | ∃ s : Iic T, b s < z i s} ∧
    ν {z | ∃ s : Iic T, z i s < b s} ≤ μ {z | ∃ s : Iic T, z i s < b s} := by
  have mev (u : Iic T) : Measurable (fun z : Fin n → C(Iic T,ℝ) ↦ z i u) :=
    (ContinuousMap.measurable_eval u).comp (measurable_pi_apply i)
  constructor
  · have h₁ := measure_exists_pos_le_of_finiteTests μ ν (fun u z ↦ z i u-b u)
      (fun u ↦ (mev u).sub_const _) (fun z ↦ (z i).continuous.sub b.continuous)
      (by
        intro J _ t φ cφ hφ bφ
        let E (x : J → ℝ) (j : J) := x j-b (t j)
        have cE : Continuous E := continuous_pi fun j ↦ (continuous_apply j).sub continuous_const
        exact h (fun _ ↦ i) t (φ ∘ E) (cφ.comp cE)
          (hφ.comp fun _ _ h j ↦ sub_le_sub_right (h j) _) (fun x ↦ bφ (E x)))
    simpa only [sub_pos] using h₁
  · have h₂ := measure_exists_pos_le_of_finiteTests ν μ (fun u z ↦ b u-z i u)
      (fun u ↦ measurable_const.sub (mev u)) (fun z ↦ b.continuous.sub (z i).continuous)
      (by
        intro J _ t φ cφ hφ bφ
        let E (x : J → ℝ) (j : J) := b (t j)-x j
        let ψ (x : J → ℝ) := 1-φ (E x)
        have cE : Continuous E := continuous_pi fun j ↦ continuous_const.sub (continuous_apply j)
        have cψ : Continuous ψ := continuous_const.sub (cφ.comp cE)
        have hψ : Monotone ψ := fun _ _ hxy ↦ sub_le_sub_left
          (hφ (fun j ↦ sub_le_sub_left (hxy j) _)) _
        have bψ (x : J → ℝ) : ψ x ∈ Icc 0 1 :=
          ⟨sub_nonneg.mpr (bφ _).2,sub_le_self _ (bφ _).1⟩
        have hh := h (fun _ ↦ i) t ψ cψ hψ bψ
        let f (z : Fin n → C(Iic T,ℝ)) := φ (fun j ↦ b (t j)-z i (t j))
        have mf : Measurable f := cφ.measurable.comp (Measurable.of_eval fun j ↦
          measurable_const.sub (mev (t j)))
        have hInt (ρ : Measure (Fin n → C(Iic T,ℝ))) [IsProbabilityMeasure ρ] :
            Integrable f ρ := Integrable.of_bound mf.aestronglyMeasurable 1
          (ae_of_all _ fun z ↦ (Real.norm_of_nonneg (bφ _).1).trans_le (bφ _).2)
        change (∫ z, 1-f z ∂μ) ≤ ∫ z, 1-f z ∂ν at hh
        rw [integral_sub (integrable_const _) (hInt μ),integral_sub (integrable_const _) (hInt ν)] at hh
        simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,
          one_smul,sub_le_sub_iff_left] using hh)
    simpa only [sub_pos] using h₂

/-- Raising the pins and the lower wall increases the chance of a selected
curve crossing above any continuous barrier on the full window. -/
theorem measure_brownianHardNearestLowerCompactKernel_crossing_le (m : ℕ)
    {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T)
    (p q : BrownianBridgeEndpointPair (m+1))
    (hp₀ : StrictAnti p.1) (hp₁ : StrictAnti p.2)
    (hq₀ : StrictAnti q.1) (hq₁ : StrictAnti q.2)
    (h₀ : p.1 ≤ q.1) (h₁ : p.2 ≤ q.2)
    (lower upper : C(Iic T,ℝ)) (hWall : ∀ u : Iic T, lower u ≤ upper u)
    (hl₀ : lower ⟨0,mem_Iic.mpr zero_le⟩ < p.1 (Fin.last m))
    (hl₁ : lower ⟨T,le_rfl⟩ < p.2 (Fin.last m))
    (hu₀ : upper ⟨0,mem_Iic.mpr zero_le⟩ < q.1 (Fin.last m))
    (hu₁ : upper ⟨T,le_rfl⟩ < q.2 (Fin.last m))
    (i : Fin (m+1)) (b : C(Iic T,ℝ)) :
    brownianHardNearestLowerCompactKernel m σ hT (p,lower) {z | ∃ s : Iic T, b s < z i s} ≤
      brownianHardNearestLowerCompactKernel m σ hT (q,upper) {z | ∃ s : Iic T, b s < z i s} :=
  (compactBridge_crossing_comparison _ _
    (fun rank time φ cφ hφ bφ ↦ integral_brownianHardNearestLowerCompactKernel_le_of_wall_endpoint_le
      m hσ hT p q hp₀ hp₁ hq₀ hq₁ h₀ h₁ lower upper hWall hl₀ hl₁ hu₀ hu₁ rank time φ cφ hφ bφ) i b).1

/-- Under mutual order alone, raising the pins increases upper crossings
and decreases lower crossings over the full compact bridge interval. -/
theorem measure_brownianMutualOrderCompactKernel_crossings (m : ℕ)
    {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T)
    (p q : BrownianBridgeEndpointPair (m+1))
    (hp₀ : StrictAnti p.1) (hp₁ : StrictAnti p.2)
    (hq₀ : StrictAnti q.1) (hq₁ : StrictAnti q.2)
    (h₀ : p.1 ≤ q.1) (h₁ : p.2 ≤ q.2)
    (i : Fin (m+1)) (b : C(Iic T,ℝ)) :
    (brownianMutualOrderCompactKernel m σ hT p {z | ∃ s : Iic T, b s < z i s} ≤
      brownianMutualOrderCompactKernel m σ hT q {z | ∃ s : Iic T, b s < z i s}) ∧
    (brownianMutualOrderCompactKernel m σ hT q {z | ∃ s : Iic T, z i s < b s} ≤
      brownianMutualOrderCompactKernel m σ hT p {z | ∃ s : Iic T, z i s < b s}) := by
  let C := min (p.1 (Fin.last m)) (p.2 (Fin.last m))-1
  let wall (j : ℕ) : C(Iic T,ℝ) := ContinuousMap.const _ (C-(j:ℝ))
  let U : Set (Fin (m+1) → C(Iic T,ℝ)) := {z | ∃ s : Iic T, b s < z i s}
  let L : Set (Fin (m+1) → C(Iic T,ℝ)) := {z | ∃ s : Iic T, z i s < b s}
  have mU : MeasurableSet U := measurableSet_compactBridgeCrossesAbove i b
  have mL : MeasurableSet L := measurableSet_compactBridgeCrossesBelow i b
  have hc (j : ℕ) : (C-(j:ℝ)) < p.1 (Fin.last m) ∧ (C-(j:ℝ)) < p.2 (Fin.last m) :=
    ⟨by dsimp [C]; linarith only [min_le_left (p.1 (Fin.last m)) (p.2 (Fin.last m)),Nat.cast_nonneg (α := ℝ) j],
      by dsimp [C]; linarith only [min_le_right (p.1 (Fin.last m)) (p.2 (Fin.last m)),Nat.cast_nonneg (α := ℝ) j]⟩
  have hFloor (j : ℕ) :
      (brownianHardNearestLowerCompactKernel m σ hT (p,wall j) U ≤
        brownianHardNearestLowerCompactKernel m σ hT (q,wall j) U) ∧
      (brownianHardNearestLowerCompactKernel m σ hT (q,wall j) L ≤
        brownianHardNearestLowerCompactKernel m σ hT (p,wall j) L) :=
    compactBridge_crossing_comparison _ _
      (fun rank time φ cφ hφ bφ ↦ integral_brownianHardNearestLowerCompactKernel_le_of_endpoint_le
        m hσ hT p q hp₀ hp₁ hq₀ hq₁ h₀ h₁ (wall j) (hc j).1 (hc j).2 rank time φ cφ hφ bφ) i b
  have hlim (r : BrownianBridgeEndpointPair (m+1)) (hr₀ : StrictAnti r.1) (hr₁ : StrictAnti r.2)
      {S : Set (Fin (m+1) → C(Iic T,ℝ))} (mS : MeasurableSet S) :
      Tendsto (fun j ↦ brownianHardNearestLowerCompactKernel m σ hT (r,wall j) S) atTop
        (𝓝 (brownianMutualOrderCompactKernel m σ hT r S)) :=
    Polymer.tendsto_brownianHardNearestLowerCompactKernel_const_floor_apply m hσ hT r hr₀ hr₁ C mS
  exact ⟨le_of_tendsto_of_tendsto' (hlim p hp₀ hp₁ mU) (hlim q hq₀ hq₁ mU) fun j ↦ (hFloor j).1,
    le_of_tendsto_of_tendsto' (hlim q hq₀ hq₁ mL) (hlim p hp₀ hp₁ mL) fun j ↦ (hFloor j).2⟩

/-- Pin comparison for upper and lower crossings of a wall-free ordered
family, expressed on its original path space. -/
theorem measure_brownianAvoidingBridgeFamily_noWall_crossings (m : ℕ)
    {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T)
    (p q : BrownianBridgeBandParameters (m+1) 0 0)
    (hp₀ : StrictAnti p.1) (hp₁ : StrictAnti p.2.1)
    (hq₀ : StrictAnti q.1) (hq₁ : StrictAnti q.2.1)
    (h₀ : p.1 ≤ q.1) (h₁ : p.2.1 ≤ q.2.1)
    (i : Fin (m+1)) (b : C(ℝ≥0,ℝ)) :
    (brownianAvoidingBridgeFamilyKernel σ hT p {z | ∃ s ≤ T, b s < z i s} ≤
      brownianAvoidingBridgeFamilyKernel σ hT q {z | ∃ s ≤ T, b s < z i s}) ∧
    (brownianAvoidingBridgeFamilyKernel σ hT q {z | ∃ s ≤ T, z i s < b s} ≤
      brownianAvoidingBridgeFamilyKernel σ hT p {z | ∃ s ≤ T, z i s < b s}) := by
  let R := brownianBridgeWindowRestrict (ι := Fin (m+1)) T
  let b' := b.restrict (Iic T)
  have hK (v : BrownianBridgeBandParameters (m+1) 0 0) :
      brownianMutualOrderCompactKernel m σ hT (v.1,v.2.1) =
        (brownianAvoidingBridgeFamilyKernel σ hT v).map R := by
    rw [brownianMutualOrderCompactKernel_apply]
    congr 2
    exact Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))
  have h := measure_brownianMutualOrderCompactKernel_crossings m hσ hT (p.1,p.2.1) (q.1,q.2.1)
    hp₀ hp₁ hq₀ hq₁ h₀ h₁ i b'
  rw [hK p,hK q,Measure.map_apply (measurable_brownianBridgeWindowRestrict T)
    (measurableSet_compactBridgeCrossesAbove i b'),Measure.map_apply
    (measurable_brownianBridgeWindowRestrict T) (measurableSet_compactBridgeCrossesAbove i b'),
    Measure.map_apply (measurable_brownianBridgeWindowRestrict T)
    (measurableSet_compactBridgeCrossesBelow i b'),Measure.map_apply
    (measurable_brownianBridgeWindowRestrict T) (measurableSet_compactBridgeCrossesBelow i b')] at h
  have hUp : R ⁻¹' {z | ∃ s : Iic T, b' s < z i s} = {z | ∃ s ≤ T, b s < z i s} := by
    ext z
    exact ⟨fun ⟨s,hs⟩ ↦ ⟨s.val,s.property,hs⟩,fun ⟨s,hT',hs⟩ ↦ ⟨⟨s,hT'⟩,hs⟩⟩
  have hLo : R ⁻¹' {z | ∃ s : Iic T, z i s < b' s} = {z | ∃ s ≤ T, z i s < b s} := by
    ext z
    exact ⟨fun ⟨s,hs⟩ ↦ ⟨s.val,s.property,hs⟩,fun ⟨s,hT',hs⟩ ↦ ⟨⟨s,hT'⟩,hs⟩⟩
  rwa [hUp,hLo] at h

/-- Raising pins and one lower wall increases the upper-crossing
probability of any chosen hard bridge. -/
theorem measure_brownianAvoidingBridgeFamily_lowerWall_crossing_le (m : ℕ)
    {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T)
    (p q : BrownianBridgeBandParameters (m+1) 1 0)
    (hp₀ : StrictAnti p.1) (hp₁ : StrictAnti p.2.1)
    (hq₀ : StrictAnti q.1) (hq₁ : StrictAnti q.2.1)
    (h₀ : p.1 ≤ q.1) (h₁ : p.2.1 ≤ q.2.1)
    (hWall : ∀ s ≤ T, p.2.2.1 0 s ≤ q.2.2.1 0 s)
    (hl₀ : p.2.2.1 0 0 < p.1 (Fin.last m))
    (hl₁ : p.2.2.1 0 T < p.2.1 (Fin.last m))
    (hu₀ : q.2.2.1 0 0 < q.1 (Fin.last m))
    (hu₁ : q.2.2.1 0 T < q.2.1 (Fin.last m))
    (i : Fin (m+1)) (b : C(ℝ≥0,ℝ)) :
    brownianAvoidingBridgeFamilyKernel σ hT p {z | ∃ s ≤ T, b s < z i s} ≤
      brownianAvoidingBridgeFamilyKernel σ hT q {z | ∃ s ≤ T, b s < z i s} := by
  let R := brownianBridgeWindowRestrict (ι := Fin (m+1)) T
  let B (v : BrownianBridgeBandParameters (m+1) 1 0) := (v.2.2.1 0).restrict (Iic T)
  let b' := b.restrict (Iic T)
  have hK (v : BrownianBridgeBandParameters (m+1) 1 0) :
      brownianHardNearestLowerCompactKernel m σ hT ((v.1,v.2.1),B v) =
        (brownianAvoidingBridgeFamilyKernel σ hT v).map R := by
    let v' := brownianCompactOneLowerBandParameters m T ((v.1,v.2.1),B v)
    have hv : brownianAvoidingBridgeFamilyKernel σ hT v' = brownianAvoidingBridgeFamilyKernel σ hT v := by
      apply brownianAvoidingBridgeFamilyKernel_eq_of_walls_eqOn
      · intro j s hs
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        change v.2.2.1 0 (min s T) = v.2.2.1 0 s
        rw [min_eq_left (show s ≤ T from hs)]
      · exact fun j ↦ j.elim0
    have h := congrArg ProbabilityMeasure.toMeasure
      (brownianHardNearestLowerCompactProbability_eq_map m σ hT ((v.1,v.2.1),B v))
    change _ = (brownianAvoidingBridgeFamilyKernel σ hT v').map R at h
    rwa [hv] at h
  have h := measure_brownianHardNearestLowerCompactKernel_crossing_le m hσ hT (p.1,p.2.1)
    (q.1,q.2.1) hp₀ hp₁ hq₀ hq₁ h₀ h₁ (B p) (B q) (fun s ↦ hWall s.val s.property)
    hl₀ hl₁ hu₀ hu₁ i b'
  rw [hK p,hK q,Measure.map_apply (measurable_brownianBridgeWindowRestrict T)
    (measurableSet_compactBridgeCrossesAbove i b'),Measure.map_apply
    (measurable_brownianBridgeWindowRestrict T) (measurableSet_compactBridgeCrossesAbove i b')] at h
  have hUp : R ⁻¹' {z | ∃ s : Iic T, b' s < z i s} = {z | ∃ s ≤ T, b s < z i s} := by
    ext z
    exact ⟨fun ⟨s,hs⟩ ↦ ⟨s.val,s.property,hs⟩,fun ⟨s,hT',hs⟩ ↦ ⟨⟨s,hT'⟩,hs⟩⟩
  rwa [hUp] at h

end HalfSpaceKPZ

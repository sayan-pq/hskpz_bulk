module

public import HalfSpaceKPZ.Polymer.WalkKernelBounds
public import HalfSpaceKPZ.Polymer.HalfLineWalkLocalLimit
public import HalfSpaceKPZ.Polymer.RobinImageLimit
public import HalfSpaceKPZ.Probability.SHEChaos
import HalfSpaceKPZ.Probability.WickChaos
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! # Diffusive limits of the cellwise walk kernels -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- A lattice point in continuum space-time coordinates. -/
@[expose] noncomputable def scaledWalkSite (N : ℕ) (p : Site) : ℝ × ℝ :=
  ((position p : ℝ) / Real.sqrt N, (time p : ℝ) / N)

/-- All full-line sites and the closed half-line for either boundary walk. -/
abbrev walkSpatialDomain {R : Type*} [Zero R] [LE R] (kind : WalkKind) (x : R) : Prop :=
  kind = .full ∨ 0 ≤ x

/-- The tilt associated with the Robin parameter. The other walks ignore it. -/
@[expose] noncomputable def walkDiffusiveTilt (α : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt N / (Real.sqrt N + (α - 1 / 2))

/-- The continuum transition corresponding to each walk. -/
@[expose] noncomputable def walkContinuumKernel (kind : WalkKind) (α : ℝ) : ℝ → ℝ → ℝ → ℝ :=
  match kind with
  | .full => fullChainKernel
  | .killed => halfLineChainKernel dirichletHeatKernel
  | .reflected => halfLineChainKernel (robinHeatKernel α)

private theorem eventually_time_lt {p q : ℕ → Site} {a b : ℝ × ℝ}
    (hp : Tendsto (fun N ↦ scaledWalkSite N (p N)) atTop (𝓝 a))
    (hq : Tendsto (fun N ↦ scaledWalkSite N (q N)) atTop (𝓝 b)) (hab : a.2 < b.2) :
    ∀ᶠ N in atTop, time (p N) < time (q N) := by
  have hp' := (continuous_snd.tendsto a).comp hp
  have hq' := (continuous_snd.tendsto b).comp hq
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
    Filter.Tendsto.eventually_lt hp' hq' hab] with N hN h
  have h' : (time (p N) : ℝ) < time (q N) := (div_lt_div_iff_of_pos_right hN).mp h
  exact_mod_cast h'

private theorem tendsto_stepCount_div {p q : ℕ → Site} {a b : ℝ × ℝ}
    (hp : Tendsto (fun N ↦ scaledWalkSite N (p N)) atTop (𝓝 a))
    (hq : Tendsto (fun N ↦ scaledWalkSite N (q N)) atTop (𝓝 b)) (hab : a.2 < b.2) :
    Tendsto (fun N ↦ (stepCount (p N) (q N) : ℝ) / N) atTop (𝓝 (b.2 - a.2)) := by
  have hp' := (continuous_snd.tendsto a).comp hp
  have hq' := (continuous_snd.tendsto b).comp hq
  refine (hq'.sub hp').congr' ?_
  filter_upwards [eventually_time_lt hp hq hab] with N hN
  change (time (q N) : ℝ) / N - (time (p N) : ℝ) / N = (stepCount (p N) (q N) : ℝ) / N
  rw [← sub_div]
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.mpr hN.le)).symm

private theorem even_stepCount_add_position_sub {p q : Site} (h : time p ≤ time q) :
    Even ((stepCount p q : ℤ) + (position q - position p)) := by
  refine ⟨q.1 - p.1, ?_⟩
  have hd := time_add_stepCount h
  dsimp only [time, position] at hd ⊢
  omega

/-- The parity in the local limit is automatic for the step count between two
lattice sites. The terminal normalization includes the reflecting wall. -/
theorem tendsto_walkModelTransition_diffusive (kind : WalkKind) (α : ℝ)
    {p q : ℕ → Site} {a b : ℝ × ℝ} (hab : a.2 < b.2)
    (hp : Tendsto (fun N ↦ scaledWalkSite N (p N)) atTop (𝓝 a))
    (hq : Tendsto (fun N ↦ scaledWalkSite N (q N)) atTop (𝓝 b))
    (ha : walkSpatialDomain kind a.1) (hb : walkSpatialDomain kind b.1)
    (hclosed : ∀ᶠ N in atTop,
      walkSpatialDomain kind (position (p N)) ∧ walkSpatialDomain kind (position (q N))) :
    Tendsto (fun N : ℕ ↦ walkModelEndpointFactor N kind (q N) *
      walkModelTransition kind (walkDiffusiveTilt α N) (stepCount (p N) (q N))
        (position (p N)) (position (q N)))
      atTop (𝓝 (walkContinuumKernel kind α (b.2 - a.2) a.1 b.1)) := by
  have ht := sub_pos.mpr hab
  have hn := tendsto_stepCount_div hp hq hab
  have hp' : Tendsto (fun N ↦ (position (p N) : ℝ) / Real.sqrt N) atTop (𝓝 a.1) :=
    (continuous_fst.tendsto a).comp hp
  have hq' : Tendsto (fun N ↦ (position (q N) : ℝ) / Real.sqrt N) atTop (𝓝 b.1) :=
    (continuous_fst.tendsto b).comp hq
  have hpar : ∀ᶠ N in atTop, Even ((stepCount (p N) (q N) : ℤ) + (position (q N) - position (p N))) :=
    (eventually_time_lt hp hq hab).mono fun _ h ↦ even_stepCount_add_position_sub h.le
  cases kind with
  | full =>
    have hd : Tendsto (fun N : ℕ ↦ ((position (q N) - position (p N) : ℤ) : ℝ) / Real.sqrt N)
        atTop (𝓝 (b.1 - a.1)) := by
      simpa only [Int.cast_sub, sub_div] using hq'.sub hp'
    have hlim := tendsto_simpleWalkMass_diffusive ht hn hd hpar
    simpa only [walkModelEndpointFactor, forcedDeparture, ite_false, walkModelTransition,
      walkTransitionMass_full, walkContinuumKernel, fullChainKernel, heatKernel_apply,
      Real.coe_toNNReal _ ht.le] using hlim
  | killed =>
    have hne : WalkKind.killed ≠ WalkKind.full := by intro h; cases h
    have ha' : 0 ≤ a.1 := ha.resolve_left hne
    have hb' : 0 ≤ b.1 := hb.resolve_left hne
    have hclosed' : ∀ᶠ N in atTop, 0 ≤ position (p N) ∧ 0 ≤ position (q N) :=
      hclosed.mono fun _ h ↦ ⟨h.1.resolve_left hne, h.2.resolve_left hne⟩
    have hlim := tendsto_killedWalkMass_diffusive
      (t := (b.2 - a.2).toNNReal) (x := a.1.toNNReal) (y := b.1.toNNReal)
      (by simpa [Real.coe_toNNReal _ ht.le] using ht)
      (by simpa [Real.coe_toNNReal _ ht.le] using hn)
      (by simpa [Real.coe_toNNReal _ ha'] using hp')
      (by simpa [Real.coe_toNNReal _ hb'] using hq') hpar hclosed'
    simpa only [walkModelEndpointFactor, forcedDeparture, ite_false, walkModelTransition,
      walkContinuumKernel, halfLineChainKernel, ite_eq_left (And.intro ha' hb')] using hlim
  | reflected =>
    have hne : WalkKind.reflected ≠ WalkKind.full := by intro h; cases h
    have ha' : 0 ≤ a.1 := ha.resolve_left hne
    have hb' : 0 ≤ b.1 := hb.resolve_left hne
    have hclosed' : ∀ᶠ N in atTop, 0 ≤ position (p N) ∧ 0 ≤ position (q N) :=
      hclosed.mono fun _ h ↦ ⟨h.1.resolve_left hne, h.2.resolve_left hne⟩
    have hlim := tendsto_reflectedTiltedTransition_diffusive α
      (t := (b.2 - a.2).toNNReal) (x := a.1.toNNReal) (y := b.1.toNNReal)
      (by simpa [Real.coe_toNNReal _ ht.le] using ht)
      (by simpa [Real.coe_toNNReal _ ht.le] using hn)
      (by simpa [Real.coe_toNNReal _ ha'] using hp')
      (by simpa [Real.coe_toNNReal _ hb'] using hq') hpar hclosed'
    simpa only [walkModelEndpointFactor, forcedDeparture, walkModelTransition, walkDiffusiveTilt,
      walkContinuumKernel, halfLineChainKernel, ite_eq_left (And.intro ha' hb')] using hlim

private theorem endpointFactor_eq_bulk_of_noiseMark (N : ℕ) (kind : WalkKind) {v : Site}
    (hv : walkNoiseMark kind v) : walkModelEndpointFactor N kind v = Real.sqrt N / 2 := by
  cases kind with
  | full | killed => simp [walkModelEndpointFactor, forcedDeparture]
  | reflected =>
    exact ite_eq_right (ne_of_gt hv)

private theorem spatialDomain_of_noiseMark {kind : WalkKind} {v : Site} (hv : walkNoiseMark kind v) :
    walkSpatialDomain kind (position v) := by
  cases kind with
  | full => exact Or.inl rfl
  | killed | reflected => exact Or.inr hv.le

private theorem walkTupleKernel_zero (N : ℕ) (kind : WalkKind) (m : ℝ) (p q : Site) (v : Fin 0 → Site) :
    walkTupleKernel N kind m p q v =
      walkModelEndpointFactor N kind q * walkModelTransition kind m (stepCount p q) (position p) (position q) := by
  rw [walkTupleKernel, List.ofFn_zero]
  simp [normalizedWalkLegProduct, walkLegProduct, relativeMarks, stepCount]

private theorem walkTupleKernel_succ {k : ℕ} (N : ℕ) (kind : WalkKind) (m : ℝ)
    (p q : Site) (v : Fin (k + 1) → Site) :
    walkTupleKernel N kind m p q v =
      ((Real.sqrt N / 2) * walkModelTransition kind m (stepCount p (v 0)) (position p) (position (v 0))) *
        walkTupleKernel N kind m (v 0) q (v ∘ Fin.succ) := by
  conv_lhs => rw [walkTupleKernel, List.ofFn_succ]
  simp only [List.foldl_cons, relativeMarks, normalizedWalkLegProduct_cons]
  rw [walkTupleKernel, stepCount]
  rfl

/-- Along an interior tuple with strictly ordered times, each leg has the
one-step local limit with its own moving endpoints. -/
theorem tendsto_walkTupleKernel_diffusive {k : ℕ} (kind : WalkKind) (α : ℝ)
    {p q : ℕ → Site} {v : ℕ → Fin k → Site} {a b : ℝ × ℝ} {z : Fin k → ℝ × ℝ}
    (hab : a.2 < b.2) (hz : StrictMono (fun i ↦ (z i).2))
    (hwin : ∀ i, (z i).2 ∈ Ioo a.2 b.2)
    (hp : Tendsto (fun N ↦ scaledWalkSite N (p N)) atTop (𝓝 a))
    (hq : Tendsto (fun N ↦ scaledWalkSite N (q N)) atTop (𝓝 b))
    (hv : ∀ i, Tendsto (fun N ↦ scaledWalkSite N (v N i)) atTop (𝓝 (z i)))
    (ha : walkSpatialDomain kind a.1) (hb : walkSpatialDomain kind b.1)
    (hzSpace : ∀ i, walkSpatialDomain kind (z i).1)
    (hclosed : ∀ᶠ N in atTop,
      walkSpatialDomain kind (position (p N)) ∧ walkSpatialDomain kind (position (q N)))
    (hmarks : ∀ᶠ N in atTop, ∀ i, walkNoiseMark kind (v N i)) :
    Tendsto (fun N : ℕ ↦ walkTupleKernel N kind (walkDiffusiveTilt α N) (p N) (q N) (v N))
      atTop (𝓝 (kernelChain (walkContinuumKernel kind α) k a b z)) := by
  induction k generalizing a p with
  | zero =>
    simpa only [walkTupleKernel_zero, kernelChain] using
      tendsto_walkModelTransition_diffusive kind α hab hp hq ha hb hclosed
  | succ k ih =>
    have hmarkZero := hmarks.mono fun _ h ↦ h 0
    have hzTime := hwin 0
    have hfirst := tendsto_walkModelTransition_diffusive kind α hzTime.1 hp (hv 0) ha (hzSpace 0)
      (hclosed.mp (hmarkZero.mono fun _ hv' hp' ↦ ⟨hp'.1, spatialDomain_of_noiseMark hv'⟩))
    have hfirst' : Tendsto (fun N : ℕ ↦ (Real.sqrt N / 2) *
        walkModelTransition kind (walkDiffusiveTilt α N) (stepCount (p N) (v N 0))
          (position (p N)) (position (v N 0))) atTop
        (𝓝 (walkContinuumKernel kind α ((z 0).2 - a.2) a.1 (z 0).1)) := by
      refine hfirst.congr' ?_
      filter_upwards [hmarkZero] with N hN
      simp only [endpointFactor_eq_bulk_of_noiseMark N kind hN]
    have htail := ih (a := z 0) (p := fun N ↦ v N 0) hzTime.2
      (fun _ _ hij ↦ hz ((Fin.succ_lt_succ_iff).2 hij))
      (fun i ↦ ⟨hz (Fin.succ_pos i), (hwin i.succ).2⟩) (hv 0) (fun i ↦ hv i.succ)
      (hzSpace 0) (fun i ↦ hzSpace i.succ)
      (hclosed.mp (hmarkZero.mono fun _ hv' hq' ↦ ⟨spatialDomain_of_noiseMark hv', hq'.2⟩))
      (hmarks.mono fun _ h i ↦ h i.succ)
    simpa only [walkTupleKernel_succ, kernelChain, ite_eq_left hzTime, Function.comp_def] using
      hfirst'.mul htail

private theorem walkTupleKernel_eq_zero_of_notMem_walkKernelTuples {k N : ℕ}
    (kind : WalkKind) (m : ℝ) {p q : Site} (hpq : time p ≤ time q) (v : Fin k → Site)
    (hmono : StrictMono (fun i ↦ time (v i)))
    (hwin : ∀ i, time p ≤ time (v i) ∧ time (v i) < time q ∧ walkNoiseMark kind (v i))
    (hv : v ∉ walkKernelTuples kind p q k) : walkTupleKernel N kind m p q v = 0 := by
  classical
  let marks := List.ofFn v
  let M := marks.toFinset
  have hD (word : Fin (stepCount p q) → Bool) :
      ¬ M ⊆ (vertices p (List.ofFn word)).dropLast.toFinset := by
    intro hsub
    apply hv
    exact mem_walkKernelTuples.mpr ⟨fun i ↦ departures_subset_robinDepartureUniverse p q word
      (hsub ((List.mem_toFinset).mpr (List.mem_ofFn.mpr ⟨i, rfl⟩))), hmono, hwin⟩
  have hzero : walkConstrainedPrefix kind (walkModelMean kind m) p q M = 0 := by
    rw [walkConstrainedPrefix]
    exact Finset.sum_eq_zero fun word _ ↦ ite_eq_right (hD word)
  have ht : marks.Pairwise (fun u w ↦ time u < time w) := List.pairwise_ofFn.mpr hmono
  have hw : ∀ u ∈ marks, time p ≤ time u ∧ time u < time q := by
    intro u hu
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
    exact ⟨(hwin i).1, (hwin i).2.1⟩
  have hmass : walkLegProduct (walkModelTransition kind m)
      (time q - marks.foldl (fun _ u ↦ time u) (time p)).toNat
      (position q) (position p) (relativeMarks (time p) marks) = 0 := by
    cases kind with
    | full =>
      rw [walkModelTransition, ← walkMarkedTransition_eq_walkLegProduct,
        ← walkConstrainedPrefix_one_eq_markedTransition _ hpq ht hw]
      exact hzero
    | killed =>
      rw [walkModelTransition, ← walkMarkedTransition_eq_walkLegProduct,
        ← walkConstrainedPrefix_one_eq_markedTransition _ hpq ht hw]
      exact hzero
    | reflected =>
      rw [walkModelTransition, ← reflectedMarkedTransition_eq_walkLegProduct,
        ← walkConstrainedPrefix_wall_eq_markedTransition _ hpq ht hw]
      exact hzero
  rw [walkTupleKernel, normalizedWalkLegProduct]
  exact mul_eq_zero_of_right _ hmass

private noncomputable def containingWalkSite (N : ℕ) (x : ℝ × ℝ) : Site :=
  if hN : 0 < N then (existsUnique_mem_noiseCell (N := (N : ℝ)) (by exact_mod_cast hN) x).exists.choose
  else (0, 0)

private theorem mem_noiseCell_containingWalkSite {N : ℕ} (hN : 0 < N) (x : ℝ × ℝ) :
    x ∈ noiseCell N (time (containingWalkSite N x)) (position (containingWalkSite N x)) := by
  rw [containingWalkSite, dite_eq_left hN]
  exact (existsUnique_mem_noiseCell (N := (N : ℝ)) (by exact_mod_cast hN) x).exists.choose_spec

private theorem tendsto_containingWalkSite (x : ℝ × ℝ) :
    Tendsto (fun N ↦ scaledWalkSite N (containingWalkSite N x.swap)) atTop (𝓝 x) := by
  have hm := (eventually_gt_atTop (0 : ℕ)).mono fun _ hN ↦ mem_noiseCell_containingWalkSite hN x.swap
  have h := tendsto_noiseCell_anchor hm
  simpa only [scaledWalkSite, Function.comp_def, Prod.swap_prod_mk, Prod.swap_swap] using
    (continuous_swap.tendsto x.swap).comp h

private theorem eventually_position_pos {p : ℕ → Site} {a : ℝ × ℝ}
    (hp : Tendsto (fun N ↦ scaledWalkSite N (p N)) atTop (𝓝 a)) (ha : 0 < a.1) :
    ∀ᶠ N in atTop, 0 < position (p N) := by
  have hp' := (continuous_fst.tendsto a).comp hp
  filter_upwards [Filter.Tendsto.eventually_lt tendsto_const_nhds hp' ha] with N hN
  change 0 < (position (p N) : ℝ) / Real.sqrt N at hN
  have hpos : 0 < (position (p N) : ℝ) := by
    by_contra! h
    exact (not_le_of_gt hN) (div_nonpos_of_nonpos_of_nonneg h (Real.sqrt_nonneg _))
  exact_mod_cast hpos

private theorem eventually_position_neg {p : ℕ → Site} {a : ℝ × ℝ}
    (hp : Tendsto (fun N ↦ scaledWalkSite N (p N)) atTop (𝓝 a)) (ha : a.1 < 0) :
    ∀ᶠ N in atTop, position (p N) < 0 := by
  have hp' := (continuous_fst.tendsto a).comp hp
  filter_upwards [Filter.Tendsto.eventually_lt hp' tendsto_const_nhds ha] with N hN
  change (position (p N) : ℝ) / Real.sqrt N < 0 at hN
  have hneg : (position (p N) : ℝ) < 0 := by
    by_contra! h
    exact (not_le_of_gt hN) (div_nonneg h (Real.sqrt_nonneg _))
  exact_mod_cast hneg

private theorem walkContinuumKernel_eq_zero_of_neg_end {kind : WalkKind} {α d x y : ℝ}
    (hkind : kind ≠ .full) (hy : y < 0) : walkContinuumKernel kind α d x y = 0 := by
  cases kind with
  | full => exact (hkind rfl).elim
  | killed | reflected =>
    simp only [walkContinuumKernel, halfLineChainKernel, not_le.mpr hy, and_false, ite_false]

private theorem kernelChain_eq_zero_of_neg_mark {k : ℕ} {kind : WalkKind} {α : ℝ}
    {a b : ℝ × ℝ} {z : Fin k → ℝ × ℝ} (hkind : kind ≠ .full) (i : Fin k) (hi : (z i).1 < 0) :
    kernelChain (walkContinuumKernel kind α) k a b z = 0 := by
  induction k generalizing a with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [kernelChain]
    split_ifs with ht
    · refine Fin.cases (fun hi₀ ↦ ?_) (fun j hj ↦ ?_) i hi
      · rw [walkContinuumKernel_eq_zero_of_neg_end hkind hi₀, zero_mul]
      · rw [ih (a := z 0) j hj, mul_zero]
    · rfl

/-- Pointwise convergence off the time-equality hyperplanes and the wall. -/
theorem tendsto_walkCellKernel_of_generic_tuple {k : ℕ} (kind : WalkKind) (α : ℝ)
    {p q : ℕ → Site} {a b : ℝ × ℝ} (hab : a.2 < b.2)
    (hp : Tendsto (fun N ↦ scaledWalkSite N (p N)) atTop (𝓝 a))
    (hq : Tendsto (fun N ↦ scaledWalkSite N (q N)) atTop (𝓝 b))
    (ha : walkSpatialDomain kind a.1) (hb : walkSpatialDomain kind b.1)
    (hclosed : ∀ᶠ N in atTop,
      walkSpatialDomain kind (position (p N)) ∧ walkSpatialDomain kind (position (q N)))
    {z : Fin k → ℝ × ℝ} (htDistinct : Function.Injective (fun i ↦ (z i).2))
    (htNe : ∀ i, (z i).2 ≠ a.2 ∧ (z i).2 ≠ b.2)
    (hxNe : ∀ i, (z i).1 ≠ 0) :
    Tendsto (fun N ↦ walkCellKernel N kind (walkDiffusiveTilt α N) (p N) (q N) k
      (fun i ↦ (z i).swap)) atTop (𝓝 (kernelChain (walkContinuumKernel kind α) k a b z)) := by
  classical
  let v (N : ℕ) (i : Fin k) := containingWalkSite N (z i).swap
  have hv (i : Fin k) : Tendsto (fun N ↦ scaledWalkSite N (v N i)) atTop (𝓝 (z i)) :=
    tendsto_containingWalkSite (z i)
  have hCell : ∀ᶠ N in atTop,
      walkCellKernel N kind (walkDiffusiveTilt α N) (p N) (q N) k (fun i ↦ (z i).swap) =
        if v N ∈ walkKernelTuples kind (p N) (q N) k then
          walkTupleKernel N kind (walkDiffusiveTilt α N) (p N) (q N) (v N) else 0 := by
    exact (eventually_gt_atTop (0 : ℕ)).mono fun N hN ↦ walkCellKernel_eq_on_productNoiseCell hN
      kind _ (p N) (q N) (v N) (fun i _ ↦ mem_noiseCell_containingWalkSite hN (z i).swap)
  have hzero (hN : ∀ᶠ N in atTop, v N ∉ walkKernelTuples kind (p N) (q N) k)
      (hK : kernelChain (walkContinuumKernel kind α) k a b z = 0) :
      Tendsto (fun N ↦ walkCellKernel N kind (walkDiffusiveTilt α N) (p N) (q N) k
        (fun i ↦ (z i).swap)) atTop (𝓝 (kernelChain (walkContinuumKernel kind α) k a b z)) := by
    rw [hK]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hCell, hN] with N hC hN
    rw [hC, ite_eq_right hN]
  by_cases hmono : StrictMono (fun i ↦ (z i).2)
  · by_cases hwin : ∀ i, (z i).2 ∈ Ioo a.2 b.2
    · by_cases hspace : ∀ i, kind = .full ∨ 0 < (z i).1
      · have hmark (i : Fin k) : ∀ᶠ N in atTop, walkNoiseMark kind (v N i) := by
          rcases hspace i with rfl | hpos
          · exact Eventually.of_forall fun _ ↦ trivial
          · have h := eventually_position_pos (hv i) hpos
            cases kind with
            | full => exact Eventually.of_forall fun _ ↦ trivial
            | killed | reflected => exact h
        have hmarks := eventually_all.mpr hmark
        have hlimit := tendsto_walkTupleKernel_diffusive kind α hab hmono hwin hp hq hv ha hb
          (fun i ↦ (hspace i).imp_right le_of_lt) hclosed hmarks
        have htimes : ∀ᶠ N in atTop, StrictMono (fun i ↦ time (v N i)) := by
          refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
          by_cases hij : i < j
          · exact (eventually_time_lt (hv i) (hv j) (hmono hij)).mono fun _ h _ ↦ h
          · exact Eventually.of_forall fun _ h ↦ (hij h).elim
        have hwindow : ∀ᶠ N in atTop, ∀ i, time (p N) ≤ time (v N i) ∧ time (v N i) < time (q N) :=
          eventually_all.mpr fun i ↦ ((eventually_time_lt hp (hv i) (hwin i).1).and
            (eventually_time_lt (hv i) hq (hwin i).2)).mono fun _ h ↦ ⟨h.1.le, h.2⟩
        refine hlimit.congr' ?_
        filter_upwards [hCell, htimes, hwindow, hmarks,
          eventually_time_lt hp hq hab] with N hC hT hW hM hPQ
        rw [hC]
        by_cases hV : v N ∈ walkKernelTuples kind (p N) (q N) k
        · rw [ite_eq_left hV]
        · rw [ite_eq_right hV]
          exact walkTupleKernel_eq_zero_of_notMem_walkKernelTuples kind _ hPQ.le (v N) hT
            (fun i ↦ ⟨(hW i).1, (hW i).2, hM i⟩) hV
      · push Not at hspace
        obtain ⟨i, hkind, hle⟩ := hspace
        have hneg : (z i).1 < 0 := lt_of_le_of_ne hle (hxNe i)
        refine hzero ((eventually_position_neg (hv i) hneg).mono fun N hN hTuple ↦ ?_)
          (kernelChain_eq_zero_of_neg_mark hkind i hneg)
        have hi := (mem_walkKernelTuples.mp hTuple).2.2 i |>.2.2
        exact (not_le_of_gt hN) ((spatialDomain_of_noiseMark hi).resolve_left hkind)
    · have hK : kernelChain (walkContinuumKernel kind α) k a b z = 0 := by
        by_contra h
        exact hwin (kernelChain_nonzero_timeOrder h).2
      simp only [mem_Ioo, not_forall, not_and_or] at hwin
      obtain ⟨i, htime⟩ := hwin
      rcases htime with hs | ht
      · have ht := eventually_time_lt (hv i) hp (lt_of_le_of_ne (le_of_not_gt hs) (htNe i).1)
        exact hzero (ht.mono fun _ hN hv' ↦ (not_le_of_gt hN) ((mem_walkKernelTuples.mp hv').2.2 i).1) hK
      · have hs := eventually_time_lt hq (hv i) (lt_of_le_of_ne (le_of_not_gt ht) (htNe i).2.symm)
        exact hzero (hs.mono fun _ hN hv' ↦ (not_lt_of_ge hN.le) ((mem_walkKernelTuples.mp hv').2.2 i).2.1) hK
  · have hK : kernelChain (walkContinuumKernel kind α) k a b z = 0 := by
      by_contra h
      exact hmono (kernelChain_nonzero_timeOrder h).1
    unfold StrictMono at hmono
    push Not at hmono
    obtain ⟨i, j, hij, hle⟩ := hmono
    have hlt : (z j).2 < (z i).2 := lt_of_le_of_ne hle (fun he ↦ hij.ne (htDistinct he.symm))
    exact hzero ((eventually_time_lt (hv j) (hv i) hlt).mono fun _ hN hv' ↦
      (not_lt_of_ge hN.le) ((mem_walkKernelTuples.mp hv').2.1 hij)) hK

private theorem ae_coordinate_snd_ne (k : ℕ) (t : ℝ) :
    ∀ᵐ z : Fin k → ℝ × ℝ ∂volume, ∀ i, (z i).2 ≠ t := by
  rw [ae_all_iff]
  intro i
  have ht : ∀ᵐ u : ℝ ∂volume, u ≠ t := by simp [ae_iff, measure_singleton]
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin k ↦ (volume : Measure (ℝ × ℝ))) i).ae
    (Measure.quasiMeasurePreserving_snd.ae ht)

private theorem ae_coordinate_fst_ne_zero (k : ℕ) :
    ∀ᵐ z : Fin k → ℝ × ℝ ∂volume, ∀ i, (z i).1 ≠ 0 := by
  rw [ae_all_iff]
  intro i
  have ht : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by simp [ae_iff, measure_singleton]
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin k ↦ (volume : Measure (ℝ × ℝ))) i).ae
    (Measure.quasiMeasurePreserving_fst.ae ht)

/-- The cellwise deterministic chain in (2.17) converges almost everywhere to
the continuum deterministic SHE chain, with both lattice endpoints moving. -/
theorem ae_tendsto_walkCellKernel {k : ℕ} (kind : WalkKind) (α : ℝ)
    {p q : ℕ → Site} {a b : ℝ × ℝ} (hab : a.2 < b.2)
    (hp : Tendsto (fun N ↦ scaledWalkSite N (p N)) atTop (𝓝 a))
    (hq : Tendsto (fun N ↦ scaledWalkSite N (q N)) atTop (𝓝 b))
    (ha : walkSpatialDomain kind a.1) (hb : walkSpatialDomain kind b.1)
    (hclosed : ∀ᶠ N in atTop,
      walkSpatialDomain kind (position (p N)) ∧ walkSpatialDomain kind (position (q N))) :
    ∀ᵐ z : Fin k → ℝ × ℝ ∂volume,
      Tendsto (fun N ↦ walkCellKernel N kind (walkDiffusiveTilt α N) (p N) (q N) k
        (fun i ↦ (z i).swap)) atTop (𝓝 (kernelChain (walkContinuumKernel kind α) k a b z)) := by
  filter_upwards [ae_injective_timeCoordinates k, ae_coordinate_snd_ne k a.2,
    ae_coordinate_snd_ne k b.2, ae_coordinate_fst_ne_zero k] with z hinj hs ht hx
  exact tendsto_walkCellKernel_of_generic_tuple kind α hab hp hq ha hb hclosed hinj
    (fun i ↦ ⟨hs i, ht i⟩) hx

/-- A uniform strictly positive separation of all ordered times including the
endpoints. -/
@[expose] def separatedWalkTimes {k : ℕ} (δ : ℝ) (a b : ℝ × ℝ) (z : Fin k → ℝ × ℝ) : Prop :=
  a.2 + δ ≤ b.2 ∧
    (∀ i, a.2 + δ ≤ (z i).2 ∧ (z i).2 + δ ≤ b.2) ∧
    ∀ ⦃i j⦄, i < j → (z i).2 + δ ≤ (z j).2

private abbrev PairCondition {k : ℕ} (P : Site → Site → Prop) (p q : Site) (v : Fin k → Site) :=
  P p q ∧ (∀ i, P p (v i) ∧ P (v i) q) ∧ ∀ ⦃i j⦄, i < j → P (v i) (v j)

theorem abs_scaled_time_error_mem_cell {N : ℕ} {v : Site} {x : ℝ × ℝ}
    (hx : x ∈ noiseCell N (time v) (position v)) :
    |(scaledWalkSite N v).2 - x.1| ≤ 1 / (N : ℝ) := by
  have h₁ := hx.1.1
  have h₂ := hx.1.2
  rw [add_div] at h₂
  rw [scaledWalkSite, abs_le]
  exact ⟨by linarith, by linarith [show 0 ≤ 1 / (N : ℝ) by positivity]⟩

private theorem stepCount_bounds_of_close_times {N : ℕ} {δ L s t : ℝ} {p q : Site}
    (hN : 0 < (N : ℝ)) (hδ : 0 < δ) (hst : s + δ ≤ t) (hL : t - s ≤ L)
    (hp : |(scaledWalkSite N p).2 - s| ≤ δ / 4)
    (hq : |(scaledWalkSite N q).2 - t| ≤ δ / 4) :
    0 < stepCount p q ∧ δ / 2 * N ≤ (stepCount p q : ℝ) ∧ (stepCount p q : ℝ) ≤ (L + δ) * N := by
  change |(time p : ℝ) / N - s| ≤ δ / 4 at hp
  change |(time q : ℝ) / N - t| ≤ δ / 4 at hq
  rw [abs_le] at hp hq
  have hlo : δ / 2 ≤ ((time q : ℝ) - time p) / N := by rw [sub_div]; linarith
  have hhi : ((time q : ℝ) - time p) / N ≤ L + δ := by rw [sub_div]; linarith
  have hpq' : (time p : ℝ) < time q := sub_pos.mp
    ((mul_pos (by positivity : (0 : ℝ) < δ / 2) hN).trans_le ((le_div_iff₀ hN).mp hlo))
  have hpq : time p < time q := by exact_mod_cast hpq'
  have heq : (stepCount p q : ℝ) = (time q : ℝ) - time p := by
    exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.mpr hpq.le))
  have hn' : (0 : ℝ) < (stepCount p q : ℝ) := heq ▸ sub_pos.mpr hpq'
  exact ⟨by exact_mod_cast hn', heq ▸ (le_div_iff₀ hN).mp hlo, heq ▸ (div_le_iff₀ hN).mp hhi⟩


private noncomputable def markSpatialEnergy : (k : ℕ) → ℝ → (Fin k → ℝ × ℝ) → ℝ
  | 0, _, _ => 0
  | k + 1, x, z => ((z 0).1 - x) ^ 2 + markSpatialEnergy k (z 0).1 (z ∘ Fin.succ)

private theorem markSpatialEnergy_nonneg (k : ℕ) (x : ℝ) (z : Fin k → ℝ × ℝ) :
    0 ≤ markSpatialEnergy k x z := by
  induction k generalizing x with
  | zero => exact le_rfl
  | succ k ih =>
    rw [markSpatialEnergy]
    exact add_nonneg (sq_nonneg _) (ih _ _)

private def energyComparison : ℕ → ℝ
  | 0 => 1
  | k + 1 => 2 * energyComparison k + (2 * k + 1)

private theorem energyComparison_pos (k : ℕ) : 0 < energyComparison k := by
  induction k with
  | zero => norm_num [energyComparison]
  | succ k ih =>
    rw [energyComparison]
    positivity

private theorem sum_sq_displacement_le_energy (k : ℕ) (x : ℝ) (z : Fin k → ℝ × ℝ) :
    (∑ i, ((z i).1 - x) ^ 2) ≤ energyComparison k * markSpatialEnergy k x z := by
  induction k generalizing x with
  | zero => simp [markSpatialEnergy]
  | succ k ih =>
    rw [Fin.sum_univ_succ, markSpatialEnergy, energyComparison]
    have hterm (i : Fin k) : ((z i.succ).1 - x) ^ 2 ≤
        2 * ((z i.succ).1 - (z 0).1) ^ 2 + 2 * ((z 0).1 - x) ^ 2 := by
      nlinarith [sq_nonneg ((z i.succ).1 - 2 * (z 0).1 + x)]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    have htail := ih (z 0).1 (z ∘ Fin.succ)
    simp only [Function.comp_def] at htail
    have h₁ := mul_nonneg (energyComparison_pos k).le (sq_nonneg ((z 0).1 - x))
    have h₂ := mul_nonneg (by positivity : 0 ≤ (2 : ℝ) * k + 1)
      (markSpatialEnergy_nonneg k (z 0).1 (z ∘ Fin.succ))
    simp only [Function.comp_def] at h₂ ⊢
    have htail₂ := mul_le_mul_of_nonneg_left htail (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith only [hsum, htail₂, h₁, h₂]

private theorem abs_walkTupleKernel_le_exp_energy {k N : ℕ}
    (kind : WalkKind) (m D c : ℝ) (hD : 0 ≤ D) (hc : 0 ≤ c)
    (P : Site → Site → Prop) (S : Site → ℝ → Prop)
    (hbulk : ∀ ⦃u w x y⦄, P u w → S u x → S w y → |(Real.sqrt N / 2) *
      walkModelTransition kind m (stepCount u w) (position u) (position w)| ≤
      D * Real.exp (-c * (y - x) ^ 2))
    (hterminal : ∀ ⦃u w x y⦄, P u w → S u x → S w y → |walkModelEndpointFactor N kind w *
      walkModelTransition kind m (stepCount u w) (position u) (position w)| ≤
      D * Real.exp (-c * (y - x) ^ 2))
    {p q : Site} {v : Fin k → Site} {x y : ℝ} {z : Fin k → ℝ × ℝ}
    (hP : PairCondition P p q v) (hp : S p x) (hq : S q y) (hz : ∀ i, S (v i) (z i).1) :
    |walkTupleKernel N kind m p q v| ≤ D ^ (k + 1) * Real.exp (-c * markSpatialEnergy k x z) := by
  induction k generalizing p x with
  | zero =>
    rw [walkTupleKernel_zero, markSpatialEnergy, mul_zero, Real.exp_zero, mul_one, Nat.zero_add, pow_one]
    exact (hterminal hP.1 hp hq).trans
      (mul_le_of_le_one_right hD (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sq_nonneg _))))
  | succ k ih =>
    have htail : PairCondition P (v 0) q (v ∘ Fin.succ) := by
      refine ⟨(hP.2.1 0).2, fun i ↦ ⟨hP.2.2 (Fin.succ_pos i), (hP.2.1 i.succ).2⟩,
        fun i j hij ↦ hP.2.2 (Fin.succ_lt_succ_iff.mpr hij)⟩
    rw [walkTupleKernel_succ, abs_mul, markSpatialEnergy, pow_succ']
    calc
      _ ≤ (D * Real.exp (-c * ((z 0).1 - x) ^ 2)) *
          (D ^ (k + 1) * Real.exp (-c * markSpatialEnergy k (z 0).1 (z ∘ Fin.succ))) :=
        mul_le_mul (hbulk (hP.2.1 0).1 hp (hz 0)) (ih htail (hz 0) (fun i ↦ hz i.succ))
          (abs_nonneg _) (mul_nonneg hD (Real.exp_nonneg _))
      _ = _ := by rw [mul_add, Real.exp_add]; ring
/-- With continuum time gaps bounded below, the cellwise chains have a
uniform product Gaussian envelope in the spatial coordinates. -/
theorem eventually_abs_walkCellKernel_le_spatialGaussian {k : ℕ} (kind : WalkKind) (α : ℝ)
    {p q : ℕ → Site} {a b : ℝ × ℝ} (hab : a.2 < b.2)
    (hp : Tendsto (fun N ↦ scaledWalkSite N (p N)) atTop (𝓝 a))
    (hq : Tendsto (fun N ↦ scaledWalkSite N (q N)) atTop (𝓝 b))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N in atTop, ∀ z : Fin k → ℝ × ℝ,
      separatedWalkTimes δ a b z →
      |walkCellKernel N kind (walkDiffusiveTilt α N) (p N) (q N) k (fun i ↦ (z i).swap)| ≤
        C * Real.exp (-c * ∑ i, ((z i).1 - a.1) ^ 2) := by
  classical
  let A := α - 1 / 2
  let L := b.2 - a.2
  obtain ⟨G, hG, hgauss⟩ := walkModelTransition_le_gaussian A (T := L + δ)
    (by dsimp [L]; linarith)
  let T := L + δ
  have hT : 0 < T := by dsimp [T, L]; linarith
  let B := G / Real.sqrt (δ / 2)
  have hB : 0 < B := div_pos hG (Real.sqrt_pos.2 (by positivity))
  let D := B * Real.exp (1 / T)
  have hD : 0 < D := mul_pos hB (Real.exp_pos _)
  let c := 1 / (8 * T)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨D ^ (k + 1), c / energyComparison k, pow_pos hD _, div_pos hc (energyComparison_pos k), ?_⟩
  have hP := (continuous_snd.tendsto a).comp hp
  have hQ := (continuous_snd.tendsto b).comp hq
  have hpa : ∀ᶠ N in atTop, |(scaledWalkSite N (p N)).2 - a.2| ≤ δ / 4 := by
    have hzero : Tendsto (fun N ↦ (scaledWalkSite N (p N)).2 - a.2) atTop (𝓝 0) := by
      simpa only [sub_self, Function.comp_def] using hP.sub (tendsto_const_nhds (x := a.2))
    exact ((continuous_abs.tendsto 0).comp hzero).eventually_le_const (by simpa using (show 0 < δ / 4 by positivity))
  have hqb : ∀ᶠ N in atTop, |(scaledWalkSite N (q N)).2 - b.2| ≤ δ / 4 := by
    have hzero : Tendsto (fun N ↦ (scaledWalkSite N (q N)).2 - b.2) atTop (𝓝 0) := by
      simpa only [sub_self, Function.comp_def] using hQ.sub (tendsto_const_nhds (x := b.2))
    exact ((continuous_abs.tendsto 0).comp hzero).eventually_le_const (by simpa using (show 0 < δ / 4 by positivity))
  have hsmall : ∀ᶠ N : ℕ in atTop, 1 / (N : ℝ) ≤ δ / 4 :=
    (tendsto_natCast_atTop_atTop.const_div_atTop (1 : ℝ)).eventually_le_const (by positivity)
  have hlarge : ∀ᶠ N : ℕ in atTop, 2 * |A| ≤ Real.sqrt N :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 * |A|)
  have hsmallX : ∀ᶠ N : ℕ in atTop, 2 / Real.sqrt (N : ℝ) ≤ 1 :=
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop
      (2 : ℝ)).eventually_le_const (by norm_num)
  have nearX {r : ℕ → Site} {w : ℝ × ℝ}
      (hr : Tendsto (fun N ↦ scaledWalkSite N (r N)) atTop (𝓝 w)) :
      ∀ᶠ N in atTop, |(scaledWalkSite N (r N)).1 - w.1| ≤ 1 := by
    have hfst := (continuous_fst.tendsto w).comp hr
    have hzero : Tendsto (fun N ↦ (scaledWalkSite N (r N)).1 - w.1) atTop (𝓝 0) := by
      simpa only [sub_self, Function.comp_def] using hfst.sub (tendsto_const_nhds (x := w.1))
    exact ((continuous_abs.tendsto 0).comp hzero).eventually_le_const (by norm_num)
  filter_upwards [hpa, hqb, hsmall, hlarge, eventually_gt_atTop (0 : ℕ), hsmallX, nearX hp,
    nearX hq] with N ha hb hmesh hA hN hmeshX haX hbX z hz
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  let v (i : Fin k) := containingWalkSite N (z i).swap
  have hm (i : Fin k) : (z i).swap ∈ noiseCell N (time (v i)) (position (v i)) :=
    mem_noiseCell_containingWalkSite hN (z i).swap
  have hv (i : Fin k) : |(scaledWalkSite N (v i)).2 - (z i).2| ≤ δ / 4 :=
    (abs_scaled_time_error_mem_cell (hm i)).trans hmesh
  let P (u w : Site) := 0 < stepCount u w ∧ δ / 2 * N ≤ (stepCount u w : ℝ) ∧
    (stepCount u w : ℝ) ≤ (L + δ) * N
  have hPq : PairCondition P (p N) (q N) v := by
    refine ⟨stepCount_bounds_of_close_times hN' hδ hz.1 le_rfl ha hb, ?_, ?_⟩
    · intro i
      exact ⟨stepCount_bounds_of_close_times hN' hδ (hz.2.1 i).1
          (by dsimp [L]; linarith [(hz.2.1 i).2]) ha (hv i),
        stepCount_bounds_of_close_times hN' hδ (hz.2.1 i).2
          (by dsimp [L]; linarith [(hz.2.1 i).1]) (hv i) hb⟩
    · intro i j hij
      exact stepCount_bounds_of_close_times hN' hδ (hz.2.2 hij)
        (by dsimp [L]; linarith [(hz.2.1 i).1, (hz.2.1 j).2]) (hv i) (hv j)
  have htilt : 0 ≤ walkDiffusiveTilt α N := by
    unfold walkDiffusiveTilt
    exact div_nonneg (Real.sqrt_nonneg _) (by dsimp [A] at hA; linarith [neg_abs_le (α - 1 / 2), abs_nonneg (α - 1 / 2)])
  let S (u : Site) (x : ℝ) := |(scaledWalkSite N u).1 - x| ≤ 1
  have hs (i : Fin k) : S (v i) (z i).1 := by
    have hlo := (hm i).2.1
    have hhi := (hm i).2.2
    rw [add_div] at hhi
    simp only [Prod.snd_swap] at hlo hhi
    change |(position (v i) : ℝ) / Real.sqrt N - (z i).1| ≤ 1
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hleg {u w : Site} (hP : P u w) {x y f : ℝ} (hx : S u x) (hy : S w y)
      (hf₀ : 0 ≤ f) (hfN : f ≤ Real.sqrt N) :
      |f * walkModelTransition kind (walkDiffusiveTilt α N) (stepCount u w) (position u) (position w)| ≤
        D * Real.exp (-c * (y - x) ^ 2) := by
    let d := stepCount u w
    let K := walkModelTransition kind (walkDiffusiveTilt α N) d (position u) (position w)
    let g : ℝ := (position w : ℝ) - position u
    let g' : ℝ := g / Real.sqrt N
    have hK₀ : 0 ≤ K := walkModelTransition_nonneg htilt kind d _ _
    have hd : 0 < (d : ℝ) := by exact_mod_cast hP.1
    have hK : K ≤ G / Real.sqrt d * Real.exp (-g ^ 2 / (4 * d)) := by
      simpa only [g, K, walkDiffusiveTilt, A, Int.cast_sub] using hgauss N d hN hA hP.1 hP.2.2 kind (position u) (position w)
    have hroot := Real.sqrt_le_sqrt hP.2.1
    rw [Real.sqrt_mul (by positivity : 0 ≤ δ / 2)] at hroot
    have hratio : Real.sqrt N / Real.sqrt d ≤ (Real.sqrt (δ / 2))⁻¹ := by
      apply (div_le_iff₀ (Real.sqrt_pos.2 hd)).2
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ (Real.sqrt_pos.2 (by positivity))).2 (by linarith only [hroot])
    have hsize : Real.sqrt N * (G / Real.sqrt d) ≤ B := by
      calc
        _ = G * (Real.sqrt N / Real.sqrt d) := by ring
        _ ≤ B := by simpa only [B, div_eq_mul_inv] using mul_le_mul_of_nonneg_left hratio hG.le
    have hexp : -g ^ 2 / (4 * d) ≤ -(g' ^ 2) / (4 * T) := by
      have hsqrt : Real.sqrt (N : ℝ) ^ 2 = N := Real.sq_sqrt hN'.le
      dsimp [g']
      rw [div_pow, hsqrt, ← neg_div, div_div]
      have hdenom : 4 * (d : ℝ) ≤ N * (4 * T) := by
        calc
          _ ≤ 4 * (T * N) := mul_le_mul_of_nonneg_left hP.2.2 (by norm_num)
          _ = _ := by ring
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg g) (by positivity) hdenom
    have hxy : (y - x) ^ 2 ≤ 2 * (g' ^ 2) + 8 := by
      change |(position u : ℝ) / Real.sqrt N - x| ≤ 1 at hx
      change |(position w : ℝ) / Real.sqrt N - y| ≤ 1 at hy
      have he : |g' - (y - x)| ≤ 2 := by
        unfold g' g
        rw [sub_div]
        rw [abs_le] at hx hy ⊢
        exact ⟨by linarith, by linarith⟩
      have he₂ : (g' - (y - x)) ^ 2 ≤ 4 := by
        simpa only [sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using
          pow_le_pow_left₀ (abs_nonneg _) he 2
      nlinarith only [he₂, sq_nonneg (2 * g' - (y - x))]
    have hexp' : -(g' ^ 2) / (4 * T) ≤ 1 / T - c * (y - x) ^ 2 := by
      dsimp [c]
      field_simp [hT.ne']
      linarith
    change |f * K| ≤ _
    calc
      |f * K| = f * K := abs_of_nonneg (mul_nonneg hf₀ hK₀)
      _ ≤ Real.sqrt N * (G / Real.sqrt d * Real.exp (-g ^ 2 / (4 * d))) :=
        mul_le_mul hfN hK hK₀ (Real.sqrt_nonneg _)
      _ = Real.sqrt N * (G / Real.sqrt d) * Real.exp (-g ^ 2 / (4 * d)) := by ring
      _ ≤ B * Real.exp (1 / T - c * (y - x) ^ 2) := by
        exact mul_le_mul hsize (Real.exp_le_exp.mpr (hexp.trans hexp')) (Real.exp_nonneg _) hB.le
      _ = D * Real.exp (-c * (y - x) ^ 2) := by
        rw [sub_eq_add_neg, Real.exp_add, neg_mul]; dsimp only [D]; rw [mul_assoc]
  have htuple := abs_walkTupleKernel_le_exp_energy kind (walkDiffusiveTilt α N) D c hD.le hc.le P S
    (fun _ _ _ _ h h₁ h₂ ↦ hleg h h₁ h₂ (by positivity)
      (by linarith [Real.sqrt_nonneg (N : ℝ)]))
    (fun _ w _ _ h h₁ h₂ ↦ hleg h h₁ h₂ (by rw [walkModelEndpointFactor]; split <;> positivity)
      (by rw [walkModelEndpointFactor]; split <;> linarith [Real.sqrt_nonneg (N : ℝ)]))
    hPq haX hbX hs
  rw [walkCellKernel_eq_on_productNoiseCell hN kind _ (p N) (q N) v (fun i _ ↦ hm i)]
  split_ifs
  · refine htuple.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hD.le _))
    have hh := (div_le_iff₀ (energyComparison_pos k)).2
      (by rw [mul_comm]; exact sum_sq_displacement_le_energy k a.1 z :
        (∑ i, ((z i).1 - a.1) ^ 2) ≤ markSpatialEnergy k a.1 z * energyComparison k)
    have hh' := mul_le_mul_of_nonneg_left hh hc.le
    linarith only [show c / energyComparison k * (∑ i, ((z i).1 - a.1) ^ 2) ≤
        c * markSpatialEnergy k a.1 z by simpa only [div_mul_eq_mul_div, mul_div_assoc] using hh']
  · rw [abs_zero]
    exact mul_nonneg (pow_nonneg hD.le _) (Real.exp_nonneg _)

/-- The entire region of separated insertion times is measurable, with no
restriction on the spatial coordinates. -/
theorem measurableSet_separatedWalkTimes {k : ℕ} (δ : ℝ) (a b : ℝ × ℝ) :
    MeasurableSet {z : Fin k → ℝ × ℝ | separatedWalkTimes δ a b z} := by
  let τ (i : Fin k) (z : Fin k → ℝ × ℝ) := (z i).2
  have hτ (i : Fin k) : Measurable (τ i) := (measurable_pi_apply i).snd
  have heq : {z : Fin k → ℝ × ℝ | separatedWalkTimes δ a b z} =
      {z | a.2 + δ ≤ b.2} ∩
        (⋂ i, {z | a.2 + δ ≤ τ i z ∧ τ i z + δ ≤ b.2}) ∩
        (⋂ i, ⋂ j, ⋂ (_ : i < j), {z | τ i z + δ ≤ τ j z}) := by
    ext z
    simp only [separatedWalkTimes, mem_ofPred_eq, mem_inter_iff, mem_iInter, τ, and_assoc]
  rw [heq]
  exact ((MeasurableSet.const _).inter (MeasurableSet.iInter fun i ↦
    (measurableSet_le measurable_const (hτ i)).inter
      (measurableSet_le ((hτ i).add_const δ) measurable_const))).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le ((hτ i).add_const δ) (hτ j))

/-- Away from short gaps, the Gaussian envelope controls the spatial tails and
gives squared-integral convergence over the whole separated-time region. -/
theorem tendsto_setIntegral_sq_sub_walkCellKernel_on_separatedTimes {k : ℕ}
    (kind : WalkKind) (α : ℝ) {p q : ℕ → Site} {a b : ℝ × ℝ} (hab : a.2 < b.2)
    (hp : Tendsto (fun N ↦ scaledWalkSite N (p N)) atTop (𝓝 a))
    (hq : Tendsto (fun N ↦ scaledWalkSite N (q N)) atTop (𝓝 b))
    (ha : walkSpatialDomain kind a.1) (hb : walkSpatialDomain kind b.1)
    (hclosed : ∀ᶠ N in atTop,
      walkSpatialDomain kind (position (p N)) ∧ walkSpatialDomain kind (position (q N)))
    (H : GaussianKernelBound (walkContinuumKernel kind α) (b.2 - a.2)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N ↦ ∫ z in {z : Fin k → ℝ × ℝ | separatedWalkTimes δ a b z},
      (walkCellKernel N kind (walkDiffusiveTilt α N) (p N) (q N) k (fun i ↦ (z i).swap) -
        kernelChain (walkContinuumKernel kind α) k a b z) ^ 2) atTop (𝓝 0) := by
  let E : Set (Fin k → ℝ × ℝ) := {z | separatedWalkTimes δ a b z}
  let μ := (volume : Measure (Fin k → ℝ × ℝ)).restrict E
  let F (N : ℕ) (z : Fin k → ℝ × ℝ) :=
    walkCellKernel N kind (walkDiffusiveTilt α N) (p N) (q N) k (fun i ↦ (z i).swap)
  let K := kernelChain (walkContinuumKernel kind α) k a b
  have hAE : ∀ᵐ z ∂μ, Tendsto (fun N ↦ F N z) atTop (𝓝 (K z)) :=
    ae_restrict_of_ae (ae_tendsto_walkCellKernel kind α hab hp hq ha hb hclosed)
  obtain ⟨C, c, hC, hc, hbound⟩ := eventually_abs_walkCellKernel_le_spatialGaussian kind α hab hp hq hδ
  let g (z : Fin k → ℝ × ℝ) := C * Real.exp (-c * ∑ i, ((z i).1 - a.1) ^ 2)
  have hmem : ∀ᵐ z ∂μ, z ∈ E := ae_restrict_mem (measurableSet_separatedWalkTimes δ a b)
  have hlimit : ∀ᵐ z ∂μ, |K z| ≤ g z := by
    filter_upwards [hAE, hmem] with z hZ hz
    exact le_of_tendsto hZ.abs (hbound.mono fun _ hN ↦ hN z hz)
  have hInt : Integrable (fun z ↦ (g z + g z) ^ 2) μ := by
    let h (x : ℝ × ℝ) := Real.exp (-(2 * c) * (x.1 - a.1) ^ 2) *
      (Icc a.2 b.2).indicator (fun _ ↦ (1 : ℝ)) x.2
    have htime : Integrable ((Icc a.2 b.2).indicator (fun _ ↦ (1 : ℝ))) (volume : Measure ℝ) :=
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
        measurableSet_Icc
    have hspace : Integrable (fun x : ℝ ↦ Real.exp (-(2 * c) * (x - a.1) ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < 2 * c)).comp_sub_right a.1
    have hh : Integrable h (volume : Measure (ℝ × ℝ)) := hspace.mul_prod htime
    have hprod : Integrable (fun z : Fin k → ℝ × ℝ ↦ (C + C) ^ 2 * ∏ i, h (z i)) volume :=
      (Integrable.fintype_prod fun _ : Fin k ↦ hh).const_mul ((C + C) ^ 2)
    refine hprod.restrict.congr ?_
    filter_upwards [hmem] with z hz
    have ht (i : Fin k) : (z i).2 ∈ Icc a.2 b.2 :=
      ⟨by linarith [(hz.2.1 i).1], by linarith [(hz.2.1 i).2]⟩
    have heq : (∏ i, h (z i)) = Real.exp (-(2 * c) * ∑ i, ((z i).1 - a.1) ^ 2) := by
      rw [Finset.mul_sum, Real.exp_sum]
      apply Finset.prod_congr rfl
      intro i _
      simp only [h, indicator_of_mem (ht i), mul_one]
    dsimp only [g]
    rw [heq, ← add_mul, mul_pow, ← Real.exp_natCast_mul]
    congr 2
    push_cast
    ring
  have hG : MemLp K 2 volume := memLp_kernelChain_of_gaussianKernelBound H hab k
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (F := fun N z ↦ (F N z - K z) ^ (2 : ℕ)) (f := fun _ ↦ (0 : ℝ))
    (fun z ↦ (g z + g z) ^ (2 : ℕ))
    ((eventually_gt_atTop (0 : ℕ)).mono fun N hN ↦ by
      have hf : MemLp (F N) 2 volume :=
        (memLp_walkCellKernel hN kind (walkDiffusiveTilt α N) (p N) (q N) k).comp_measurePreserving
          (measurePreserving_swapNoiseCoordinates k)
      exact (hf.sub hG).integrable_sq.aestronglyMeasurable.restrict)
    (hbound.mono fun N hN ↦ by
      filter_upwards [hlimit, hmem] with z hK hz
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have h := abs_add_le (F N z) (-K z)
      rw [← sub_eq_add_neg, abs_neg] at h
      exact h.trans (add_le_add (hN z hz) hK))
    hInt
    (hAE.mono fun z hz ↦ by simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (hz.sub (tendsto_const_nhds (x := K z))).pow 2)
  simpa only [integral_zero] using hDCT

end HalfSpaceKPZ.Polymer

module

public import HalfSpaceKPZ.Polymer.OrderedArrayLimit
public import HalfSpaceKPZ.Polymer.WalkChaosExpansion
import Mathlib.Data.Int.Interval

/-! # Cellwise walk kernels of the polymer chaos expansion -/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The departure sites eligible for a noise mark after the wall replacement. -/
abbrev walkNoiseMark : WalkKind → Site → Prop
  | .full, _ => True
  | .killed, v => 0 < position v
  | .reflected, v => 0 < position v

instance (kind : WalkKind) (v : Site) : Decidable (walkNoiseMark kind v) := by
  cases kind <;> infer_instance

/-- The one-leg transition in (2.17), with the local-time tilt for the Robin walk. -/
@[expose] noncomputable def walkModelTransition (kind : WalkKind) (m : ℝ) : ℕ → ℤ → ℤ → ℝ :=
  match kind with
  | .full => walkTransitionMass .full
  | .killed => walkTransitionMass .killed
  | .reflected => reflectedTiltedTransition m

/-- The mean-one bulk weight and the deterministic mean at the reflecting wall. -/
@[expose] noncomputable def walkModelMean (kind : WalkKind) (m : ℝ) : Site → ℝ :=
  match kind with
  | .full | .killed => fun _ ↦ 1
  | .reflected => fun v ↦ if position v = 0 then m else 1

@[expose] noncomputable def walkModelEndpointFactor (N : ℕ) (kind : WalkKind) (q : Site) : ℝ :=
  if forcedDeparture kind (position q) then sqrt N else sqrt N / 2

/-- The finite ordered tuples of eligible departure sites in the prefix window. -/
@[expose] noncomputable def walkKernelTuples (kind : WalkKind) (p q : Site) (k : ℕ) : Finset (Fin k → Site) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin k ↦ robinDepartureUniverse p q)).filter fun v ↦
    StrictMono (fun j ↦ time (v j)) ∧
      ∀ j, time p ≤ time (v j) ∧ time (v j) < time q ∧ walkNoiseMark kind (v j)

theorem mem_walkKernelTuples {kind : WalkKind} {p q : Site} {k : ℕ} {v : Fin k → Site} :
    v ∈ walkKernelTuples kind p q k ↔
      (∀ j, v j ∈ robinDepartureUniverse p q) ∧ StrictMono (fun j ↦ time (v j)) ∧
        ∀ j, time p ≤ time (v j) ∧ time (v j) < time q ∧ walkNoiseMark kind (v j) := by
  classical
  simp only [walkKernelTuples, Finset.mem_filter, Fintype.mem_piFinset]

/-- The constant value of (2.17) on its ordered product cell. The intermediate
normalizations use positive-site factors and the endpoint factor uses the
model's terminal coordinate. -/
@[expose] noncomputable def walkTupleKernel {k : ℕ} (N : ℕ) (kind : WalkKind) (m : ℝ) (p q : Site)
    (v : Fin k → Site) : ℝ :=
  let marks := List.ofFn v
  normalizedWalkLegProduct N (walkModelEndpointFactor N kind q) (walkModelTransition kind m)
    (time q - marks.foldl (fun _ u ↦ time u) (time p)).toNat
    (position p) (position q) (relativeMarks (time p) marks)

/-- The discrete kernel in (2.17), with time before space in each coordinate. -/
noncomputable def walkCellKernel (N : ℕ) (kind : WalkKind) (m : ℝ) (p q : Site) (k : ℕ)
    (x : Fin k → ℝ × ℝ) : ℝ :=
  ∑ v ∈ walkKernelTuples kind p q k, (productNoiseCell N v).indicator
    (fun _ ↦ walkTupleKernel N kind m p q v) x

theorem memLp_walkCellKernel {N : ℕ} (hN : 0 < N) (kind : WalkKind) (m : ℝ) (p q : Site) (k : ℕ) :
    MemLp (walkCellKernel N kind m p q k) 2 volume := by
  unfold walkCellKernel
  exact memLp_finsetSum _ fun v _ ↦ memLp_indicator_const 2
    (measurableSet_productNoiseCell N v).nullMeasurableSet _
    (Or.inr (volume_productNoiseCell_ne_top hN v))

theorem walkCellKernel_eq_on_productNoiseCell {N k : ℕ} (hN : 0 < N)
    (kind : WalkKind) (m : ℝ) (p q : Site) (v : Fin k → Site) {x : Fin k → ℝ × ℝ}
    (hx : x ∈ productNoiseCell N v) :
    walkCellKernel N kind m p q k x =
      if v ∈ walkKernelTuples kind p q k then walkTupleKernel N kind m p q v else 0 := by
  classical
  have hother (u : Fin k → Site) (hu : u ≠ v) : x ∉ productNoiseCell N u :=
    disjoint_left.1 (disjoint_productNoiseCell hN hu.symm) hx
  unfold walkCellKernel
  by_cases hv : v ∈ walkKernelTuples kind p q k
  · rw [ite_eq_left hv, Finset.sum_eq_single_of_mem v hv]
    · rw [indicator_of_mem hx]
    · exact fun u _ hu ↦ indicator_of_notMem (hother u hu) _
  · rw [ite_eq_right hv]
    exact Finset.sum_eq_zero fun u hu ↦ indicator_of_notMem
      (hother u (fun h ↦ hv (h ▸ hu))) _

/-- The cell average of the walk kernel equals its constant on each included
product cell. The coefficient is zero on cells outside the ordered support. -/
theorem productNoiseCellCoefficient_walkCellKernel {N k : ℕ} (hN : 0 < N)
    (kind : WalkKind) (m : ℝ) (p q : Site) (v : Fin k → Site) :
    productNoiseCellCoefficient N (walkCellKernel N kind m p q k) v =
      if v ∈ walkKernelTuples kind p q k then
        (noiseCellCoefficient N) ^ k * walkTupleKernel N kind m p q v else 0 := by
  have heq := setIntegral_congr_fun (μ := volume) (measurableSet_productNoiseCell N v)
    (f := walkCellKernel N kind m p q k)
    (g := fun _ ↦ if v ∈ walkKernelTuples kind p q k then walkTupleKernel N kind m p q v else 0)
    (fun _ hx ↦ walkCellKernel_eq_on_productNoiseCell hN kind m p q v hx)
  rw [productNoiseCellCoefficient, heq, setIntegral_const, smul_eq_mul, measureReal_def,
    measureReal_productNoiseCell hN]
  by_cases hv : v ∈ walkKernelTuples kind p q k
  · rw [ite_eq_left hv, ite_eq_left hv]
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hc : 0 < noiseCellCoefficient N := by unfold noiseCellCoefficient; positivity
    field_simp [hc.ne']
  · rw [ite_eq_right hv, ite_eq_right hv, mul_zero, zero_div]

private theorem mem_orderedSimplex_of_mem_walkKernelCell {N k : ℕ} (hN : 0 < N)
    {kind : WalkKind} {p q : Site} {v : Fin k → Site} {x : Fin k → ℝ × ℝ}
    (hv : v ∈ walkKernelTuples kind p q k) (hx : (fun j ↦ (x j).swap) ∈ productNoiseCell N v) :
    x ∈ orderedSimplex k := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  intro i j hij
  have hi' : (x i).2 < ((time (v i) : ℝ) + 1) / N := (hx i (mem_univ i)).1.2
  have hj' : (time (v j) : ℝ) / N ≤ (x j).2 := (hx j (mem_univ j)).1.1
  have ht : time (v i) + 1 ≤ time (v j) := (mem_walkKernelTuples.1 hv).2.1 hij
  have ht' : (time (v i) : ℝ) + 1 ≤ time (v j) := by exact_mod_cast ht
  exact hi'.trans_le ((div_le_div_of_nonneg_right ht' hN'.le).trans hj')

private theorem walkCellKernel_swap_eq_zero_of_notMem_orderedSimplex {N k : ℕ} (hN : 0 < N)
    (kind : WalkKind) (m : ℝ) (p q : Site) {x : Fin k → ℝ × ℝ} (hx : x ∉ orderedSimplex k) :
    walkCellKernel N kind m p q k (fun j ↦ (x j).swap) = 0 := by
  unfold walkCellKernel
  refine Finset.sum_eq_zero fun v hv ↦ indicator_of_notMem ?_ _
  exact fun h ↦ hx (mem_orderedSimplex_of_mem_walkKernelCell hN hv h)

/-- The deterministic kernel (2.17) as a square-integrable test of the ordered
Wiener integral in continuum space-time coordinates. -/
noncomputable def walkOrderedWienerKernel (N : ℕ) (kind : WalkKind) (m : ℝ) (p q : Site)
    (k : ℕ) : OrderedWienerTests k := by
  if hN : 0 < N then
    let f (x : Fin k → ℝ × ℝ) := walkCellKernel N kind m p q k (fun j ↦ (x j).swap)
    have h : MemLp f 2 volume :=
      (memLp_walkCellKernel hN kind m p q k).comp_measurePreserving (measurePreserving_swapNoiseCoordinates k)
    refine ⟨h.toLp f, (mem_supportedL2_iff volume).2 ?_⟩
    refine (ae_restrict_iff' (measurableSet_orderedSimplex k).compl).2 ?_
    filter_upwards [h.coeFn_toLp] with x hx hnot
    exact hx.trans (walkCellKernel_swap_eq_zero_of_notMem_orderedSimplex hN kind m p q hnot)
  else exact 0

theorem orderedKernelOnCells_walkOrderedWienerKernel {N : ℕ} (hN : 0 < N)
    (kind : WalkKind) (m : ℝ) (p q : Site) (k : ℕ) :
    orderedKernelOnCells (walkOrderedWienerKernel N kind m p q k) =ᵐ[volume] walkCellKernel N kind m p q k := by
  let f (x : Fin k → ℝ × ℝ) := walkCellKernel N kind m p q k (fun j ↦ (x j).swap)
  have h : MemLp f 2 volume :=
    (memLp_walkCellKernel hN kind m p q k).comp_measurePreserving (measurePreserving_swapNoiseCoordinates k)
  have heq := (measurePreserving_swapNoiseCoordinates k).quasiMeasurePreserving.ae_eq_comp h.coeFn_toLp
  filter_upwards [heq] with x hx
  unfold orderedKernelOnCells walkOrderedWienerKernel
  rw [dite_eq_left hN]
  exact hx.trans (by simp only [f, Function.comp_apply, Prod.swap_swap])

/-- The normalized mean-wall prefix with the actual coupled bulk field. -/
noncomputable def walkModelPrefix (N : ℕ) (kind : WalkKind) (m : ℝ) (p q : Site)
    (ω : Environment) : ℝ :=
  walkModelEndpointFactor N kind q * walkPrefixExpectation kind
    (fun v ↦ walkModelMean kind m v *
      (1 + if walkNoiseMark kind v then bulkWalkNoiseCoefficient N * bulkNoise N v ω else 0)) p q

theorem walkModelPrefix_eq_discreteChaos (N : ℕ) (kind : WalkKind) (m : ℝ) (p q : Site)
    (ω : Environment) :
    walkModelPrefix N kind m p q ω = walkModelEndpointFactor N kind q *
      discreteChaos (bulkNoise N)
        ((robinDepartureUniverse p q).powerset.filter (fun M ↦ ∀ v ∈ M, walkNoiseMark kind v))
        (fun M ↦ bulkWalkNoiseCoefficient N ^ M.card * walkConstrainedPrefix kind (walkModelMean kind m) p q M)
        ω := by
  unfold walkModelPrefix
  rw [walkPrefixExpectation_scaledNoise_eq_discreteChaos _ _ _ _ _ _ _ _
    (departures_subset_robinDepartureUniverse p q)]

theorem walkModelPrefix_full_eq (N : ℕ) (hN : 0 < N) (m : ℝ) (p q : Site) (ω : Environment) :
    walkModelPrefix N .full m p q ω = bulkLogGammaPrefix .full N p q ω := by
  rw [walkModelPrefix_eq_discreteChaos, bulkLogGammaPrefix_eq_discreteChaos N hN .full p q
    (robinDepartureUniverse p q) (departures_subset_robinDepartureUniverse p q)]
  rfl

theorem walkModelPrefix_killed_eq (N : ℕ) (hN : 0 < N) (m : ℝ) (p q : Site) (ω : Environment) :
    walkModelPrefix N .killed m p q ω = bulkLogGammaPrefix .killed N p q ω := by
  rw [walkModelPrefix_eq_discreteChaos, bulkLogGammaPrefix_eq_discreteChaos N hN .killed p q
    (robinDepartureUniverse p q) (departures_subset_robinDepartureUniverse p q)]
  rfl

theorem walkModelPrefix_reflected_eq (N : ℕ) (hN : 0 < N) (α : ℝ) (p q : Site) (ω : Environment) :
    walkModelPrefix N .reflected (sqrt N / (sqrt N + (α - 1 / 2))) p q ω =
      robinLogGammaMeanWallPrefix N α p q ω := by
  rw [walkModelPrefix_eq_discreteChaos, robinLogGammaMeanWallPrefix_eq_discreteChaos N hN α p q
    (robinDepartureUniverse p q) (departures_subset_robinDepartureUniverse p q)]
  rfl

private theorem length_relativeMarks (r : ℤ) (marks : List Site) :
    (relativeMarks r marks).length = marks.length := by
  induction marks generalizing r with
  | nil => rfl
  | cons u marks ih => simp only [relativeMarks, List.length_cons, ih]

theorem scaled_walkTupleKernel_eq_walkConstrainedPrefix {N k : ℕ} (hN : 0 < N)
    (kind : WalkKind) (m : ℝ) {p q : Site} (hpq : time p ≤ time q)
    {v : Fin k → Site} (hv : v ∈ walkKernelTuples kind p q k) :
    (noiseCellCoefficient N) ^ k * walkTupleKernel N kind m p q v =
      walkModelEndpointFactor N kind q * (bulkWalkNoiseCoefficient N) ^ k *
        walkConstrainedPrefix kind (walkModelMean kind m) p q (Finset.univ.image v) := by
  let marks := List.ofFn v
  have hm : marks.toFinset = Finset.univ.image v := by
    ext u
    simp only [marks, List.mem_toFinset, List.mem_ofFn, Finset.mem_image, Finset.mem_univ, true_and]
  have ht : marks.Pairwise (fun u v ↦ time u < time v) :=
    List.pairwise_ofFn.2 (mem_walkKernelTuples.1 hv).2.1
  have hwin : ∀ u ∈ marks, time p ≤ time u ∧ time u < time q := by
    intro u hu
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu
    have h := (mem_walkKernelTuples.1 hv).2.2 j
    exact ⟨h.1, h.2.1⟩
  have hlen : (relativeMarks (time p) marks).length = k := (length_relativeMarks _ _).trans List.length_ofFn
  have hn := scaled_normalizedWalkLegProduct_eq_noise_coefficients hN (walkModelEndpointFactor N kind q)
    (walkModelTransition kind m) (time q - marks.foldl (fun _ u ↦ time u) (time p)).toNat
    (position p) (position q) (relativeMarks (time p) marks)
  rw [hlen] at hn
  change (noiseCellCoefficient N) ^ k * normalizedWalkLegProduct N _ _
    (time q - marks.foldl (fun _ u ↦ time u) (time p)).toNat
    (position p) (position q) (relativeMarks (time p) marks) = _
  rw [hn, ← hm]
  cases kind with
  | full =>
    rw [walkModelTransition, walkModelMean, walkConstrainedPrefix_one_eq_markedTransition _ hpq ht hwin,
      walkMarkedTransition_eq_walkLegProduct]
  | killed =>
    rw [walkModelTransition, walkModelMean, walkConstrainedPrefix_one_eq_markedTransition _ hpq ht hwin,
      walkMarkedTransition_eq_walkLegProduct]
  | reflected =>
    rw [walkModelTransition, walkModelMean, walkConstrainedPrefix_wall_eq_markedTransition m hpq ht hwin,
      reflectedMarkedTransition_eq_walkLegProduct]

private theorem sum_walkKernelTuples_eq_markSets (kind : WalkKind) (m : ℝ) {p q : Site}
    (hpq : time p ≤ time q) (k : ℕ) (f : Finset Site → ℝ)
    (hzero : ∀ M, walkConstrainedPrefix kind (walkModelMean kind m) p q M = 0 → f M = 0) :
    (∑ v ∈ walkKernelTuples kind p q k, f (Finset.univ.image v)) =
      ∑ M ∈ ((robinDepartureUniverse p q).powersetCard k).filter (fun M ↦ ∀ v ∈ M, walkNoiseMark kind v),
        f M := by
  classical
  let A := walkKernelTuples kind p q k
  let B := ((robinDepartureUniverse p q).powersetCard k).filter (fun M ↦ ∀ v ∈ M, walkNoiseMark kind v)
  let I (v : Fin k → Site) := Finset.univ.image v
  have hmono (v : Fin k → Site) (hv : v ∈ A) : StrictMono (fun j ↦ time (v j)) :=
    (mem_walkKernelTuples.1 hv).2.1
  have hinj (v : Fin k → Site) (hv : v ∈ A) : Function.Injective v :=
    fun _ _ h ↦ (hmono v hv).injective (congrArg time h)
  have hI : Set.InjOn I A :=
    fun u hu v hv h ↦ eq_of_ordered_siteFinsets_eq (hmono u hu) (hmono v hv) h
  rw [← Finset.sum_image hI]
  refine Finset.sum_subset ?_ ?_
  · intro M hM
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hM
    obtain ⟨hU, _, hgood⟩ := mem_walkKernelTuples.1 hv
    refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩
    · intro u hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hu
      exact hU j
    · simpa only [I, Finset.card_univ, Fintype.card_fin] using Finset.card_image_of_injective Finset.univ (hinj v hv)
    · intro u hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hu
      exact (hgood j).2.2
  · intro M hM hnot
    by_contra hne
    have hmass : walkConstrainedPrefix kind (walkModelMean kind m) p q M ≠ 0 :=
      fun h ↦ hne (hzero M h)
    obtain ⟨ht, hwindow⟩ := valid_departureMarks_of_walkConstrainedPrefix_ne_zero kind _ hpq M hmass
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.1 (Finset.mem_filter.1 hM).1
    obtain ⟨v, hmono', he'⟩ := exists_ordered_siteTuple_of_injOn_time M hcard ht
    have hin (j : Fin k) : v j ∈ M := he' ▸ Finset.mem_image_of_mem v (Finset.mem_univ j)
    refine hnot (Finset.mem_image.2 ⟨v, mem_walkKernelTuples.2 ⟨fun j ↦ hsub (hin j), hmono', fun j ↦ ?_⟩, he'⟩)
    exact ⟨(hwindow _ (hin j)).1, (hwindow _ (hin j)).2, (Finset.mem_filter.1 hM).2 _ (hin j)⟩

theorem finiteProductCellChaos_walkOrderedWienerKernel_eq_markSets {N : ℕ} (hN : 0 < N)
    (kind : WalkKind) (m : ℝ) {p q : Site} (hpq : time p ≤ time q) (k : ℕ) (ω : Environment) :
    finiteProductCellChaos N (walkKernelTuples kind p q k)
      (orderedKernelOnCells (walkOrderedWienerKernel N kind m p q k)) ω =
      ∑ M ∈ ((robinDepartureUniverse p q).powersetCard k).filter (fun M ↦ ∀ v ∈ M, walkNoiseMark kind v),
        (walkModelEndpointFactor N kind q * (bulkWalkNoiseCoefficient N) ^ k *
          walkConstrainedPrefix kind (walkModelMean kind m) p q M) * ∏ v ∈ M, bulkNoise N v ω := by
  let A := walkKernelTuples kind p q k
  let f (M : Finset Site) := (walkModelEndpointFactor N kind q * (bulkWalkNoiseCoefficient N) ^ k *
    walkConstrainedPrefix kind (walkModelMean kind m) p q M) * ∏ v ∈ M, bulkNoise N v ω
  calc
    _ = ∑ v ∈ A, f (Finset.univ.image v) := by
      unfold finiteProductCellChaos
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [productNoiseCellCoefficient_congr_ae (orderedKernelOnCells_walkOrderedWienerKernel hN kind m p q k),
        productNoiseCellCoefficient_walkCellKernel hN, ite_eq_left hv,
        scaled_walkTupleKernel_eq_walkConstrainedPrefix hN kind m hpq hv]
      have hmono := (mem_walkKernelTuples.1 hv).2.1
      have hinj : Function.Injective v := fun _ _ h ↦ hmono.injective (congrArg time h)
      simp only [f, Finset.prod_image hinj.injOn]
    _ = _ := sum_walkKernelTuples_eq_markSets kind m hpq k f
      (fun M h ↦ by simp only [f, h, mul_zero, zero_mul])

/-- The finite walk prefix is exactly the chaos expansion (2.18) with the
product-cell kernels (2.17). -/
theorem walkModelPrefix_eq_tsum_finiteProductCellChaos (N : ℕ) (hN : 0 < N)
    (kind : WalkKind) (m : ℝ) (p q : Site) (hpq : time p ≤ time q) (ω : Environment) :
    walkModelPrefix N kind m p q ω =
      ∑' k : ℕ, finiteProductCellChaos N (walkKernelTuples kind p q k)
        (orderedKernelOnCells (walkOrderedWienerKernel N kind m p q k)) ω := by
  classical
  let U := robinDepartureUniverse p q
  let f (k : ℕ) (M : Finset Site) := walkModelEndpointFactor N kind q * (bulkWalkNoiseCoefficient N) ^ k *
    walkConstrainedPrefix kind (walkModelMean kind m) p q M * ∏ v ∈ M, bulkNoise N v ω
  rw [tsum_eq_sum (s := Finset.range (U.card + 1))]
  · rw [walkModelPrefix_eq_discreteChaos]
    simp only [discreteChaos, Finset.mul_sum]
    have hfilter : (∑ M ∈ U.powerset.filter (fun M ↦ ∀ v ∈ M, walkNoiseMark kind v), f M.card M) =
        ∑ k ∈ Finset.range (U.card + 1),
          ∑ M ∈ (U.powersetCard k).filter (fun M ↦ ∀ v ∈ M, walkNoiseMark kind v), f k M := by
      simp only [Finset.sum_filter]
      rw [Finset.powerset_card_biUnion, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun M hM ↦ ?_
        rw [(Finset.mem_powersetCard.1 hM).2]
      · intro k _ l _ hkl
        exact Finset.disjoint_left.2 fun M hk hl ↦
          hkl ((Finset.mem_powersetCard.1 hk).2.symm.trans (Finset.mem_powersetCard.1 hl).2)
    have hleft : (∑ M ∈ U.powerset.filter (fun M ↦ ∀ v ∈ M, walkNoiseMark kind v),
        walkModelEndpointFactor N kind q * ((bulkWalkNoiseCoefficient N ^ M.card *
          walkConstrainedPrefix kind (walkModelMean kind m) p q M) * ∏ v ∈ M, bulkNoise N v ω)) =
        ∑ M ∈ U.powerset.filter (fun M ↦ ∀ v ∈ M, walkNoiseMark kind v), f M.card M := by
      simp only [f, mul_assoc]
    rw [hleft, hfilter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (finiteProductCellChaos_walkOrderedWienerKernel_eq_markSets hN kind m hpq k ω).symm
  · intro k hk
    have hlt : U.card < k := by
      have h := not_lt.1 (fun h ↦ hk (Finset.mem_range.2 h))
      omega
    rw [finiteProductCellChaos_walkOrderedWienerKernel_eq_markSets hN kind m hpq k ω]
    change (∑ M ∈ (U.powersetCard k).filter _, f k M) = 0
    rw [Finset.powersetCard_eq_empty.2 hlt, Finset.filter_empty, Finset.sum_empty]

theorem walkKernelTuples_eq_empty_of_stepCount_lt {kind : WalkKind} {p q : Site} {k : ℕ}
    (hk : stepCount p q < k) : walkKernelTuples kind p q k = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.2
  intro v hv
  obtain ⟨_, htime, hwindow⟩ := mem_walkKernelTuples.1 hv
  have hsub : Finset.univ.image (fun j ↦ time (v j)) ⊆ Finset.Ico (time p) (time q) := by
    intro t ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 ht
    exact Finset.mem_Ico.2 ⟨(hwindow j).1, (hwindow j).2.1⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ htime.injective, Finset.card_univ, Fintype.card_fin, Int.card_Ico] at hcard
  exact (not_lt_of_ge hcard) hk

theorem walkCellKernel_eq_zero_of_stepCount_lt (N : ℕ) (kind : WalkKind) (m : ℝ)
    (p q : Site) (k : ℕ) (hk : stepCount p q < k) : walkCellKernel N kind m p q k = 0 := by
  funext x
  rw [walkCellKernel, walkKernelTuples_eq_empty_of_stepCount_lt hk, Finset.sum_empty, Pi.zero_apply]

/-- The squared mass on a union of walk cells equals the sum over those cells. -/
theorem integral_sq_walkCellKernel_biUnion {N k : ℕ} (hN : 0 < N) (kind : WalkKind)
    (m : ℝ) (p q : Site) (A : Finset (Fin k → Site)) (hA : A ⊆ walkKernelTuples kind p q k) :
    (∫ z in ⋃ v ∈ A, productNoiseCell N v, walkCellKernel N kind m p q k z ^ 2) =
      ∑ v ∈ A, ((noiseCellCoefficient N) ^ k * walkTupleKernel N kind m p q v) ^ 2 := by
  let C := productNoiseCell (k := k) N
  let F := walkCellKernel N kind m p q k
  have hdisj : Set.PairwiseDisjoint (↑A : Set (Fin k → Site)) C :=
    fun _ _ _ _ h ↦ disjoint_productNoiseCell hN h
  have hF := memLp_walkCellKernel hN kind m p q k
  have hFi := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).1 hF
  calc
    _ = ∑ v ∈ A, ∫ z in C v, F z ^ 2 :=
      integral_biUnion_finset A (fun v _ ↦ measurableSet_productNoiseCell N v) hdisj
        (fun _ _ ↦ hFi.integrableOn)
    _ = _ := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hconst : (∫ z in C v, F z ^ 2) = ∫ _ in C v, walkTupleKernel N kind m p q v ^ 2 := by
        refine setIntegral_congr_fun (measurableSet_productNoiseCell N v) fun z hz ↦ ?_
        rw [show F z = if v ∈ walkKernelTuples kind p q k then walkTupleKernel N kind m p q v else 0 from
          walkCellKernel_eq_on_productNoiseCell hN kind m p q v hz, ite_eq_left (hA hv)]
      rw [hconst, setIntegral_const, smul_eq_mul, measureReal_def, measureReal_productNoiseCell hN, mul_pow]

/-- A measurable region meeting the walk support only in cells from A has at
most the squared mass of those cells. -/
theorem integral_sq_walkCellKernel_le_sum {N k : ℕ} (hN : 0 < N) (kind : WalkKind)
    (m : ℝ) (p q : Site) (A : Finset (Fin k → Site)) (hA : A ⊆ walkKernelTuples kind p q k)
    {E : Set (Fin k → ℝ × ℝ)} (hE : MeasurableSet E)
    (hcover : ∀ v ∈ walkKernelTuples kind p q k, ∀ z ∈ E, z ∈ productNoiseCell N v → v ∈ A) :
    (∫ z in E, walkCellKernel N kind m p q k z ^ 2) ≤
      ∑ v ∈ A, ((noiseCellCoefficient N) ^ k * walkTupleKernel N kind m p q v) ^ 2 := by
  let F := walkCellKernel N kind m p q k
  let U := ⋃ v ∈ A, productNoiseCell N v
  have hU : MeasurableSet U := A.measurableSet_biUnion fun v _ ↦ measurableSet_productNoiseCell N v
  have hF := memLp_walkCellKernel hN kind m p q k
  have hFi := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).1 hF
  have hz (z : Fin k → ℝ × ℝ) (he : z ∈ E) (hu : z ∉ U) : F z = 0 := by
    unfold F walkCellKernel
    refine Finset.sum_eq_zero fun v hv ↦ indicator_of_notMem ?_ _
    exact fun h ↦ hu (mem_iUnion₂.2 ⟨v, hcover v hv z he h, h⟩)
  calc
    _ = ∫ z in E ∩ U, F z ^ 2 := by
      rw [← integral_indicator hE, ← integral_indicator (hE.inter hU)]
      apply integral_congr_ae
      exact Eventually.of_forall fun z ↦ by
        change E.indicator (fun y ↦ F y ^ 2) z = (E ∩ U).indicator (fun y ↦ F y ^ 2) z
        by_cases he : z ∈ E
        · by_cases hu : z ∈ U
          · have hI : z ∈ E ∩ U := ⟨he, hu⟩
            rw [indicator_of_mem he, indicator_of_mem hI]
          · have hI : z ∉ E ∩ U := fun h ↦ hu h.2
            rw [indicator_of_mem he, indicator_of_notMem hI, hz z he hu, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        · have hI : z ∉ E ∩ U := fun h ↦ he h.1
          rw [indicator_of_notMem he, indicator_of_notMem hI]
    _ ≤ ∫ z in U, F z ^ 2 :=
      setIntegral_mono_set hFi.integrableOn (ae_of_all _ fun z ↦ sq_nonneg _) (Eventually.of_forall inter_subset_right)
    _ = _ := integral_sq_walkCellKernel_biUnion hN kind m p q A hA

/-- The squared kernel norm is the sum of the squared constants times the
common product-cell volume. -/
theorem sq_norm_walkOrderedWienerKernel_eq_sum {N : ℕ} (hN : 0 < N) (kind : WalkKind)
    (m : ℝ) (p q : Site) (k : ℕ) :
    ‖walkOrderedWienerKernel N kind m p q k‖ ^ 2 =
      ∑ v ∈ walkKernelTuples kind p q k, ((noiseCellCoefficient N) ^ k * walkTupleKernel N kind m p q v) ^ 2 := by
  let A := walkKernelTuples kind p q k
  let C := productNoiseCell (k := k) N
  let F := walkCellKernel N kind m p q k
  let V := ⋃ v ∈ A, C v
  have hV : MeasurableSet V := A.measurableSet_biUnion fun v _ ↦ measurableSet_productNoiseCell N v
  rw [← integral_sq_orderedKernelOnCells]
  rw [integral_congr_ae ((orderedKernelOnCells_walkOrderedWienerKernel hN kind m p q k).mono
    fun _ h ↦ congrArg (· ^ (2 : ℕ)) h)]
  change (∫ z, F z ^ 2 ∂volume) = _
  have hzero (z : Fin k → ℝ × ℝ) (hz : z ∉ V) : F z = 0 := by
    unfold F walkCellKernel
    refine Finset.sum_eq_zero fun v hv ↦ indicator_of_notMem ?_ _
    exact fun h ↦ hz (mem_iUnion₂.2 ⟨v, hv, h⟩)
  calc
    _ = ∫ z in V, F z ^ 2 := by
      rw [← integral_indicator hV]
      apply integral_congr_ae
      exact Eventually.of_forall fun z ↦ by
        by_cases hz : z ∈ V
        · rw [indicator_of_mem hz]
        · simp only [indicator_of_notMem hz, hzero z hz, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    _ = _ := integral_sq_walkCellKernel_biUnion hN kind m p q A (fun _ h ↦ h)

theorem sq_norm_walkOrderedWienerKernel_eq_markSets {N : ℕ} (hN : 0 < N) (kind : WalkKind)
    (m : ℝ) {p q : Site} (hpq : time p ≤ time q) (k : ℕ) :
    ‖walkOrderedWienerKernel N kind m p q k‖ ^ 2 =
      ∑ M ∈ ((robinDepartureUniverse p q).powersetCard k).filter (fun M ↦ ∀ v ∈ M, walkNoiseMark kind v),
        (walkModelEndpointFactor N kind q * (bulkWalkNoiseCoefficient N) ^ k *
          walkConstrainedPrefix kind (walkModelMean kind m) p q M) ^ 2 := by
  let f (M : Finset Site) := (walkModelEndpointFactor N kind q * (bulkWalkNoiseCoefficient N) ^ k *
    walkConstrainedPrefix kind (walkModelMean kind m) p q M) ^ 2
  rw [sq_norm_walkOrderedWienerKernel_eq_sum hN]
  calc
    _ = ∑ v ∈ walkKernelTuples kind p q k, f (Finset.univ.image v) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [scaled_walkTupleKernel_eq_walkConstrainedPrefix hN kind m hpq hv]
    _ = _ := sum_walkKernelTuples_eq_markSets kind m hpq k f
      (fun M h ↦ by simp only [f, h, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)])

end HalfSpaceKPZ.Polymer

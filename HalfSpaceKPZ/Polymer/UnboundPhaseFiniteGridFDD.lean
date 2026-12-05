module

public import HalfSpaceKPZ.Polymer.HalfSpaceGibbsTopIdentification
public import HalfSpaceKPZ.Polymer.UnboundPhaseFiniteGridLimit
import HalfSpaceKPZ.Probability.CompactUniformDensityLimit

/-! # The rounded affine height at finite unbound windows -/

public section

open Filter MeasureTheory Real Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The rounded even position for the affine height coordinates. -/
@[expose] noncomputable def unboundEvenMeshIndex (N : ℕ) (t x y : ℝ) : ℕ :=
  ⌊(t^(1/3:ℝ))^2*(x+y)*sqrt N/2⌋₊

/-- The mesh position in the rescaled window after rounding. -/
@[expose] noncomputable def unboundEvenMeshCoordinate (N : ℕ) (t x y : ℝ) : ℝ :=
  (sqrt (N:ℝ))⁻¹*(2*unboundEvenMeshIndex N t x y:ℕ)/(t^(1/3:ℝ))^2-x

/-- The actual staggered top line with the spatial affine correction
evaluated at its rounded even site. -/
@[expose] noncomputable def unboundEvenMeshHeight (N : ℕ) (b t x y : ℝ) (ω : Environment) : ℝ :=
  (halfSpaceIntermediateLineProfile N (-b) t 0 ω
    ((sqrt (N:ℝ))⁻¹*(2*unboundEvenMeshIndex N t x y:ℕ)) + log 2+t/24)/(t^(1/3:ℝ)) +
      x^2/2+x*unboundEvenMeshCoordinate N t x y

theorem tendsto_unboundEvenMeshCoordinate {t : ℝ} (ht : 0 < t) {x y : ℝ} (hxy : 0 ≤ x+y) :
    Tendsto (fun N ↦ unboundEvenMeshCoordinate N t x y) atTop (𝓝 y) := by
  let p := t^(1/3:ℝ)
  let u := p^2*(x+y)
  have hp : 0 < p := rpow_pos_of_pos ht _
  have hu : 0 ≤ u := mul_nonneg (sq_nonneg _) hxy
  have h := (continuous_fst.tendsto (u,0)).comp (tendsto_scaled_approximateEvenSite (u,0))
  change Tendsto (fun N ↦ (position (approximateEvenSite N (u,0)) : ℝ) / sqrt (N : ℝ))
    atTop (𝓝 u) at h
  have hMesh (N : ℕ) : (position (approximateEvenSite N (u,0)) : ℝ) / sqrt (N : ℝ) =
      (sqrt (N:ℝ))⁻¹*(2*unboundEvenMeshIndex N t x y:ℕ) := by
    rw [position_approximateEvenSite,Int.cast_mul,Int.cast_ofNat]
    have hj : (unboundEvenMeshIndex N t x y : ℤ) = ⌊u*sqrt (N:ℝ)/2⌋ := by
      change ((⌊u*sqrt (N:ℝ)/2⌋₊:ℕ):ℤ) = _
      rw [← Int.floor_toNat,Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))]
    rw [← hj,Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat,div_eq_mul_inv,mul_comm]
  simp_rw [hMesh] at h
  have hLim : u/p^2-x = y := by
    rw [show u = (x+y)*p^2 by dsimp [u]; ring, mul_div_cancel_right₀ _ (pow_ne_zero _ hp.ne')]
    ring
  have h' := (h.div_const (p^2)).sub_const x
  change Tendsto (fun N ↦ unboundEvenMeshCoordinate N t x y) atTop (𝓝 (u/p^2-x)) at h'
  rwa [hLim] at h'

private theorem tendstoInDistribution_add_gridOffsets {I Ω Ω' : Type*} [Fintype I]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : ℕ → Measure Ω} {ν : Measure Ω'}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    {X : ℕ → Ω → WithLp 2 (I → ℝ)} {Y : Ω' → WithLp 2 (I → ℝ)}
    (h : TendstoInDistribution X atTop Y μ ν) {a : ℕ → WithLp 2 (I → ℝ)}
    {a₀ : WithLp 2 (I → ℝ)} (ha : Tendsto a atTop (𝓝 a₀)) :
    TendstoInDistribution (fun n ω ↦ X n ω+a n) atTop (fun ω ↦ Y ω+a₀) μ ν := by
  let E := WithLp 2 (I → ℝ)
  apply (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ (h.forall_aemeasurable n).add_const _) (h.aemeasurable_limit.add_const _)).mpr
  intro g
  let G (a : E) : E →ᵇ ℝ := g.compContinuous ⟨(fun u ↦ u+a),continuous_id.add continuous_const⟩
  have cG : Continuous (fun a : E ↦ (⟨G a,(G a).continuous⟩ : C(E,ℝ))) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun v : E × E ↦ g (v.2+v.1))
    exact g.continuous.comp (continuous_snd.add continuous_fst)
  have hG := cG.tendsto a₀ |>.comp ha
  have hT := tendsto_integral_of_bounded_compactUniform h.tendsto (fun n ↦ G (a n)) (G a₀)
    (M := ‖g‖+‖g‖+1) (by positivity) (fun n u ↦ ?_) (fun K hK ↦ ?_)
  · have hX (n : ℕ) := integral_map (h.forall_aemeasurable n) (G (a n)).continuous.measurable.aestronglyMeasurable
    have hY := integral_map h.aemeasurable_limit (G a₀).continuous.measurable.aestronglyMeasurable
    simp only [Measure.coe_toProbabilityMeasure,hX,hY] at hT
    exact hT
  · exact ((norm_sub_le _ _).trans (add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _))).trans
      (le_add_of_nonneg_right zero_le_one)
  · exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hG K hK

/-- Joint convergence of the actual affinely rescaled even-grid heights.
The affine correction uses the lattice position in each member of the
array and the prescribed window position in the limit. -/
theorem tendstoInDistribution_unboundEvenMeshHeight {I : Type*} [Fintype I] {b t x : ℝ}
    (ht : 0 < t) (y : I → ℝ) (hy : ∀ i, 0 ≤ x+y i)
    (R : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0)) :
    TendstoInDistribution (fun N ω ↦ WithLp.toLp 2 (fun i ↦ unboundEvenMeshHeight N b t x (y i) ω)) atTop
      (fun ω ↦ WithLp.toLp 2 (fun i ↦ unboundWindowProfile ht R x (y i) ω))
      (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw := by
  let p := t^(1/3:ℝ)
  let E := WithLp 2 (I → ℝ)
  let u (i : I) : ℝ≥0 := ⟨p^2*(x+y i),mul_nonneg (sq_nonneg _) (hy i)⟩
  let A (v : E) : E := WithLp.toLp 2 (fun i ↦ (v i+log 2+t/24)/p+x^2/2)
  have cA : Continuous A := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    ((((PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).add_const _).add_const _).div_const _).add_const _)
  have h := (tendstoInDistribution_halfSpaceIntermediateTopLogAtRoundedEven (-b) ht u R).continuous_comp cA
  let a (N : ℕ) : E := WithLp.toLp 2 (fun i ↦ x*unboundEvenMeshCoordinate N t x (y i))
  let a₀ : E := WithLp.toLp 2 (fun i ↦ x*y i)
  have ha : Tendsto a atTop (𝓝 a₀) := (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun i ↦ (tendsto_unboundEvenMeshCoordinate ht (hy i)).const_mul x)
  refine (tendstoInDistribution_add_gridOffsets h ha).congr (fun N ↦ Eventually.of_forall fun ω ↦ ?_)
    (Eventually.of_forall fun ω ↦ ?_)
  · rfl
  · apply congrArg (WithLp.toLp 2)
    funext i
    change (log (stationaryRobinSHEKernel ht R 0 (u i) ω)-log 2+log 2+t/24)/p+x^2/2+x*y i = _
    rw [sub_add_cancel]
    change _ = (log (stationaryRobinSHEKernel ht R 0 (p^2*(x+y i)).toNNReal ω)+t/24)/p+x^2/2+x*y i
    rw [show (p^2*(x+y i)).toNNReal = u i by exact NNReal.eq (Real.coe_toNNReal _ (u i).property)]

/-- A fixed finite set of actual mesh heights has a uniform joint
tail bound, allowing the exterior endpoints to be restricted to a compact set. -/
theorem exists_uniform_measure_unboundEvenMeshHeight_abs_gt {I : Type*} [Fintype I] {b t x : ℝ}
    (ht : 0 < t) (y : I → ℝ) (hy : ∀ i, 0 ≤ x+y i)
    (R : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ,
      environmentLaw (latticeTheta N) {ω | ∃ i, M < |unboundEvenMeshHeight N b t x (y i) ω|} ≤ ε := by
  let E := WithLp 2 (I → ℝ)
  let X (N : ℕ) (ω : Environment) : E := WithLp.toLp 2 (fun i ↦ unboundEvenMeshHeight N b t x (y i) ω)
  let P (N : ℕ) : ProbabilityMeasure E := ((environmentLaw (latticeTheta N)).map (X N)).toProbabilityMeasure
  have h := tendstoInDistribution_unboundEvenMeshHeight ht y hy R
  have hC := h.tendsto.isCompact_insert_range
  have hClosure : IsCompact (closure (range P)) :=
    hC.of_isClosed_subset isClosed_closure (closure_minimal (subset_insert _ _) hC.isClosed)
  obtain ⟨C,hC,hTail⟩ := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_of_isCompact_closure hClosure)) ε hε
  obtain ⟨M,hM⟩ := hC.bddAbove_image continuous_norm.continuousOn
  refine ⟨max 0 M, le_max_left _ _, fun N ↦ ?_⟩
  have hSub : {ω | ∃ i, max 0 M < |unboundEvenMeshHeight N b t x (y i) ω|} ⊆ X N ⁻¹' Cᶜ := by
    rintro ω ⟨i,hi⟩ hω
    have hV : ‖X N ω‖ ≤ M := hM (mem_image_of_mem norm hω)
    have hi' : max 0 M < ‖(X N ω) i‖ := hi
    exact hi'.not_ge ((PiLp.norm_apply_le (X N ω) i).trans (hV.trans (le_max_right _ _)))
  apply (measure_mono hSub).trans
  rw [← Measure.map_apply_of_aemeasurable (h.forall_aemeasurable N) hC.isClosed.measurableSet.compl]
  exact hTail (P N) ⟨P N,mem_range_self N,rfl⟩

/-- An eventual comparison for the actual rounded lattice heights
passes to the corresponding finite tests of the continuous height.
The discrete comparison can use arbitrarily small additive errors. -/
theorem measure_unboundWindowGridComparison_of_eventuallyApprox {b t x K : ℝ} (ht : 0 < t) (hx : 0 ≤ x)
    (R : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0))
    (W : (NoiseTests → ℝ) → C(ℝ,ℝ)) (mW : Measurable W)
    (hW : ∀ᵐ ω ∂whiteNoiseLaw, ∀ y, W ω y = unboundWindowProfile ht R x y ω)
    {n m : ℕ} (right : Fin n → ℝ) (left : Fin m → ℝ)
    (hRight : ∀ i, 0 ≤ right i) (hLeft : ∀ i, 0 ≤ left i)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ N : ℕ in atTop,
      c*environmentLaw (latticeTheta N) ({ω | ∃ i, -K < unboundEvenMeshHeight N b t x (right i) ω} ∩
        {ω | 2*K < unboundEvenMeshHeight N b t x 0 ω}) ≤
      environmentLaw (latticeTheta N) {ω | ∀ i, K ≤ unboundEvenMeshHeight N b t x (left i) ω}+ε) :
    c*(whiteNoiseLaw.map W) ({f | ∃ i, -K < f (right i)} ∩ {f | 2*K < f 0}) ≤
      (whiteNoiseLaw.map W) {f | ∀ i, K ≤ f (left i)} := by
  let I := Option (Fin n ⊕ Fin m)
  let y (i : I) : ℝ := match i with
    | none => 0
    | some (.inl j) => right j
    | some (.inr j) => left j
  have hy (i : I) : 0 ≤ x+y i := by
    rcases i with _ | (i | i)
    · exact add_nonneg hx le_rfl
    · exact add_nonneg hx (hRight i)
    · exact add_nonneg hx (hLeft i)
  let E := WithLp 2 (I → ℝ)
  let V (f : C(ℝ,ℝ)) : E := WithLp.toLp 2 (fun i ↦ f (y i))
  have mV : Measurable V := (MeasurableEquiv.toLp 2 (I → ℝ)).measurable.comp
    (Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (y i))
  let X (N : ℕ) (ω : Environment) : E := WithLp.toLp 2 (fun i ↦ unboundEvenMeshHeight N b t x (y i) ω)
  have hDist : TendstoInDistribution X atTop (V ∘ W) (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw :=
    (tendstoInDistribution_unboundEvenMeshHeight ht y hy R).congr (fun _ ↦ EventuallyEq.rfl) (by
      filter_upwards [hW] with ω hω
      exact congrArg (WithLp.toLp 2) (funext fun i ↦ (hω _).symm))
  let A : Set E := {v | ∃ i : Fin n, -K < v (some (.inl i))} ∩ {v | 2*K < v none}
  let B : Set E := {v | ∀ i : Fin m, K ≤ v (some (.inr i))}
  have hA : IsOpen A := by
    unfold A
    refine IsOpen.inter ?_ (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) none))
    rw [show {v : E | ∃ i : Fin n, -K < v (some (.inl i))} =
      ⋃ i : Fin n, {v : E | -K < v (some (.inl i))} by ext v; simp]
    exact isOpen_iUnion fun i ↦ isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) (some (.inl i)))
  have hB : IsClosed B := by
    rw [show B = ⋂ i : Fin m, {v : E | K ≤ v (some (.inr i))} by ext v; simp [B]]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) (some (.inr i)))
  have hWeak := mul_measure_open_le_measure_closed_of_gridWeakApprox hc hDist.tendsto hA hB (by
    intro ε hε
    filter_upwards [h ε hε] with N hN
    rw [Measure.coe_toProbabilityMeasure,
      Measure.map_apply_of_aemeasurable (hDist.forall_aemeasurable N) hA.measurableSet,
      Measure.map_apply_of_aemeasurable (hDist.forall_aemeasurable N) hB.measurableSet]
    exact hN)
  rw [Measure.coe_toProbabilityMeasure,← Measure.map_map mV mW,
    Measure.map_apply mV hA.measurableSet,Measure.map_apply mV hB.measurableSet] at hWeak
  exact hWeak

/-- The zero-error case of the rounded-lattice comparison. -/
theorem measure_unboundWindowGridComparison_of_eventually {b t x K : ℝ} (ht : 0 < t) (hx : 0 ≤ x)
    (R : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0))
    (W : (NoiseTests → ℝ) → C(ℝ,ℝ)) (mW : Measurable W)
    (hW : ∀ᵐ ω ∂whiteNoiseLaw, ∀ y, W ω y = unboundWindowProfile ht R x y ω)
    {n m : ℕ} (right : Fin n → ℝ) (left : Fin m → ℝ)
    (hRight : ∀ i, 0 ≤ right i) (hLeft : ∀ i, 0 ≤ left i)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ᶠ N : ℕ in atTop,
      c*environmentLaw (latticeTheta N) ({ω | ∃ i, -K < unboundEvenMeshHeight N b t x (right i) ω} ∩
        {ω | 2*K < unboundEvenMeshHeight N b t x 0 ω}) ≤
      environmentLaw (latticeTheta N) {ω | ∀ i, K ≤ unboundEvenMeshHeight N b t x (left i) ω}) :
    c*(whiteNoiseLaw.map W) ({f | ∃ i, -K < f (right i)} ∩ {f | 2*K < f 0}) ≤
      (whiteNoiseLaw.map W) {f | ∀ i, K ≤ f (left i)} :=
  measure_unboundWindowGridComparison_of_eventuallyApprox ht hx R W mW hW right left hRight hLeft hc
    fun _ _ ↦ h.mono fun _ hN ↦ hN.trans le_self_add

/-- The discrete event inequality sufficient for the unbound-window
upper-tail estimate. Both finite sets of labels are held fixed as the
actual intermediate-disorder lattice varies. -/
@[expose] def UnboundEvenMeshComparison (b t x r K : ℝ) : Prop :=
  ∀ {n m : ℕ} (right : Fin n → Icc (1:ℝ) (1+r)) (left : Fin m → Icc (0:ℝ) r),
    ∀ᶠ N : ℕ in atTop,
      (1/2:ℝ≥0∞)*environmentLaw (latticeTheta N)
        ({ω | ∃ i, -K < unboundEvenMeshHeight N b t x (right i).val ω} ∩
          {ω | 2*K < unboundEvenMeshHeight N b t x 0 ω}) ≤
      environmentLaw (latticeTheta N) {ω | ∀ i, K ≤ unboundEvenMeshHeight N b t x (left i).val ω}

theorem finiteUnboundWindowComparison_of_evenMeshComparison {b t x r K : ℝ} (ht : 0 < t) (hx : 0 ≤ x)
    (R : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0))
    (W : (NoiseTests → ℝ) → C(ℝ,ℝ)) (mW : Measurable W)
    (hW : ∀ᵐ ω ∂whiteNoiseLaw, ∀ y, W ω y = unboundWindowProfile ht R x y ω)
    (h : UnboundEvenMeshComparison b t x r K) : FiniteUnboundWindowComparison (whiteNoiseLaw.map W) r K := by
  intro n m right left
  exact measure_unboundWindowGridComparison_of_eventually ht hx R W mW hW (fun i ↦ (right i).val)
    (fun i ↦ (left i).val) (fun i ↦ zero_le_one.trans (right i).property.1)
    (fun i ↦ (left i).property.1) (by norm_num) (h right left)

end HalfSpaceKPZ.Polymer

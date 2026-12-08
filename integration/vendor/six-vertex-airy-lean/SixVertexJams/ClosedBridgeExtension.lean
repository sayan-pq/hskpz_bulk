import SixVertexJams.BridgeLimitComparison
import SixVertexJams.TightProbabilityLaws

/-!
# Construction of the closed-chamber bridge law from path tightness
-/

namespace SixVertexJams.Dyson

open Set Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

open SixVertexJams.Brownian

/-- Path tightness at one pair of weakly ordered endpoints. -/
def BridgeEndpointTightness {n : ℕ} (x y : closedChamber n) : Prop :=
  ∀ (xs ys : ℕ → strictChamber n),
    Tendsto (fun k => (xs k).val) atTop (𝓝 x.val) →
    Tendsto (fun k => (ys k).val) atTop (𝓝 y.val) →
    IsTightMeasureSet (range fun k =>
      (nonintersectingUnitBridgeLaw (xs k) (ys k) : Measure (BridgeFamily n)))

/-- A fixed strictly ordered approximation of every weakly ordered endpoint. -/
def strictBridgeEndpointApprox {n : ℕ} (x : closedChamber n) (k : ℕ) : strictChamber n :=
  ⟨fun i => x.val i + (i.val : ℝ) / ((k : ℝ) + 1), by
    intro i j h
    apply add_lt_add_of_le_of_lt (x.property h.le)
    exact div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity)⟩

theorem tendsto_strictBridgeEndpointApprox {n : ℕ} (x : closedChamber n) :
    Tendsto (fun k => (strictBridgeEndpointApprox x k).val) atTop (𝓝 x.val) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hN : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h := (tendsto_const_nhds (x := (i.val : ℝ))).div_atTop hN
  have hv := (tendsto_const_nhds (x := x.val i)).add h
  simpa only [Function.comp_apply, strictBridgeEndpointApprox, Nat.cast_add, Nat.cast_one, add_zero] using hv

private theorem limits_same_rationalBridgeSnapshot {n : ℕ}
    {xs ys us vs : ℕ → strictChamber n} {x y : closedChamber n}
    (hx : Tendsto (fun k => (xs k).val) atTop (𝓝 x.val))
    (hy : Tendsto (fun k => (ys k).val) atTop (𝓝 y.val))
    (hu : Tendsto (fun k => (us k).val) atTop (𝓝 x.val))
    (hv : Tendsto (fun k => (vs k).val) atTop (𝓝 y.val))
    {μ ν : ProbabilityMeasure (BridgeFamily n)}
    (hμ : Tendsto (fun k => nonintersectingUnitBridgeLaw (xs k) (ys k)) atTop (𝓝 μ))
    (hν : Tendsto (fun k => nonintersectingUnitBridgeLaw (us k) (vs k)) atTop (𝓝 ν))
    (a b : ℕ) :
    (μ : Measure (BridgeFamily n)).map (observeBridgeFamily (rationalBridgeTime a b)) =
    (ν : Measure (BridgeFamily n)).map (observeBridgeFamily (rationalBridgeTime a b)) := by
  let F := @observeBridgeFamily n (rationalBridgeTime a b)
  have hF : Continuous F := continuous_observeBridgeFamily _
  have hμ' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun k => nonintersectingUnitBridgeLaw (xs k) (ys k)) μ hμ hF
  have hν' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun k => nonintersectingUnitBridgeLaw (us k) (vs k)) ν hν hF
  have hμEq := tendsto_nhds_unique hμ' (tendsto_rationalBridgeSnapshotLaw a b hx hy)
  have hνEq := tendsto_nhds_unique hν' (tendsto_rationalBridgeSnapshotLaw a b hu hv)
  exact congrArg Subtype.val (hμEq.trans hνEq.symm)

/-- Any weak limits of strict endpoint approximations to the same ordered
endpoints coincide. The proof uses comparison of nearby translated bridges. -/
theorem eq_closedBridgeLimit {n : ℕ} (hCompare : BridgeEndpointComparison n)
    {xs ys us vs : ℕ → strictChamber n} {x y : closedChamber n}
    (hx : Tendsto (fun k => (xs k).val) atTop (𝓝 x.val))
    (hy : Tendsto (fun k => (ys k).val) atTop (𝓝 y.val))
    (hu : Tendsto (fun k => (us k).val) atTop (𝓝 x.val))
    (hv : Tendsto (fun k => (vs k).val) atTop (𝓝 y.val))
    {μ ν : ProbabilityMeasure (BridgeFamily n)}
    (hμ : Tendsto (fun k => nonintersectingUnitBridgeLaw (xs k) (ys k)) atTop (𝓝 μ))
    (hν : Tendsto (fun k => nonintersectingUnitBridgeLaw (us k) (vs k)) atTop (𝓝 ν)) :
    μ = ν := by
  cases n with
  | zero =>
    apply Subtype.ext
    ext1 S _
    by_cases h : S = ∅
    · simp [h]
    · obtain ⟨f, hf⟩ := nonempty_iff_ne_empty.mpr h
      have hS : S = univ := eq_univ_of_forall fun p => (Subsingleton.elim p f).symm ▸ hf
      simp [hS]
  | succ m =>
    let d (k : ℕ) := max ‖(xs k).val - (us k).val‖ ‖(ys k).val - (vs k).val‖
    have hd : Tendsto d atTop (𝓝 0) := by
      simpa only [d, sub_self, norm_zero, max_self] using (hx.sub hu).norm.max (hy.sub hv).norm
    have hx_le (k : ℕ) : (translateEndpoint (-d k) (xs k)).val ≤ (us k).val := by
      intro i
      have hb := (norm_le_pi_norm ((xs k).val - (us k).val) i).trans
        (le_max_left ‖(xs k).val - (us k).val‖ ‖(ys k).val - (vs k).val‖)
      change |(xs k).val i - (us k).val i| ≤ d k at hb
      change (xs k).val i + -d k ≤ (us k).val i
      linarith only [(le_abs_self _).trans hb]
    have hy_le (k : ℕ) : (translateEndpoint (-d k) (ys k)).val ≤ (vs k).val := by
      intro i
      have hb := (norm_le_pi_norm ((ys k).val - (vs k).val) i).trans
        (le_max_right ‖(xs k).val - (us k).val‖ ‖(ys k).val - (vs k).val‖)
      change |(ys k).val i - (vs k).val i| ≤ d k at hb
      change (ys k).val i + -d k ≤ (vs k).val i
      linarith only [(le_abs_self _).trans hb]
    have hC (k : ℕ) := hCompare (translateEndpoint (-d k) (xs k))
      (translateEndpoint (-d k) (ys k)) (us k) (vs k) (hx_le k) (hy_le k)
    choose π hπ₁ hπ₂ hπO using hC
    have hd' : Tendsto (fun k => -d k) atTop (𝓝 0) := by simpa only [neg_zero] using hd.neg
    have hL := tendsto_nonintersectingUnitBridgeLaw_translate_zero hμ hd'
    obtain ⟨ρ, hρ₁, hρ₂, hρO⟩ := LineEnsemble.exists_orderedBridgeCoupling_of_weak π
      (Eventually.of_forall hπO) (hL.congr fun k => (hπ₁ k).symm) (hν.congr fun k => (hπ₂ k).symm)
    exact eq_of_orderedCoupling_same_rationalObservations ρ hρ₁ hρ₂ hρO
      (limits_same_rationalBridgeSnapshot hx hy hu hv hμ hν)

/-- Under full path tightness the closed-endpoint law is the common weak
limit of every strict approximation. -/
theorem exists_closedBridgeLimit_of_tightness {n : ℕ} (hCompare : BridgeEndpointComparison n)
    {x y : closedChamber n} (hT : BridgeEndpointTightness x y) :
    ∃ μ : ProbabilityMeasure (BridgeFamily n), ∀ (xs ys : ℕ → strictChamber n),
      Tendsto (fun k => (xs k).val) atTop (𝓝 x.val) →
      Tendsto (fun k => (ys k).val) atTop (𝓝 y.val) →
      Tendsto (fun k => nonintersectingUnitBridgeLaw (xs k) (ys k)) atTop (𝓝 μ) := by
  let X := BridgeFamily n
  haveI : PolishSpace UnitPath := by infer_instance
  haveI : PolishSpace X := by dsimp [X]; infer_instance
  let xs := strictBridgeEndpointApprox x
  let ys := strictBridgeEndpointApprox y
  have hx := tendsto_strictBridgeEndpointApprox x
  have hy := tendsto_strictBridgeEndpointApprox y
  let F (k : ℕ) := nonintersectingUnitBridgeLaw (xs k) (ys k)
  obtain ⟨μ, φ, hφ, hμ⟩ := exists_weakSubsequence_of_tight F (hT xs ys hx hy)
  refine ⟨μ, ?_⟩
  intro us vs hu hv
  let G (k : ℕ) := nonintersectingUnitBridgeLaw (us k) (vs k)
  change Tendsto G atTop (𝓝 μ)
  by_contra hBad
  obtain ⟨U, hU, hFreq⟩ : ∃ U ∈ 𝓝 μ, ∃ᶠ k in atTop, G k ∉ U := by
    by_contra! h
    apply hBad
    intro U hU
    apply Filter.mem_map.mpr
    change ∀ᶠ k in atTop, G k ∈ U
    simpa only [not_frequently, not_not] using h U hU
  obtain ⟨ψ, hψ, hψU⟩ := extraction_of_frequently_atTop hFreq
  have huψ := hu.comp hψ.tendsto_atTop
  have hvψ := hv.comp hψ.tendsto_atTop
  obtain ⟨ν, ξ, hξ, hν⟩ := exists_weakSubsequence_of_tight (G ∘ ψ) (hT (us ∘ ψ) (vs ∘ ψ) huψ hvψ)
  have hEq : ν = μ := eq_closedBridgeLimit hCompare (huψ.comp hξ.tendsto_atTop)
    (hvψ.comp hξ.tendsto_atTop) (hx.comp hφ.tendsto_atTop) (hy.comp hφ.tendsto_atTop) hν hμ
  have hEv : ∀ᶠ k in atTop, ((G ∘ ψ) ∘ ξ) k ∈ U := (hEq ▸ hν).eventually hU
  have hMem := hEv.exists
  obtain ⟨k, hk⟩ := hMem
  exact hψU (ξ k) hk

/-- The closed endpoint law constructed from full path tightness and comparison. -/
def closedNonintersectingUnitBridgeLawOfTightness {n : ℕ} (hCompare : BridgeEndpointComparison n)
    {x y : closedChamber n} (hT : BridgeEndpointTightness x y) : ProbabilityMeasure (BridgeFamily n) :=
  (exists_closedBridgeLimit_of_tightness hCompare hT).choose

theorem tendsto_closedNonintersectingUnitBridgeLawOfTightness {n : ℕ}
    (hCompare : BridgeEndpointComparison n) {x y : closedChamber n} (hT : BridgeEndpointTightness x y)
    {xs ys : ℕ → strictChamber n}
    (hx : Tendsto (fun k => (xs k).val) atTop (𝓝 x.val))
    (hy : Tendsto (fun k => (ys k).val) atTop (𝓝 y.val)) :
    Tendsto (fun k => nonintersectingUnitBridgeLaw (xs k) (ys k)) atTop
      (𝓝 (closedNonintersectingUnitBridgeLawOfTightness hCompare hT)) :=
  (exists_closedBridgeLimit_of_tightness hCompare hT).choose_spec xs ys hx hy

theorem closedNonintersectingUnitBridgeLawOfTightness_eq_of_strict {n : ℕ}
    (hCompare : BridgeEndpointComparison n) (x y : strictChamber n)
    (hT : BridgeEndpointTightness ⟨x.val, x.property.monotone⟩ ⟨y.val, y.property.monotone⟩) :
    closedNonintersectingUnitBridgeLawOfTightness hCompare hT = nonintersectingUnitBridgeLaw x y := by
  exact tendsto_nhds_unique
    (tendsto_closedNonintersectingUnitBridgeLawOfTightness hCompare hT
      (xs := fun _ => x) (ys := fun _ => y) tendsto_const_nhds tendsto_const_nhds) tendsto_const_nhds

/-- Common limits of all strict approximations vary continuously on the closed chamber. -/
theorem continuous_closedNonintersectingUnitBridgeLawOfTightness {n : ℕ}
    (hCompare : BridgeEndpointComparison n)
    (hT : ∀ x y : closedChamber n, BridgeEndpointTightness x y) :
    Continuous (fun z : closedChamber n × closedChamber n =>
      closedNonintersectingUnitBridgeLawOfTightness hCompare (hT z.1 z.2)) := by
  let X := BridgeFamily n
  let C (z : closedChamber n × closedChamber n) :=
    closedNonintersectingUnitBridgeLawOfTightness hCompare (hT z.1 z.2)
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := X)
  change Continuous C
  apply continuous_iff_seqContinuous.mpr
  intro zs z hz
  let δ (k : ℕ) := 1 / ((k : ℝ) + 1)
  have hδpos (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hN : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simpa only [δ, Nat.cast_add, Nat.cast_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hN)
  have hS (k : ℕ) : ∃ j : ℕ,
      dist (strictBridgeEndpointApprox (zs k).1 j).val (zs k).1.val < δ k ∧
      dist (strictBridgeEndpointApprox (zs k).2 j).val (zs k).2.val < δ k ∧
      dist (e (nonintersectingUnitBridgeLaw
        (strictBridgeEndpointApprox (zs k).1 j) (strictBridgeEndpointApprox (zs k).2 j)))
        (e (C (zs k))) < δ k := by
    have hx := tendsto_strictBridgeEndpointApprox (zs k).1
    have hy := tendsto_strictBridgeEndpointApprox (zs k).2
    have hL := tendsto_closedNonintersectingUnitBridgeLawOfTightness hCompare
      (hT (zs k).1 (zs k).2) hx hy
    exact ((Metric.tendsto_nhds.mp hx _ (hδpos k)).and
      ((Metric.tendsto_nhds.mp hy _ (hδpos k)).and
        (Metric.tendsto_nhds.mp ((e.continuous.tendsto _).comp hL) _ (hδpos k)))).exists
  choose j hjx hjy hjL using hS
  let xs (k : ℕ) := strictBridgeEndpointApprox (zs k).1 (j k)
  let ys (k : ℕ) := strictBridgeEndpointApprox (zs k).2 (j k)
  have hx₀ : Tendsto (fun k => (zs k).1.val) atTop (𝓝 z.1.val) :=
    ((continuous_subtype_val.comp continuous_fst).tendsto _).comp hz
  have hy₀ : Tendsto (fun k => (zs k).2.val) atTop (𝓝 z.2.val) :=
    ((continuous_subtype_val.comp continuous_snd).tendsto _).comp hz
  have hx : Tendsto (fun k => (xs k).val) atTop (𝓝 z.1.val) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h := hδ.add (tendsto_iff_dist_tendsto_zero.mp hx₀)
    rw [zero_add] at h
    exact squeeze_zero (fun _ => dist_nonneg) (fun k =>
      (dist_triangle _ (zs k).1.val _).trans
        (add_le_add_left (hjx k).le _)) h
  have hy : Tendsto (fun k => (ys k).val) atTop (𝓝 z.2.val) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h := hδ.add (tendsto_iff_dist_tendsto_zero.mp hy₀)
    rw [zero_add] at h
    exact squeeze_zero (fun _ => dist_nonneg) (fun k =>
      (dist_triangle _ (zs k).2.val _).trans
        (add_le_add_left (hjy k).le _)) h
  have hL := (e.continuous.tendsto (C z)).comp
    (tendsto_closedNonintersectingUnitBridgeLawOfTightness hCompare (hT z.1 z.2) hx hy)
  apply e.isInducing.tendsto_nhds_iff.mpr
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := hδ.add (tendsto_iff_dist_tendsto_zero.mp hL)
  rw [zero_add] at h
  exact squeeze_zero (fun _ => dist_nonneg) (fun k =>
    (dist_triangle _ (e (nonintersectingUnitBridgeLaw (xs k) (ys k))) _).trans
      (add_le_add_left (by rw [dist_comm]; exact (hjL k).le) _)) h

end

end SixVertexJams.Dyson

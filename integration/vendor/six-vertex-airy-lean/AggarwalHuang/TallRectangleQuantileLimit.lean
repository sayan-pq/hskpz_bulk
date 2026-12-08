import AggarwalHuang.TallRectangleCouplingProbability
import AggarwalHuang.TallRectangleCenteredEndpoint

/-!
# The conditional quantile estimate in Section 16.3

The two boundary-removal couplings use the same deterministic free
bridge law. A single reference tail event for that law supplies both
quantile comparisons with the continuum process.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

/-- Express the time variable in (16.28) using the unit bridge time. -/
def tallBridgeUnitTime (t : ℝ) : UnitTime :=
  Set.projIcc 0 1 zero_le_one ((t+2)/4)

theorem tallBridgeUnitTime_coe_of_mem {t : ℝ} (ht : t ∈ Icc (-2:ℝ) 2) :
    (tallBridgeUnitTime t : ℝ) = (t+2)/4 := by
  have he : (t+2)/4 ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  unfold tallBridgeUnitTime
  rw [Set.projIcc_of_mem _ he]

/-- The empirical height used in (16.28) for a variance-one bridge. -/
def tallNormalizedBridgeHeight {n : ℕ} (k : ℕ) (p : BridgeFamily n)
    (t : ℝ) (i : Fin n) : ℝ :=
  p i (tallBridgeUnitTime t)/tallBridgeHeightScale k

/-- The original probability cost of the two couplings plus twice the
reference comparison cost bounds the exact quantile event. -/
theorem tallRectangleQuantileBounds_of_freeReferenceEvent
    {k M N : ℕ} {θ e ρ : ℝ} {ν : UnitTime → Measure ℝ}
    {Q : Measure (BridgeFamily N)}
    {γ : Measure (BridgeFamily N × Ensemble)} {η : Measure (Ensemble × BridgeFamily N)}
    [IsFiniteMeasure γ] [IsFiniteMeasure η]
    (hCommon : γ.snd = η.fst) (hγ : γ.fst = Q) (hη : η.snd = Q)
    (hk : 0 < k) (hMN : M ≤ N) (hLarge : 2 ≤ θ^6*(k:ℝ))
    (hFinite : ∀ t, ν t univ ≠ ∞)
    {E : Set (BridgeFamily N)} (hE : MeasurableSet E) (hP : Q.real Eᶜ ≤ ρ)
    (hGood : ∀ p ∈ E, p ∈ freeBridgeOrdered N ∧ ∀ t,
      TallTailApprox (θ^6/2) (tallEmpiricalTail k (fun i => p i t/tallBridgeHeightScale k))
        (fun z => (ν t).real (Ici z)))
    {A : Set (BridgeFamily N × Ensemble)} {B : Set (Ensemble × BridgeFamily N)}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hUpper : ∀ p ∈ A, ∀ t ∈ Icc (-2:ℝ) 2, ∀ (i : Fin N), i.val < M →
      p.2 i.val (t*onScaleTime k)/onScaleTime k^2 ≤ 2*tallNormalizedBridgeHeight k p.1 t i+e)
    (hLower : ∀ p ∈ B, ∀ t ∈ Icc (-2:ℝ) 2, ∀ (i : Fin N), i.val < M →
      2*tallNormalizedBridgeHeight k p.2 t i ≤ p.1 i.val (t*onScaleTime k)/onScaleTime k^2) :
    γ.snd.real {X | TallRectangleQuantileBounds X
      (fun t y => 2*invertedHeight (ν (tallBridgeUnitTime t)) y) k M θ e}ᶜ ≤
      γ.real Aᶜ+η.real Bᶜ+2*ρ := by
  let μ (t : ℝ) := ν (Set.projIcc 0 1 zero_le_one t)
  let A' := A ∩ Prod.fst ⁻¹' E
  let B' := B ∩ Prod.snd ⁻¹' E
  have hA' : MeasurableSet A' := hA.inter (measurable_fst hE)
  have hB' : MeasurableSet B' := hB.inter (measurable_snd hE)
  have hS := tallBridgeHeightScale_pos hk
  have hOrder (p : BridgeFamily N) (hp : p ∈ E) (t : ℝ) :
      Antitone (tallNormalizedBridgeHeight k p t) := by
    intro i j hij
    rcases hij.eq_or_lt with he | hlt
    · simp [he]
    · exact div_le_div_of_nonneg_right
        (mem_freeBridgeOrdered.mp (hGood p hp).1 (tallBridgeUnitTime t) i j hlt).le hS.le
  have hTail (p : BridgeFamily N) (hp : p ∈ E) (t : ℝ) :
      TallTailClose k (tallNormalizedBridgeHeight k p t)
        (fun z => (μ ((t+2)/4)).real (Ici z)) (θ^6/2) :=
    TallTailApprox.swap ((hGood p hp).2 (tallBridgeUnitTime t))
  have hQuantile := tallRectangleQuantileBounds_probability_of_twoCouplings
    (ν := μ) (Y := tallNormalizedBridgeHeight k) hCommon hk hMN hLarge
    (fun _ _ => hFinite _) hA' hB'
    (fun p hp => ⟨fun t _ => hOrder _ hp.2 t,fun t _ => hTail _ hp.2 t,hUpper p hp.1⟩)
    (fun p hp => ⟨fun t _ => hOrder _ hp.2 t,fun t _ => hTail _ hp.2 t,hLower p hp.1⟩)
  have hγP : γ.real (Prod.fst ⁻¹' Eᶜ) = Q.real Eᶜ := by
    simp only [← hγ,Measure.fst,measureReal_def,Measure.map_apply measurable_fst hE.compl]
  have hηP : η.real (Prod.snd ⁻¹' Eᶜ) = Q.real Eᶜ := by
    simp only [← hη,Measure.snd,measureReal_def,Measure.map_apply measurable_snd hE.compl]
  have hγB : γ.real A'ᶜ ≤ γ.real Aᶜ+Q.real Eᶜ := by
    rw [show A'ᶜ = Aᶜ ∪ (Prod.fst ⁻¹' Eᶜ) by simp [A',compl_inter],← hγP]
    exact measureReal_union_le _ _
  have hηB : η.real B'ᶜ ≤ η.real Bᶜ+Q.real Eᶜ := by
    rw [show B'ᶜ = Bᶜ ∪ (Prod.snd ⁻¹' Eᶜ) by simp [B',compl_inter],← hηP]
    exact measureReal_union_le _ _
  change γ.snd.real {X | TallRectangleQuantileBounds X
    (fun t y => 2*invertedHeight (ν (tallBridgeUnitTime t)) y) k M θ e}ᶜ ≤
    γ.real A'ᶜ+η.real B'ᶜ at hQuantile
  linarith only [hQuantile,hγB,hηB,hP]

/-- The two independent application tolerances in (16.26) can be
enforced by using the smaller of them in Proposition 16.3. -/
theorem eventually_tallRectangle_conditionalQuantileLimit
    (hLimit : HasTallFixedBridgeLimits) {L B θ ϖ : ℝ}
    (hL : 1 ≤ L) (hB : 1 ≤ B) (hθ : 0 < θ) (hϖ : 0 < ϖ) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, k ≤ N → (N:ℝ) = L^(3/2:ℝ)*(k:ℝ) →
      ∀ a b : Fin N → ℝ, StrictAnti a → StrictAnti b →
      TallRectangleEndpointData k B a → TallRectangleEndpointData k B b →
      ∃ (G H : ℝ → ℝ) (ν : UnitTime → Measure ℝ),
        TallRectangleEndpointProfile L (10*B^3) G ∧
        TallRectangleEndpointProfile L (10*B^3) H ∧
        IsTallFixedBridgeLimit L G H ν ∧
        -B-1 ≤ G 0 ∧ -B-1 ≤ H 0 ∧
        ∀ {M : ℕ}, M ≤ N → ∀ (e : ℝ)
          (γ : Measure (BridgeFamily N × Ensemble)) (η : Measure (Ensemble × BridgeFamily N))
          [IsFiniteMeasure γ] [IsFiniteMeasure η],
          γ.snd = η.fst →
          γ.fst = freeOrderedBridgeMeasure (fun i => a i/tallBridgeUnitScale k)
            (fun i => b i/tallBridgeUnitScale k) →
          η.snd = freeOrderedBridgeMeasure (fun i => a i/tallBridgeUnitScale k)
            (fun i => b i/tallBridgeUnitScale k) →
          ∀ (A : Set (BridgeFamily N × Ensemble)) (B' : Set (Ensemble × BridgeFamily N)),
            MeasurableSet A → MeasurableSet B' → γ.real Aᶜ + η.real B'ᶜ ≤ ϖ/4 →
            (∀ p ∈ A, ∀ t ∈ Icc (-2:ℝ) 2, ∀ (i : Fin N), i.val < M →
              p.2 i.val (t*onScaleTime k)/onScaleTime k^2 ≤ 2*tallNormalizedBridgeHeight k p.1 t i+e) →
            (∀ p ∈ B', ∀ t ∈ Icc (-2:ℝ) 2, ∀ (i : Fin N), i.val < M →
              2*tallNormalizedBridgeHeight k p.2 t i ≤ p.1 i.val (t*onScaleTime k)/onScaleTime k^2) →
            γ.snd.real {X | TallRectangleQuantileBounds X
              (fun t y => 2*invertedHeight (ν (tallBridgeUnitTime t)) y) k M θ e}ᶜ ≤ ϖ/2 := by
  let β := min (min (θ^6/2) (ϖ/8)) (1/2)
  have hβ : 0 < β := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hβ₁ : β < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hβθ : β ≤ θ^6/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hβϖ : β ≤ ϖ/8 := (min_le_left _ _).trans (min_le_right _ _)
  have hθ₆ : 0 < θ^6 := by positivity
  obtain ⟨D,ν₀,_,hD,hLimitD,hEvent⟩ := eventually_tallRectangle_uniformFiniteLimit hLimit hL hB hβ
  filter_upwards [hEvent,eventually_ge_atTop ⌈(2:ℝ)/θ^6⌉₊]
    with k hK hLarge N hkN hRatio a b ha hb hDa hDb
  obtain ⟨hk,hK⟩ := hK
  obtain ⟨hSelect,hReady⟩ := hK N hkN hRatio
  obtain ⟨G,hMG⟩ := hSelect a ha.antitone hDa
  obtain ⟨H,hMH⟩ := hSelect b hb.antitone hDb
  let ν := ν₀ G H
  have hν := hLimitD G H
  let E := tallBridgeTailEvent N k (tallBridgeHeightScale k) β ν
  have hFin (t : UnitTime) : ν t univ ≠ ∞ := by
    rw [hν.total]
    exact ENNReal.ofReal_ne_top
  have hE : MeasurableSet E := measurableSet_tallBridgeTailEvent _ _ _ _ _ hFin
  have hPr := hReady a b G H ha hb hMG hMH
  have hMass : (N:ℝ)/k = L^(3/2:ℝ) :=
    (div_eq_iff (by exact_mod_cast hk.ne' : (k:ℝ) ≠ 0)).mpr hRatio
  have hG0 := tallEndpointMatches_top_ge hk hkN hMass ⟨hβ,hβ₁⟩ (hD G) ha.antitone hDa hMG
  have hH0 := tallEndpointMatches_top_ge hk hkN hMass ⟨hβ,hβ₁⟩ (hD H) hb.antitone hDb hMH
  refine ⟨G,H,ν,hD G,hD H,hν,hG0,hH0,?_⟩
  intro M hMN e γ η _ _ hC hγ hη A B' hA hB' hPr' hUpper hLower
  have hLarge' : 2 ≤ θ^6*(k:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hθ₆).mp ((Nat.le_ceil _).trans (by exact_mod_cast hLarge))
  have hRef (p : BridgeFamily N) (hp : p ∈ E) :
      p ∈ freeBridgeOrdered N ∧ ∀ t,
        TallTailApprox (θ^6/2) (tallEmpiricalTail k (fun i => p i t/tallBridgeHeightScale k))
          (fun z => (ν t).real (Ici z)) := by
    refine ⟨hp.1,fun t => ?_⟩
    apply (hp.2 t).mono _ hβθ
    intro x y hxy
    exact measureReal_mono (Ici_subset_Ici.mpr hxy)
      (ne_top_of_le_ne_top (hFin t) (measure_mono (subset_univ _)))
  have hBound := tallRectangleQuantileBounds_of_freeReferenceEvent hC hγ hη hk hMN hLarge'
    hFin hE hPr hRef hA hB' hUpper hLower
  linarith only [hBound,hPr',hβϖ]

end

end AggarwalHuang

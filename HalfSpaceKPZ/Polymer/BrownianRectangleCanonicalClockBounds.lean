module

public import HalfSpaceKPZ.Polymer.BrownianRectangleClockLimit
public import HalfSpaceKPZ.Polymer.LineEnsembleGeodesicContinuity
public import HalfSpaceKPZ.Polymer.LineEnsembleRightmostSuffix
public import HalfSpaceKPZ.Polymer.AiryGeodesicStabilization
public import HalfSpaceKPZ.Polymer.AiryBrownianGibbs
public import HalfSpaceKPZ.Probability.WeakConvergenceVaryingMap
import Mathlib.Topology.Metrizable.ContinuousMap

/-! # Exact canonical clock brackets from neighboring rectangle sources -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem tendsto_rightmostAiryFinite_of_unique {F : ℕ → ℕ → C(ℝ,ℝ)} {f : ℕ → C(ℝ,ℝ)}
    (hF : Tendsto F atTop (𝓝 f)) {x y : ℝ} (k : ℕ) (hxy : airySheetLastPassageStart x k ≤ y)
    (hUnique : HasUniqueLastPassageGeodesic f 0 k (airySheetLastPassageStart x k) y) :
    Tendsto (fun n ↦ rightmostAiryFiniteGeodesic x y k (F n)) atTop
      (𝓝 (rightmostAiryFiniteGeodesic x y k f)) := by
  obtain ⟨u, -, hu⟩ := hUnique
  have hBest (g : ℕ → C(ℝ,ℝ)) := (isGreatest_rightmostAiryFiniteGeodesic x y k g hxy).1
  apply tendsto_lineEnsembleGeodesic_of_unique 0 k hF tendsto_const_nhds tendsto_const_nhds
    (Eventually.of_forall fun n ↦ hBest (F n))
  intro v hv hVal
  exact (hu v ⟨hv,hVal⟩).trans (hu _ (hBest f)).symm

private theorem continuousAt_rightmostAiryFinite_of_unique {f : ℕ → C(ℝ,ℝ)} {x y : ℝ}
    (k : ℕ) (hxy : airySheetLastPassageStart x k ≤ y)
    (hUnique : HasUniqueLastPassageGeodesic f 0 k (airySheetLastPassageStart x k) y) :
    ContinuousAt (rightmostAiryFiniteGeodesic x y k) f := by
  apply tendsto_nhds_iff_seq_tendsto.mpr
  exact fun _ hF ↦ tendsto_rightmostAiryFinite_of_unique hF k hxy hUnique

private theorem brownianRectangleClock_bounds_canonicalAtDepth_aux (g : ℕ → C(ℝ,ℝ))
    {a b x y : ℝ} {k m : ℕ} (hm : k ≤ m) (hxy : airySheetLastPassageStart x k ≤ y)
    (h₁ : standardAiryEdgeBrownianSource a m ≤ y) (h₂ : standardAiryEdgeBrownianSource b m ≤ y)
    (h₃ : brownianRectangleRightmostClocks a y m g (k+1) ≤ airySheetLastPassageStart x k)
    (h₄ : airySheetLastPassageStart x k ≤ brownianRectangleRightmostClocks b y m g (k+1))
    (r : ℕ) (hr : r ≤ k+1) :
    brownianRectangleRightmostClocks a y m g r ≤
        lineEnsembleReverseJumpTimes k (rightmostAiryFiniteGeodesic x y k g) r ∧
      lineEnsembleReverseJumpTimes k (rightmostAiryFiniteGeodesic x y k g) r ≤
        brownianRectangleRightmostClocks b y m g r := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
  simp only [brownianRectangleRightmostClocks, dite_eq_left h₁, dite_eq_left h₂] at h₃ h₄ ⊢
  have hCanon : rightmostAiryFiniteGeodesic x y k g = rightmostLineEnsembleGeodesic g 0 k hxy := by
    simp only [rightmostAiryFiniteGeodesic, dite_eq_left hxy]
  rw [hCanon]
  exact ⟨lineEnsembleReverseJumpTimes_rightmost_le_of_entrance_le g 0 k l h₁ hxy h₃ r hr,
    lineEnsembleReverseJumpTimes_le_rightmost_of_le_entrance g 0 k l h₂ hxy h₄ r hr⟩

private abbrev RectangleClockSamples (I : Type*) :=
  (((ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ)) × (I → ℕ → ℝ))

/-- Moving either endpoint forward moves the rightmost reverse clocks
forward, including the constant clocks used for an empty interval. -/
theorem brownianRectangleRightmostClocks_mono_endpoints {a b y z : ℝ}
    (hab : a ≤ b) (hyz : y ≤ z) (n : ℕ) (f : ℕ → C(ℝ,ℝ)) :
    brownianRectangleRightmostClocks a y n f ≤ brownianRectangleRightmostClocks b z n f := by
  have hs : standardAiryEdgeBrownianSource a n ≤ standardAiryEdgeBrownianSource b n :=
    sub_le_sub_right hab _
  intro r
  by_cases hA : standardAiryEdgeBrownianSource a n ≤ y
  · by_cases hB : standardAiryEdgeBrownianSource b n ≤ z
    · simp only [brownianRectangleRightmostClocks,dite_eq_left hA,dite_eq_left hB]
      exact (rightmostLineEnsembleGeodesic_mono_endpoints f 0 n hA hB hs hyz) _
    · simp only [brownianRectangleRightmostClocks,dite_eq_left hA,dite_eq_right hB]
      have hp := (isGreatest_rightmostLineEnsembleGeodesic f 0 n hA).1.1
      exact ((antitone_lineEnsembleReverseJumpTimes hp.1 (Nat.zero_le r)).trans_eq
        (lineEnsembleReverseJumpTimes_zero hp)).trans hyz
  · by_cases hB : standardAiryEdgeBrownianSource b n ≤ z
    · simp only [brownianRectangleRightmostClocks,dite_eq_right hA,dite_eq_left hB]
      have hp := (isGreatest_rightmostLineEnsembleGeodesic f 0 n hB).1.1
      rw [lineEnsembleReverseJumpTimes]
      exact ((le_of_not_ge hA).trans hs).trans (hp.2.1.symm.trans_le (hp.1 (Fin.zero_le _)))
    · simpa only [brownianRectangleRightmostClocks,dite_eq_right hA,dite_eq_right hB] using hyz

/-- At a fixed target the clock vector is monotone in the source. -/
theorem brownianRectangleRightmostClocks_mono_source {a b y : ℝ} (hab : a ≤ b) (n : ℕ)
    (f : ℕ → C(ℝ,ℝ)) : brownianRectangleRightmostClocks a y n f ≤ brownianRectangleRightmostClocks b y n f :=
  brownianRectangleRightmostClocks_mono_endpoints hab le_rfl n f

/-- Endpoint ordering persists in every joint Brownian rectangle clock limit. -/
theorem ae_brownianRectangleRightmostClocks_mono_endpoints_of_limit
    {I : Type*} [Countable I] (s t : I → ℝ) (d : ℕ → ℕ)
    {ν : ℕ → ProbabilityMeasure ((ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ))}
    {π : ProbabilityMeasure (((ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ)) × (I → ℕ → ℝ))}
    (hπ : Tendsto (fun n ↦ (ν n).map (fun p ↦ (p,
      fun i ↦ brownianRectangleRightmostClocks (s i) (t i) (d n) p.1))) atTop (𝓝 π)) :
    ∀ᵐ p ∂π.toMeasure, ∀ i j : I, s i ≤ s j → t i ≤ t j → p.2 i ≤ p.2 j := by
  have hOne (i j : I) (r : ℕ) : ∀ᵐ p ∂π.toMeasure,
      s i ≤ s j → t i ≤ t j → p.2 i r ≤ p.2 j r := by
    by_cases h : s i ≤ s j ∧ t i ≤ t j
    · let X := RectangleClockSamples I
      let E : Set X := {p | p.2 j r < p.2 i r}
      have cCoord (a : I) : Continuous (fun p : X ↦ p.2 a r) :=
        (continuous_apply r).comp ((continuous_apply a).comp continuous_snd)
      have cE : IsOpen E := isOpen_lt (cCoord j) (cCoord i)
      let Q (n : ℕ) (p : (ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ)) : X :=
        (p, fun a ↦ brownianRectangleRightmostClocks (s a) (t a) (d n) p.1)
      have mQ n : Measurable (Q n) := measurable_id.prodMk (Measurable.of_eval fun a ↦
        (measurable_brownianRectangleRightmostClocks (s a) (t a) (d n)).comp measurable_fst)
      have hZero (n : ℕ) : ((ν n).map (Q n)).toMeasure E = 0 := by
        rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (mQ n) cE.measurableSet]
        apply measure_eq_zero_iff_ae_notMem.mpr
        apply ae_of_all
        intro p hp
        change brownianRectangleRightmostClocks (s j) (t j) (d n) p.1 r <
          brownianRectangleRightmostClocks (s i) (t i) (d n) p.1 r at hp
        exact hp.not_ge (brownianRectangleRightmostClocks_mono_endpoints h.1 h.2 (d n) p.1 r)
      have hNull : π.toMeasure E = 0 := by
        apply le_antisymm _ zero_le
        have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hπ cE
        change π.toMeasure E ≤ liminf (fun n ↦ ((ν n).map (Q n)).toMeasure E) atTop at h
        simpa only [hZero, liminf_const] using h
      exact (measure_eq_zero_iff_ae_notMem.mp hNull).mono fun _ hp _ _ ↦ le_of_not_gt hp
    · exact ae_of_all _ fun _ h₀ h₁ ↦ (h ⟨h₀,h₁⟩).elim
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr (hOne i j)] with p hp
  exact fun i j hs ht r ↦ hp i j r hs ht

/-- Source ordering persists in every joint Brownian rectangle clock limit. -/
theorem ae_brownianRectangleRightmostClocks_mono_sources_of_limit
    {I : Type*} [Countable I] (s t : I → ℝ) (d : ℕ → ℕ)
    {ν : ℕ → ProbabilityMeasure ((ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ))}
    {π : ProbabilityMeasure (((ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ)) × (I → ℕ → ℝ))}
    (hπ : Tendsto (fun n ↦ (ν n).map (fun p ↦ (p,
      fun i ↦ brownianRectangleRightmostClocks (s i) (t i) (d n) p.1))) atTop (𝓝 π)) :
    ∀ᵐ p ∂π.toMeasure, ∀ i j : I, s i ≤ s j → t i = t j → p.2 i ≤ p.2 j :=
  (ae_brownianRectangleRightmostClocks_mono_endpoints_of_limit s t d hπ).mono fun _ h i j hs ht ↦
    h i j hs ht.le

/-- The fixed-depth comparison holds on every actual weak joint clock
limit with the canonical Airy ranked marginal. Only strict inequalities
at the two cut clocks are required to transfer the comparison. -/
theorem ae_brownianRectangleClock_bounds_canonical_of_limit
    {I : Type*} [Countable I] (s t : I → ℝ) {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    {ν : ℕ → ProbabilityMeasure ((ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ))}
    {π : ProbabilityMeasure (((ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ)) × (I → ℕ → ℝ))}
    (hπ : Tendsto (fun n ↦ (ν n).map (fun p ↦ (p,
      fun i ↦ brownianRectangleRightmostClocks (s i) (t i) (d n) p.1))) atTop (𝓝 π))
    (hRank : π.toMeasure.map (Prod.fst ∘ Prod.fst) = parabolicAiryRankedPathLaw)
    (i j : I) (x : {q : ℚ // 0 < q}) (y : ℚ) (hi : t i = y) (hj : t j = y)
    (k r : ℕ) (hr : r ≤ k+1) (hxy : airySheetLastPassageStart x.val k ≤ (y:ℝ)) :
    ∀ᵐ p ∂π.toMeasure,
      p.2 i (k+1) < airySheetLastPassageStart x.val k →
      airySheetLastPassageStart x.val k < p.2 j (k+1) →
      p.2 i r ≤ lineEnsembleReverseJumpTimes k (rightmostAiryFiniteGeodesic x.val y k p.1.1) r ∧
        lineEnsembleReverseJumpTimes k (rightmostAiryFiniteGeodesic x.val y k p.1.1) r ≤ p.2 j r := by
  let X := RectangleClockSamples I
  let Q (n : ℕ) (p : (ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ)) : X :=
    (p, fun a ↦ brownianRectangleRightmostClocks (s a) (t a) (d n) p.1)
  let V (p : X) := rightmostAiryFiniteGeodesic x.val y k p.1.1
  let R (p : X) := (p,V p)
  have mQ n : Measurable (Q n) := measurable_id.prodMk (Measurable.of_eval fun a ↦
    (measurable_brownianRectangleRightmostClocks (s a) (t a) (d n)).comp measurable_fst)
  have mR : Measurable R := measurable_id.prodMk
    ((measurable_rightmostAiryFiniteGeodesic x.val y k).comp (measurable_fst.comp measurable_fst))
  have hU : ∀ᵐ p ∂π.toMeasure, HasUniqueLastPassageGeodesic p.1.1 0 k
      (airySheetLastPassageStart x.val k) y := by
    let P : X → ℕ → C(ℝ,ℝ) := Prod.fst ∘ Prod.fst
    have hPres : MeasurePreserving P π.toMeasure parabolicAiryRankedPathLaw :=
      ⟨measurable_fst.comp measurable_fst,hRank⟩
    exact hPres.quasiMeasurePreserving.ae
      (ae_parabolicAiryLastPassage_rationalSources_unique.mono fun f hf ↦ hf k x y hxy)
  have hπR : Tendsto (fun n ↦ ((ν n).map (Q n)).map R) atTop (𝓝 (π.map R)) := by
    apply tendsto_probabilityMeasure_map_of_ae_varying_continuous hπ (fun _ ↦ R) R (fun _ ↦ mR) mR
    filter_upwards [hU] with p hp
    have cV : ContinuousAt V p := by
      have cP : Continuous (fun q : X ↦ q.1.1) := continuous_fst.comp continuous_fst
      change ContinuousAt (rightmostAiryFiniteGeodesic x.val y k ∘ fun q : X ↦ q.1.1) p
      exact (continuousAt_rightmostAiryFinite_of_unique k hxy hp).comp
        (f := fun q : X ↦ q.1.1) (x := p) cP.continuousAt
    have cR : ContinuousAt R p := continuousAt_id.prodMk cV
    exact cR.tendsto.comp tendsto_snd
  let E : Set (X × (Fin (k+2) → ℝ)) := {p |
    p.1.2 i (k+1) < airySheetLastPassageStart x.val k ∧
    airySheetLastPassageStart x.val k < p.1.2 j (k+1) ∧
    (lineEnsembleReverseJumpTimes k p.2 r < p.1.2 i r ∨ p.1.2 j r < lineEnsembleReverseJumpTimes k p.2 r)}
  have cC (a : I) (l : ℕ) : Continuous (fun p : X × (Fin (k+2) → ℝ) ↦ p.1.2 a l) :=
    (continuous_apply l).comp ((continuous_apply a).comp (continuous_snd.comp continuous_fst))
  have cJ : Continuous (fun p : X × (Fin (k+2) → ℝ) ↦ lineEnsembleReverseJumpTimes k p.2 r) :=
    (continuous_apply _).comp continuous_snd
  have cE : IsOpen E := (isOpen_lt (cC i (k+1)) continuous_const).inter
    ((isOpen_lt continuous_const (cC j (k+1))).inter ((isOpen_lt cJ (cC i r)).union (isOpen_lt (cC j r) cJ)))
  have hZero : ∀ᶠ n in atTop, (((ν n).map (Q n)).map R).toMeasure E = 0 := by
    filter_upwards [hd.eventually_ge_atTop k,
      hd.eventually ((tendsto_standardAiryEdgeBrownianSource (s i)).eventually_le_atBot (y:ℝ)),
      hd.eventually ((tendsto_standardAiryEdgeBrownianSource (s j)).eventually_le_atBot (y:ℝ))] with n hn h₁ h₂
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, Measure.map_map mR (mQ n),
      Measure.map_apply (mR.comp (mQ n)) cE.measurableSet]
    apply measure_eq_zero_iff_ae_notMem.mpr
    apply ae_of_all
    intro p hp
    have hE : R (Q n p) ∈ E := hp
    rcases hE with ⟨hA,hB,hBad⟩
    change brownianRectangleRightmostClocks (s i) (t i) (d n) p.1 (k+1) < _ at hA
    change _ < brownianRectangleRightmostClocks (s j) (t j) (d n) p.1 (k+1) at hB
    rw [hi] at hA
    rw [hj] at hB
    have h := brownianRectangleClock_bounds_canonicalAtDepth_aux p.1 hn hxy h₁ h₂ hA.le hB.le r hr
    change lineEnsembleReverseJumpTimes k (rightmostAiryFiniteGeodesic x.val y k p.1) r <
      brownianRectangleRightmostClocks (s i) (t i) (d n) p.1 r ∨
      brownianRectangleRightmostClocks (s j) (t j) (d n) p.1 r <
        lineEnsembleReverseJumpTimes k (rightmostAiryFiniteGeodesic x.val y k p.1) r at hBad
    rw [hi,hj] at hBad
    exact hBad.elim h.1.not_gt h.2.not_gt
  have hNull : (π.map R).toMeasure E = 0 := le_antisymm
    ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hπR cE).trans
      (liminf_le_of_frequently_le' (hZero.mono fun _ h ↦ h.le).frequently)) zero_le
  have hRPres : MeasurePreserving R π.toMeasure (π.map R).toMeasure :=
    ⟨mR, by rw [ProbabilityMeasure.toMeasure_map]⟩
  filter_upwards [hRPres.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp hNull)] with p hp hA hB
  exact ⟨le_of_not_gt fun h ↦ hp ⟨hA,hB,Or.inl h⟩, le_of_not_gt fun h ↦ hp ⟨hA,hB,Or.inr h⟩⟩

/-- Neighboring lower and upper clock bounds at a single common occupied
interval are enough for exact stabilization at all sufficiently deep starts. -/
theorem airySheetLastPassageIncrement_stabilizes_of_neighbor_clock_overlap
    (f : ℕ → C(ℝ,ℝ)) {x y z : ℝ} (hx : 0 < x) (hyz : y ≤ z)
    {A₁ B₁ A₂ B₂ : ℕ → ℝ}
    (hBounds₁ : ∀ᶠ n : ℕ in atTop, ∀ r ≤ n+1,
      A₁ r ≤ lineEnsembleReverseJumpTimes n (rightmostAiryFiniteGeodesic x y n f) r ∧
        lineEnsembleReverseJumpTimes n (rightmostAiryFiniteGeodesic x y n f) r ≤ B₁ r)
    (hBounds₂ : ∀ᶠ n : ℕ in atTop, ∀ r ≤ n+1,
      A₂ r ≤ lineEnsembleReverseJumpTimes n (rightmostAiryFiniteGeodesic x z n f) r ∧
        lineEnsembleReverseJumpTimes n (rightmostAiryFiniteGeodesic x z n f) r ≤ B₂ r)
    (k : ℕ) (hk : max (B₁ (k+1)) (B₂ (k+1)) < min (A₁ k) (A₂ k)) :
    ∃ u ∈ Ioo (max (B₁ (k+1)) (B₂ (k+1))) (min (A₁ k) (A₂ k)),
      ∀ᶠ n in atTop, airySheetLastPassageIncrement f x y z n =
        lineEnsembleLastPassage f 0 k u z-lineEnsembleLastPassage f 0 k u y := by
  obtain ⟨u,hU₁,hU₂⟩ := exists_between hk
  refine ⟨u, ⟨hU₁,hU₂⟩, airySheetLastPassageIncrement_stabilizes_of_geodesic_shared_point x y z u k ?_⟩
  have hDepth : Tendsto (fun l : ℕ ↦ k+l) atTop atTop :=
    tendsto_atTop_mono (fun l ↦ Nat.le_add_left l k) tendsto_id
  have hStart := hDepth.eventually ((tendsto_airySheetLastPassageStart_atBot hx).eventually_le_atBot y)
  filter_upwards [hStart, hDepth.eventually hBounds₁, hDepth.eventually hBounds₂] with l hl h₁ h₂
  let p := rightmostAiryFiniteGeodesic x y (k+l) f
  let q := rightmostAiryFiniteGeodesic x z (k+l) f
  have hP := (isGreatest_rightmostAiryFiniteGeodesic x y (k+l) f hl).1
  have hQ := (isGreatest_rightmostAiryFiniteGeodesic x z (k+l) f (hl.trans hyz)).1
  have hRead (v : Fin (k+l+2) → ℝ) :
      lineEnsembleReverseJumpTimes (k+l) v (k+1) = v ⟨l,by omega⟩ ∧
        lineEnsembleReverseJumpTimes (k+l) v k = v ⟨l+1,by omega⟩ := by
    constructor <;> apply congrArg v <;> apply Fin.ext
    · change k+l+1-(k+1) = l
      omega
    · change k+l+1-k = l+1
      omega
  refine ⟨p,hP.1,q,hQ.1,hP.2,hQ.2,?_,?_,?_,?_⟩
  · rw [← (hRead p).1]
    exact ((h₁ (k+1) (by omega)).2.trans ((le_max_left _ _).trans hU₁.le))
  · rw [← (hRead p).2]
    exact hU₂.le.trans ((min_le_left _ _).trans (h₁ k (by omega)).1)
  · rw [← (hRead q).1]
    exact ((h₂ (k+1) (by omega)).2.trans ((le_max_right _ _).trans hU₁.le))
  · rw [← (hRead q).2]
    exact hU₂.le.trans ((min_le_right _ _).trans (h₂ k (by omega)).1)

end HalfSpaceKPZ.Polymer

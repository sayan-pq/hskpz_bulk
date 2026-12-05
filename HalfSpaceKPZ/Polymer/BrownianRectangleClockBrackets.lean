module

public import HalfSpaceKPZ.Polymer.BrownianRectangleClockLimit
public import HalfSpaceKPZ.Polymer.LandscapeNeighborCouplingIdentification

/-! # Exact endpoint increment bounds from limiting Brownian rectangle clocks -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private abbrev Paths := ℕ → C(ℝ,ℝ)
private abbrev Sheet := C(ℝ × ℝ,ℝ)

/-- At each finite rank the actual terminal clocks bound the full-depth
Brownian rectangle increment by their corresponding finite suffixes. -/
theorem standardBrownianRectangleEndpointPath_increment_clock_bounds
    (f : ℕ → C(ℝ,ℝ)) {x y z : ℝ} {n j : ℕ} (hj : j ≤ n)
    (hs : standardAiryEdgeBrownianSource x n ≤ y) (hyz : y ≤ z) :
    let r₁ := brownianRectangleRightmostClocks x y n f (j+1)
    let r₂ := brownianRectangleRightmostClocks x z n f (j+1)
    let F := standardBrownianRectangleEndpointPath x n f
    lineEnsembleLastPassage f 0 j r₁ z-lineEnsembleLastPassage f 0 j r₁ y ≤ F z-F y ∧
      (r₂ ≤ y → F z-F y ≤ lineEnsembleLastPassage f 0 j r₂ z-lineEnsembleLastPassage f 0 j r₂ y) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
  let n := j+l
  let s := standardAiryEdgeBrownianSource x n
  have hsY : standardAiryEdgeBrownianSource x n ≤ y := hs
  have hsZ : standardAiryEdgeBrownianSource x n ≤ z := hsY.trans hyz
  let p := rightmostLineEnsembleGeodesic f 0 n hsY
  let q := rightmostLineEnsembleGeodesic f 0 n hsZ
  let i : Fin (n+2) := ⟨l,by unfold n; omega⟩
  have hp := (isGreatest_rightmostLineEnsembleGeodesic f 0 n hsY).1
  have hq := (isGreatest_rightmostLineEnsembleGeodesic f 0 n hsZ).1
  have hr₁ : brownianRectangleRightmostClocks x y n f (j+1) = p i := by
    simp only [brownianRectangleRightmostClocks,dite_eq_left hsY,lineEnsembleReverseJumpTimes]
    apply congrArg p
    apply Fin.ext
    change n+1-(j+1) = l
    unfold n
    omega
  have hr₂ : brownianRectangleRightmostClocks x z n f (j+1) = q i := by
    simp only [brownianRectangleRightmostClocks,dite_eq_left hsZ,lineEnsembleReverseJumpTimes]
    apply congrArg q
    apply Fin.ext
    change n+1-(j+1) = l
    unfold n
    omega
  intro r₁ r₂ F
  have hF : F z-F y = lineEnsembleLastPassage f 0 n s z-lineEnsembleLastPassage f 0 n s y := by
    unfold F
    rw [standardBrownianRectangleEndpointPath_apply_of_source_le _ _ _ (hs.trans hyz),
      standardBrownianRectangleEndpointPath_apply_of_source_le _ _ _ hs]
    ring
  have hpY : p i ≤ y := (hp.1.1 (Fin.le_last _)).trans_eq hp.1.2.2
  change _ ≤ F z-F y ∧ (_ → F z-F y ≤ _)
  rw [hF]
  constructor
  · obtain ⟨a,ha,haMax,_⟩ := exists_lineEnsembleLastPassage_maximizer f 0 j (hpY.trans hyz)
    have he : r₁ = p i := hr₁
    rw [he]
    exact lineEnsembleLastPassage_increment_ge_of_ordered_entrance f 0 j l hp.1 ha hp.2 haMax le_rfl hyz
  · intro hR
    have hRY : q i ≤ y := hr₂ ▸ hR
    obtain ⟨a,ha,haMax,_⟩ := exists_lineEnsembleLastPassage_maximizer f 0 j hRY
    have he : r₂ = q i := hr₂
    rw [he]
    exact lineEnsembleLastPassage_increment_le_of_ordered_entrance f 0 j l hq.1 ha hq.2 haMax le_rfl hyz

set_option maxHeartbeats 800000 in
/-- The complete joint limit keeps the finite-suffix lower bound and the
upper bound whenever the later terminal entrance lies strictly before the
earlier terminal time. This uses the actual same-environment prelimit rows. -/
theorem ae_standardBrownianRectangle_increment_clock_bounds_of_limit
    {I : Type*} [Countable I] (x y : I → ℝ) {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    {νs : ℕ → ProbabilityMeasure ((ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ))}
    {π : ProbabilityMeasure (((ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ)) × (I → ℕ → ℝ))}
    (hπ : Tendsto (fun n ↦ (νs n).map (fun p ↦ (p,
      fun i ↦ brownianRectangleRightmostClocks (x i) (y i) (d n) p.1))) atTop (𝓝 π))
    (hRow : ∀ n (a : ℝ), 0 ≤ a → ∀ᵐ p ∂(νs n).toMeasure,
      ∀ u ≥ standardAiryEdgeBrownianSource a (d n),
        p.2 (a,u) = standardBrownianRectangleEndpointPath a (d n) p.1 u)
    (i i' : I) (hx : 0 ≤ x i) (hSame : x i' = x i) (hy : y i ≤ y i') (j : ℕ) :
    ∀ᵐ p ∂π.toMeasure,
      let r₁ := p.2 i (j+1)
      let r₂ := p.2 i' (j+1)
      let f := p.1.1
      let D := landscapeRowIncrement p.1.2 (x i) (y i) (y i')
      lineEnsembleLastPassage f 0 j r₁ (y i')-lineEnsembleLastPassage f 0 j r₁ (y i) ≤ D ∧
        (r₂ < y i → D ≤ lineEnsembleLastPassage f 0 j r₂ (y i')-lineEnsembleLastPassage f 0 j r₂ (y i)) := by
  let Q (n : ℕ) (p : Paths × Sheet) := (p,fun i ↦ brownianRectangleRightmostClocks (x i) (y i) (d n) p.1)
  let P (n : ℕ) := (νs n).map (Q n)
  let r (i : I) (p : (Paths × Sheet) × (I → ℕ → ℝ)) := p.2 i (j+1)
  let L (a : I) (p : (Paths × Sheet) × (I → ℕ → ℝ)) :=
    lineEnsembleLastPassage p.1.1 0 j (r a p) (y i')-lineEnsembleLastPassage p.1.1 0 j (r a p) (y i)
  let D (p : (Paths × Sheet) × (I → ℕ → ℝ)) := landscapeRowIncrement p.1.2 (x i) (y i) (y i')
  let E : Set ((Paths × Sheet) × (I → ℕ → ℝ)) := {p | D p < L i p ∨ (r i' p < y i ∧ L i' p < D p)}
  have cr (a : I) : Continuous (r a) :=
    (continuous_apply (j+1)).comp ((continuous_apply a).comp continuous_snd)
  have cL (a : I) : Continuous (L a) := by
    have c (u : ℝ) : Continuous (fun p : (Paths × Sheet) × (I → ℕ → ℝ) ↦
        lineEnsembleLastPassage p.1.1 0 j (r a p) u) :=
      (continuous_lineEnsembleLastPassage 0 j).comp ((continuous_fst.comp continuous_fst).prodMk
        ((cr a).prodMk continuous_const))
    exact (c (y i')).sub (c (y i))
  have cD : Continuous D := by
    have c (u : ℝ) : Continuous (fun p : (Paths × Sheet) × (I → ℕ → ℝ) ↦ p.1.2 (x i,u)) :=
      (continuous_eval_const (x i,u)).comp (continuous_snd.comp continuous_fst)
    exact (c (y i')).sub (c (y i))
  have cE : IsOpen E := (isOpen_lt cD (cL i)).union
    ((isOpen_lt (cr i') continuous_const).inter (isOpen_lt (cL i') cD))
  have mQ (n : ℕ) : Measurable (Q n) := measurable_id.prodMk (Measurable.of_eval fun a ↦
    (measurable_brownianRectangleRightmostClocks (x a) (y a) (d n)).comp measurable_fst)
  have hZero : ∀ᶠ n in atTop, (P n).toMeasure E = 0 := by
    filter_upwards [hd.eventually_ge_atTop j,
      ((tendsto_standardAiryEdgeBrownianSource (x i)).comp hd).eventually_le_atBot (y i)] with n hn hs
    change ((νs n).toMeasure.map (Q n)) E = 0
    rw [Measure.map_apply (mQ n) cE.measurableSet]
    have hAE : ∀ᵐ p ∂(νs n).toMeasure, Q n p ∉ E := by
      filter_upwards [hRow n (x i) hx] with p hp
      have h := standardBrownianRectangleEndpointPath_increment_clock_bounds p.1 hn hs hy
      dsimp only at h
      have he₂ : r i' (Q n p) = brownianRectangleRightmostClocks (x i) (y i') (d n) p.1 (j+1) := by
        change brownianRectangleRightmostClocks (x i') (y i') (d n) p.1 (j+1) = _
        rw [hSame]
      have hD : D (Q n p) = standardBrownianRectangleEndpointPath (x i) (d n) p.1 (y i')-
          standardBrownianRectangleEndpointPath (x i) (d n) p.1 (y i) := by
        change p.2 (x i,y i')-p.2 (x i,y i) = _
        rw [hp (y i') (hs.trans hy),hp (y i) hs]
      rintro (hbad | ⟨hcut,hbad⟩)
      · change D (Q n p) < L i (Q n p) at hbad
        rw [hD] at hbad
        exact hbad.not_ge h.1
      · have hcut' := hcut.le
        change r i' (Q n p) ≤ y i at hcut'
        rw [he₂] at hcut'
        change L i' (Q n p) < D (Q n p) at hbad
        unfold L at hbad
        rw [he₂,hD] at hbad
        exact hbad.not_ge (h.2 hcut')
    change (νs n).toMeasure {p | Q n p ∈ E} = 0
    simpa only [not_not] using ae_iff.mp hAE
  have hNull : π.toMeasure E = 0 := le_antisymm
    ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hπ cE).trans
      (liminf_le_of_frequently_le' (hZero.mono fun _ h ↦ h.le).frequently)) zero_le
  have hAE : ∀ᵐ p ∂π.toMeasure, p ∉ E := measure_eq_zero_iff_ae_notMem.mp hNull
  filter_upwards [hAE] with p hp
  refine ⟨le_of_not_gt fun h ↦ hp (Or.inl h),fun hc ↦ le_of_not_gt fun h ↦ hp (Or.inr ⟨hc,h⟩)⟩

end HalfSpaceKPZ.Polymer

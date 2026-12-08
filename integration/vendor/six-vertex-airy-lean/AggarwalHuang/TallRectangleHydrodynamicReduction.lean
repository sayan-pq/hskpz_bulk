import AggarwalHuang.TallRectangleEndpointNet
import AggarwalHuang.TallRectangleTailEvents

/-!
# From fixed-boundary convergence to Proposition 16.3

On the physical time interval of length `4 k^(1/3)`, the standard
Brownian scale is `sqrt (4 k^(1/3))`. After dividing physical heights
by `2 k^(2/3)`, the bridge variance is `1/k`. The finite net separates
the uniformity argument from the fixed-endpoint limit in Lemma 8.1.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped Topology ENNReal BoundedContinuousFunction

noncomputable section

/-- The Brownian standard deviation for the physical time interval. -/
def tallBridgeUnitScale (k : ℕ) : ℝ :=
  Real.sqrt (4 * onScaleTime k)

/-- The divisor for a unit bridge height, yielding the paper's height scale. -/
def tallBridgeHeightScale (k : ℕ) : ℝ :=
  2 * onScaleTime k ^ 2 / tallBridgeUnitScale k

theorem tallBridgeUnitScale_pos {k : ℕ} (hk : 0 < k) : 0 < tallBridgeUnitScale k :=
  Real.sqrt_pos_of_pos (mul_pos (by norm_num) (onScaleTime_pos hk))

theorem tallBridgeHeightScale_pos {k : ℕ} (hk : 0 < k) : 0 < tallBridgeHeightScale k :=
  div_pos (mul_pos (by norm_num) (sq_pos_of_pos (onScaleTime_pos hk))) (tallBridgeUnitScale_pos hk)

/-- The bridge variance after the height rescaling is exactly `1/k`. -/
theorem tallBridgeHeightScale_sq {k : ℕ} (hk : 0 < k) :
    tallBridgeHeightScale k ^ 2 = (k:ℝ) := by
  have hk' : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
  have hT := onScaleTime_pos hk
  have hP : onScaleTime k ^ 3 = (k:ℝ) := by
    unfold onScaleTime
    rw [← Real.rpow_natCast,← Real.rpow_mul hk']
    norm_num
  rw [tallBridgeHeightScale,div_pow,tallBridgeUnitScale,Real.sq_sqrt (by positivity),← hP]
  apply (div_eq_iff (by positivity : (4*onScaleTime k:ℝ) ≠ 0)).mpr
  ring

theorem tallBridge_normalized_endpoint {k : ℕ} (hk : 0 < k) (a : ℝ) :
    (a/tallBridgeUnitScale k)/tallBridgeHeightScale k = a/(2*onScaleTime k^2) := by
  have hU := (tallBridgeUnitScale_pos hk).ne'
  have hT := (onScaleTime_pos hk).ne'
  unfold tallBridgeHeightScale
  field_simp

/-- The fixed reference boundaries in variance-one bridge coordinates. -/
def tallFixedBridgeEndpoint (G : ℝ → ℝ) (k n : ℕ) (i : Fin n) : ℝ :=
  tallBridgeHeightScale k * tallRankReferenceSample G k n i

theorem tallFixedBridgeEndpoint_normalized {G : ℝ → ℝ} {k n : ℕ} (hk : 0 < k) :
    (fun i => tallFixedBridgeEndpoint G k n i / tallBridgeHeightScale k) =
      tallRankReferenceSample G k n := by
  funext i
  simp only [tallFixedBridgeEndpoint, mul_div_cancel_left₀ _ (tallBridgeHeightScale_pos hk).ne']

/-- A deterministic limiting process and the fixed-boundary convergence
along exact integer aspect ratios. Its continuity is weak continuity
of the finite measures, including at the two endpoints. -/
structure IsTallFixedBridgeLimit (L : ℝ) (G H : ℝ → ℝ) (ν : UnitTime → Measure ℝ) : Prop where
  total : ∀ t, ν t univ = ENNReal.ofReal (L^(3/2:ℝ))
  start : ν unitTimeZero = tallRankProfileMeasure G (L^(3/2:ℝ))
  finish : ν unitTimeOne = tallRankProfileMeasure H (L^(3/2:ℝ))
  continuous : ∀ f : ℝ →ᵇ ℝ, Continuous fun t => ∫ z, f z ∂ν t
  converges : ∀ ε > (0:ℝ), ∀ ρ > (0:ℝ), ∀ᶠ k : ℕ in atTop,
    ∀ n : ℕ, k ≤ n → (n:ℝ) = L^(3/2:ℝ)*(k:ℝ) →
      ∃ E : Set (BridgeFamily n), MeasurableSet E ∧
        (freeOrderedBridgeMeasure
          (tallFixedBridgeEndpoint G k n) (tallFixedBridgeEndpoint H k n)).real Eᶜ ≤ ρ ∧
        ∀ p ∈ E, p ∈ freeBridgeOrdered n ∧ ∀ t,
          TallTailApprox ε (tallEmpiricalTail k (fun i => p i t/tallBridgeHeightScale k))
            (fun z => (ν t).real (Ici z))

/-- The fixed-boundary portion of Lemma 8.1 needed for Proposition 16.3. -/
def HasTallFixedBridgeLimits : Prop :=
  ∀ L ≥ 1, ∀ U ≥ 0, ∀ G H : ℝ → ℝ,
    TallRectangleEndpointProfile L U G → TallRectangleEndpointProfile L U H →
    ∃ ν : UnitTime → Measure ℝ, IsTallFixedBridgeLimit L G H ν

private theorem tail_antitone {ν : Measure ℝ} (hν : ν univ ≠ ∞) :
    Antitone (fun z : ℝ => ν.real (Ici z)) :=
  fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)
    (ne_top_of_le_ne_top hν (measure_mono (subset_univ _)))

/-- Whether the physical endpoint array is approximated by a finite-net center. -/
def TallEndpointMatches {n : ℕ} (k : ℕ) (θ : ℝ) (G : ℝ → ℝ) (a : Fin n → ℝ) : Prop :=
  TallTailApprox (θ/5+θ/5+θ/5)
    (tallEmpiricalTail k (fun i => a i/(2*onScaleTime k^2)))
    (tallEmpiricalTail k (tallRankReferenceSample G k n))

theorem isClosed_tallEndpointMatches {n : ℕ} {k : ℕ} (hk : 0 < k)
    (θ : ℝ) (G : ℝ → ℝ) : IsClosed {a : Fin n → ℝ | TallEndpointMatches k θ G a} := by
  let ν := tallEmpiricalMeasure k (tallRankReferenceSample G k n)
  have hν : ν univ ≠ ∞ := by
    dsimp only [ν]
    rw [tallEmpiricalMeasure,smul_apply,smul_eq_mul,← Measure.sum_fintype,Measure.sum_apply _ MeasurableSet.univ]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast hk.ne')) (by simp)
  let scale (a : Fin n → ℝ) (i : Fin n) := a i/(2*onScaleTime k^2)
  have hC : Continuous scale := continuous_pi fun i => (continuous_apply i).div_const _
  have h := (isClosed_tallEmpiricalTailApprox k (θ/5+θ/5+θ/5) ν hν).preimage hC
  simpa only [TallEndpointMatches,scale,preimage_setOf_eq,ν,tallEmpiricalMeasure_tail] using h

/-- A single finite family of boundary profiles and limiting processes
works for all admissible endpoint arrays once the rank is large enough.
The conditions selecting a profile and the resulting path events are
measurable. -/
theorem eventually_tallRectangle_uniformFiniteLimit
    (hLimit : HasTallFixedBridgeLimits) {L B θ : ℝ}
    (hL : 1 ≤ L) (hB : 1 ≤ B) (hθ : 0 < θ) :
    ∃ (D : Set (ℝ → ℝ)) (ν : D → D → UnitTime → Measure ℝ), D.Finite ∧
      (∀ G : D, TallRectangleEndpointProfile L (10*B^3) G) ∧
      (∀ G H : D, IsTallFixedBridgeLimit L G H (ν G H)) ∧
      ∀ᶠ k : ℕ in atTop, 0 < k ∧ ∀ n : ℕ, k ≤ n → (n:ℝ) = L^(3/2:ℝ)*(k:ℝ) →
        (∀ a : Fin n → ℝ, Antitone a → TallRectangleEndpointData k B a →
          ∃ G : D, TallEndpointMatches k θ G a) ∧
        (∀ (a b : Fin n → ℝ) (G H : D), StrictAnti a → StrictAnti b →
          TallEndpointMatches k θ G a → TallEndpointMatches k θ H b →
          (freeOrderedBridgeMeasure (fun i => a i/tallBridgeUnitScale k)
            (fun i => b i/tallBridgeUnitScale k)).real
            (tallBridgeTailEvent n k (tallBridgeHeightScale k) θ (ν G H))ᶜ ≤ θ) := by
  classical
  let U := 10*B^3
  let M := L^(3/2:ℝ)
  let ε := θ/5
  let tail (G : ℝ → ℝ) (z : ℝ) := (tallRankProfileMeasure G M).real (Ici z)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  obtain ⟨D,hD,hDP,hCover⟩ := finite_cover_tallRectangleEndpointProfiles
    (zero_le_one.trans hL) hU hε
  letI : Finite D := hD.to_subtype
  have hFixed (G H : D) : ∃ ν : UnitTime → Measure ℝ, IsTallFixedBridgeLimit L G H ν :=
    hLimit L hL U hU G H (hDP G G.2) (hDP H H.2)
  choose ν hν using hFixed
  refine ⟨D,ν,hD,fun G => hDP G G.2,hν,?_⟩
  have hSampling (G : D) := eventually_tallRankReferenceSample_tailApprox hM hε
    (hDP G G.2).2.1 (hDP G G.2).1
  have hAllSamples := eventually_all.mpr hSampling
  have hAllLimits : ∀ᶠ k : ℕ in atTop, ∀ GH : D × D, ∀ n : ℕ,
      k ≤ n → (n:ℝ) = M*(k:ℝ) →
      ∃ E : Set (BridgeFamily n), MeasurableSet E ∧
        (freeOrderedBridgeMeasure (tallFixedBridgeEndpoint GH.1 k n)
          (tallFixedBridgeEndpoint GH.2 k n)).real Eᶜ ≤ θ/2 ∧
        ∀ p ∈ E, p ∈ freeBridgeOrdered n ∧ ∀ t,
          TallTailApprox ε (tallEmpiricalTail k (fun i => p i t/tallBridgeHeightScale k))
            (fun z => (ν GH.1 GH.2 t).real (Ici z)) :=
    eventually_all.mpr fun GH => (hν GH.1 GH.2).converges ε hε (θ/2) (half_pos hθ)
  filter_upwards [eventually_gt_atTop (0:ℕ),hAllSamples,hAllLimits,
    eventually_tallRectangleEndpoint_profileApprox hB hL hε]
    with k hk hSamples hLimits hApprox
  refine ⟨hk,fun n hkn hRatio => ?_⟩
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hMass : (n:ℝ)/k = M := (div_eq_iff hk'.ne').mpr hRatio
  refine ⟨?_,?_⟩
  · intro a ha hDa
    obtain ⟨F,hF,hAF⟩ := hApprox n hkn hRatio a ha hDa
    obtain ⟨G,hG,hFG⟩ := hCover F hF
    let G' : D := ⟨G,hG⟩
    obtain ⟨_,hSG⟩ := (hSamples G').2 n hMass
    refine ⟨G',?_⟩
    have hA : TallTailApprox ε (tallEmpiricalTail k (fun i => a i/(2*onScaleTime k^2)))
        (tail F) := TallTailApprox.swap hAF
    exact (hA.trans hFG).trans (TallTailApprox.swap hSG)
  intro a b G H ha hb hAG hBH
  let a₀ (i : Fin n) := a i/tallBridgeUnitScale k
  let b₀ (i : Fin n) := b i/tallBridgeUnitScale k
  let S := tallBridgeHeightScale k
  have hUnit := tallBridgeUnitScale_pos hk
  have hS := tallBridgeHeightScale_pos hk
  have ha₀ : StrictAnti a₀ := fun _ _ h => div_lt_div_of_pos_right (ha h) hUnit
  have hb₀ : StrictAnti b₀ := fun _ _ h => div_lt_div_of_pos_right (hb h) hUnit
  have hR (G : D) : StrictAnti (tallFixedBridgeEndpoint G k n) := by
    intro i j hij
    exact mul_lt_mul_of_pos_left (((hSamples G).2 n hMass).1 hij) hS
  have hRank (x : Fin n → ℝ) (G : D) (h : TallEndpointMatches k θ G x) :
      TallTailApprox (ε+ε+ε) (tallEmpiricalTail k (fun i => (x i/tallBridgeUnitScale k)/S))
        (tallEmpiricalTail k (fun i => tallFixedBridgeEndpoint G k n i/S)) := by
    have hF₀ : (fun i => (x i/tallBridgeUnitScale k)/S) =
        fun i => x i/(2*onScaleTime k^2) := by
      funext i
      exact tallBridge_normalized_endpoint hk (x i)
    rw [hF₀,tallFixedBridgeEndpoint_normalized hk]
    exact h
  obtain ⟨E,hE,hPr,hGood⟩ := hLimits (G,H) n hkn hRatio
  let ref (t : UnitTime) (z : ℝ) := (ν G H t).real (Ici z)
  have hFinite (t : UnitTime) : ν G H t univ ≠ ∞ := by
    rw [(hν G H).total t]
    exact ENNReal.ofReal_ne_top
  have hRefMass (t : UnitTime) (z : ℝ) : ref t z ∈ Icc 0 ((n:ℝ)/k) := by
    refine ⟨ENNReal.toReal_nonneg,?_⟩
    have h := measureReal_mono (μ := ν G H t) (subset_univ (Ici z)) (hFinite t)
    simp only [measureReal_def,(hν G H).total t] at h
    change _ ≤ (ENNReal.ofReal M).toReal at h
    rw [ENNReal.toReal_ofReal hM.le] at h
    exact h.trans_eq hMass.symm
  have hη : 0 ≤ ε+ε+ε := by positivity
  have hSlack : ε+ε+ε+ε < θ := by dsimp [ε]; linarith only [hθ]
  obtain ⟨F,hF,hP,hFGood⟩ := freeBridge_uniform_tail_transfer (a := a₀) (b := b₀)
    hk hS hη hε.le hSlack ha₀ hb₀ (hR G) (hR H) (hRank a G hAG) (hRank b H hBH)
    (fun t => tail_antitone (hFinite t)) hRefMass hE hGood
  have hSub : F ⊆ tallBridgeTailEvent n k S θ (ν G H) := fun p hp => hFGood p hp
  have hCompare : (freeOrderedBridgeMeasure a₀ b₀).real
      (tallBridgeTailEvent n k S θ (ν G H))ᶜ ≤ (freeOrderedBridgeMeasure a₀ b₀).real Fᶜ := by
    rw [freeOrderedBridgeMeasure_real_apply,freeOrderedBridgeMeasure_real_apply]
    exact div_le_div_of_nonneg_right
      (measureReal_mono (compl_subset_compl.mpr hSub) (measure_ne_top _ _)) ENNReal.toReal_nonneg
  linarith only [hPr,hP,hCompare]

/-- Uniform convergence over the endpoint data of Proposition 16.3,
conditional on the fixed-boundary hydrodynamic limit alone. -/
theorem eventually_tallRectangle_uniformLimit
    (hLimit : HasTallFixedBridgeLimits) {L B θ : ℝ}
    (hL : 1 ≤ L) (hB : 1 ≤ B) (hθ : 0 < θ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k ≤ n → (n:ℝ) = L^(3/2:ℝ)*(k:ℝ) →
      ∀ a b : Fin n → ℝ, StrictAnti a → StrictAnti b →
      TallRectangleEndpointData k B a → TallRectangleEndpointData k B b →
      ∃ (G H : ℝ → ℝ) (ν : UnitTime → Measure ℝ) (E : Set (BridgeFamily n)),
        TallRectangleEndpointProfile L (10*B^3) G ∧
        TallRectangleEndpointProfile L (10*B^3) H ∧
        IsTallFixedBridgeLimit L G H ν ∧ MeasurableSet E ∧
        (freeOrderedBridgeMeasure (fun i => a i/tallBridgeUnitScale k)
          (fun i => b i/tallBridgeUnitScale k)).real Eᶜ ≤ θ ∧
        ∀ p ∈ E, p ∈ freeBridgeOrdered n ∧ ∀ t,
          TallTailApprox θ (tallEmpiricalTail k (fun i => p i t/tallBridgeHeightScale k))
            (fun z => (ν t).real (Ici z)) := by
  obtain ⟨D,ν,_,hD,hLimitD,hEvent⟩ := eventually_tallRectangle_uniformFiniteLimit hLimit hL hB hθ
  filter_upwards [hEvent] with k hk n hkn hRatio a b ha hb hDa hDb
  obtain ⟨hSelect,hGood⟩ := hk.2 n hkn hRatio
  obtain ⟨G,hG⟩ := hSelect a ha.antitone hDa
  obtain ⟨H,hH⟩ := hSelect b hb.antitone hDb
  have hFinite (t : UnitTime) : ν G H t univ ≠ ∞ := by
    rw [(hLimitD G H).total t]
    exact ENNReal.ofReal_ne_top
  exact ⟨G,H,ν G H,tallBridgeTailEvent n k (tallBridgeHeightScale k) θ (ν G H),hD G,hD H,
    hLimitD G H,measurableSet_tallBridgeTailEvent _ _ _ _ _ hFinite,
    hGood a b G H ha hb hG hH,fun _ hp => hp⟩

end

end AggarwalHuang

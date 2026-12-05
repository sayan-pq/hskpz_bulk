module

public import HalfSpaceKPZ.Polymer.LineEnsembleInfiniteGeodesic
public import HalfSpaceKPZ.Polymer.AiryRankedPathLaw

/-! # The probability estimate needed for subsequential Airy geodesics -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The canonical finite problem has a maximizing path whose entrance to
line `r` occurs below cutoff `a`. -/
@[expose] def AiryFiniteGeodesicEntranceBelow (x y : ℝ) (f : ℕ → C(ℝ,ℝ)) (n r : ℕ) (a : ℝ) : Prop :=
  ∃ q ∈ lineEnsembleJumpTimes n (airySheetLastPassageStart x n) y,
    lineEnsembleLastPassage f 0 n (airySheetLastPassageStart x n) y = lineEnsemblePathWeight f 0 n q ∧
      lineEnsembleReverseJumpTimes n q (r+1) < a

/-- Vanishing lower-tail probabilities for infinitely many deep starts
imply eventual boundedness of each fixed-rank entrance for almost every
canonical parabolic Airy ensemble. The event covers all maximizing paths. -/
theorem ae_bddBelow_airyFiniteGeodesic_entrances_of_limsup_tail (x y : ℝ)
    (hTail : ∀ r : ℕ, Tendsto (fun M : ℕ ↦ parabolicAiryRankedPathLaw
      {f | ∃ᶠ n : ℕ in atTop, AiryFiniteGeodesicEntranceBelow x y f n r (-(M:ℝ))})
      atTop (𝓝 0)) :
    ∀ᵐ f ∂parabolicAiryRankedPathLaw, ∀ r : ℕ, ∃ M : ℕ, ∀ᶠ n : ℕ in atTop,
      ¬AiryFiniteGeodesicEntranceBelow x y f n r (-(M:ℝ)) := by
  refine ae_all_iff.mpr fun r ↦ ?_
  let B (M : ℕ) := {f | ∃ᶠ n : ℕ in atTop, AiryFiniteGeodesicEntranceBelow x y f n r (-(M:ℝ))}
  have hNull : parabolicAiryRankedPathLaw (⋂ M, B M) = 0 := by
    refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds (hTail r) (Eventually.of_forall fun M ↦ ?_)) bot_le
    exact measure_mono (iInter_subset B M)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hNull] with f hf
  have hSome : ∃ M, f ∉ B M := by
    by_contra! hAll
    exact hf (mem_iInter.mpr hAll)
  obtain ⟨M,hM⟩ := hSome
  exact ⟨M,not_frequently.mp hM⟩

/-- The fixed-rank limsup estimate is sufficient to construct a
subsequential optimizing reverse clock vector on the actual Airy law. -/
theorem ae_exists_infiniteAiryGeodesic_of_entrance_limsup_tail {x : ℝ} (hx : 0 < x) (y : ℝ)
    (hTail : ∀ r : ℕ, Tendsto (fun M : ℕ ↦ parabolicAiryRankedPathLaw
      {f | ∃ᶠ n : ℕ in atTop, AiryFiniteGeodesicEntranceBelow x y f n r (-(M:ℝ))})
      atTop (𝓝 0)) :
    ∀ᵐ f ∂parabolicAiryRankedPathLaw, ∃ (q : (n : ℕ) → Fin (n+2) → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ᶠ n in atTop, q n ∈ lineEnsembleJumpTimes n (airySheetLastPassageStart x n) y ∧
        lineEnsembleLastPassage f 0 n (airySheetLastPassageStart x n) y = lineEnsemblePathWeight f 0 n (q n)) ∧
      ∃ c : ℕ → ℝ, Tendsto (fun n ↦ lineEnsembleReverseJumpTimes (φ n) (q (φ n))) atTop (𝓝 c) ∧
        IsInfiniteLineEnsembleGeodesic f 0 y c := by
  classical
  filter_upwards [ae_bddBelow_airyFiniteGeodesic_entrances_of_limsup_tail x y hTail] with f hf
  let s := airySheetLastPassageStart x
  let q (n : ℕ) : Fin (n+2) → ℝ := if h : s n ≤ y then
    (exists_lineEnsembleLastPassage_maximizer f 0 n h).choose else fun _ ↦ 0
  have hPath : ∀ᶠ n in atTop, q n ∈ lineEnsembleJumpTimes n (s n) y ∧
      lineEnsembleLastPassage f 0 n (s n) y = lineEnsemblePathWeight f 0 n (q n) := by
    filter_upwards [(tendsto_airySheetLastPassageStart_atBot hx).eventually_le_atBot y] with n hn
    simp only [q,dite_eq_left (show s n ≤ y from hn)]
    exact ⟨(exists_lineEnsembleLastPassage_maximizer f 0 n hn).choose_spec.1,
      (exists_lineEnsembleLastPassage_maximizer f 0 n hn).choose_spec.2.1⟩
  have hLoc (r : ℕ) : ∃ a : ℝ, ∀ᶠ n in atTop, a ≤ lineEnsembleReverseJumpTimes n (q n) (r+1) := by
    obtain ⟨M,hM⟩ := hf r
    refine ⟨-(M:ℝ),?_⟩
    filter_upwards [hPath,hM] with n hn hNo
    by_contra! hEntry
    exact hNo ⟨q n,hn.1,hn.2,hEntry⟩
  obtain ⟨φ,hφ,c,hConv,hGeo⟩ := exists_infiniteLineEnsembleGeodesic_of_bddBelow_entrances f 0 y s q hPath hLoc
  exact ⟨q,φ,hφ,hPath,c,hConv,hGeo⟩

/-- Uniform upper bounds on deeper entrances pass to an extracted
optimizing clock vector and ensure its entrance times tend to `-∞`. -/
theorem tendsto_extractedAiryGeodesic_atBot_of_upper_entrances {C : ℕ → ℕ → ℝ} {c : ℕ → ℝ}
    (hC : Tendsto C atTop (𝓝 c)) (hc : Antitone c)
    (hUpper : ∀ a : ℝ, ∃ r : ℕ, ∀ᶠ n in atTop, C n (r+1) ≤ a) : Tendsto c atTop atBot := by
  apply tendsto_atBot.mpr
  intro a
  obtain ⟨r,hr⟩ := hUpper a
  have he : c (r+1) ≤ a := le_of_tendsto
    ((continuous_apply (r+1)).continuousAt.tendsto.comp hC) hr
  filter_upwards [eventually_ge_atTop (r+1)] with i hi
  exact (hc hi).trans he

/-- Characteristic entrance bands, with source depth tending to infinity
at each fixed entrance rank before the entrance-rank limit. -/
@[expose] def AiryGeodesicCharacteristicEntrances (x : ℝ) (q : (n : ℕ) → Fin (n+2) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    |lineEnsembleReverseJumpTimes n (q n) (r+1)-airySheetLastPassageStart x r| ≤
      ε*Real.sqrt (((r+1:ℕ):ℝ))

/-- Normalized characteristic direction of an infinite Airy jump vector. -/
@[expose] def AiryGeodesicCharacteristicDirection (x : ℝ) (c : ℕ → ℝ) : Prop :=
  Tendsto (fun r : ℕ ↦ c (r+1)/Real.sqrt (((r+1:ℕ):ℝ))) atTop
    (𝓝 (-(1/Real.sqrt (2*x))))

/-- Characteristic bands at high ranks also give eventual lower bounds
at every fixed rank because reverse clocks are antitone. -/
theorem bddBelow_reverseJumpTimes_of_characteristic_entrances (x : ℝ)
    (q : (n : ℕ) → Fin (n+2) → ℝ)
    (hPath : ∀ᶠ n in atTop, Monotone (q n))
    (hBand : AiryGeodesicCharacteristicEntrances x q) :
    ∀ r : ℕ, ∃ a : ℝ, ∀ᶠ n in atTop, a ≤ lineEnsembleReverseJumpTimes n (q n) (r+1) := by
  let C (n : ℕ) := lineEnsembleReverseJumpTimes n (q n)
  let S (r : ℕ) := Real.sqrt (((r+1:ℕ):ℝ))
  intro r
  obtain ⟨j,hj,hJ⟩ := ((eventually_ge_atTop r).and (hBand 1 one_pos)).exists
  refine ⟨airySheetLastPassageStart x j-S j,?_⟩
  filter_upwards [hJ,hPath] with n hJ' hP
  have hh : airySheetLastPassageStart x j-S j ≤ C n (j+1) := by
    have he := (abs_le.mp hJ').1
    change -(1*S j) ≤ C n (j+1)-airySheetLastPassageStart x j at he
    linarith only [he]
  exact hh.trans (antitone_lineEnsembleReverseJumpTimes hP (Nat.succ_le_succ hj))

/-- Every convergent finite reverse-clock subsequence inherits the same
characteristic direction from the two-limit entrance bands. -/
theorem airyGeodesicCharacteristicDirection_of_tendsto_reverseJumpTimes
    {x : ℝ} (hx : 0 < x) (q : (n : ℕ) → Fin (n+2) → ℝ) {d : ℕ → ℕ}
    (hDepth : Tendsto d atTop atTop) {c : ℕ → ℝ}
    (hConv : Tendsto (fun n ↦ lineEnsembleReverseJumpTimes (d n) (q (d n))) atTop (𝓝 c))
    (hBand : AiryGeodesicCharacteristicEntrances x q) : AiryGeodesicCharacteristicDirection x c := by
  let C (n : ℕ) := lineEnsembleReverseJumpTimes n (q n)
  let S (r : ℕ) := Real.sqrt (((r+1:ℕ):ℝ))
  have hS (r : ℕ) : 0 < S r := Real.sqrt_pos_of_pos (by positivity)
  have hPass (ε : ℝ) (hε : 0 < ε) : ∀ᶠ r : ℕ in atTop,
      |c (r+1)-airySheetLastPassageStart x r| ≤ ε*S r := by
    filter_upwards [hBand ε hε] with r hr
    have ht : Tendsto (fun n ↦ |C (d n) (r+1)-airySheetLastPassageStart x r|) atTop
        (𝓝 |c (r+1)-airySheetLastPassageStart x r|) :=
      ((continuous_apply (r+1)).continuousAt.tendsto.comp hConv).sub_const _ |>.abs
    exact le_of_tendsto ht (hDepth.eventually hr)
  have hNorm (r : ℕ) : airySheetLastPassageStart x r/S r = -(1/Real.sqrt (2*x)) := by
    unfold airySheetLastPassageStart S
    rw [Real.sqrt_div (Nat.cast_nonneg _)]
    field_simp [(hS r).ne', (Real.sqrt_pos_of_pos (by positivity : 0 < 2*x)).ne']
  unfold AiryGeodesicCharacteristicDirection
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hPass (ε/2) (half_pos hε)] with r hr
  change dist (c (r+1)/S r) (-(1/Real.sqrt (2*x))) < ε
  rw [Real.dist_eq,← hNorm r,← sub_div,abs_div,abs_of_pos (hS r)]
  exact ((div_le_iff₀ (hS r)).mpr hr).trans_lt (half_lt_self hε)

/-- A characteristic entrance estimate for finite Airy paths passes to a
subsequential infinite geodesic with the same normalized direction. The
first limit sends the starting depth to infinity at fixed entrance rank. -/
theorem exists_infiniteAiryGeodesic_of_characteristic_entrances
    (f : ℕ → C(ℝ,ℝ)) {x : ℝ} (hx : 0 < x) (y : ℝ)
    (q : (n : ℕ) → Fin (n+2) → ℝ)
    (hPath : ∀ᶠ n in atTop, q n ∈ lineEnsembleJumpTimes n (airySheetLastPassageStart x n) y ∧
      lineEnsembleLastPassage f 0 n (airySheetLastPassageStart x n) y = lineEnsemblePathWeight f 0 n (q n))
    (hBand : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      |lineEnsembleReverseJumpTimes n (q n) (r+1)-airySheetLastPassageStart x r| ≤
        ε*Real.sqrt (((r+1:ℕ):ℝ))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ℕ → ℝ,
      Tendsto (fun n ↦ lineEnsembleReverseJumpTimes (φ n) (q (φ n))) atTop (𝓝 c) ∧
      IsInfiniteLineEnsembleGeodesic f 0 y c ∧
      Tendsto (fun r : ℕ ↦ c (r+1)/Real.sqrt (((r+1:ℕ):ℝ))) atTop
        (𝓝 (-(1/Real.sqrt (2*x)))) := by
  have hLoc := bddBelow_reverseJumpTimes_of_characteristic_entrances x q
    (hPath.mono fun _ h ↦ h.1.1) hBand
  obtain ⟨φ,hφ,c,hConv,hGeo⟩ := exists_infiniteLineEnsembleGeodesic_of_bddBelow_entrances
    f 0 y (airySheetLastPassageStart x) q hPath hLoc
  exact ⟨φ,hφ,c,hConv,hGeo,
    airyGeodesicCharacteristicDirection_of_tendsto_reverseJumpTimes hx q hφ.tendsto_atTop hConv hBand⟩

/-- A unique characteristic Airy geodesic is the limit of all finite
maximizing clock vectors whose entrances satisfy the characteristic bands. -/
theorem tendsto_reverseJumpTimes_of_unique_characteristicAiryGeodesic
    (f : ℕ → C(ℝ,ℝ)) {x : ℝ} (hx : 0 < x) (y : ℝ)
    (q : (n : ℕ) → Fin (n+2) → ℝ)
    (hPath : ∀ᶠ n in atTop, q n ∈ lineEnsembleJumpTimes n (airySheetLastPassageStart x n) y ∧
      lineEnsembleLastPassage f 0 n (airySheetLastPassageStart x n) y = lineEnsemblePathWeight f 0 n (q n))
    (hBand : AiryGeodesicCharacteristicEntrances x q) {c : ℕ → ℝ}
    (hUnique : ∀ v : ℕ → ℝ, IsInfiniteLineEnsembleGeodesic f 0 y v → AiryGeodesicCharacteristicDirection x v → v = c) :
    Tendsto (fun n ↦ lineEnsembleReverseJumpTimes n (q n)) atTop (𝓝 c) := by
  apply tendsto_reverseJumpTimes_of_unique_infiniteGeodesic f 0 y (airySheetLastPassageStart x) q hPath
    (bddBelow_reverseJumpTimes_of_characteristic_entrances x q (hPath.mono fun _ h ↦ h.1.1) hBand)
    (AiryGeodesicCharacteristicDirection x) _ hUnique
  intro d hd v hConv
  exact airyGeodesicCharacteristicDirection_of_tendsto_reverseJumpTimes hx q hd.tendsto_atTop hConv hBand

end HalfSpaceKPZ.Polymer

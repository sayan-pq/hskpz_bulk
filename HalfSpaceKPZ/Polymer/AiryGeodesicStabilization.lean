module

public import HalfSpaceKPZ.Polymer.AiryGeodesicEntranceLocalization
public import HalfSpaceKPZ.Polymer.LineEnsembleGeodesicSplice
public import HalfSpaceKPZ.Polymer.AiryGeodesicEntranceEvents

/-! # Exact Airy-sheet increment stabilization from directional geodesics -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- A point strictly inside a limiting occupied interval belongs to the
corresponding finite occupied intervals at every sufficiently deep start. -/
theorem eventually_occupied_of_tendsto_reverseJumpTimes
    (q : (n : ℕ) → Fin (n+2) → ℝ) {c : ℕ → ℝ}
    (hConv : Tendsto (fun n ↦ lineEnsembleReverseJumpTimes n (q n)) atTop (𝓝 c))
    (k : ℕ) {u : ℝ} (hIn : c (k+1) < u) (hOut : u < c k) :
    ∀ᶠ l in atTop, q (k+l) ⟨l,by omega⟩ ≤ u ∧ u ≤ q (k+l) ⟨l+1,by omega⟩ := by
  have hDepth : Tendsto (fun l : ℕ ↦ k+l) atTop atTop :=
    tendsto_atTop_mono (fun l ↦ Nat.le_add_left l k) tendsto_id
  have hEnter := ((continuous_apply (k+1)).continuousAt.tendsto.comp hConv).eventually_lt_const hIn
  have hExit := ((continuous_apply k).continuousAt.tendsto.comp hConv).eventually_const_lt hOut
  filter_upwards [hDepth.eventually hEnter,hDepth.eventually hExit] with l hi ho
  have h₁ : lineEnsembleReverseJumpTimes (k+l) (q (k+l)) (k+1) = q (k+l) ⟨l,by omega⟩ := by
    unfold lineEnsembleReverseJumpTimes
    apply congrArg (q (k+l))
    apply Fin.ext
    simp only
    omega
  have h₂ : lineEnsembleReverseJumpTimes (k+l) (q (k+l)) k = q (k+l) ⟨l+1,by omega⟩ := by
    unfold lineEnsembleReverseJumpTimes
    apply congrArg (q (k+l))
    apply Fin.ext
    simp only
    omega
  exact ⟨h₁ ▸ hi.le,h₂ ▸ ho.le⟩

/-- A positive-length overlap of the limiting occupied intervals gives
one fixed point that both finite geodesics occupy for all sufficiently
deep starts. Their endpoint increment then equals a fixed suffix difference. -/
theorem airySheetLastPassageIncrement_stabilizes_of_convergent_reverseJumpTimes
    {f : ℕ → C(ℝ,ℝ)} (x y z : ℝ)
    (p q : (n : ℕ) → Fin (n+2) → ℝ)
    (hP : ∀ᶠ n in atTop, p n ∈ lineEnsembleJumpTimes n (airySheetLastPassageStart x n) y ∧
      lineEnsembleLastPassage f 0 n (airySheetLastPassageStart x n) y = lineEnsemblePathWeight f 0 n (p n))
    (hQ : ∀ᶠ n in atTop, q n ∈ lineEnsembleJumpTimes n (airySheetLastPassageStart x n) z ∧
      lineEnsembleLastPassage f 0 n (airySheetLastPassageStart x n) z = lineEnsemblePathWeight f 0 n (q n))
    {cY cZ : ℕ → ℝ}
    (hCY : Tendsto (fun n ↦ lineEnsembleReverseJumpTimes n (p n)) atTop (𝓝 cY))
    (hCZ : Tendsto (fun n ↦ lineEnsembleReverseJumpTimes n (q n)) atTop (𝓝 cZ))
    (hOverlap : ∃ k : ℕ, max (cY (k+1)) (cZ (k+1)) < min (cY k) (cZ k)) :
    ∃ (k : ℕ) (u : ℝ), ∀ᶠ n in atTop, airySheetLastPassageIncrement f x y z n =
      lineEnsembleLastPassage f 0 k u z-lineEnsembleLastPassage f 0 k u y := by
  obtain ⟨k,hk⟩ := hOverlap
  obtain ⟨u,hIn,hOut⟩ := exists_between hk
  have hOY := eventually_occupied_of_tendsto_reverseJumpTimes p hCY k
    ((le_max_left _ _).trans_lt hIn) (hOut.trans_le (min_le_left _ _))
  have hOZ := eventually_occupied_of_tendsto_reverseJumpTimes q hCZ k
    ((le_max_right _ _).trans_lt hIn) (hOut.trans_le (min_le_right _ _))
  have hDepth : Tendsto (fun l : ℕ ↦ k+l) atTop atTop :=
    tendsto_atTop_mono (fun l ↦ Nat.le_add_left l k) tendsto_id
  refine ⟨k,u,airySheetLastPassageIncrement_stabilizes_of_geodesic_shared_point x y z u k ?_⟩
  filter_upwards [hDepth.eventually hP,hDepth.eventually hQ,hOY,hOZ] with l hp hq hy hz
  exact ⟨p (k+l),hp.1,q (k+l),hq.1,hp.2,hq.2,hy.1,hy.2,hz.1,hz.2⟩

/-- Fixed-rank localization and uniqueness among the infinite geodesics
in direction `x` upgrade all finite reverse clocks to full convergence,
provided each convergent subsequence inherits that direction. Their
nondegenerate overlap then gives exact eventual stabilization. -/
theorem airySheetLastPassageIncrement_stabilizes_of_unique_directionalGeodesics
    {f : ℕ → C(ℝ,ℝ)} (x y z : ℝ)
    (p q : (n : ℕ) → Fin (n+2) → ℝ)
    (hP : ∀ᶠ n in atTop, p n ∈ lineEnsembleJumpTimes n (airySheetLastPassageStart x n) y ∧
      lineEnsembleLastPassage f 0 n (airySheetLastPassageStart x n) y = lineEnsemblePathWeight f 0 n (p n))
    (hQ : ∀ᶠ n in atTop, q n ∈ lineEnsembleJumpTimes n (airySheetLastPassageStart x n) z ∧
      lineEnsembleLastPassage f 0 n (airySheetLastPassageStart x n) z = lineEnsemblePathWeight f 0 n (q n))
    (hLocP : ∀ r : ℕ, ∃ a : ℝ, ∀ᶠ n in atTop, a ≤ lineEnsembleReverseJumpTimes n (p n) (r+1))
    (hLocQ : ∀ r : ℕ, ∃ a : ℝ, ∀ᶠ n in atTop, a ≤ lineEnsembleReverseJumpTimes n (q n) (r+1))
    (hDirP : ∀ (d : ℕ → ℕ), StrictMono d → ∀ c : ℕ → ℝ,
      Tendsto (fun n ↦ lineEnsembleReverseJumpTimes (d n) (p (d n))) atTop (𝓝 c) →
        AiryGeodesicCharacteristicDirection x c)
    (hDirQ : ∀ (d : ℕ → ℕ), StrictMono d → ∀ c : ℕ → ℝ,
      Tendsto (fun n ↦ lineEnsembleReverseJumpTimes (d n) (q (d n))) atTop (𝓝 c) →
        AiryGeodesicCharacteristicDirection x c)
    {cY cZ : ℕ → ℝ}
    (hUniqueY : ∀ c : ℕ → ℝ, IsInfiniteLineEnsembleGeodesic f 0 y c →
      AiryGeodesicCharacteristicDirection x c → c = cY)
    (hUniqueZ : ∀ c : ℕ → ℝ, IsInfiniteLineEnsembleGeodesic f 0 z c →
      AiryGeodesicCharacteristicDirection x c → c = cZ)
    (hOverlap : ∃ k : ℕ, max (cY (k+1)) (cZ (k+1)) < min (cY k) (cZ k)) :
    ∃ (k : ℕ) (u : ℝ), ∀ᶠ n in atTop, airySheetLastPassageIncrement f x y z n =
      lineEnsembleLastPassage f 0 k u z-lineEnsembleLastPassage f 0 k u y := by
  have hCY := tendsto_reverseJumpTimes_of_unique_infiniteGeodesic f 0 y (airySheetLastPassageStart x)
    p hP hLocP (AiryGeodesicCharacteristicDirection x) hDirP hUniqueY
  have hCZ := tendsto_reverseJumpTimes_of_unique_infiniteGeodesic f 0 z (airySheetLastPassageStart x)
    q hQ hLocQ (AiryGeodesicCharacteristicDirection x) hDirQ hUniqueZ
  exact airySheetLastPassageIncrement_stabilizes_of_convergent_reverseJumpTimes x y z p q hP hQ hCY hCZ hOverlap

/-- Characteristic entrance bands supply both fixed-rank localization
and the direction of all clock limits for the stabilization argument. -/
theorem airySheetLastPassageIncrement_stabilizes_of_characteristic_entrances_and_overlap
    {f : ℕ → C(ℝ,ℝ)} {x : ℝ} (hx : 0 < x) (y z : ℝ)
    (p q : (n : ℕ) → Fin (n+2) → ℝ)
    (hP : ∀ᶠ n in atTop, p n ∈ lineEnsembleJumpTimes n (airySheetLastPassageStart x n) y ∧
      lineEnsembleLastPassage f 0 n (airySheetLastPassageStart x n) y = lineEnsemblePathWeight f 0 n (p n))
    (hQ : ∀ᶠ n in atTop, q n ∈ lineEnsembleJumpTimes n (airySheetLastPassageStart x n) z ∧
      lineEnsembleLastPassage f 0 n (airySheetLastPassageStart x n) z = lineEnsemblePathWeight f 0 n (q n))
    (hBandP : AiryGeodesicCharacteristicEntrances x p)
    (hBandQ : AiryGeodesicCharacteristicEntrances x q)
    {cY cZ : ℕ → ℝ}
    (hUniqueY : ∀ c : ℕ → ℝ, IsInfiniteLineEnsembleGeodesic f 0 y c →
      AiryGeodesicCharacteristicDirection x c → c = cY)
    (hUniqueZ : ∀ c : ℕ → ℝ, IsInfiniteLineEnsembleGeodesic f 0 z c →
      AiryGeodesicCharacteristicDirection x c → c = cZ)
    (hOverlap : ∃ k : ℕ, max (cY (k+1)) (cZ (k+1)) < min (cY k) (cZ k)) :
    ∃ (k : ℕ) (u : ℝ), ∀ᶠ n in atTop, airySheetLastPassageIncrement f x y z n =
      lineEnsembleLastPassage f 0 k u z-lineEnsembleLastPassage f 0 k u y := by
  have hCY := tendsto_reverseJumpTimes_of_unique_characteristicAiryGeodesic f hx y p hP hBandP hUniqueY
  have hCZ := tendsto_reverseJumpTimes_of_unique_characteristicAiryGeodesic f hx z q hQ hBandQ hUniqueZ
  exact airySheetLastPassageIncrement_stabilizes_of_convergent_reverseJumpTimes x y z p q hP hQ hCY hCZ hOverlap

/-- Reverse clocks in a positive characteristic direction diverge to the
left. This also excludes a tail formed entirely of zero-length intervals. -/
theorem tendsto_atBot_of_airyGeodesicCharacteristicDirection {x : ℝ} (hx : 0 < x) {c : ℕ → ℝ}
    (hDir : AiryGeodesicCharacteristicDirection x c) : Tendsto c atTop atBot := by
  let d := 1/Real.sqrt (2*x)
  have hd : 0 < d := by unfold d; positivity
  let S (r : ℕ) := Real.sqrt (((r+1:ℕ):ℝ))
  have hS (r : ℕ) : 0 < S r := Real.sqrt_pos_of_pos (by positivity)
  have hT : Tendsto S atTop atTop := Real.tendsto_sqrt_atTop.comp
    ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hLim : Tendsto (fun r : ℕ ↦ c (r+1)/S r) atTop (𝓝 (-d)) := hDir
  have hRatio := hLim.eventually_lt_const (show -d < -(d/2) by linarith only [hd])
  have hBound := hT.const_mul_atTop_of_neg (show -(d/2) < 0 by linarith only [hd])
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply tendsto_atBot.mpr
  intro a
  filter_upwards [hRatio,hBound.eventually_le_atBot a] with r hr ha
  exact ((div_lt_iff₀ (hS r)).mp hr).le.trans ha

/-- If two reverse paths agree at all sufficiently high ranks and that
common tail tends to the left, at some finite rank their occupied interval
has positive length. -/
theorem exists_nondegenerate_overlap_of_eventually_eq_reverseJumpTimes
    {cY cZ : ℕ → ℝ} (hMono : Antitone cY) (hLeft : Tendsto cY atTop atBot)
    (hTail : cY =ᶠ[atTop] cZ) :
    ∃ k : ℕ, max (cY (k+1)) (cZ (k+1)) < min (cY k) (cZ k) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hTail
  by_contra! hNone
  have hStep (k : ℕ) (hk : N ≤ k) : cY (k+1) = cY k := by
    have h := hNone k
    rw [← hN k hk,← hN (k+1) (hk.trans (Nat.le_succ k)),max_self,min_self] at h
    exact (hMono (Nat.le_succ k)).antisymm h
  have hConst (j : ℕ) : cY (N+j) = cY N := by
    induction j with
    | zero => rfl
    | succ j ih => exact (hStep (N+j) (Nat.le_add_right N j)).trans ih
  obtain ⟨n,hn,hl⟩ := ((eventually_ge_atTop N).and (hLeft.eventually_lt_atBot (cY N))).exists
  have he : cY n = cY N := by simpa only [Nat.add_sub_of_le hn] using hConst (n-N)
  exact hl.ne he

/-- The stochastic characteristic-band estimate, directional uniqueness,
and nondegenerate coalescence together give a single full-measure event
with exact eventual stabilization for every rational Airy-sheet query.
Existence of the characteristic geodesics follows from the entrance bands. -/
theorem ae_airySheetLastPassageIncrement_stabilizes_of_characteristic_bands_unique_overlap
    (hBand : ∀ᵐ f ∂parabolicAiryRankedPathLaw, ∀ (x : {q : ℚ // 0 < q}) (y : ℚ),
      AiryGeodesicCharacteristicEntrances x.val (fun n ↦ rightmostAiryFiniteGeodesic x.val y n f))
    (hUnique : ∀ᵐ f ∂parabolicAiryRankedPathLaw, ∀ (x : {q : ℚ // 0 < q}) (y : ℚ) (c d : ℕ → ℝ),
      IsInfiniteLineEnsembleGeodesic f 0 y c → AiryGeodesicCharacteristicDirection x.val c →
      IsInfiniteLineEnsembleGeodesic f 0 y d → AiryGeodesicCharacteristicDirection x.val d → c = d)
    (hOverlap : ∀ᵐ f ∂parabolicAiryRankedPathLaw, ∀ (x : {q : ℚ // 0 < q}) (y z : ℚ) (cY cZ : ℕ → ℝ),
      IsInfiniteLineEnsembleGeodesic f 0 y cY → AiryGeodesicCharacteristicDirection x.val cY →
      IsInfiniteLineEnsembleGeodesic f 0 z cZ → AiryGeodesicCharacteristicDirection x.val cZ →
        ∃ k : ℕ, max (cY (k+1)) (cZ (k+1)) < min (cY k) (cZ k)) :
    ∀ᵐ f ∂parabolicAiryRankedPathLaw, ∀ (x : {q : ℚ // 0 < q}) (y z : ℚ),
      ∃ (k : ℕ) (u : ℝ), ∀ᶠ n in atTop, airySheetLastPassageIncrement f x.val y z n =
        lineEnsembleLastPassage f 0 k u z-lineEnsembleLastPassage f 0 k u y := by
  filter_upwards [hBand,hUnique,hOverlap] with f hb hu ho
  intro x y z
  have hx : 0 < (x.val:ℝ) := by exact_mod_cast x.property
  let q (y : ℚ) (n : ℕ) := rightmostAiryFiniteGeodesic x.val y n f
  have hPath (y : ℚ) : ∀ᶠ n in atTop,
      q y n ∈ lineEnsembleJumpTimes n (airySheetLastPassageStart x.val n) y ∧
        lineEnsembleLastPassage f 0 n (airySheetLastPassageStart x.val n) y =
          lineEnsemblePathWeight f 0 n (q y n) := by
    filter_upwards [(tendsto_airySheetLastPassageStart_atBot hx).eventually_le_atBot (y:ℝ)] with n hn
    exact (isGreatest_rightmostAiryFiniteGeodesic x.val y n f hn).1
  obtain ⟨_,_,cY,_,hGY,hDY⟩ := exists_infiniteAiryGeodesic_of_characteristic_entrances f hx y (q y)
    (hPath y) (hb x y)
  obtain ⟨_,_,cZ,_,hGZ,hDZ⟩ := exists_infiniteAiryGeodesic_of_characteristic_entrances f hx z (q z)
    (hPath z) (hb x z)
  exact airySheetLastPassageIncrement_stabilizes_of_characteristic_entrances_and_overlap hx y z
    (q y) (q z) (hPath y) (hPath z) (hb x y) (hb x z)
    (fun c hc hd ↦ hu x y c cY hc hd hGY hDY) (fun c hc hd ↦ hu x z c cZ hc hd hGZ hDZ)
    (ho x y z cY cZ hGY hDY hGZ hDZ)

end HalfSpaceKPZ.Polymer

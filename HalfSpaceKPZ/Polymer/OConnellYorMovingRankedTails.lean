module

public import HalfSpaceKPZ.Polymer.OConnellYorMovingRankedPaths
public import HalfSpaceKPZ.Polymer.OConnellYorMovingDurationNormalizerLipschitz
public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingDurationMoment

/-! # Compact-uniform increment tails for the actual ranked moving paths -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

@[expose] def oyMovingWidthExponent (m : ℕ) : ℝ :=
  oyConsecutiveEndpointMomentExponent (m+1)/8

theorem oyMovingWidthExponent_pos (m : ℕ) : 0 < oyMovingWidthExponent m :=
  div_pos (oyConsecutiveEndpointMomentExponent_pos _) (by norm_num)

theorem oyMovingWidthExponent_le_one (m : ℕ) : oyMovingWidthExponent m ≤ 1 := by
  unfold oyMovingWidthExponent oyConsecutiveEndpointMomentExponent
  have h : 1 ≤ ((oyConsecutiveExitExponent (m+1)+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos _
  have h' : 1/(8*((oyConsecutiveExitExponent (m+1)+1:ℕ):ℝ)) ≤ 8 :=
    (div_le_iff₀ (by positivity)).2 (by nlinarith only [h])
  exact (div_le_iff₀ (by norm_num)).2 (by simpa only [one_mul] using h')

@[expose] def oyMovingRankExponent (m : ℕ) : ℝ :=
  min (oyMovingWidthExponent m) (oyMovingWidthExponent (m-1))

theorem oyMovingRankExponent_pos (m : ℕ) : 0 < oyMovingRankExponent m :=
  lt_min (oyMovingWidthExponent_pos _) (oyMovingWidthExponent_pos _)

private def oyMovingNormalizedLog (m N k : ℕ) (s : ℝ) (ω : NoiseTests → ℝ) : ℝ :=
  log (oyCoalescingPoissonNormalizer (m+1) N k s * oyCoalescingWickPartition m N k s ω)

private theorem ae_oyMovingNormalizedLog (m : ℕ) {N k : ℕ} (hN : 0 < N) (hk : k+m ≤ N^2)
    {s : ℝ} (hs : 0 < s) : ∀ᵐ ω ∂whiteNoiseLaw, oyMovingNormalizedLog m N k s ω =
      log (oyCoalescingPoissonNormalizer (m+1) N k s) + log (oyCoalescingWickPartition m N k s ω) := by
  have hA := ae_oyRescaledNonintersectingWickPartitionL2_mul_poissonNormalizer_eq_ranked
    (w := m+1) hN hk (show m+1 ≤ k+m+1 by omega) (show k = k+m+1-(m+1) by omega) hs
  have hP := oyCoalescingPoissonNormalizer_pos (m+1) hN k hs
  filter_upwards [hA] with ω hω
  unfold oyMovingNormalizedLog
  apply log_mul hP.ne'
  apply ne_of_gt
  refine pos_of_mul_pos_right ?_ hP.le
  change oyCoalescingPoissonNormalizer (m+1) N k s *
    oyRescaledNonintersectingWickPartitionL2 (oyConsecutiveParticleConfiguration (m+1) 0)
      (oyConsecutiveParticleConfiguration (m+1) k) N (oyDiffusiveTemperature N) (N^2) 0 s ω > 0
  rw [hω]
  exact mul_pos (oyCoalescingRankedScale_pos _ hN _ _) (oyRankedPartition_pos _ _ _ _ hs)

private theorem exists_eventually_tail_oyMovingNormalizedLog
    (m : ℕ) {t R B a : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (hB : 0 ≤ B) (ha : 0 < a) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      ∀ k : ℕ, k+m ≤ N^2 → |oyConsecutivePinCenter N t k| ≤ R →
      ∀ x y : ℝ, |x| ≤ B → |y| ≤ B → 0 < |x-y| → |x-y| ≤ 1 →
      whiteNoiseLaw {ω | D*|x-y|^(oyMovingWidthExponent m) <
        dist (oyMovingNormalizedLog m N k (t+x/√(N:ℝ)) ω)
          (oyMovingNormalizedLog m N k (t+y/√(N:ℝ)) ω)} ≤ C*ENNReal.ofReal (|x-y|^a) := by
  obtain ⟨C,hC,hWick⟩ := exists_eventually_tail_log_oyCoalescingWickPartition_duration m ht hR hB ha
  let A := 2*((m+1:ℕ):ℝ)*(R+B)/t
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨C,hC,A+1,by positivity,?_⟩
  filter_upwards [hWick,eventually_oyMovingDuration_mem_compact (B := B) ht,
    eventually_log_oyCoalescingPoissonNormalizer_moving_sub_le (m+1) ht hR hB] with N hW hDur hLip
  intro k hk hPin x y hx hy he he₁
  let sx := t+x/√(N:ℝ)
  let sy := t+y/√(N:ℝ)
  have hsx := (half_pos ht).trans_le (hDur.2 x hx).1
  have hsy := (half_pos ht).trans_le (hDur.2 y hy).1
  refine (measure_mono_ae ?_).trans (hW hk hPin x y hx hy he he₁)
  filter_upwards [ae_oyMovingNormalizedLog m hDur.1 hk hsx,
    ae_oyMovingNormalizedLog m hDur.1 hk hsy] with ω hX hY hw
  change (A+1)*|x-y|^(oyMovingWidthExponent m) <
    dist (oyMovingNormalizedLog m N k sx ω) (oyMovingNormalizedLog m N k sy ω) at hw
  change |x-y|^(oyMovingWidthExponent m) <
    dist (log (oyCoalescingWickPartition m N k sx ω)) (log (oyCoalescingWickPartition m N k sy ω))
  rw [hX,hY,Real.dist_eq] at hw
  rw [Real.dist_eq]
  have h := hLip k hPin x y hx hy
  have hp : |x-y| ≤ |x-y|^(oyMovingWidthExponent m) := by
    simpa only [Real.rpow_one] using rpow_le_rpow_of_exponent_ge he he₁ (oyMovingWidthExponent_le_one m)
  have hL : |log (oyCoalescingPoissonNormalizer (m+1) N k sx)-
      log (oyCoalescingPoissonNormalizer (m+1) N k sy)| ≤ A*|x-y|^(oyMovingWidthExponent m) :=
    h.trans (mul_le_mul_of_nonneg_left hp hA)
  have hT := abs_add_le (log (oyCoalescingPoissonNormalizer (m+1) N k sx)-
      log (oyCoalescingPoissonNormalizer (m+1) N k sy))
    (log (oyCoalescingWickPartition m N k sx ω)-log (oyCoalescingWickPartition m N k sy ω))
  rw [show (log (oyCoalescingPoissonNormalizer (m+1) N k sx)-
      log (oyCoalescingPoissonNormalizer (m+1) N k sy))+
      (log (oyCoalescingWickPartition m N k sx ω)-log (oyCoalescingWickPartition m N k sy ω)) =
      log (oyCoalescingPoissonNormalizer (m+1) N k sx)+
      log (oyCoalescingWickPartition m N k sx ω) - (log (oyCoalescingPoissonNormalizer (m+1) N k sy)+
        log (oyCoalescingWickPartition m N k sy ω)) by ring] at hT
  linarith only [hw,hL,hT]

private theorem ae_oyCenteredCoalescingRankedLog_eq_normalized_sub {m n N : ℕ}
    (hN : 0 < N) (hm : m ≤ n) (hn : n ≤ N^2) {s : ℝ} (hs : 0 < s) :
    ∀ᵐ ω ∂whiteNoiseLaw, oyCenteredCoalescingRankedLog m n N s ω =
      oyMovingNormalizedLog m N (n-m) s ω -
        (match m with | 0 => 0 | j+1 => oyMovingNormalizedLog j N (n-m+1) s ω) := by
  cases m with
  | zero =>
    have h := ae_oyRankedLogPartition_add_coalescingCenter (m := 0) (k := n) hN (by simpa using hn) hs
    have hNorm : oyCoalescingPoissonNormalizer 0 N (n+1) s = 1 := by
      simp [oyCoalescingPoissonNormalizer,oyPoissonNonintersectingTransition]
    filter_upwards [h,ae_oyRescaledNonintersectingWickPartitionL2_empty hN (n+1) (N^2) hs] with ω hω hEmpty
    rw [hEmpty,hNorm,one_mul,log_one] at hω
    simpa only [oyCenteredCoalescingRankedLog,dite_eq_left hm,oyMovingNormalizedLog,Nat.sub_zero,Nat.add_zero] using hω
  | succ j =>
    generalize hk : n-j.succ = k
    have he : k+j.succ = n := hk ▸ Nat.sub_add_cancel hm
    subst n
    have h := ae_oyRankedLogPartition_add_coalescingCenter (m := j.succ) (k := k) hN hn hs
    filter_upwards [h] with ω hω
    simpa only [oyCenteredCoalescingRankedLog,dite_eq_left hm,oyMovingNormalizedLog,
      oyCoalescingWickPartition,oyCoalescingStartPin,oyCoalescingEndPin,Nat.add_sub_cancel] using hω

/-- Every polynomial decay power is available in the compact-uniform
increment tail for the actual moving log at each fixed rank. -/
theorem exists_eventually_tail_oyMovingCenteredRankedPath (m : ℕ) {t R B a : ℝ}
    (ht : 0 < t) (hR : 0 ≤ R) (hB : 0 ≤ B) (ha : 0 < a) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      ∀ n : ℕ, m ≤ n → n ≤ N^2 → |oyConsecutivePinCenter N t n| ≤ R →
      ∀ x y : ℝ, |x| ≤ B → |y| ≤ B → 0 < |x-y| → |x-y| ≤ 1 →
      whiteNoiseLaw {ω | D*|x-y|^(oyMovingRankExponent m) <
        dist (oyMovingCenteredRankedPath m n N ht ω x) (oyMovingCenteredRankedPath m n N ht ω y)} ≤
        C*ENNReal.ofReal (|x-y|^a) := by
  have hR' : 0 ≤ R+(m:ℝ) := by positivity
  obtain ⟨C,hC,D,hD,hU⟩ := exists_eventually_tail_oyMovingNormalizedLog m ht hR' hB ha
  obtain ⟨E,hE,F,hF,hL⟩ := exists_eventually_tail_oyMovingNormalizedLog (m-1) ht hR' hB ha
  refine ⟨C+E,ENNReal.add_ne_top.2 ⟨hC,hE⟩,D+F,by positivity,?_⟩
  filter_upwards [hU,hL,eventually_oyMovingDuration_mem_compact (B := B) ht,
    eventually_oyMovingRankedTime_apply ht B] with N hU hL hDur hTime
  intro n hm hn hPin x y hx hy he he₁
  let k := n-m
  let sx := t+x/√(N:ℝ)
  let sy := t+y/√(N:ℝ)
  let X (c : ℝ) (ω : NoiseTests → ℝ) := oyMovingNormalizedLog m N k c ω
  let Y (c : ℝ) (ω : NoiseTests → ℝ) := match m with
    | 0 => 0
    | j+1 => oyMovingNormalizedLog j N (k+1) c ω
  have hPin' (l : ℕ) (hl : k ≤ l) (hln : l ≤ n) : |oyConsecutivePinCenter N t l| ≤ R+(m:ℝ) := by
    have hDelta : dist (oyConsecutivePinCenter N t l) (oyConsecutivePinCenter N t n) ≤ (m:ℝ) := by
      rw [dist_oyConsecutivePinCenter hDur.1,abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hln)),neg_sub]
      have hS : 1 ≤ √(N:ℝ) := by rw [← sqrt_one]; exact sqrt_le_sqrt (by exact_mod_cast hDur.1)
      have hdiff : (n:ℝ)-l ≤ m := by
        have h : (n:ℝ) ≤ ((l+m:ℕ):ℝ) := Nat.cast_le.mpr (by dsimp [k] at hl; omega)
        push_cast at h
        linarith
      exact (div_le_self (sub_nonneg.mpr (Nat.cast_le.mpr hln)) hS).trans hdiff
    have hA := abs_add_le (oyConsecutivePinCenter N t l-oyConsecutivePinCenter N t n)
      (oyConsecutivePinCenter N t n)
    rw [sub_add_cancel] at hA
    rw [Real.dist_eq] at hDelta
    linarith only [hA,hDelta,hPin]
  let U := {ω | D*|x-y|^(oyMovingWidthExponent m) < dist (X sx ω) (X sy ω)}
  let V := {ω | F*|x-y|^(oyMovingWidthExponent (m-1)) < dist (Y sx ω) (Y sy ω)}
  have hUM : whiteNoiseLaw U ≤ C*ENNReal.ofReal (|x-y|^a) :=
    hU k (by dsimp [k]; omega) (hPin' k le_rfl (Nat.sub_le ..)) x y hx hy he he₁
  have hVM : whiteNoiseLaw V ≤ E*ENNReal.ofReal (|x-y|^a) := by
    cases m with
    | zero =>
      have h0 : V = ∅ := by
        ext ω
        change (F*|x-y|^(oyMovingWidthExponent (0-1)) < dist (0:ℝ) 0) ↔ False
        rw [dist_self]
        simp only [iff_false,not_lt]
        positivity
      simp only [h0,measure_empty,zero_le]
    | succ j =>
      exact hL (k+1) (by dsimp [k]; omega)
        (hPin' (k+1) (by omega) (by dsimp [k]; omega)) x y hx hy he he₁
  have hsx := (half_pos ht).trans_le (hDur.2 x hx).1
  have hsy := (half_pos ht).trans_le (hDur.2 y hy).1
  have hSub : whiteNoiseLaw {ω | (D+F)*|x-y|^(oyMovingRankExponent m) <
        dist (oyMovingCenteredRankedPath m n N ht ω x) (oyMovingCenteredRankedPath m n N ht ω y)} ≤
      whiteNoiseLaw (U ∪ V) := by
    apply measure_mono_ae
    filter_upwards [ae_oyCenteredCoalescingRankedLog_eq_normalized_sub hDur.1 hm hn hsx,
      ae_oyCenteredCoalescingRankedLog_eq_normalized_sub hDur.1 hm hn hsy] with ω hX hY hw
    by_contra hNot
    rw [Set.mem_union,not_or] at hNot
    have hUX : dist (X sx ω) (X sy ω) ≤ D*|x-y|^(oyMovingWidthExponent m) := le_of_not_gt (show ¬ _ from hNot.1)
    have hVX : dist (Y sx ω) (Y sy ω) ≤ F*|x-y|^(oyMovingWidthExponent (m-1)) := le_of_not_gt (show ¬ _ from hNot.2)
    change _ < dist (oyCenteredCoalescingRankedLog m n N (oyMovingRankedTime N ht x) ω)
      (oyCenteredCoalescingRankedLog m n N (oyMovingRankedTime N ht y) ω) at hw
    rw [hTime x hx,hTime y hy,hX,hY] at hw
    change _ < dist (X sx ω-Y sx ω) (X sy ω-Y sy ω) at hw
    have hT := dist_sub_sub_le (X sx ω) (Y sx ω) (X sy ω) (Y sy ω)
    have hP₁ : |x-y|^(oyMovingWidthExponent m) ≤ |x-y|^(oyMovingRankExponent m) :=
      rpow_le_rpow_of_exponent_ge he he₁ (min_le_left _ _)
    have hP₂ : |x-y|^(oyMovingWidthExponent (m-1)) ≤ |x-y|^(oyMovingRankExponent m) :=
      rpow_le_rpow_of_exponent_ge he he₁ (min_le_right _ _)
    have hU := hUX.trans (mul_le_mul_of_nonneg_left hP₁ hD.le)
    have hV := hVX.trans (mul_le_mul_of_nonneg_left hP₂ hF.le)
    exact (not_lt_of_ge (hT.trans ((add_le_add hU hV).trans_eq (by rw [add_mul])))) hw
  exact hSub.trans ((measure_union_le ..).trans ((add_le_add hUM hVM).trans_eq (by rw [add_mul])))

end HalfSpaceKPZ.Polymer

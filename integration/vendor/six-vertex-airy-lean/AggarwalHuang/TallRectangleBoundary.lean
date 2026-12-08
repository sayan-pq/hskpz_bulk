import AggarwalHuang.GlobalLawProfile

/-!
# The fixed-aspect-ratio tall rectangle in Section 16.1

Proposition 15.1 uses a power of the rank as its aspect ratio. For the
application of Proposition 16.1 the aspect ratio is fixed. In this regime
one can use a finite union of on-scale events with ranks that are integer
multiples of the base rank. The BTR bounds obtained this way have constants
independent of the chosen aspect ratio.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

@[irreducible] def tallRectangleChi : ℝ := (2:ℝ) ^ (-(5000:ℤ))

theorem tallRectangleChi_pos : 0 < tallRectangleChi := by
  unfold tallRectangleChi
  positivity

def tallRectangleLocation (k i : ℕ) (B : ℝ) : Set ℝ :=
  Icc (-B * onScaleRankHeight i - B * onScaleTime k^2)
    (B * onScaleTime k^2 - B⁻¹ * onScaleRankHeight i)

/-- Definition 12.2. Rank `N` in the Lean indexing is the lower wall. -/
def boundaryTallRectangleEvent (N k : ℕ) (A B L : ℝ) : Set Ensemble :=
  {X |
    (∀ i < N, ∀ t ∈ onScaleEndpoints k A, X i t ∈ tallRectangleLocation k i B) ∧
    (∀ t ∈ onScaleInterval k A, X N t ∈ tallRectangleLocation k N B) ∧
    (∀ i : ℕ, k ≤ i+1 → i ≤ N → ∀ t ∈ onScaleEndpoints (i+1) (2*A),
      -L ^ (tallRectangleChi/2) * onScaleRankHeight i ≤ X i t)}

private theorem onScaleTime_mono : Monotone onScaleTime :=
  fun _ _ h => Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)

private theorem rankHeight_time (i : ℕ) : onScaleRankHeight i = onScaleTime (i+1)^2 := by
  rw [onScaleTime_sq,onScaleRankHeight,Nat.cast_add,Nat.cast_one]

private theorem abs_le_of_interval {n : ℕ} {A t : ℝ} (ht : t ∈ onScaleInterval n A) :
    |t| ≤ A*onScaleTime n := by
  unfold onScaleInterval at ht
  rw [abs_le, ← neg_mul]
  exact ht

private theorem mem_interval_of_abs_le {n : ℕ} {A t : ℝ} (ht : |t| ≤ A*onScaleTime n) :
    t ∈ onScaleInterval n A := by
  unfold onScaleInterval
  rw [neg_mul]
  exact abs_le.mp ht

private theorem abs_le_of_endpoint {n : ℕ} {A t : ℝ} (hA : 0 ≤ A)
    (ht : t ∈ onScaleEndpoints n A) : |t| ≤ A*onScaleTime n := by
  have h : 0 ≤ A*onScaleTime n := mul_nonneg hA (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rcases (show t = -A*onScaleTime n ∨ t = A*onScaleTime n by
    simpa only [onScaleEndpoints, mem_insert_iff, mem_singleton_iff] using ht) with rfl | rfl
  · rw [neg_mul, abs_neg, abs_of_nonneg h]
  · rw [abs_of_nonneg h]

private theorem rank_medium_of_onScale {μ₀ N k : ℕ} {R : ℝ} {X : Ensemble}
    (hk : 0 < k) (hN : N = μ₀*k)
    (hGood : ∀ q : ℕ, 1 ≤ q → q ≤ μ₀+1 → X ∈ onScaleEvent (q*k) 8 2 R)
    {i : ℕ} (hi : k ≤ i+1) (hiN : i ≤ N)
    {t : ℝ} (ht : |t| ≤ 8*onScaleTime (i+1)) :
    X i t ∈ Icc (-514*onScaleRankHeight i) (-(onScaleRankHeight i / 100)) := by
  let q := (i+1)/k
  let m := q*k
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hk).2 (by simpa using hi)
  have hqN : q ≤ μ₀+1 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hk).2
    rw [hN] at hiN
    have h : k + k ≥ 2 := by omega
    change i+1 < (μ₀+2)*k
    rw [Nat.add_mul, two_mul]
    omega
  have hm₁ : m ≤ i+1 := Nat.div_mul_le_self _ _
  have hm₂ : i+1 ≤ 2*m := by
    have hMod := Nat.mod_lt (i+1) hk
    have hSplit := Nat.mod_add_div (i+1) k
    rw [mul_comm k q] at hSplit
    have hM : k ≤ m := Nat.le_mul_of_pos_left k hq
    omega
  have hRank : i+1 ∈ Icc ⌈(m:ℝ)/2⌉₊ ⌊2*(m:ℝ)⌋₊ := by
    refine ⟨Nat.ceil_le.mpr ?_, Nat.le_floor ?_⟩
    · have hh : (m:ℝ) ≤ ((i+1:ℕ):ℝ) := by exact_mod_cast hm₁
      linarith only [hh, Nat.cast_nonneg (α := ℝ) m]
    · exact_mod_cast hm₂
  have hTime : t ∈ onScaleInterval m (3*8) := by
    apply mem_interval_of_abs_le
    have hmT := onScaleTime_le_factor (B := 2) (by norm_num)
      (show ((i+1:ℕ):ℝ) ≤ 2*(m:ℝ) by exact_mod_cast hm₂)
    have hm0 : 0 ≤ onScaleTime m := Real.rpow_nonneg (Nat.cast_nonneg m) _
    linarith only [hmT,hm0,ht]
  have hiScale := mem_iInter.mp (hGood q hq hqN).1 i
  rw [if_pos hRank] at hiScale
  have hmE := hiScale.1 t hTime
  have hs : 1 ≤ Real.sqrt 2 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 2 by norm_num)
  have hSquare : t^2 / Real.sqrt 2 ≤ 64 * onScaleRankHeight i := by
    have hh : t^2 ≤ (8*onScaleTime (i+1))^2 := by
      simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg t) ht 2)
    calc
      _ ≤ t^2 := div_le_self (sq_nonneg t) hs
      _ ≤ _ := by rw [rankHeight_time]; nlinarith only [hh]
  constructor
  · linarith only [hmE.2,hSquare]
  · have hSub : 0 ≤ t^2 / Real.sqrt 2 := by positivity
    linarith only [hmE.1,hSub]

set_option maxHeartbeats 800000 in
private theorem boundaryTallRectangle_of_onScale {μ₀ N k : ℕ} {R L : ℝ} {X : Ensemble}
    (hk : 0 < k) (hμ : 1 ≤ μ₀) (hN : N = μ₀*k)
    (hL : 514 ≤ L ^ (tallRectangleChi/2))
    (hOrd : StrictlyOrdered X)
    (hTop : X ∈ topEvent (onScaleTime k ^ 2) (onScaleInterval k 4))
    (hGood : ∀ q : ℕ, 1 ≤ q → q ≤ μ₀+1 → X ∈ onScaleEvent (q*k) 8 2 R) :
    X ∈ boundaryTallRectangleEvent N k 4 520 L := by
  have hkN : k ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_left k hμ
  have hTime (i : ℕ) (hi : k ≤ i+1) (t : ℝ) (ht : t ∈ onScaleInterval k 4) :
      |t| ≤ 8*onScaleTime (i+1) := by
    have ht' := abs_le_of_interval ht
    have hT := onScaleTime_mono hi
    have h0 : 0 ≤ onScaleTime k := (onScaleTime_pos hk).le
    linarith only [ht',hT,h0]
  have hCenter (i : ℕ) (hiN : i ≤ N) (t : ℝ) (ht : t ∈ onScaleInterval k 4) :
      X i t ∈ tallRectangleLocation k i 520 := by
    have hh : 0 ≤ onScaleRankHeight i := Real.rpow_nonneg (by positivity) _
    have hhK : 0 ≤ onScaleTime k^2 := sq_nonneg _
    by_cases hi : k ≤ i+1
    · have h := rank_medium_of_onScale hk hN hGood hi hiN (hTime i hi t ht)
      change -514*onScaleRankHeight i ≤ X i t ∧ X i t ≤ -(onScaleRankHeight i/100) at h
      change -(520:ℝ)*onScaleRankHeight i - 520*onScaleTime k^2 ≤ X i t ∧
        X i t ≤ 520*onScaleTime k^2 - (520:ℝ)⁻¹*onScaleRankHeight i
      constructor <;> linarith only [h.1,h.2,hh,hhK]
    · let j := k-1
      have hj : j+1 = k := by dsimp [j]; omega
      have hjN : j ≤ N := by omega
      have h := rank_medium_of_onScale hk hN hGood (i := j) (by rw [hj]) hjN
        (hTime j (by rw [hj]) t ht)
      have ha : Antitone (fun m => X m t) :=
        antitone_nat_of_succ_le fun i => (hOrd i t).le
      have hLow := ha (show i ≤ j by dsimp [j]; omega)
      have hUp := ha (show 0 ≤ i from Nat.zero_le _)
      have hRank : onScaleRankHeight i ≤ onScaleTime k^2 := by
        rw [rankHeight_time]
        exact pow_le_pow_left₀ (onScaleTime_pos (Nat.succ_pos i)).le
          (onScaleTime_mono (show i+1 ≤ k by omega)) 2
      have h0 := mem_topEvent.mp hTop t ht
      simp only [parabolicResidual, zero_mul, sub_zero] at h0
      have htop := (abs_le.mp h0).2
      have hn : 0 ≤ t^2 / Real.sqrt 2 := by positivity
      have hbot : -514*onScaleRankHeight j ≤ X j t := h.1
      rw [rankHeight_time, hj] at hbot
      change -(520:ℝ)*onScaleRankHeight i - 520*onScaleTime k^2 ≤ X i t ∧
        X i t ≤ 520*onScaleTime k^2 - (520:ℝ)⁻¹*onScaleRankHeight i
      constructor <;> linarith only [hbot,hLow,hUp,hRank,htop,hn,hh,hhK]
  refine ⟨fun i hi t ht => hCenter i hi.le t
    (mem_interval_of_abs_le (abs_le_of_endpoint (by norm_num) ht)), hCenter N le_rfl, ?_⟩
  intro i hi hiN t ht
  have h := rank_medium_of_onScale hk hN hGood hi hiN
    (show |t| ≤ 8*onScaleTime (i+1) by
      norm_num at ht ⊢
      exact abs_le_of_endpoint (by norm_num) ht)
  have hRank : 0 ≤ onScaleRankHeight i := Real.rpow_nonneg (by positivity) _
  exact (mul_le_mul_of_nonneg_right (neg_le_neg hL) hRank).trans h.1

/-- The fixed-aspect-ratio form of the BTR/GAP input to Proposition 16.1. -/
def HasFixedTallRectangleEstimates (μ : Measure Ensemble) : Prop :=
  ∃ B > 1, ∃ R > 1, ∃ L₀ ≥ 1, ∀ (ℓ : ℕ), L₀ ≤ (ℓ:ℝ)^2 →
    ∀ ϖ > 0, ∀ᶠ k : ℕ in atTop,
      let N := ℓ^3*k
      μ (boundaryTallRectangleEvent N k 4 B ((ℓ:ℝ)^2) ∩
        onScaleGapEvent N (onScaleInterval k 4) R)ᶜ ≤ ENNReal.ofReal ϖ

set_option maxHeartbeats 900000 in
/-- On a fixed aspect ratio the finitely many on-scale estimates suffice. -/
theorem hasFixedTallRectangleEstimates_of_onScale
    {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hG : HasBrownianGibbs 1 μ) (hParabolic : HasParabolicDecay μ)
    (hScale : HasOnScaleEstimates μ) : HasFixedTallRectangleEstimates μ := by
  obtain ⟨C,_,c,hc,hTop⟩ := exists_threePointTopEstimate_of_gibbs hG
  have h8 : (2 : ℝ) ≤ 8 := by norm_num
  obtain ⟨R,hR,hOn⟩ := exists_onScaleEvent_probability_tendsto_one hTop hc hParabolic hScale
    h8 (le_rfl : (2 : ℝ) ≤ 2)
  have hChi : 0 < tallRectangleChi/2 := div_pos (a := tallRectangleChi) (b := (2 : ℝ)) tallRectangleChi_pos zero_lt_two
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp ((tendsto_rpow_atTop hChi).eventually_ge_atTop 514)
  refine ⟨520,by norm_num,R+1,by linarith,max L₀ 1,le_max_right _ _,?_⟩
  intro ℓ hℓ ϖ hϖ
  have hℓ0 : 0 < ℓ := by
    by_contra! h
    interval_cases ℓ
    norm_num at hℓ
  let D := ℓ^3
  let M := D+1
  have hD : 1 ≤ D := pow_pos hℓ0 3
  have hGel : 514 ≤ ((ℓ:ℝ)^2) ^ (tallRectangleChi/2) := hL₀ _ ((le_max_left _ _).trans hℓ)
  let β := ϖ / ((M:ℝ)+1)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hz : Tendsto (fun k => μ (onScaleEvent k 8 2 R)ᶜ) atTop (𝓝 0) := by
    simp_rw [prob_compl_eq_one_sub (measurableSet_onScaleEvent _ _ _ _)]
    simpa only [Function.comp_def, tsub_self] using
      (ENNReal.continuous_sub_left ENNReal.one_ne_top).continuousAt.tendsto.comp hOn
  have hEach (j : Fin M) : ∀ᶠ k : ℕ in atTop,
      μ (onScaleEvent ((j.val+1)*k) 8 2 R)ᶜ ≤ ENNReal.ofReal β := by
    have h : Tendsto (fun k : ℕ => (j.val+1)*k) atTop atTop :=
      tendsto_atTop_atTop.mpr fun k => ⟨k, fun n hn =>
        hn.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩
    exact h.eventually ((hz.eventually_lt_const (ENNReal.ofReal_pos.mpr hβ)).mono fun _ z => z.le)
  have hTop' := eventually_topEvent_compl_le hTop hc hParabolic (B := 4) zero_lt_one hβ
  filter_upwards [eventually_all.mpr hEach,hTop',eventually_gt_atTop (0:ℕ)] with k hk hTop' hk0
  let O : Set Ensemble := {X | StrictlyOrdered X}
  let F (j : Fin M) := onScaleEvent ((j.val+1)*k) 8 2 R
  let T := topEvent (onScaleTime k^2) (onScaleInterval k 4)
  have hO : μ Oᶜ = 0 := ae_iff.mp hG.2.1
  have hT : μ Tᶜ ≤ ENNReal.ofReal β := by simpa [T, onScaleInterval] using hTop'
  have hInc : O ∩ (T ∩ ⋂ j : Fin M, F j) ⊆
      boundaryTallRectangleEvent (D*k) k 4 520 ((ℓ:ℝ)^2) ∩
        onScaleGapEvent (D*k) (onScaleInterval k 4) (R+1) := by
    rintro X ⟨hX,hXT,hXFin⟩
    have hAll (q : ℕ) (hq : 1 ≤ q) (hqM : q ≤ D+1) :
        X ∈ onScaleEvent (q*k) 8 2 R := by
      let j : Fin M := ⟨q-1, by dsimp [M]; omega⟩
      have hj : j.val+1 = q := by dsimp [j]; omega
      simpa only [F,hj] using mem_iInter.mp hXFin j
    refine ⟨boundaryTallRectangle_of_onScale hk0 hD rfl hGel hX hXT hAll,?_⟩
    intro i j hij hj t ht
    have hkt : k ≤ D*k := Nat.le_mul_of_pos_left _ hD
    have hT0 : 0 ≤ onScaleTime k := (onScaleTime_pos hk0).le
    have hTime := onScaleTime_mono hkt
    have ht' := abs_le_of_interval ht
    have ht'' : t ∈ onScaleInterval (D*k) 8 :=
      mem_interval_of_abs_le (by linarith only [ht',hTime,hT0])
    have hGap := (hAll D hD (by omega)).2 i j hij hj t ht''
    have hRank : onScaleRankHeight i ≤ onScaleRankHeight j := by
      simp only [rankHeight_time]
      exact pow_le_pow_left₀ (onScaleTime_pos (Nat.succ_pos i)).le (onScaleTime_mono (by omega)) 2
    exact hGap.trans (by
      unfold gapAllowance
      linarith only [mul_nonneg (zero_le_one : (0:ℝ) ≤ 1) (sub_nonneg.mpr hRank)])
  have hFin : μ (⋂ j : Fin M, F j)ᶜ ≤ ENNReal.ofReal ((M:ℝ)*β) := by
    rw [compl_iInter]
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun j _ => hk j).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
  refine (measure_mono (compl_subset_compl.mpr hInc)).trans ?_
  rw [compl_inter,compl_inter]
  calc
    μ (Oᶜ ∪ (Tᶜ ∪ (⋂ j : Fin M, F j)ᶜ)) ≤ μ Oᶜ + (μ Tᶜ + μ (⋂ j : Fin M, F j)ᶜ) :=
      (measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)
    _ ≤ ENNReal.ofReal ϖ := by
      rw [hO,zero_add]
      refine (add_le_add hT hFin).trans ?_
      rw [← ENNReal.ofReal_add hβ.le (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      unfold β
      have hM : 0 < (M:ℝ)+1 := by positivity
      have hEq : ϖ / ((M:ℝ)+1) + (M:ℝ)*(ϖ / ((M:ℝ)+1)) = ϖ := by field_simp; ring
      exact hEq.le

/-- Proposition 16.1 with the BTR and GAP events and their original scales. -/
def HasTallRectangleAiryProfiles (μ : Measure Ensemble) : Prop :=
  ∀ B ≥ 1, ∀ R ≥ 1, ∃ C > 1,
    ∀ θ ∈ Ioo (0:ℝ) (1/2), θ < C⁻¹ →
    ∀ ϖ ∈ Ioo (0:ℝ) (1/2), ∀ L ≥ C+θ^(-((2:ℝ)^6000)),
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, k ≤ N → (N:ℝ) = L^(3/2:ℝ)*(k:ℝ) →
      μ (boundaryTallRectangleEvent N k 4 B L ∩
        onScaleGapEvent N (onScaleInterval k 4) R)ᶜ ≤ ENNReal.ofReal ϖ →
      LocalAiryProfileGood μ C θ ϖ k

theorem hasLocalAiryProfiles_of_fixedTallRectangle {μ : Measure Ensemble}
    (hRect : HasFixedTallRectangleEstimates μ) (hProfile : HasTallRectangleAiryProfiles μ) :
    HasLocalAiryProfiles μ := by
  obtain ⟨B,hB,R,hR,L₀,hL₀,hRect⟩ := hRect
  obtain ⟨C,hC,hProfile⟩ := hProfile B hB.le R hR.le
  refine ⟨C,hC,?_⟩
  intro θ hθ hθC ϖ hϖ
  let Q := max L₀ (C+θ^(-((2:ℝ)^6000)))
  obtain ⟨ℓ,hℓ⟩ := exists_nat_gt Q
  have hℓ1 : 1 ≤ ℓ := by
    have hh := hL₀.trans_lt ((le_max_left _ _).trans_lt hℓ)
    exact Nat.le_of_lt (by exact_mod_cast hh)
  let L := (ℓ:ℝ)^2
  have hL : Q ≤ L := hℓ.le.trans (by
    have hh : (1:ℝ) ≤ ℓ := by exact_mod_cast hℓ1
    unfold L
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (Nat.cast_nonneg (α := ℝ) ℓ)])
  have hScale : L ^ (3/2:ℝ) = (ℓ:ℝ)^3 := by
    unfold L
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  filter_upwards [hRect ℓ ((le_max_left _ _).trans hL) ϖ hϖ.1,
    hProfile θ hθ hθC ϖ hϖ L ((le_max_right _ _).trans hL)] with k hk hP
  exact hP (ℓ^3*k) (Nat.le_mul_of_pos_left _ (pow_pos hℓ1 3))
    (by push_cast; rw [hScale]) hk

/-- Theorem 3.11 with only Proposition 16.1 as the additional input
once Theorem 3.8 has been established. -/
theorem hasGlobalLawEstimates_of_tallRectangleProfiles
    {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hG : HasBrownianGibbs 1 μ) (hD : HasParabolicDecay μ)
    (hScale : HasOnScaleEstimates μ) (hProfile : HasTallRectangleAiryProfiles μ) :
    HasGlobalLawEstimates μ :=
  hasGlobalLawEstimates_of_localAiryProfiles hG hD
    (hasLocalAiryProfiles_of_fixedTallRectangle
      (hasFixedTallRectangleEstimates_of_onScale hG hD hScale) hProfile)

end

end AggarwalHuang

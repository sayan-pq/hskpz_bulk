module

public import HalfSpaceKPZ.Polymer.OConnellYorRescaledWick
public import HalfSpaceKPZ.Polymer.OConnellYorOccupationGeometry
public import HalfSpaceKPZ.Polymer.OConnellYorBridgeMultiCut
public import HalfSpaceKPZ.Polymer.OConnellYorMultiCutLocalLimit

/-! # The order-`m` coefficient as an actual multinomial occupation kernel -/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace HalfSpaceKPZ.Polymer

/-- Insert the initial and terminal times around the ordered noise points. -/
@[expose] def oyNoiseCutTimes {m : ℕ} (t : ℝ) (z : Fin m → ℝ × ℝ) : Fin (m+2) → ℝ :=
  oyPathTimes 0 t (Prod.snd ∘ z)

/-- The full spatial chain associated with the ordered noise points. -/
@[expose] def oyNoiseCutSpaces {m : ℕ} (x y : ℝ) (z : Fin m → ℝ × ℝ) : Fin (m+2) → ℝ :=
  oyPathTimes x y (Prod.fst ∘ z)

/-- The initial, interior, and terminal raw ranks use a single affine grid. -/
@[expose] noncomputable def oyNoiseCutRanks {m : ℕ} (N : ℕ) (t x y : ℝ)
    (z : Fin m → ℝ × ℝ) (i : Fin (m+2)) : ℤ :=
  oyDiffusiveRank N (oyNoiseCutSpaces x y z i) (oyNoiseCutTimes t z i)

@[simp] theorem oyNoiseCutTimes_zero {m : ℕ} (t : ℝ) (z : Fin m → ℝ × ℝ) :
    oyNoiseCutTimes t z 0 = 0 := by simp [oyNoiseCutTimes,oyPathTimes]

@[simp] theorem oyNoiseCutTimes_last {m : ℕ} (t : ℝ) (z : Fin m → ℝ × ℝ) :
    oyNoiseCutTimes t z (Fin.last (m+1)) = t := by
  rw [← Fin.succ_last]
  simp [oyNoiseCutTimes,oyPathTimes]

@[simp] theorem oyNoiseCutTimes_internal {m : ℕ} (t : ℝ) (z : Fin m → ℝ × ℝ) (i : Fin m) :
    oyNoiseCutTimes t z i.castSucc.succ = (z i).2 := by
  simp [oyNoiseCutTimes,oyPathTimes]

@[simp] theorem oyNoiseCutSpaces_zero {m : ℕ} (x y : ℝ) (z : Fin m → ℝ × ℝ) :
    oyNoiseCutSpaces x y z 0 = x := by simp [oyNoiseCutSpaces,oyPathTimes]

@[simp] theorem oyNoiseCutSpaces_last {m : ℕ} (x y : ℝ) (z : Fin m → ℝ × ℝ) :
    oyNoiseCutSpaces x y z (Fin.last (m+1)) = y := by
  rw [← Fin.succ_last]
  simp [oyNoiseCutSpaces,oyPathTimes]

@[simp] theorem oyNoiseCutSpaces_internal {m : ℕ} (x y : ℝ) (z : Fin m → ℝ × ℝ) (i : Fin m) :
    oyNoiseCutSpaces x y z i.castSucc.succ = (z i).1 := by
  simp [oyNoiseCutSpaces,oyPathTimes]

@[simp] theorem oyNoiseCutRanks_zero {m : ℕ} (N : ℕ) (t x y : ℝ) (z : Fin m → ℝ × ℝ) :
    oyNoiseCutRanks N t x y z 0 = oyDiffusiveRank N x 0 := by simp [oyNoiseCutRanks]

@[simp] theorem oyNoiseCutRanks_last {m : ℕ} (N : ℕ) (t x y : ℝ) (z : Fin m → ℝ × ℝ) :
    oyNoiseCutRanks N t x y z (Fin.last (m+1)) = oyDiffusiveRank N y t := by simp [oyNoiseCutRanks]

@[simp] theorem oyNoiseCutRanks_internal {m : ℕ} (N : ℕ) (t x y : ℝ) (z : Fin m → ℝ × ℝ)
    (i : Fin m) : oyNoiseCutRanks N t x y z i.castSucc.succ = oyDiffusiveRank N (z i).1 (z i).2 := by
  simp [oyNoiseCutRanks]

theorem strictMono_oyNoiseCutTimes {m : ℕ} {t : ℝ} (ht : 0 < t) {z : Fin m → ℝ × ℝ}
    (hO : z ∈ orderedSimplex m) (hI : ∀ j, (z j).2 ∈ Ioo 0 t) : StrictMono (oyNoiseCutTimes t z) :=
  oyPathTimes_strictMono_of_mem ht ⟨hO,hI⟩

/-- The coefficient of order `m` is represented by this deterministic
integral of the actual path occupation indicators. -/
@[expose] noncomputable def oyRescaledOrderMeanIndicator (N : ℕ) (m : ℕ) (t x y : ℝ)
    (z : Fin m → ℝ × ℝ) : ℝ :=
  let β := oyDiffusiveTemperature N
  let b := (oyDiffusiveRank N y t).toNat
  let k := oyDiffusiveCount N 0 x t y
  ∫ u, (orderedSimplex m).indicator
    (fun z' ↦ ∏ j, oyRescaledPathIndicator N β b k 0 t u (z' j)) z ∂oyJumpLaw k 0 t

private theorem oyRescaledOrderIndicator_product (N m : ℕ) {t x y : ℝ} (ht : 0 < t)
    (z : Fin m → ℝ × ℝ) (hI : ∀ j, (z j).2 ∈ Ioo 0 t) (hBase : 0 ≤ oyDiffusiveRank N y t)
    (hRank : oyDiffusiveRank N y t ≤ oyDiffusiveRank N x 0)
    {u : Fin (oyDiffusiveCount N 0 x t y) → ℝ}
    (hu : u ∈ oyJumpSimplex (oyDiffusiveCount N 0 x t y) 0 t)
    (hNo : ∀ j l, oyPathTimes 0 t u l ≠ (z j).2) :
    let β := oyDiffusiveTemperature N
    let b := (oyDiffusiveRank N y t).toNat
    let k := oyDiffusiveCount N 0 x t y
    (∏ j, oyRescaledPathIndicator N β b k 0 t u (z j)) =
      if ∀ j : Fin m, oyDiffusiveRank N (z j).1 (z j).2 =
        oyDiffusiveRank N x 0-(oyLeftJumpCount u (z j).2:ℤ)
      then (√(N:ℝ))^m else 0 := by
  intro β b k
  have hb : (b:ℤ) = oyDiffusiveRank N y t := Int.toNat_of_nonneg hBase
  have hk : (k:ℤ) = oyDiffusiveRank N x 0-oyDiffusiveRank N y t :=
    Int.toNat_of_nonneg (sub_nonneg.mpr hRank)
  have hPoint (j : Fin m) : oyRescaledPathIndicator N β b k 0 t u (z j) =
      if oyDiffusiveRank N (z j).1 (z j).2 =
        oyDiffusiveRank N x 0-(oyLeftJumpCount u (z j).2:ℤ)
      then √(N:ℝ) else 0 := by
    have hCount : oyLeftJumpCount u (z j).2 ≤ k := by
      unfold oyLeftJumpCount
      exact (card_filter_le _ _).trans_eq (card_univ.trans (Fintype.card_fin k))
    have hR : ((b+(k-oyLeftJumpCount u (z j).2):ℕ):ℤ) =
        oyDiffusiveRank N x 0-(oyLeftJumpCount u (z j).2:ℤ) := by
      rw [Nat.cast_add,Nat.cast_sub hCount,hb,hk]
      ring
    unfold oyRescaledPathIndicator
    rw [oyWickPathIndicator_eq_of_cut β b k ht hu (oyDiffusivePoint N (z j)) (hI j) (hNo j)]
    change β * (if oyDiffusiveRank N (z j).1 (z j).2 =
      ((b+(k-oyLeftJumpCount u (z j).2):ℕ):ℤ) then β else 0) = _
    rw [hR]
    split_ifs <;> simp [show β * β = √(N:ℝ) by rw [← pow_two]; exact sq_oyDiffusiveTemperature N]
  by_cases h : ∀ j : Fin m, oyDiffusiveRank N (z j).1 (z j).2 =
      oyDiffusiveRank N x 0-(oyLeftJumpCount u (z j).2:ℤ)
  · rw [ite_eq_left h]
    calc
      _ = ∏ _j : Fin m, √(N:ℝ) := prod_congr rfl (fun j _ ↦ (hPoint j).trans (ite_eq_left (h j)))
      _ = _ := by rw [prod_const,card_univ,Fintype.card_fin]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨j,hj⟩ := h
    exact prod_eq_zero (mem_univ j) (by rw [hPoint,ite_eq_right hj])

private theorem ae_oyNoiseCutTimes_no_tie {m k : ℕ} {t : ℝ} {z : Fin m → ℝ × ℝ}
    (hI : ∀ j, (z j).2 ∈ Ioo 0 t) :
    ∀ᵐ u ∂oyJumpLaw k 0 t, u ∈ oyJumpSimplex k 0 t ∧
      (∀ j l, oyPathTimes 0 t u l ≠ (z j).2) ∧ ∀ i l, u l ≠ oyNoiseCutTimes t z i := by
  have hS : ∀ᵐ u ∂oyJumpLaw k 0 t, u ∈ oyJumpSimplex k 0 t :=
    Measure.ae_smul_measure (ae_restrict_mem (isOpen_oyJumpSimplex k 0 t).measurableSet) _
  have hNo : ∀ᵐ u ∂oyJumpLaw k 0 t, ∀ j l, oyPathTimes 0 t u l ≠ (z j).2 :=
    ae_all_iff.mpr (fun j ↦ ae_oyPathTimes_ne_of_interior k (hI j).1 (hI j).2)
  filter_upwards [hS,hNo] with u hu hn
  refine ⟨hu,hn,fun i l ↦ ?_⟩
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [oyNoiseCutTimes_zero]
    exact (hu.2 l).1.ne'
  · refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · rw [Fin.succ_last,oyNoiseCutTimes_last]
      exact (hu.2 l).2.ne
    · rw [oyNoiseCutTimes_internal]
      simpa only [oyPathTimes,Fin.cons_succ,Fin.snoc_castSucc] using hn j l.castSucc.succ

/-- For an interior ordered tuple, the actual order-`m` occupation
coefficient is the rescaled multinomial mass of the intervening rank drops. -/
theorem oyRescaledOrderMeanIndicator_eq_multinomial (N m : ℕ) {t x y : ℝ}
    (ht : 0 < t) {z : Fin m → ℝ × ℝ} (hO : z ∈ orderedSimplex m)
    (hI : ∀ j, (z j).2 ∈ Ioo 0 t) (hBase : 0 ≤ oyDiffusiveRank N y t)
    (hRank : oyDiffusiveRank N y t ≤ oyDiffusiveRank N x 0) :
    oyRescaledOrderMeanIndicator N m t x y z =
      if Antitone (oyNoiseCutRanks N t x y z) then
        (√(N:ℝ))^m*oyPoissonBridgeCountMass (oyDiffusiveCount N 0 x t y)
          (oyMultiCutFractions (oyNoiseCutTimes t z)) (oyRankGapCounts (oyNoiseCutRanks N t x y z))
      else 0 := by
  let ρ := oyNoiseCutRanks N t x y z
  let τ := oyNoiseCutTimes t z
  let k := oyDiffusiveCount N 0 x t y
  let β := oyDiffusiveTemperature N
  let b := (oyDiffusiveRank N y t).toNat
  have hτ : StrictMono τ := strictMono_oyNoiseCutTimes ht hO hI
  have hτ₀ : τ 0 = 0 := oyNoiseCutTimes_zero t z
  have hτ₁ : τ (Fin.last (m+1)) = t := oyNoiseCutTimes_last t z
  have hDiff : ρ 0-ρ (Fin.last (m+1)) = (k:ℤ) := by
    dsimp only [ρ]
    rw [oyNoiseCutRanks_zero,oyNoiseCutRanks_last]
    exact (Int.toNat_of_nonneg (sub_nonneg.mpr hRank)).symm
  have hTop : ρ 0 = ρ (Fin.last (m+1))+(k:ℤ) := by omega
  let R (u : Fin k → ℝ) := ∀ j, ρ j = ρ 0-(oyLeftJumpCount u (τ j):ℤ)
  have hR (u : Fin k → ℝ) (hu : u ∈ oyJumpSimplex k 0 t) :
      (∀ j : Fin m, oyDiffusiveRank N (z j).1 (z j).2 =
        oyDiffusiveRank N x 0-(oyLeftJumpCount u (z j).2:ℤ)) ↔ R u := by
    have hu' : u ∈ oyJumpSimplex k (τ 0) (τ (Fin.last (m+1))) := by simpa only [hτ₀,hτ₁] using hu
    simpa only [R,ρ,τ,oyNoiseCutRanks_internal,oyNoiseCutRanks_zero,oyNoiseCutTimes_internal] using
      oy_rank_match_internal_iff τ ρ hu' hTop
  have hE : oyRescaledOrderMeanIndicator N m t x y z =
      ∫ u, if R u then (√(N:ℝ))^m else 0 ∂oyJumpLaw k 0 t := by
    unfold oyRescaledOrderMeanIndicator
    apply integral_congr_ae
    filter_upwards [ae_oyNoiseCutTimes_no_tie (k := k) hI] with u hu
    rw [indicator_of_mem hO,oyRescaledOrderIndicator_product N m ht z hI hBase hRank hu.1 hu.2.1]
    by_cases h : R u
    · rw [ite_eq_left ((hR u hu.1).mpr h),ite_eq_left h]
    · rw [ite_eq_right (fun h' ↦ h ((hR u hu.1).mp h')),ite_eq_right h]
  rw [hE]
  split
  next hρ =>
    let a := oyRankGapCounts ρ
    let S := {u : Fin k → ℝ | ∀ i : Fin (m+1),
      (Finset.univ.filter (fun j ↦ u j ∈ Ioo (τ i.castSucc) (τ i.succ))).card = a i}
    have hSum : ∑ i, a i = k := sum_oyRankGapCounts hρ hDiff
    have hRep : (fun u : Fin k → ℝ ↦ if R u then (√(N:ℝ))^m else 0) =ᵐ[oyJumpLaw k 0 t]
        S.indicator (fun _ ↦ (√(N:ℝ))^m) := by
      filter_upwards [ae_oyNoiseCutTimes_no_tie (k := k) hI] with u hu
      have hu' : u ∈ oyJumpSimplex k (τ 0) (τ (Fin.last (m+1))) := by simpa only [hτ₀,hτ₁] using hu.1
      have hh : R u ↔ u ∈ S := oy_rank_match_iff_gap_counts τ hτ ρ hρ hu' hu.2.2 hTop
      change (if R u then (√(N:ℝ))^m else 0) = _
      by_cases hS : u ∈ S
      · rw [ite_eq_left (hh.mpr hS),indicator_of_mem hS]
      · rw [ite_eq_right (fun h' ↦ hS (hh.mp h')),indicator_of_notMem hS]
    have hMeas : MeasurableSet S := by
      unfold S
      simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter fun i ↦ ?_
      have hF : Measurable (fun u : Fin k → ℝ ↦
          (Finset.univ.filter (fun j ↦ u j ∈ Ioo (τ i.castSucc) (τ i.succ))).card) := by
        have hh : (fun u : Fin k → ℝ ↦
            (Finset.univ.filter (fun j ↦ u j ∈ Ioo (τ i.castSucc) (τ i.succ))).card) =
            fun u ↦ ∑ j : Fin k, if u j ∈ Ioo (τ i.castSucc) (τ i.succ) then 1 else 0 := by
          funext u
          simp [Finset.sum_boole]
        rw [hh]
        exact Finset.measurable_sum _ (fun j _ ↦ Measurable.ite
          (measurableSet_Ioo.preimage (measurable_pi_apply j)) measurable_const measurable_const)
      exact hF (measurableSet_singleton (a i))
    have hLaw := measureReal_oyJumpLaw_gapCounts m k τ hτ a hSum
    rw [hτ₀,hτ₁] at hLaw
    rw [integral_congr_ae hRep,integral_indicator_const _ hMeas,smul_eq_mul,hLaw]
    ring
  next hρ =>
    apply integral_eq_zero_of_ae
    exact ae_of_all _ fun u ↦ by
      change (if R u then (√(N:ℝ))^m else 0) = 0
      rw [ite_eq_right fun hU ↦ hρ (fun i j hij ↦ by
        have hh := (monotone_oyLeftJumpCount u) (hτ.monotone hij)
        change ρ j ≤ ρ i
        rw [hU i,hU j]
        exact sub_le_sub_left (by exact_mod_cast hh) _)]

end HalfSpaceKPZ.Polymer

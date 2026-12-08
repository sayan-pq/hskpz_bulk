import AggarwalHuang.MediumScaleArithmetic

/-!
# Proposition 6.3 from the Hermitian snapshot estimate

The proof uses the mesoscopic time scale of Section 6.2 and a
finite union over ranks and a time mesh.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

private theorem mediumScale_window_subset {n m : ℕ} {A B T : ℝ} (hn : 0 < n)
    (hA : 20 ≤ A) (hB : 1 ≤ B) (hRank : onScaleTime (m+1) ≤ B*onScaleTime n)
    (hT : |T| ≤ A*onScaleTime n+1) :
    Icc (T-3*(8*onScaleTime (m+1))) (T+4*(8*onScaleTime (m+1))) ⊆
      onScaleInterval n (10*A*B) := by
  have hr := one_le_onScaleTime hn
  have hAB : A+1+32*B ≤ 10*A*B := by
    have hB₀ : 0 ≤ B := by linarith only [hB]
    have hA₀ : 0 ≤ A := by linarith only [hA]
    have hProd := mul_le_mul_of_nonneg_right hA hB₀
    have hProd' := mul_le_mul_of_nonneg_left hB hA₀
    nlinarith only [hProd,hProd',hB]
  have hRoom := mul_le_mul_of_nonneg_right hAB (zero_le_one.trans hr)
  have hS := (onScaleTime_pos (Nat.succ_pos m)).le
  intro t ht
  obtain ⟨hL,hU⟩ := abs_le.mp hT
  refine ⟨?_,?_⟩
  · change -(10*A*B)*onScaleTime n ≤ t
    nlinarith only [hL,ht.1,hRank,hRoom,hr,hS]
  · change t ≤ (10*A*B)*onScaleTime n
    nlinarith only [hU,ht.2,hRank,hRoom,hr]

private theorem mediumScale_log_tail {n j : ℕ} (hn : 0 < n)
    (hLog : 16 ≤ Real.log (n:ℝ)) (hj : Real.log (n:ℝ)/2 ≤ Real.log (j:ℝ)) :
    (n:ℝ)^2 * Real.exp (-(Real.log (j:ℝ))^3) ≤ Real.exp (-(Real.log (n:ℝ))^2) := by
  have hL : 0 ≤ Real.log (n:ℝ) := by linarith only [hLog]
  have hCube := pow_le_pow_left₀ (div_nonneg hL (by norm_num)) hj 3
  have hProd := mul_nonneg (sub_nonneg.mpr hLog) (sq_nonneg (Real.log (n:ℝ)))
  have hSq := mul_nonneg (show 0 ≤ Real.log (n:ℝ)-2 by linarith only [hLog]) hL
  have hExp : 2*Real.log (n:ℝ) - (Real.log (j:ℝ))^3 ≤ -(Real.log (n:ℝ))^2 := by
    nlinarith only [hCube,hProd,hSq]
  rw [← Real.exp_log (Nat.cast_pos.mpr hn : (0:ℝ) < n), ← Real.exp_nat_mul]
  simp only [Nat.cast_ofNat, Real.log_exp]
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr hExp

/-- The corrected-time-scale Proposition 6.3. Both the rank endpoints
and the TOP tolerance are as in the statement of the paper. -/
theorem hasMediumScaleEstimates_of_snapshot (hSnap : HasHermitianTopSnapshotBound)
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ) :
    HasMediumScaleEstimates μ := by
  classical
  intro A hA B hB
  obtain ⟨C,hC,hLocal⟩ := exists_mediumInterval_logCubeTail_of_snapshot hSnap hG
  let P (n : ℕ) := topEvent (onScaleTime n^2/(200*B)) (onScaleInterval n (10*A*B)) ∩
    (mediumScaleEvent n A B)ᶜ
  let K := (B+1)*(2*A+3)*C
  have hK : 0 < K := by
    have ha : 0 < 2*A+3 := by linarith only [hA]
    have hb : 0 < B+1 := by linarith only [hB]
    exact mul_pos (mul_pos hb ha) (zero_lt_one.trans hC)
  have hnLarge : ∀ᶠ n : ℕ in atTop, Real.exp 16 ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have hEventual : ∀ᶠ n : ℕ in atTop,
      μ (P n) ≤ ENNReal.ofReal (K*Real.exp (-(Real.log (n:ℝ))^2)) := by
    filter_upwards [hnLarge, eventually_mediumScale_rank_comparisons hB] with n hnLarge hRanks
    have hn : 0 < n := Nat.cast_pos.mp ((Real.exp_pos 16).trans_le hnLarge)
    have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hAr : 0 ≤ A*onScaleTime n :=
      mul_nonneg (by linarith only [hA]) (onScaleTime_pos hn).le
    have hBn : 0 ≤ B*(n:ℝ) := mul_nonneg (by linarith only [hB]) (Nat.cast_nonneg n)
    have hnLog : 16 ≤ Real.log (n:ℝ) := by
      simpa using Real.log_le_log (Real.exp_pos 16) hnLarge
    let N := ⌈A*onScaleTime n⌉₊
    let I := (Finset.range (⌊B*(n:ℝ)⌋₊+1)).filter
      fun m => m+1 ∈ Icc ⌊(n:ℝ)/B⌋₊ ⌊B*(n:ℝ)⌋₊
    let J := Finset.range (2*N+1)
    let t (i : ℕ) := (i:ℝ)-N
    let E (p : ℕ × ℕ) :=
      let m := p.1
      let r := onScaleTime (m+1)
      let S := 8*r
      let T := t p.2
      topEvent (r^2/200) (Icc (T-3*S) (T+4*S)) ∩
        (mediumEvent m (r^2/100) (450*r^2) (Icc T (T+S)))ᶜ
    have hN₁ : A*onScaleTime n ≤ (N:ℝ) := Nat.le_ceil _
    have hN₂ : (N:ℝ) ≤ A*onScaleTime n+1 := (Nat.ceil_lt_add_one hAr).le
    have hSub : P n ⊆ ⋃ p ∈ I.product J, E p := by
      rintro L ⟨hTop,hNot⟩
      simp only [mediumScaleEvent, compl_iInter, mem_iUnion] at hNot
      obtain ⟨m,hm⟩ := hNot
      split at hm
      · rename_i hR
        have hI : m ∈ I := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_succ m).trans hR.2)),hR⟩
        have hRank : (m+1:ℕ) ≤ ⌊B*(n:ℝ)⌋₊ := hR.2
        have hRup := onScaleTime_le_factor hB ((Nat.cast_le.mpr hRank).trans (Nat.floor_le hBn))
        have hRlo := (hRanks (m+1) hR.1).1
        have hHeight : onScaleRankHeight m = onScaleTime (m+1)^2 := by
          simp [onScaleTime_sq, onScaleRankHeight]
        rw [hHeight] at hm
        change ¬ (∀ s ∈ onScaleInterval n A,
          -L m s-s^2/Real.sqrt 2 ∈ Icc (onScaleTime (m+1)^2/100) (450*onScaleTime (m+1)^2)) at hm
        push_neg at hm
        obtain ⟨s,hs,hFail⟩ := hm
        have hs₀ : 0 ≤ s+N := by
          have h := hs.1
          change -A*onScaleTime n ≤ s at h
          linarith only [hN₁,h]
        have hs₂ : s+N ≤ ((2*N : ℕ):ℝ) := by
          push_cast
          have h := hs.2
          change s ≤ A*onScaleTime n at h
          linarith only [hN₁,h]
        let i := ⌊s+N⌋₊
        have hi : i ≤ 2*N := Nat.floor_le_of_le hs₂
        have hJ : i ∈ J := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
        have hiCast : (i:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast hi
        have hiLower : t i ≤ s := by
          dsimp only [t,i]
          linarith only [Nat.floor_le hs₀]
        have hiUpper : s ≤ t i+8*onScaleTime (m+1) := by
          have := Nat.lt_floor_add_one (s+N)
          have hr₁ := one_le_onScaleTime (Nat.succ_pos m)
          dsimp only [t]
          change s+N < (i:ℝ)+1 at this
          linarith only [this,hr₁]
        have ht : |t i| ≤ A*onScaleTime n+1 := by
          apply abs_le.mpr
          dsimp only [t]
          constructor
          · linarith only [hN₂,Nat.cast_nonneg (α := ℝ) i]
          · linarith only [hN₂,hiCast]
        have hTop' : onScaleTime n^2/(200*B) ≤ onScaleTime (m+1)^2/200 := by
          rw [mul_comm 200 B, ← div_div]
          exact div_le_div_of_nonneg_right hRlo (by norm_num)
        refine mem_iUnion.mpr ⟨(m,i),mem_iUnion.mpr ⟨Finset.mem_product.mpr ⟨hI,hJ⟩,?_⟩⟩
        exact ⟨topEvent_mono hTop' (mediumScale_window_subset hn hA hB hRup ht) hTop,
          fun hh => hFail (hh s ⟨hiLower,hiUpper⟩)⟩
      · exact (hm (mem_univ _)).elim
    have hCount : ((I.product J).card:ℝ) ≤ (B+1)*(2*A+3)*(n:ℝ)^2 := by
      have hI : (I.card:ℝ) ≤ (B+1)*(n:ℝ) := by
        have h := Finset.card_filter_le (s := Finset.range (⌊B*(n:ℝ)⌋₊+1))
          (fun m => m+1 ∈ Icc ⌊(n:ℝ)/B⌋₊ ⌊B*(n:ℝ)⌋₊)
        rw [Finset.card_range] at h
        have h' : (I.card:ℝ) ≤ (⌊B*(n:ℝ)⌋₊ : ℝ) + 1 := by exact_mod_cast h
        nlinarith only [h',Nat.floor_le hBn,hn₁]
      have hJ : (J.card:ℝ) ≤ (2*A+3)*(n:ℝ) := by
        simp only [J, Finset.card_range, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        have h := mul_le_mul_of_nonneg_left (onScaleTime_le_natCast n)
          (by linarith only [hA] : 0 ≤ A)
        nlinarith only [h,hN₂,hn₁]
      rw [show (I.product J).card = I.card * J.card from Finset.card_product I J, Nat.cast_mul]
      exact (mul_le_mul hI hJ (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
    let Q := ENNReal.ofReal (C*Real.exp (-(Real.log (n:ℝ))^2)/(n:ℝ)^2)
    have hEach (p : ℕ × ℕ) (hp : p ∈ I.product J) : μ (E p) ≤ Q := by
      have hI := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      apply (hLocal p.1 (t p.2)).trans
      apply ENNReal.ofReal_le_ofReal
      apply (le_div_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hn))).mpr
      rw [mul_right_comm,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mediumScale_log_tail hn hnLog
        (hRanks (p.1+1) hI.1).2) (by linarith only [hC])
    calc
      _ ≤ μ (⋃ p ∈ I.product J, E p) := measure_mono hSub
      _ ≤ ∑ p ∈ I.product J, μ (E p) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ I.product J, Q := Finset.sum_le_sum hEach
      _ = ENNReal.ofReal ((I.product J).card * (C*Real.exp (-(Real.log (n:ℝ))^2)/(n:ℝ)^2)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        refine (mul_le_mul_of_nonneg_right hCount (by positivity)).trans_eq ?_
        dsimp only [K]
        field_simp [Nat.cast_ne_zero.mpr hn.ne']
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp hEventual
  let D := 1+K+Real.exp ((Real.log (max 1 n₀ : ℕ))^2)
  have hD : 1 < D := by dsimp only [D]; linarith only [hK,Real.exp_pos ((Real.log (max 1 n₀ : ℕ))^2)]
  refine ⟨D,hD,fun n hn => ?_⟩
  change μ (P n) ≤ _
  by_cases hg : n₀ ≤ n
  · refine (h₀ n hg).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    dsimp only [D]
    linarith only [Real.exp_pos ((Real.log (max 1 n₀ : ℕ))^2)]
  · have hMono := Real.log_le_log (Nat.cast_pos.mpr hn : 0 < (n:ℝ))
      (Nat.cast_le.mpr (show n ≤ max 1 n₀ by omega))
    have hL := pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)) hMono 2
    have hExp : Real.exp ((Real.log (n:ℝ))^2) ≤ D := by
      apply (Real.exp_le_exp.mpr hL).trans
      dsimp only [D]
      linarith only [hK]
    apply (prob_le_one : μ (P n) ≤ 1).trans
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    calc
      1 = Real.exp ((Real.log (n:ℝ))^2) * Real.exp (-(Real.log (n:ℝ))^2) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_right hExp (by positivity)

end

end AggarwalHuang

import SixVertexJams.BinomialBounds

/-!
# Uniform transition bounds for the probe walk
-/

open Set
open scoped BigOperators

namespace SixVertexJams.Probe

noncomputable section

private theorem sum_shiftedBinomialMass_le_one {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n d : ℕ) :
    (∑ k ∈ Finset.Icc 1 (min n (d + 1)), binomialMass p d (k - 1)) ≤ 1 := by
  let s := Finset.Icc 1 (min n (d + 1))
  let f := fun k : ℕ => k - 1
  have hInj : Set.InjOn f (s : Set ℕ) := by
    intro i hi j hj hEq
    have hi' := (Finset.mem_Icc.mp hi).1
    have hj' := (Finset.mem_Icc.mp hj).1
    dsimp [f] at hEq
    omega
  rw [← sum_binomialMass p d]
  change (∑ k ∈ s, binomialMass p d (f k)) ≤ _
  rw [← Finset.sum_image hInj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => binomialMass_nonneg hp hp1 d k)
  intro k hk
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
  have hj' := ((Finset.mem_Icc.mp hj).2).trans (min_le_right n (d + 1))
  exact Finset.mem_range.mpr (show j - 1 < d + 1 by omega)

/-- Uniform heat-kernel upper bound for every endpoint. -/
theorem exists_endpointMass_upper (W : Weights) {Theta : Set ℝ} (hTheta : IsCompact Theta)
    (hPos : Theta ⊆ Ioi 0) : ∃ U > 0, ∀ lam ∈ Theta, ∀ n d : ℕ,
    Real.sqrt n * endpointMass W lam n d ≤ U := by
  obtain ⟨eps, he, hCompact⟩ := exists_compact_active_success_bounds W hTheta hPos
  obtain ⟨U, hU, hBin⟩ := exists_binomialMass_global_upper he
  refine ⟨U, hU, ?_⟩
  intro lam hlam n d
  let p := activeStepProbability W lam
  let s := 1 - Real.exp (-lam)
  obtain ⟨hp, hs⟩ := hCompact lam hlam
  have hs0 : 0 ≤ s := he.le.trans hs.1
  have hs1 : s ≤ 1 := by linarith [hs.2]
  cases d with
  | zero =>
    rw [endpointMass_zero W (hPos hlam)]
    simpa only [binomialMass, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero] using
      hBin (n := n) (k := 0) hp
  | succ d =>
    rw [endpointMass_succ_eq_binomialOverlap W (hPos hlam) n d]
    change Real.sqrt n * (s * ∑ k ∈ Finset.Icc 1 (min n (d + 1)),
      binomialMass p n k * binomialMass s d (k - 1)) ≤ U
    rw [mul_left_comm, Finset.mul_sum]
    calc
      _ = s * ∑ k ∈ Finset.Icc 1 (min n (d + 1)),
          (Real.sqrt n * binomialMass p n k) * binomialMass s d (k - 1) := by
        simp only [mul_assoc]
      _ ≤ s * ∑ k ∈ Finset.Icc 1 (min n (d + 1)), U * binomialMass s d (k - 1) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ =>
          mul_le_mul_of_nonneg_right (hBin (k := k) hp) (binomialMass_nonneg hs0 hs1 _ _))) hs0
      _ ≤ s * (U * 1) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (sum_shiftedBinomialMass_le_one hs0 hs1 n d) hU.le) hs0
      _ ≤ U := by simpa only [mul_one] using mul_le_of_le_one_left hU.le hs1

set_option maxHeartbeats 600000 in
private theorem exists_large_endpointMass_diag_lower (W : Weights) {eps : ℝ} (he : 0 < eps) :
    ∃ N₀ > 0, ∃ L > 0, ∀ {lam : ℝ} (_hLam : 0 < lam) {n d : ℕ}, N₀ ≤ n →
      activeStepProbability W lam ∈ Icc eps (1 - eps) → 1 - Real.exp (-lam) ∈ Icc eps (1 - eps) →
      ((d + 1 : ℕ) : ℝ) * (1 - Real.exp (-lam)) = n * activeStepProbability W lam →
      L ≤ Real.sqrt n * endpointMass W lam n (d + 1) := by
  let R := Real.sqrt (2 / eps)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨N₁, hN₁, A₁, hA₁, U₁, hU₁, hFirst⟩ := exists_binomialMass_bounds_near_mean (B := 2) he (by norm_num)
  obtain ⟨N₂, hN₂, A₂, hA₂, U₂, hU₂, hSecond⟩ := exists_binomialMass_bounds_near_mean (B := 3 * R) he (by positivity)
  let N₀ := max N₁ ⌈(2 / eps) * (N₂ : ℝ)⌉₊
  let L := eps * A₁ * A₂ * Real.sqrt eps
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨N₀, hN₁.trans_le (le_max_left _ _), L, hL, ?_⟩
  intro lam hLam n d hn hp hs hMean
  let p := activeStepProbability W lam
  let s := 1 - Real.exp (-lam)
  change ((d + 1 : ℕ) : ℝ) * s = (n : ℝ) * p at hMean
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hN₁.trans_le hn₁
  have hNN₂ : (2 / eps) * (N₂ : ℝ) ≤ n := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right N₁ ⌈(2 / eps) * (N₂ : ℝ)⌉₊).trans hn)
  have hs0 : 0 < s := he.trans_le hs.1
  have hp0 : 0 < p := he.trans_le hp.1
  have hs1 : s ≤ 1 := by linarith [hs.2]
  have hp1 : p ≤ 1 := by linarith [hp.2]
  have hdL : eps * (n : ℝ) ≤ (d : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one] at hMean
    calc
      _ ≤ n * p := by simpa only [mul_comm eps] using mul_le_mul_of_nonneg_left hp.1 hnR.le
      _ = ((d : ℝ) + 1) * s := hMean.symm
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hs1
  have hdH : (d : ℝ) ≤ (n : ℝ) / eps := by
    apply (le_div_iff₀ he).mpr
    calc
      _ ≤ ((d + 1 : ℕ) : ℝ) * s := by
        rw [Nat.cast_add, Nat.cast_one]
        exact mul_le_mul (by linarith) hs.1 he.le (by positivity)
      _ = n * p := hMean
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hp1
  have hd₂0 : (N₂ : ℝ) ≤ eps / 2 * n := by
    have h := (div_le_iff₀ he).mp (show (2 * (N₂ : ℝ)) / eps ≤ n by
      rw [← div_mul_eq_mul_div]
      exact hNN₂)
    nlinarith
  have hd₂ : N₂ ≤ d := by
    have h₂ : 1 ≤ (N₂ : ℝ) := by exact_mod_cast hN₂
    exact_mod_cast (show (N₂ : ℝ) ≤ d by nlinarith)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hN₂.trans_le hd₂
  have hsN : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hN₁.trans_le hn₁)
  have hsNpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  have hsDpos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdR
  have hRad : Real.sqrt n ≤ R * Real.sqrt d := by
    have h₂ : 1 ≤ (N₂ : ℝ) := by exact_mod_cast hN₂
    have hdHalf : eps / 2 * n ≤ (d : ℝ) := by nlinarith
    have hND : (n : ℝ) ≤ (2 / eps) * d := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ he).mpr
      nlinarith
    exact (Real.sqrt_le_sqrt hND).trans_eq (Real.sqrt_mul (by positivity) _)
  let start := ⌈(n : ℝ) * p⌉₊
  let len := ⌊Real.sqrt n⌋₊ + 1
  let e : ℕ ↪ ℕ := ⟨(start + ·), fun _ _ h => Nat.add_left_cancel h⟩
  let J := (Finset.range len).map e
  have hLen : Real.sqrt n ≤ (len : ℝ) := by
    simpa only [len, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (Real.sqrt n)).le
  have hWin₁ (k : ℕ) (hk : k ∈ J) : |(k : ℝ) - (n : ℝ) * p| ≤ 2 * Real.sqrt n := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
    have hj' : (j : ℝ) ≤ Real.sqrt n := by
      have hJ : j ≤ ⌊Real.sqrt n⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact (by exact_mod_cast hJ : (j : ℝ) ≤ (⌊Real.sqrt n⌋₊ : ℝ)).trans (Nat.floor_le (Real.sqrt_nonneg _))
    have hStartL : (n : ℝ) * p ≤ (start : ℝ) := Nat.le_ceil _
    have hStartH : (start : ℝ) < (n : ℝ) * p + 1 := Nat.ceil_lt_add_one (by positivity)
    change |((start + j : ℕ) : ℝ) - n * p| ≤ 2 * Real.sqrt n
    rw [Nat.cast_add, abs_of_nonneg (by linarith [show 0 ≤ (j : ℝ) by positivity])]
    linarith
  have hWin₂ (k : ℕ) (hk : k ∈ J) (hK : 0 < k) : |((k - 1 : ℕ) : ℝ) - (d : ℝ) * s| ≤ 3 * R * Real.sqrt d := by
    rw [Nat.cast_sub (Nat.succ_le_iff.mpr hK), Nat.cast_one]
    rw [Nat.cast_add, Nat.cast_one] at hMean
    have hEq : (k : ℝ) - 1 - (d : ℝ) * s = ((k : ℝ) - (n : ℝ) * p) + (s - 1) := by nlinarith
    rw [hEq]
    have hS : |s - 1| ≤ 1 := by rw [abs_of_nonpos (sub_nonpos.mpr hs1)]; linarith
    calc
      _ ≤ |(k : ℝ) - (n : ℝ) * p| + |s - 1| := abs_add_le _ _
      _ ≤ 2 * Real.sqrt n + 1 := add_le_add (hWin₁ k hk) hS
      _ ≤ 3 * Real.sqrt n := by linarith
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hRad (by norm_num : 0 ≤ (3 : ℝ))]
  have hMembers (k : ℕ) (hk : k ∈ J) :
      k ∈ Finset.Icc 1 (min n (d + 1)) ∧
      A₁ ≤ Real.sqrt n * binomialMass p n k ∧ A₂ ≤ Real.sqrt d * binomialMass s d (k - 1) := by
    obtain ⟨⟨hk₀, hkn⟩, hL₁, _⟩ := hFirst hn₁ hp (hWin₁ k hk)
    obtain ⟨⟨_, hkd⟩, hL₂, _⟩ := hSecond hd₂ hs (hWin₂ k hk hk₀)
    exact ⟨Finset.mem_Icc.mpr ⟨hk₀, le_min hkn.le (by omega)⟩, hL₁, hL₂⟩
  let v := (A₁ / Real.sqrt n) * (A₂ / Real.sqrt d)
  have hv : 0 ≤ v := by dsimp only [v]; positivity
  have hSum : (len : ℝ) * v ≤ ∑ k ∈ Finset.Icc 1 (min n (d + 1)),
      binomialMass p n k * binomialMass s d (k - 1) := by
    calc
      _ = ∑ _ ∈ J, v := by rw [Finset.sum_const, nsmul_eq_mul]; simp [J]
      _ ≤ ∑ k ∈ J, binomialMass p n k * binomialMass s d (k - 1) := by
        apply Finset.sum_le_sum
        intro k hk
        obtain ⟨_, hL₁, hL₂⟩ := hMembers k hk
        exact mul_le_mul ((div_le_iff₀' hsNpos).mpr hL₁) ((div_le_iff₀' hsDpos).mpr hL₂)
          (by positivity) (binomialMass_nonneg hp0.le hp1 _ _)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => (hMembers k hk).1) (fun _ _ _ =>
        mul_nonneg (binomialMass_nonneg hp0.le hp1 _ _) (binomialMass_nonneg hs0.le hs1 _ _))
  have hRatio : Real.sqrt eps ≤ Real.sqrt n / Real.sqrt d := by
    apply (le_div_iff₀ hsDpos).mpr
    rw [← Real.sqrt_mul he.le]
    exact Real.sqrt_le_sqrt (by nlinarith [(le_div_iff₀ he).mp hdH])
  have hMain : L ≤ Real.sqrt n * (s * ((len : ℝ) * v)) := by
    calc
      _ ≤ eps * A₁ * A₂ * (Real.sqrt n / Real.sqrt d) :=
        mul_le_mul_of_nonneg_left hRatio (by positivity)
      _ = Real.sqrt n * (eps * (Real.sqrt n * v)) := by
        unfold v
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hs.1
        (mul_le_mul_of_nonneg_right hLen hv) (by positivity) hs0.le) (Real.sqrt_nonneg _)
  rw [endpointMass_succ_eq_binomialOverlap W hLam n d]
  exact hMain.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSum hs0.le) (Real.sqrt_nonneg _))

/-- Uniform centered diagonal lower bound on compact sets of tilt parameters. -/
theorem exists_endpointMass_diag_lower (W : Weights) {Theta : Set ℝ} (hTheta : IsCompact Theta)
    (hPos : Theta ⊆ Ioi 0) : ∃ L > 0, ∀ lam ∈ Theta, ∀ {n d : ℕ}, 0 < n →
    (d : ℝ) = (n : ℝ) * stepMean W lam → L ≤ Real.sqrt n * endpointMass W lam n d := by
  obtain ⟨eps, he, hBounds⟩ := exists_compact_active_success_bounds W hTheta hPos
  obtain ⟨N₀, hN₀, L₀, hL₀, hLarge⟩ := exists_large_endpointMass_diag_lower W he
  let D₀ := ⌈(N₀ : ℝ) / eps⌉₊
  let F := fun (i : Fin (N₀ + 1) × Fin (D₀ + 1)) (lam : ℝ) =>
    Real.sqrt ((i.1.val + 1 : ℕ) : ℝ) * endpointMass W lam (i.1.val + 1) i.2.val
  let K := ⋃ i, F i '' Theta
  have hK : IsCompact K := isCompact_iUnion fun i => hTheta.image_of_continuousOn
    (continuousOn_const.mul ((continuousOn_endpointMass W (i.1.val + 1) i.2.val).mono hPos))
  by_cases hNE : Theta.Nonempty
  · have hKNE : K.Nonempty := ⟨_, mem_iUnion.mpr ⟨(0, 0), hNE.some, hNE.some_mem, rfl⟩⟩
    obtain ⟨L₁, hLeast⟩ := hK.exists_isLeast hKNE
    have hL₁ : 0 < L₁ := by
      obtain ⟨i, lam, hlam, rfl⟩ := mem_iUnion.mp hLeast.1
      exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (endpointMass_pos W (hPos hlam) (by omega) _)
    refine ⟨min L₀ L₁, lt_min hL₀ hL₁, ?_⟩
    intro lam hlam n d hn hMean
    obtain ⟨hp, hs⟩ := hBounds lam hlam
    have hs0 : 0 < 1 - Real.exp (-lam) := he.trans_le hs.1
    rw [stepMean_eq_active_div_success W (hPos hlam), ← mul_div_assoc] at hMean
    have hDiag := (eq_div_iff hs0.ne').mp hMean
    by_cases hnBig : N₀ ≤ n
    · cases d with
      | zero =>
        have hProd : 0 < (n : ℝ) * activeStepProbability W lam := by
          exact mul_pos (by exact_mod_cast hn) (he.trans_le hp.1)
        simp only [Nat.cast_zero, zero_mul] at hDiag
        exact False.elim (hProd.ne' hDiag.symm)
      | succ d => exact (min_le_left _ _).trans (hLarge (hPos hlam) hnBig hp hs hDiag)
    · have hN : n ≤ N₀ := le_of_lt (lt_of_not_ge hnBig)
      have hD' : (d : ℝ) ≤ (D₀ : ℝ) := by
        refine le_trans (?_ : (d : ℝ) ≤ (N₀ : ℝ) / eps) (Nat.le_ceil _)
        apply (le_div_iff₀ he).mpr
        calc
          _ ≤ (d : ℝ) * (1 - Real.exp (-lam)) := mul_le_mul_of_nonneg_left hs.1 (by positivity)
          _ = (n : ℝ) * activeStepProbability W lam := hDiag
          _ ≤ (n : ℝ) := mul_le_of_le_one_right (by positivity) (activeStepProbability_lt_one W (hPos hlam)).le
          _ ≤ _ := by exact_mod_cast hN
      have hD : d ≤ D₀ := by exact_mod_cast hD'
      let i : Fin (N₀ + 1) × Fin (D₀ + 1) := ⟨⟨n - 1, by omega⟩, ⟨d, by omega⟩⟩
      have hMem : F i lam ∈ K := mem_iUnion.mpr ⟨i, lam, hlam, rfl⟩
      have hVal : F i lam = Real.sqrt n * endpointMass W lam n d := by
        change _ * endpointMass W lam (n - 1 + 1) d = _
        rw [Nat.sub_add_cancel hn]
      exact (min_le_right _ _).trans ((hLeast.2 hMem).trans_eq hVal)
  · exact ⟨1, one_pos, fun _ h => (hNE ⟨_, h⟩).elim⟩

end

end SixVertexJams.Probe

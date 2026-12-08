import SixVertexJams.ProbeCoarseLimit

/-!
# Deterministic error of the coarse probe interpolation
-/

namespace SixVertexJams.Probe

open Set Brownian
open scoped BigOperators

noncomputable section

/-- Keep a consecutive window of a fixed increment vector. -/
def probeWindow {n a l : ℕ} {A : Type*} (h : a + l ≤ n) (x : Fin n → A) (i : Fin l) : A :=
  x ⟨a + i.val, (Nat.add_lt_add_left i.isLt _).trans_le h⟩

private def extendReal {n : ℕ} (z : Fin n → ℝ) (k : ℕ) : ℝ := if h : k < n then z ⟨k, h⟩ else 0

private theorem realPrefix_eq_sum_range {n : ℕ} (z : Fin n → ℝ) {r : ℕ} (hr : r ≤ n) :
    realPrefix z r = ∑ j ∈ Finset.range r, extendReal z j := by
  unfold realPrefix
  have he (i : Fin n) : (if i.val < r then z i else 0) =
      (fun j : ℕ => if j < r then extendReal z j else 0) i.val := by
    dsimp only [extendReal]
    rw [dif_pos i.isLt]
  simp_rw [he, Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < r then extendReal z j else 0) n]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨h.trans_le hr, h⟩⟩

theorem realPrefix_add_window {n a l : ℕ} (h : a + l ≤ n) (z : Fin n → ℝ) {r : ℕ} (hr : r ≤ l) :
    realPrefix z (a + r) = realPrefix z a + realPrefix (probeWindow h z) r := by
  have ha : a ≤ n := (Nat.le_add_right a l).trans h
  have har : a + r ≤ n := (Nat.add_le_add_left hr _).trans h
  rw [realPrefix_eq_sum_range z har, realPrefix_eq_sum_range z ha,
    realPrefix_eq_sum_range (probeWindow h z) hr, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hil : i < l := (Finset.mem_range.mp hi).trans_le hr
  have hin : a + i < n := (Nat.add_lt_add_left hil a).trans_le h
  simp only [extendReal, dif_pos hil, dif_pos hin, probeWindow]

private theorem realPrefix_end {n : ℕ} (z : Fin n → ℝ) : realPrefix z n = ∑ i, z i := by
  unfold realPrefix
  exact Finset.sum_congr rfl (fun i _ => if_pos i.isLt)

/-- Centered displacement of a complete block, before any normalization. -/
def centeredProbeBlocks (v : ℝ) {M n q : ℕ} (h : M * q ≤ n) (x : Fin n → ℕ) (i : Fin M) : ℝ :=
  ∑ j : Fin q, ((probeBlocks h x i j : ℝ) - v)

theorem realPrefix_centeredProbeBlocks (v : ℝ) {M n q : ℕ} (h : M * q ≤ n) (x : Fin n → ℕ)
    {r : ℕ} (hr : r ≤ M) :
    realPrefix (centeredProbeBlocks v h x) r = realPrefix (fun i => (x i : ℝ) - v) (r * q) := by
  induction r with
  | zero => simp [realPrefix_zero]
  | succ r ih =>
    let i : Fin M := ⟨r, Nat.lt_of_succ_le hr⟩
    have hR : r * q + q ≤ n := by
      rw [← Nat.succ_mul]
      exact (Nat.mul_le_mul_right q hr).trans h
    have he : centeredProbeBlocks v h x i = realPrefix (probeWindow hR (fun j => (x j : ℝ) - v)) q := by
      rw [realPrefix_end]
      rfl
    change realPrefix (centeredProbeBlocks v h x) (i.val + 1) = _
    rw [realPrefix_succ, ih (Nat.le_of_succ_le hr), he,
      ← realPrefix_add_window hR _ (le_refl q), Nat.add_mul, one_mul]

theorem coarseProbePath_eq_centeredProbeBlocks (W : Weights) {lam : ℝ} (hlam : 0 < lam) {M n : ℕ}
    (hM : 0 < M) (hLarge : M ≤ n) (x : Fin n → ℕ) :
    let q := n / M
    let h : M * q ≤ n := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self n M
    coarseProbePath W lam M x = (probeBlockScale W lam n)⁻¹ •
      walkInterpolation (centeredProbeBlocks (stepMean W lam) h x) := by
  let q := n / M
  let h : M * q ≤ n := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self n M
  let ν := rowVariance ((W.c / W.b) ^ 2) lam
  let v := stepMean W lam
  have hn : 0 < n := hM.trans_le hLarge
  have hq : 0 < q := Nat.div_pos hLarge hM
  have hν : 0 < ν := rowVariance_pos (pow_pos (div_pos W.c_pos W.b_pos) _) hlam
  have hSq : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  have hSn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hSν : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  change Real.sqrt ((q : ℝ) / n) • walkInterpolation (probeStandardBlocks W lam h x) =
    (probeBlockScale W lam n)⁻¹ • walkInterpolation (centeredProbeBlocks v h x)
  rw [Real.sqrt_div (Nat.cast_nonneg q)]
  unfold walkInterpolation
  rw [Finset.smul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul, smul_smul]
  apply congrArg (fun c : ℝ => c • walkInterpolationWeight M i)
  change Real.sqrt (q : ℝ) / Real.sqrt (n : ℝ) *
    (((((∑ j : Fin q, probeBlocks h x i j : ℕ) : ℝ) - (q : ℝ) * v) / Real.sqrt (q : ℝ)) / Real.sqrt ν) =
    (Real.sqrt ν * Real.sqrt (n : ℝ))⁻¹ * (∑ j : Fin q, ((probeBlocks h x i j : ℝ) - v))
  rw [Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hSq.ne', hSn.ne', hSν.ne']

def meshLocation (n : ℕ) (hn : 0 < n) (t : UnitTime) : Fin n :=
  ⟨min ⌊(n : ℝ) * (t : ℝ)⌋₊ (n - 1), (min_le_right _ _).trans_lt (Nat.sub_lt hn Nat.one_pos)⟩

theorem meshLocation_spec {n : ℕ} (hn : 0 < n) (t : UnitTime) :
    ((meshLocation n hn t).val : ℝ) ≤ (n : ℝ) * (t : ℝ) ∧
      (n : ℝ) * (t : ℝ) ≤ ((meshLocation n hn t).val : ℝ) + 1 := by
  let u := (n : ℝ) * (t : ℝ)
  have hu0 : 0 ≤ u := mul_nonneg (Nat.cast_nonneg _) t.property.1
  have hu1 : u ≤ (n : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg _) t.property.2
  let r := ⌊u⌋₊
  change ((min r (n - 1) : ℕ) : ℝ) ≤ u ∧ u ≤ ((min r (n - 1) : ℕ) : ℝ) + 1
  constructor
  · exact (by exact_mod_cast (min_le_left r (n - 1)) : ((min r (n - 1) : ℕ) : ℝ) ≤ r).trans (Nat.floor_le hu0)
  · rcases le_total r (n - 1) with hr | hr
    · rw [min_eq_left hr]
      exact (Nat.lt_floor_add_one u).le
    · have hc : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
      rw [min_eq_right hr, hc]
      exact hu1

theorem le_meshLocation {n a : ℕ} (hn : 0 < n) (t : UnitTime) (ha : a < n)
    (h : (a : ℝ) ≤ (n : ℝ) * (t : ℝ)) : a ≤ (meshLocation n hn t).val := by
  apply le_min
  · exact Nat.le_floor h
  · omega

/-- The window around mesh block (i) contains the fine-mesh cells that can
contribute to that coarse interval, including the discrepancy from division. -/
def approximationWindowLength (M n : ℕ) (i : Fin M) : ℕ :=
  min (n / M + M + 1) (n - i.val * (n / M))

theorem approximationWindow_fits (M n : ℕ) (i : Fin M) :
    i.val * (n / M) + approximationWindowLength M n i ≤ n := by
  have h := Nat.mul_le_mul_right (n / M) i.isLt.le
  have hN : M * (n / M) ≤ n := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self n M
  have hW : approximationWindowLength M n i ≤ n - i.val * (n / M) := min_le_right _ _
  omega

theorem completeBlock_le_approximationWindow (M n : ℕ) (i : Fin M) :
    n / M ≤ approximationWindowLength M n i := by
  have hN : M * (n / M) ≤ n := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self n M
  have h := Nat.mul_le_mul_right (n / M) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at h
  apply le_min
  · omega
  · omega

theorem abs_affine_sub_le (a b c U θ : ℝ) (hθ : θ ∈ Icc 0 1)
    (ha : |a - c| ≤ U) (hb : |b - c| ≤ U) : |(1 - θ) * a + θ * b - c| ≤ U := by
  rw [show (1 - θ) * a + θ * b - c = (1 - θ) * (a - c) + θ * (b - c) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hθ.1, abs_of_nonneg (sub_nonneg.mpr hθ.2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ.2))
    (mul_le_mul_of_nonneg_left hb hθ.1)).trans_eq (by ring)

private theorem meshAlignment {M n : ℕ} (hM : 0 < M) (hn : M ≤ n) (t : UnitTime)
    (i : Fin M) (hiL : (i.val : ℝ) ≤ (M : ℝ) * (t : ℝ)) (hiR : (M : ℝ) * (t : ℝ) ≤ (i.val : ℝ) + 1) :
    let j := meshLocation n (hM.trans_le hn) t
    let a := i.val * (n / M)
    a ≤ j.val ∧ j.val + 1 ≤ a + approximationWindowLength M n i := by
  let q := n / M
  let a := i.val * q
  let j := meshLocation n (hM.trans_le hn) t
  let r := n % M
  have hq : 0 < q := Nat.div_pos hn hM
  have hMq : M * q ≤ n := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self n M
  have hA : a < n := by
    have he := (Nat.mul_lt_mul_of_pos_right i.isLt hq).trans_le hMq
    exact he
  have hLeft : (a : ℝ) ≤ (n : ℝ) * (t : ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_right hiL (Nat.cast_nonneg (α := ℝ) q)
    have h₂ := mul_le_mul_of_nonneg_right (show (M : ℝ) * (q : ℝ) ≤ n by exact_mod_cast hMq) t.property.1
    dsimp only [a]
    push_cast
    nlinarith only [h₁, h₂]
  have hRem : r < M := Nat.mod_lt _ hM
  have hRN : r + M * q = n := Nat.mod_add_div n M
  have hRight : (n : ℝ) * (t : ℝ) ≤ (a : ℝ) + (q : ℝ) + (M : ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_right hiR (Nat.cast_nonneg (α := ℝ) q)
    have h₂ : (r : ℝ) * (t : ℝ) ≤ (M : ℝ) :=
      (mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) r) t.property.2).trans (by exact_mod_cast hRem.le)
    have h₃ : (n : ℝ) = (r : ℝ) + (M : ℝ) * (q : ℝ) := by exact_mod_cast hRN.symm
    dsimp only [a]
    push_cast
    rw [h₃]
    nlinarith only [h₁, h₂]
  have hJ : (j.val : ℝ) ≤ (n : ℝ) * (t : ℝ) := (meshLocation_spec _ t).1
  have hJU : j.val ≤ a + q + M := by
    exact_mod_cast (show (j.val : ℝ) ≤ ((a + q + M : ℕ) : ℝ) by push_cast; exact hJ.trans hRight)
  have hJ₁ := Nat.succ_le_of_lt j.isLt
  refine ⟨le_meshLocation (hM.trans_le hn) t hA hLeft, ?_⟩
  change j.val + 1 ≤ a + min (q + M + 1) (n - a)
  omega

/-- If every block window has small fluctuation, the two continuous interpolations are close. -/
theorem scaledProbePath_sub_coarse_le (W : Weights) {lam : ℝ} (hlam : 0 < lam) {M n : ℕ}
    (hM : 0 < M) (hn : M ≤ n) (x : Fin n → ℕ) {U : ℝ} (hU : 0 ≤ U)
    (hWindow : ∀ i : Fin M,
      let L := approximationWindowLength M n i
      ∀ r ≤ L, |chordPrefix (stepMean W lam) (probeWindow (approximationWindow_fits M n i) x) r| ≤ U) :
    ‖scaledProbePath W lam x - coarseProbePath W lam M x‖ ≤ 2 * U / probeBlockScale W lam n := by
  let q := n / M
  let hs : M * q ≤ n := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self n M
  let v := stepMean W lam
  let z (i : Fin n) := (x i : ℝ) - v
  let w := centeredProbeBlocks v hs x
  let ρ := probeBlockScale W lam n
  have hn0 : 0 < n := hM.trans_le hn
  have hρ : 0 < ρ := mul_pos (Real.sqrt_pos.mpr (rowVariance_pos (pow_pos (div_pos W.c_pos W.b_pos) _) hlam))
    (Real.sqrt_pos.mpr (by exact_mod_cast hn0))
  apply (ContinuousMap.norm_le _ (div_nonneg (by positivity) hρ.le)).mpr
  intro t
  obtain ⟨i, hiL, hiR⟩ := exists_walkInterpolation_cell hM t
  let j := meshLocation n hn0 t
  let a := i.val * q
  let L := approximationWindowLength M n i
  let hL := approximationWindow_fits M n i
  let b := realPrefix z a
  have ⟨hAl, hAr⟩ := meshAlignment hM hn t i hiL hiR
  change a ≤ j.val at hAl
  change j.val + 1 ≤ a + L at hAr
  have hWin (k : ℕ) (hk0 : a ≤ k) (hk1 : k ≤ a + L) : |realPrefix z k - b| ≤ U := by
    have hk : k - a ≤ L := by omega
    have he := realPrefix_add_window hL z hk
    have hA : a + (k - a) = k := Nat.add_sub_of_le hk0
    rw [hA] at he
    rw [he, add_sub_cancel_left]
    change |realPrefix (fun i => ((probeWindow hL x i : ℕ) : ℝ) - v) (k - a)| ≤ U
    rw [realPrefix_centered_eq_chordPrefix v _ hk]
    exact hWindow i _ hk
  have hFine : |walkInterpolation z t - b| ≤ U := by
    obtain ⟨hjL, hjR⟩ := meshLocation_spec hn0 t
    have h0 : |realPrefix z j.val - b| ≤ U := hWin j.val hAl (by omega)
    have h1 : |realPrefix z (j.val + 1) - b| ≤ U := hWin (j.val + 1) (by omega) hAr
    rw [walkInterpolation_apply_cell_convex z t j hjL hjR]
    exact abs_affine_sub_le _ _ _ _ _ ⟨sub_nonneg.mpr hjL, by linarith only [hjR]⟩ h0 h1
  have hCoarse : |walkInterpolation w t - b| ≤ U := by
    have hi0 : realPrefix w i.val = b := realPrefix_centeredProbeBlocks v hs x i.isLt.le
    have hi1 : realPrefix w (i.val + 1) = realPrefix z (a + q) := by
      rw [realPrefix_centeredProbeBlocks v hs x (Nat.succ_le_of_lt i.isLt), Nat.succ_mul]
    have hQ : q ≤ L := completeBlock_le_approximationWindow M n i
    rw [walkInterpolation_apply_cell_convex w t i hiL hiR]
    apply abs_affine_sub_le _ _ _ _ _ ⟨sub_nonneg.mpr hiL, by linarith only [hiR]⟩
    · rw [hi0, sub_self, abs_zero]
      exact hU
    · rw [hi1]
      exact hWin _ (Nat.le_add_right _ _) (Nat.add_le_add_left hQ _)
  have hCoarse' : |b - walkInterpolation w t| ≤ U := by rwa [abs_sub_comm]
  have hBound := (abs_sub_le (walkInterpolation z t) b (walkInterpolation w t)).trans (add_le_add hFine hCoarse')
  rw [scaledProbePath, coarseProbePath_eq_centeredProbeBlocks W hlam hM hn, ContinuousMap.sub_apply]
  change |ρ⁻¹ * walkInterpolation z t - ρ⁻¹ * walkInterpolation w t| ≤ 2 * U / ρ
  rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hρ.le), div_eq_mul_inv, mul_comm (2 * U)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hρ.le)
  simpa only [two_mul] using hBound

end

end SixVertexJams.Probe

import AggarwalHuang.CriticalGapGeometry

/-!
# Enlarging the right endpoint gaps at the critical window

The endpoint padding in (19.10) gives each adjacent pair an extra
gap of one particle count. The change in its chord at the observation
time is small because the right endpoint is at the twentieth power
of that count.
-/

namespace AggarwalHuang

open Filter Set
open SixVertexJams.LineEnsemble
open scoped Topology

noncomputable section

def criticalPaddedRight {m : ℕ} (v : Fin (m+1) → ℝ) (i : Fin (m+1)) : ℝ :=
  v i + ((m:ℝ)-(i.val:ℝ))*criticalCount m

theorem criticalPaddedRight_gap {m : ℕ} {v : Fin (m+1) → ℝ} (hv : Antitone v)
    {i j : Fin (m+1)} (hij : i < j) :
    criticalCount m ≤ criticalPaddedRight v i-criticalPaddedRight v j := by
  have hij' : ((i.val:ℝ)+1) ≤ (j.val:ℝ) := by
    exact_mod_cast (show i.val+1 ≤ j.val from hij)
  have hV := hv hij.le
  have hN := criticalCount_pos m
  have hMul := mul_le_mul_of_nonneg_right hij' hN.le
  unfold criticalPaddedRight
  nlinarith only [hV,hMul]

theorem criticalPaddedRight_strictAnti {m : ℕ} {v : Fin (m+1) → ℝ} (hv : Antitone v) :
    StrictAnti (criticalPaddedRight v) := by
  intro i j hij
  exact sub_pos.mp ((criticalCount_pos m).trans_le (criticalPaddedRight_gap hv hij))

theorem abs_criticalPaddedRight_sub {m : ℕ} (v : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    |criticalPaddedRight v i-v i| ≤ criticalCount m^2 := by
  have hi : (i.val:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hNonneg : 0 ≤ ((m:ℝ)-(i.val:ℝ))*criticalCount m :=
    mul_nonneg (sub_nonneg.mpr hi) (criticalCount_pos m).le
  unfold criticalPaddedRight
  rw [add_sub_cancel_left,abs_of_nonneg hNonneg,pow_two]
  apply mul_le_mul_of_nonneg_right _ (criticalCount_pos m).le
  unfold criticalCount
  linarith [Nat.cast_nonneg (α := ℝ) i.val]

theorem criticalRight_gap_le_count {m : ℕ} {δ : ℝ} {L : Ensemble}
    (hData : HasCriticalBridgeGeometry m δ L) {i j : Fin (m+1)} (_hij : i < j) :
    L i.val (criticalRight m)-L j.val (criticalRight m) ≤ criticalCount m := by
  let v (i : Fin (m+1)) := L i.val (criticalRight m)
  have hv : StrictAnti v :=
    Fin.strictAnti_iff_succ_lt.mpr fun i => (hData.2.1 i.val i.isLt.le).2
  have hLow : L (m+1) (criticalRight m) < v (Fin.last m) :=
    (hData.2.1 m le_rfl).2
  have hHi := hv.antitone (Fin.zero_le i)
  have hLo := hv.antitone (Fin.le_last j)
  have hWidth := hData.2.2.1
  change v i-v j ≤ criticalCount m
  change v 0 ≤ L (m+1) (criticalRight m)+criticalCount m at hWidth
  linarith only [hWidth,hHi,hLo,hLow]

theorem criticalRight_gap_le_padded {m : ℕ} {δ : ℝ} {L : Ensemble}
    (hData : HasCriticalBridgeGeometry m δ L) {v : Fin (m+1) → ℝ} (hv : Antitone v)
    {i j : Fin (m+1)} (hij : i < j) :
    L i.val (criticalRight m)-L j.val (criticalRight m) ≤
      criticalPaddedRight v i-criticalPaddedRight v j :=
  (criticalRight_gap_le_count hData hij).trans (criticalPaddedRight_gap hv hij)

/-- At time t after the Dyson cut, the endpoint padding contributes
at most one inverse particle-count squared to a chord. -/
theorem eventually_criticalPaddedRight_chord_error (t : ℝ) {ε : ℝ}
    (hε : ε ∈ Ioo (0:ℝ) (1/2)) :
    ∀ᶠ m in atTop, ∀ (v : Fin (m+1) → ℝ) i,
      let s := t-ε*criticalTimeScale m
      (t-s)/(criticalRight m-s) * |criticalPaddedRight v i-v i| ≤ (criticalCount m)^(-(2:ℤ)) := by
  have hCount : Tendsto criticalCount atTop atTop := by
    simpa [criticalCount, Function.comp_def] using!
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hRight : Tendsto criticalRight atTop atTop :=
    (tendsto_pow_atTop (by decide : (20:ℕ) ≠ 0)).comp hCount
  filter_upwards [hRight.eventually_gt_atTop (2*|t|)] with m hR v i
  intro s
  let N := criticalCount m
  have hN : 0 < N := criticalCount_pos m
  have hN₁ : 1 ≤ N := by unfold N criticalCount; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hT : criticalTimeScale m ≤ N := by
    rw [criticalTimeScale, ← Real.rpow_one N]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num)
  have hSl : 0 < ε*criticalTimeScale m := mul_pos hε.1 (criticalTimeScale_pos m)
  have hSl' : ε*criticalTimeScale m ≤ N/2 :=
    (mul_le_mul_of_nonneg_right hε.2.le (criticalTimeScale_pos m).le).trans
      (by linarith only [hT])
  have hs : t-s = ε*criticalTimeScale m := by dsimp only [s]; ring
  have hDen : N^(20:ℕ)/2 ≤ criticalRight m-s := by
    change N^(20:ℕ)/2 ≤ N^(20:ℕ)-s
    change 2*|t| < N^(20:ℕ) at hR
    dsimp only [s]
    linarith [le_abs_self t]
  have hDen0 : 0 < criticalRight m-s :=
    (div_pos (pow_pos hN _) (by norm_num)).trans_le hDen
  have hPow : N^5 ≤ N^20 := pow_le_pow_right₀ hN₁ (by decide)
  calc
    _ ≤ (t-s)/(criticalRight m-s)*N^2 := by
      apply mul_le_mul_of_nonneg_left (abs_criticalPaddedRight_sub v i)
      rw [hs]
      exact (div_pos hSl hDen0).le
    _ = ((t-s)*N^2)/(criticalRight m-s) := by ring
    _ ≤ (N^2)⁻¹ := by
      apply (div_le_iff₀ hDen0).mpr
      rw [inv_mul_eq_div,le_div_iff₀ (pow_pos hN _),hs]
      have h := mul_le_mul_of_nonneg_right hSl' (sq_nonneg N)
      have h' := mul_le_mul_of_nonneg_right h (sq_nonneg N)
      nlinarith only [h',hPow,hDen]
    _ = N^(-(2:ℤ)) := by rw [zpow_neg]; rfl

end

end AggarwalHuang

import SixVertexJams.ArcticEndpointCapacity
import SixVertexJams.ArcticUniformBlocks
import SixVertexJams.ArcticHeightInduction

namespace SixVertexJams.WindowLowerTail

open Set Filter Spectral Probe RowBridge LineEnsemble
open scoped Topology

noncomputable section

theorem exists_arcticEnsemble_top_point_error (P : Parameters) {u₀ u₁ ε : ℝ}
    (hu₀ : 0 < u₀) (hU : u₀ ≤ u₁) (hε : 0 < ε) : ∃ K > 0,
      ∀ T : ℝ, 0 ≤ T → ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc u₀ u₁, ∀ t : ℝ, |t| ≤ T →
        probabilityOnConfigurations P.weights (fun σ : Configuration (n + 1) =>
          K < |arcticEnsemble P σ u 0 t + t ^ 2|) < ε := by
  obtain ⟨C, hC, c, hc, hP⟩ := exists_arctic_topScaledLine_pointTail P hu₀ hU
  have hExp : Tendsto (fun X : ℝ => C * Real.exp (-c * X)) atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc
    simpa only [Real.rpow_zero, one_mul, mul_zero] using tendsto_const_nhds.mul h
  obtain ⟨M, hM, hEM⟩ := ((eventually_ge_atTop (1 : ℝ)).and (hExp.eventually_lt_const hε)).exists
  have hM₀ := zero_le_one.trans hM
  have hSqrt : 1 ≤ Real.sqrt M := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hM
  have hExpBound : C * Real.exp (-c * (M * Real.sqrt M)) ≤ C * Real.exp (-c * M) := by
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
    exact mul_le_mul_of_nonpos_left (le_mul_of_one_le_right hM₀ hSqrt) (neg_nonpos.mpr hc.le)
  refine ⟨M + 2, by linarith only [hM], ?_⟩
  intro T hT
  obtain ⟨Q, -, hQ⟩ := hP T hT
  have hN : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  have hRoot := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hN
  filter_upwards [hRoot.eventually_ge_atTop Q, eventually_arcticRowTime_in_rank_range P hu₀ hU hT 0]
    with n hR hRows
  intro u hu t ht
  obtain ⟨hLo, -, hHi⟩ := hRows u hu t ht
  have hEq : (fun σ : Configuration (n + 1) => M + 2 < |arcticEnsemble P σ u 0 t + t ^ 2|) =
      (fun σ : Configuration (n + 1) => M + 2 < |topScaledLine P σ u t + t ^ 2|) := by
    funext σ
    rw [arcticEnsemble_top P σ hLo hHi]
  rw [hEq]
  exact ((hQ n u t M hu ht hM₀ hR).trans hExpBound).trans_lt hEM

theorem arcticBlockGridTime_convex (P : Parameters) {n m d : ℕ}
    (B : Resampling.Block (n + 1) m d) {u : ℝ} (hu : 0 < u) (hd : 0 < d) (t : Fin (d + 1)) :
    let θ := (t.val : ℝ) / d
    arcticGridTime P n u (B.absRow t) =
      (1 - θ) * arcticGridTime P n u B.firstRow + θ * arcticGridTime P n u B.endRow := by
  rw [arcticBlockGridTime_linear P B hu hd t, physicalTime_apply]
  change arcticGridTime P n u B.firstRow +
    (arcticGridTime P n u B.endRow - arcticGridTime P n u B.firstRow) * ((t.val : ℝ) / d) = _
  ring

theorem arcticBridge_displacements (m d : ℕ) (hd : 0 < d) {k β G : ℝ}
    (hk : 1 ≤ k) (hβ : 0 < β) (hG : 1 ≤ G) :
    let q := ⌈2 * k * Real.sqrt d + β⌉₊ + 1
    let y := G * Real.sqrt d
    let L := 2 * k + β + 2
    2 * k * Real.sqrt d + β < (q : ℝ) ∧ (q : ℝ) ≤ L * Real.sqrt d ∧ 0 ≤ y ∧
      G ≤ min (y ^ 2 / d) y ∧
      (((m * q : ℕ) : ℝ) + y) ≤ ((m : ℝ) * L + G) * Real.sqrt d := by
  dsimp only
  let Y := Real.sqrt d
  let A := 2 * k * Y + β
  let q := ⌈A⌉₊ + 1
  let y := G * Y
  let L := 2 * k + β + 2
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hY : 1 ≤ Y := by
    simpa only [Y, Real.sqrt_one] using Real.sqrt_le_sqrt (by exact_mod_cast hd : (1 : ℝ) ≤ d)
  have hA : 0 ≤ A := by
    dsimp [A]
    exact add_nonneg (mul_nonneg (mul_nonneg two_pos.le (zero_le_one.trans hk)) (zero_le_one.trans hY)) hβ.le
  have hq₀ : A < (q : ℝ) := by
    rw [show (q : ℝ) = (⌈A⌉₊ : ℝ) + 1 by simp [q]]
    exact (Nat.le_ceil A).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hq₁ : (q : ℝ) ≤ L * Y := by
    have h := Nat.ceil_lt_add_one hA
    have hMul : β + 2 ≤ (β + 2) * Y := le_mul_of_one_le_right (by positivity) hY
    rw [show (q : ℝ) = (⌈A⌉₊ : ℝ) + 1 by simp [q]]
    dsimp only [L, A] at *
    linarith only [h, hMul]
  have hG₀ := zero_le_one.trans hG
  have hy : G ≤ y := le_mul_of_one_le_right hG₀ hY
  have hSq : y ^ 2 / (d : ℝ) = G ^ 2 := by
    simp only [y, Y, mul_pow, Real.sq_sqrt hd'.le, mul_div_cancel_right₀ _ hd'.ne']
  refine ⟨hq₀, hq₁, hG₀.trans hy, le_min (by rw [hSq]; nlinarith only [mul_le_mul_of_nonneg_left hG hG₀]) hy, ?_⟩
  simp only [Nat.cast_mul]
  change (m : ℝ) * q + y ≤ _
  have h := mul_le_mul_of_nonneg_left hq₁ (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  dsimp only [y]
  linarith only [h]

end

end SixVertexJams.WindowLowerTail

import SixVertexJams.ArcticModulusGapTransfer

namespace SixVertexJams.WindowLowerTail

open Set Filter Spectral Probe Brownian LineEnsemble RowBridge MeasureTheory
open scoped Topology

noncomputable section

/-- In the arctic frame, a fixed bounded clock and height region has a
vertical-scale margin to both column boundaries. -/
theorem eventually_arcticFrame_room (P : Parameters) {u₀ u₁ T C : ℝ}
    (hu₀ : 0 < u₀) (hU : u₀ ≤ u₁) (hT : 0 ≤ T) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc u₀ u₁, ∀ t : ℝ, |t| ≤ T →
      let A := (n + 1 : ℝ) * curveAbscissaAtTilt P u +
        stepMean P.weights u * (probeTimeScale P n u * t) - 1
      C * probeVerticalScale P n u ≤ A ∧ A + C * probeVerticalScale P n u < (n + 1 : ℝ) := by
  obtain ⟨δ, hδ, hA⟩ := exists_arcticAbscissa_compact_margin P hu₀ hU
  obtain ⟨α, hα, β, hβ, hSpeed⟩ := exists_stepMean_compact_margin P hu₀ hU
  let L := β * T + C + 1
  have hL : 0 < L := by dsimp [L]; positivity
  let e := δ / L
  have he : 0 < e := div_pos hδ hL
  have heL : e * L = δ := div_mul_cancel₀ _ hL.ne'
  have hN : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  filter_upwards [eventually_arctic_small_scales P hu₀ hU he,
    (tendsto_inv_atTop_zero.comp hN).eventually_lt_const he] with n hn hInv
  intro u hu t ht
  let N := (n + 1 : ℝ)
  let H := probeTimeScale P n u
  let Q := probeVerticalScale P n u
  let v := stepMean P.weights u
  have hu' := hu₀.trans_le hu.1
  have hN₀ : 0 < N := by dsimp [N]; positivity
  have hH := probeTimeScale_pos P n hu'
  have hQ := probeVerticalScale_pos P n hu'
  have hHN : H ≤ e * N := (div_le_iff₀ hN₀).1 (hn u hu).1.le
  have hQN : Q ≤ e * N := (div_le_iff₀ hN₀).1 (hn u hu).2.1.le
  have hOne : 1 ≤ e * N := (div_le_iff₀ hN₀).mp (by simpa only [one_div] using hInv.le)
  obtain ⟨hs₀, hs₁⟩ := hSpeed u hu
  have hv₀ : 0 ≤ v := by change 2 * α ≤ v at hs₀; linarith only [hs₀, hα]
  have hvB : v ≤ β := by change v + α ≤ β at hs₁; linarith only [hs₁, hα]
  have hTz : |v * (H * t)| ≤ (β * T) * (e * N) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hv₀, abs_of_pos hH]
    calc
      _ ≤ β * (H * T) := mul_le_mul hvB (mul_le_mul_of_nonneg_left ht hH.le)
        (mul_nonneg hH.le (abs_nonneg _)) hβ.le
      _ ≤ (β * T) * (e * N) := by
        convert mul_le_mul_of_nonneg_left hHN (mul_nonneg hβ.le hT) using 1
        ring
  have hCQ := mul_le_mul_of_nonneg_left hQN hC
  have hLo := mul_le_mul_of_nonneg_left (hA u hu).1 hN₀.le
  have hHi := mul_le_mul_of_nonneg_left (hA u hu).2 hN₀.le
  have hId : L * (e * N) = δ * N := by rw [← mul_assoc, mul_comm L e, heL]
  have hδN := mul_pos hδ hN₀
  dsimp only [L] at hId
  change C * Q ≤ N * curveAbscissaAtTilt P u + v * (H * t) - 1 ∧
    N * curveAbscissaAtTilt P u + v * (H * t) - 1 + C * Q < N
  exact ⟨by linarith only [hId, hLo, hOne, hTz, hCQ, neg_le_abs (v * (H * t)), hδN],
    by linarith only [hId, hHi, hOne, hTz, hCQ, le_abs_self (v * (H * t)), hδN]⟩

/-- Uniform bounded rescaled endpoints have room for every prescribed
perturbation at the vertical scale. -/
theorem eventually_arcticFreeBridge_capacity (P : Parameters)
    {N d : ℕ → ℕ} {u l r A : ℕ → ℝ} {v a b : ℝ}
    (hN : Tendsto N atTop atTop) (hv : 0 < v) (hu : Tendsto u atTop (𝓝 v))
    (hl : Tendsto l atTop (𝓝 a)) (hr : Tendsto r atTop (𝓝 b))
    (hDur : ∀ i, r i - l i = (d i : ℝ) / probeTimeScale P (N i) (u i))
    (hA : ∀ i, A i = (N i + 1 : ℝ) * curveAbscissaAtTilt P (u i) +
      stepMean P.weights (u i) * (probeTimeScale P (N i) (u i) * l i) - 1)
    {m : ℕ} (D : ∀ i, Data m (d i) (N i + 1)) {M : ℝ} (hM : 0 ≤ M)
    (hBox : ∀ i j, |(((D i).start j).val - A i) / probeVerticalScale P (N i) (u i)| ≤ M ∧
      |(((D i).finish j).val - A i - stepMean P.weights (u i) * (d i : ℝ)) /
        probeVerticalScale P (N i) (u i)| ≤ M) :
    ∀ (C : ℝ), 0 < C → ∀ᶠ i in atTop, ∀ j : Fin (m + 1),
      C * probeVerticalScale P (N i) (u i) ≤ ((D i).start j).val ∧
      ((D i).finish j).val + C * probeVerticalScale P (N i) (u i) < (N i + 1 : ℝ) := by
  intro C hC
  let T := max |a| |b| + 1
  have hT₀ : 0 ≤ T := by dsimp [T]; positivity
  have hTa : |a| < T := (le_max_left _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hTb : |b| < T := (le_max_right _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have huS : ∀ᶠ i in atTop, u i ∈ Icc (v / 2) (2 * v) := hu (Icc_mem_nhds (by linarith) (by linarith))
  have hBound := hN.eventually (eventually_arcticFrame_room P (half_pos hv)
    (show v / 2 ≤ 2 * v by linarith) hT₀ (add_nonneg hC.le hM))
  filter_upwards [hBound, huS, hl.abs.eventually_lt_const hTa, hr.abs.eventually_lt_const hTb]
    with i hi hui hil hir
  intro j
  let Q := probeVerticalScale P (N i) (u i)
  let H := probeTimeScale P (N i) (u i)
  let w := stepMean P.weights (u i)
  let X := (N i + 1 : ℝ) * curveAbscissaAtTilt P (u i)
  have hu' := (half_pos hv).trans_le hui.1
  have hQ := probeVerticalScale_pos P (N i) hu'
  have hH := probeTimeScale_pos P (N i) hu'
  have hD : (r i - l i) * H = d i := by rw [hDur i]; exact div_mul_cancel₀ _ hH.ne'
  have hTw : w * (H * r i) = w * (H * l i) + w * (d i : ℝ) := by
    linear_combination w * hD
  have hL : (C + M) * Q ≤ A i := by rw [hA i]; exact (hi (u i) hui (l i) hil.le).1
  have hR : A i + w * (d i : ℝ) + (C + M) * Q < (N i + 1 : ℝ) := by
    have hh := (hi (u i) hui (r i) hir.le).2
    change X + w * (H * r i) - 1 + (C + M) * Q < (N i + 1 : ℝ) at hh
    rw [hTw] at hh
    rw [hA i]
    linarith only [hh]
  have hs := (le_div_iff₀ hQ).1 (abs_le.mp (hBox i j).1).1
  have hf := (div_le_iff₀ hQ).1 (abs_le.mp (hBox i j).2).2
  exact ⟨by linarith only [hs, hL], by linarith only [hf, hR]⟩

theorem tendsto_arcticFreeBridge_latticeLength (P : Parameters)
    {N d : ℕ → ℕ} {u : ℕ → ℝ} {v c : ℝ}
    (hN : Tendsto N atTop atTop) (hv : 0 < v) (hU : Tendsto u atTop (𝓝 v))
    (hu : ∀ i, 0 < u i) (hc : 0 < c)
    (hDur : Tendsto (fun i => (d i : ℝ) / probeTimeScale P (N i) (u i)) atTop (𝓝 c)) :
    Tendsto d atTop atTop := by
  let H (i : ℕ) := probeTimeScale P (N i) (u i)
  have hHtop := (tendsto_probe_scales P N hN u hv hU).2.1
  have hDtopR : Tendsto (fun i => (d i : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (hHtop.const_mul_atTop (half_pos hc))
    filter_upwards [hDur.eventually_const_lt (half_lt_self hc)] with i hi
    exact (le_div_iff₀ (probeTimeScale_pos P (N i) (hu i))).mp hi.le
  exact tendsto_atTop.mpr fun M =>
    (hDtopR.eventually_ge_atTop (M : ℝ)).mono fun _ hi => by exact_mod_cast hi

def scaleBridgeBlock {m : ℕ} (c : ℝ) (L : Block m) : Block m := fun j => c • L j

theorem continuous_scaleBridgeBlock {m : ℕ} (c : ℝ) : Continuous (@scaleBridgeBlock m c) :=
  continuous_pi fun j => continuous_const.smul (continuous_apply j)

def scaleBridgeBlockHomeomorph {m : ℕ} (c : ℝ) (hc : c ≠ 0) : Block m ≃ₜ Block m where
  toFun := scaleBridgeBlock c
  invFun := scaleBridgeBlock c⁻¹
  left_inv L := by
    funext j
    simp [scaleBridgeBlock, smul_smul, hc]
  right_inv L := by
    funext j
    simp [scaleBridgeBlock, smul_smul, hc]
  continuous_toFun := continuous_scaleBridgeBlock c
  continuous_invFun := continuous_scaleBridgeBlock c⁻¹

theorem bridgeData_ordered_endpoints_of_partition_pos {m d B : ℕ} {W : Weights} {D : Data m d B}
    (hD : 0 < RowBridge.partition W 0 D) :
    Antitone D.start ∧ Antitone D.finish ∧ ∀ j, D.start j ≤ D.finish j := by
  obtain ⟨x, hx⟩ := partition_pos_iff_feasible.mp hD
  have hT (t : Fin (d + 1)) : Antitone (fun j => x (j, t)) :=
    Fin.antitone_iff_succ_le.mpr fun j => (show x (j.succ, t) < x (j.castSucc, t) from hx (.order j t)).le
  have hS : D.start = fun j => x (j, 0) := funext fun j =>
    (show x (j, 0) = D.start j from hx (.start j)).symm
  have hF : D.finish = fun j => x (j, Fin.last d) := funext fun j =>
    (show x (j, Fin.last d) = D.finish j from hx (.finish j)).symm
  refine ⟨hS ▸ hT 0, hF ▸ hT (Fin.last d), fun j => ?_⟩
  have hMono : Monotone (fun t : Fin (d + 1) => x (j, t)) :=
    Fin.monotone_iff_le_succ.mpr fun i => hx (.step j i)
  rw [hS, hF]
  exact hMono (Fin.zero_le (Fin.last d))

theorem scaleBridgeBlock_rescaledArray {m n B : ℕ} (o : ℤ) (a v R c : ℝ)
    (hc : c ≠ 0) (hR : R ≠ 0) (x : Array m n B) :
    scaleBridgeBlock c (rescaledArray o a v (c * R) x) = rescaledArray o a v R x := by
  funext j
  ext t
  simp only [scaleBridgeBlock, ContinuousMap.smul_apply, smul_eq_mul, rescaledArray,
    rescaledColumnPath, ContinuousMap.add_apply, ContinuousMap.const_apply]
  field_simp

theorem rescaledBridgeLaw_eq_scaled {m n B : ℕ} (W : Weights) (o : ℤ)
    (D : Data m n B) (hD : 0 < RowBridge.partition W o D) (a v R c : ℝ)
    (hc : c ≠ 0) (hR : R ≠ 0) :
    (rescaledBridgeLaw W o D hD a v (c * R)).map
      (continuous_scaleBridgeBlock c).measurable.aemeasurable =
        rescaledBridgeLaw W o D hD a v R := by
  apply Subtype.ext
  change ((RowBridge.probabilityMeasure W o D hD).map (rescaledArray o a v (c * R))).map
    (scaleBridgeBlock c) = (RowBridge.probabilityMeasure W o D hD).map (rescaledArray o a v R)
  rw [Measure.map_map (continuous_scaleBridgeBlock c).measurable (measurable_of_countable _)]
  congr 1
  funext x
  exact scaleBridgeBlock_rescaledArray o a v R c hc hR x

end

end SixVertexJams.WindowLowerTail

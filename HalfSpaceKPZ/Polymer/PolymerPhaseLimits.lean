module

public import HalfSpaceKPZ.Polymer.PolymerPhaseProbability
public import HalfSpaceKPZ.Polymer.TouchingPhaseScale

/-! # Combining the touching and avoiding heights in the three regimes -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem tendstoInMeasure_div_of_tendstoInDistribution {A : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    {s : ℕ → ℝ} (hA : TendstoInDistribution A atTop Z (fun _ ↦ μ) ν) (hs : Tendsto s atTop atTop) :
    TendstoInMeasure μ (fun N ω ↦ A N ω/s N) atTop 0 := by
  change TendstoInMeasure μ (fun N ω ↦ A N ω/s N) atTop (fun _ ↦ (0:ℝ))
  apply tendstoInMeasure_of_tendstoInDistribution_real_const (ν := ν)
  simpa only [div_eq_mul_inv,one_mul,mul_zero,add_zero] using
    tendstoInDistribution_affine_deterministic hA (hs.const_div_atTop 1)
      (tendsto_const_nhds (x := (0:ℝ)))

private theorem tendstoInMeasure_touching_div_sq {B : ℕ → Ω → ℝ} (β : ℕ → ℝ)
    (hβ₀ : ∀ N, 0 < β N) (hβ : Tendsto β atTop atTop) {m v : ℝ} (hv : 0 < v)
    (hB : TendstoInDistribution (fun N ω ↦ (B N ω-m*(β N)^2)/sqrt (v*β N))
      atTop id (fun _ ↦ μ) (gaussianReal 0 1)) :
    TendstoInMeasure μ (fun N ω ↦ B N ω/(β N)^2) atTop (fun _ ↦ m) := by
  have hs : Tendsto (fun N ↦ sqrt (v*β N)/(β N)^2) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop (by norm_num : 0 < (3/2:ℝ))).comp hβ
    have h := ht.const_mul (sqrt v)
    rw [mul_zero] at h
    refine h.congr' (Eventually.of_forall fun N ↦ ?_)
    change sqrt v*(β N)^(-(3/2):ℝ) = sqrt (v*β N)/(β N)^2
    rw [sqrt_mul hv.le,sqrt_eq_rpow (β N),mul_div_assoc,← rpow_natCast,← rpow_sub (hβ₀ N)]
    norm_num
  apply tendstoInMeasure_of_tendstoInDistribution_real_const (ν := gaussianReal 0 1)
  have h := tendstoInDistribution_affine_deterministic hB hs (tendsto_const_nhds (x := m))
  refine h.congr (fun N ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun _ ↦ by simp)
  rw [← mul_div_assoc,div_mul_cancel₀ _ (sqrt_pos.mpr (mul_pos hv (hβ₀ N))).ne',sub_div,
    mul_div_cancel_right₀ _ (sq_pos_of_pos (hβ₀ N)).ne',sub_add_cancel]

/-- Subcritical conclusion conditional on the avoiding law, the touching
Gaussian laws at admissible stronger parameters, and the common-noise
order and log-sum comparison. -/
theorem tendstoInDistribution_polymer_subcritical
    {X A : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {B : ℝ → ℕ → Ω → ℝ} {δ β : ℕ → ℝ}
    {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (hsub : t < 4/c)
    (hβ₀ : ∀ N, 0 < β N) (hβ : Tendsto β atTop atTop) (hδ : Tendsto δ atTop (𝓝 0))
    (mX : ∀ N, AEMeasurable (X N) μ)
    (hA : TendstoInDistribution A atTop Z (fun _ ↦ μ) ν)
    (hB : ∀ q > 0, 3 ≤ q*t → TendstoInDistribution
      (fun N ω ↦ (B q N ω-q/2*(q*t-4)*(β N)^2)/sqrt ((q*t-2)*β N))
      atTop id (fun _ ↦ μ) (gaussianReal 0 1))
    (hOrder : ∀ q, c ≤ q → ∀ᶠ N in atTop, ∀ᵐ ω ∂μ, B c N ω ≤ B q N ω)
    (hMix : ∀ᶠ N in atTop, ∀ᵐ ω ∂μ, 0 ≤ X N ω-max (A N ω) (B c N ω) ∧
      X N ω-max (A N ω) (B c N ω) ≤ δ N) :
    TendstoInDistribution X atTop Z (fun _ ↦ μ) ν := by
  have hc₄ : c < 4/t := (lt_div_iff₀ ht).mpr (by linarith [(lt_div_iff₀ hc).mp hsub])
  obtain ⟨q,hlo,hhi⟩ := exists_between (max_lt hc₄ (div_lt_div_of_pos_right (by norm_num : (3:ℝ) < 4) ht))
  have hq := hc.trans ((le_max_left _ _).trans_lt hlo)
  have hqt₃ := (div_lt_iff₀ ht).mp ((le_max_right _ _).trans_lt hlo)
  have hqt₄ := (lt_div_iff₀ ht).mp hhi
  have hBP := tendstoInMeasure_touching_div_sq β hβ₀ hβ (show 0 < q*t-2 by linarith) (hB q hq hqt₃.le)
  have hAP : TendstoInMeasure μ (fun N ω ↦ A N ω/(β N)^2) atTop 0 :=
    tendstoInMeasure_div_of_tendstoInDistribution hA ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hβ)
  let bad (N : ℕ) := {ω | A N ω < B q N ω}
  have hbad : Tendsto (fun N ↦ μ (bad N)) atTop (𝓝 0) :=
    tendsto_measure_lt_of_tendstoInMeasure_scaled (mul_neg_of_pos_of_neg (half_pos hq) (sub_neg.mpr hqt₄))
      (Eventually.of_forall fun N ↦ sq_pos_of_pos (hβ₀ N)) hBP hAP
  refine tendstoInDistribution_of_ae_close_off_event hA mX hδ hbad ?_
  filter_upwards [hMix,hOrder q ((le_max_left _ _).trans hlo.le)] with N hmix ho
  filter_upwards [hmix,ho] with ω hm hr
  intro hw
  have hBA : B c N ω ≤ A N ω := hr.trans (le_of_not_gt hw)
  rw [max_eq_left hBA] at hm
  rw [Real.norm_of_nonneg hm.1]
  exact hm.2

/-- Supercritical conclusion conditional on the avoiding and touching
limits and the log-sum comparison, including divergence to positive infinity. -/
theorem polymer_supercritical_limit
    {X A B : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {δ β : ℕ → ℝ}
    {c t : ℝ} (hc : 0 < c) (ht : 4/c < t)
    (hβ₀ : ∀ N, 0 < β N) (hβ : Tendsto β atTop atTop) (hδ : Tendsto δ atTop (𝓝 0))
    (mX : ∀ N, AEMeasurable (X N) μ)
    (hA : TendstoInDistribution A atTop Z (fun _ ↦ μ) ν)
    (hB : TendstoInDistribution (fun N ω ↦ (B N ω-c/2*(c*t-4)*(β N)^2)/sqrt ((c*t-2)*β N))
      atTop id (fun _ ↦ μ) (gaussianReal 0 1))
    (hMix : ∀ᶠ N in atTop, ∀ᵐ ω ∂μ, 0 ≤ X N ω-max (A N ω) (B N ω) ∧
      X N ω-max (A N ω) (B N ω) ≤ δ N) :
    TendstoInDistribution (fun N ω ↦ (X N ω-c/2*(c*t-4)*(β N)^2)/sqrt ((c*t-2)*β N))
      atTop id (fun _ ↦ μ) (gaussianReal 0 1) ∧
    (∀ M : ℝ, Tendsto (fun N ↦ μ {ω | X N ω ≤ M}) atTop (𝓝 0)) := by
  let m := c/2*(c*t-4)
  let v := c*t-2
  let s (N : ℕ) := (β N)^2
  let σ (N : ℕ) := sqrt (v*β N)
  have ht₄ : 4 < c*t := by linarith [(div_lt_iff₀ hc).mp ht]
  have hm : 0 < m := mul_pos (half_pos hc) (sub_pos.mpr ht₄)
  have hv : 0 < v := by unfold v; linarith
  have hσ₀ N : 0 < σ N := sqrt_pos.mpr (mul_pos hv (hβ₀ N))
  have hs : Tendsto s atTop atTop := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hβ
  have hσ : Tendsto σ atTop atTop := tendsto_sqrt_atTop.comp (hβ.const_mul_atTop hv)
  have hBP := tendstoInMeasure_touching_div_sq β hβ₀ hβ hv hB
  have hAP := tendstoInMeasure_div_of_tendstoInDistribution hA hs
  let bad (N : ℕ) := {ω | B N ω < A N ω}
  have hbad : Tendsto (fun N ↦ μ (bad N)) atTop (𝓝 0) :=
    tendsto_measure_lt_of_tendstoInMeasure_scaled hm (Eventually.of_forall fun N ↦ sq_pos_of_pos (hβ₀ N)) hAP hBP
  refine ⟨?_,?_⟩
  · have hδ' : Tendsto (fun N ↦ δ N/σ N) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,one_mul,mul_zero] using hδ.mul (hσ.const_div_atTop 1)
    refine tendstoInDistribution_of_ae_close_off_event hB
      (fun N ↦ ((mX N).sub_const _).div_const _) hδ' hbad ?_
    filter_upwards [hMix] with N hN
    filter_upwards [hN] with ω hm'
    intro hω
    rw [max_eq_right (le_of_not_gt hω)] at hm'
    change ‖(X N ω-m*s N)/σ N-(B N ω-m*s N)/σ N‖ ≤ δ N/σ N
    rw [← sub_div,sub_sub_sub_cancel_right,Real.norm_of_nonneg (div_nonneg hm'.1 (hσ₀ N).le)]
    exact div_le_div_of_nonneg_right hm'.2 (hσ₀ N).le
  · intro M
    have hM := (hs.const_div_atTop M).eventually_lt_const (half_pos hm)
    rw [tendstoInMeasure_iff_norm] at hBP
    have h := hBP (m/2) (half_pos hm)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hMix,hM] with N hN hM'
    apply measure_mono_ae
    filter_upwards [hN] with ω hw
    intro hω
    have hBX : B N ω ≤ X N ω := (le_max_right _ _).trans (sub_nonneg.mp hw.1)
    have hBM := div_le_div_of_nonneg_right (hBX.trans (show X N ω ≤ M from hω)) (sq_nonneg (β N))
    change m/2 ≤ ‖B N ω/(β N)^2-m‖
    rw [Real.norm_eq_abs,abs_of_nonpos (by linarith)]
    linarith

/-- Critical-window conclusion conditional on the avoiding and touching
limits and the log-sum comparison. The limiting normal has the mean
specified in Theorem 1.4(c). -/
theorem tendstoInDistribution_polymer_critical
    {X A B : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {δ β t : ℕ → ℝ}
    {c κ : ℝ} (hc : 0 < c) (hβ₀ : ∀ N, 0 < β N) (hβ : Tendsto β atTop atTop)
    (hκ : Tendsto (fun N ↦ (β N)^(3/2:ℝ)*(t N-4/c)) atTop (𝓝 κ))
    (hδ : Tendsto δ atTop (𝓝 0)) (mX : ∀ N, AEMeasurable (X N) μ)
    (mB : ∀ N, AEMeasurable (B N) μ)
    (hA : TendstoInDistribution A atTop Z (fun _ ↦ μ) ν)
    (hB : TendstoInDistribution (fun N ω ↦ (B N ω-c/2*(c*t N-4)*(β N)^2)/sqrt ((c*t N-2)*β N))
      atTop id (fun _ ↦ μ) (gaussianReal 0 1))
    (hMix : ∀ᶠ N in atTop, ∀ᵐ ω ∂μ, 0 ≤ X N ω-max (A N ω) (B N ω) ∧
      X N ω-max (A N ω) (B N ω) ≤ δ N) :
    TendstoInDistribution (fun N ω ↦ X N ω/sqrt (2*β N)) atTop (fun g : ℝ ↦ max g 0)
      (fun _ ↦ μ) (gaussianReal (c^2*κ/(2*sqrt 2)) 1) := by
  let s (N : ℕ) := sqrt (2*β N)
  let m := c^2*κ/(2*sqrt 2)
  let a (N : ℕ) := A N / fun _ ↦ s N
  let b (N : ℕ) := B N / fun _ ↦ s N
  have hs₀ N : 0 < s N := sqrt_pos.mpr (mul_pos two_pos (hβ₀ N))
  have hs : Tendsto s atTop atTop := tendsto_sqrt_atTop.comp (hβ.const_mul_atTop two_pos)
  obtain ⟨_,hcrit,hcenter,hscale⟩ := criticalTouchingScales β t hc hβ₀ hβ hκ
  have hAP : TendstoInMeasure μ a atTop 0 := tendstoInMeasure_div_of_tendstoInDistribution hA hs
  have ma N : AEMeasurable (a N) μ := (hA.forall_aemeasurable N).div_const _
  have hB' : TendstoInDistribution b atTop (fun z : ℝ ↦ z+m) (fun _ ↦ μ) (gaussianReal 0 1) := by
    have h := tendstoInDistribution_affine_deterministic hB hscale hcenter
    refine tendstoInDistribution_of_eventuallyEq (h.congr (fun _ ↦ EventuallyEq.rfl)
      (Eventually.of_forall fun z ↦ by simp [m])) ?_ ?_
    · exact fun N ↦ (mB N).div_const _
    · filter_upwards [hcrit] with N hN
      funext ω
      have hσ : 0 < sqrt ((c*t N-2)*β N) := sqrt_pos.mpr (mul_pos (by linarith) (hβ₀ N))
      change _ = B N ω/s N
      rw [← mul_div_assoc,div_mul_cancel₀ _ hσ.ne',← add_div,sub_add_cancel]
  have hMax : TendstoInDistribution (fun N ω ↦ max (b N ω) (a N ω)) atTop
      (fun z : ℝ ↦ max (z+m) 0) (fun _ ↦ μ) (gaussianReal 0 1) :=
    hB'.continuous_comp_prodMk_of_tendstoInMeasure_const (g := fun q : ℝ × ℝ ↦ max q.1 q.2)
      (continuous_fst.max continuous_snd) hAP ma
  have hδ' : Tendsto (fun N ↦ δ N/s N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,one_mul,mul_zero] using hδ.mul (hs.const_div_atTop 1)
  have hX := tendstoInDistribution_of_ae_close_off_event (bad := fun _ ↦ ∅) hMax
    (fun N ↦ (mX N).div_const (s N)) hδ' (by simp) (by
      filter_upwards [hMix] with N hN
      filter_upwards [hN] with ω hw
      intro _
      change ‖X N ω/s N-max (B N ω/s N) (A N ω/s N)‖ ≤ δ N/s N
      rw [max_div_div_right (hs₀ N).le,max_comm (B N ω),← sub_div,
        Real.norm_of_nonneg (div_nonneg hw.1 (hs₀ N).le)]
      exact div_le_div_of_nonneg_right hw.2 (hs₀ N).le)
  refine ⟨hX.forall_aemeasurable,(continuous_id.max continuous_const).measurable.aemeasurable,?_⟩
  have heq : (gaussianReal 0 1).map (fun z : ℝ ↦ max (z+m) 0) =
      (gaussianReal m 1).map (fun z : ℝ ↦ max z 0) := by
    rw [show (fun z : ℝ ↦ max (z+m) 0) = (fun z : ℝ ↦ max z 0) ∘ (fun z : ℝ ↦ z+m) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop),gaussianReal_map_add_const,zero_add]
  have hprob : ((gaussianReal 0 1).map (fun z : ℝ ↦ max (z+m) 0)).toProbabilityMeasure =
      ((gaussianReal m 1).map (fun z : ℝ ↦ max z 0)).toProbabilityMeasure := by
    apply Subtype.ext
    exact heq
  rw [← hprob]
  exact hX.tendsto

end HalfSpaceKPZ.Polymer

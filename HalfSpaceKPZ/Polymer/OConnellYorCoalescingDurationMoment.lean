module

public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingDurationCoefficientIncrement
public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingEndpointMoment
public import HalfSpaceKPZ.Polymer.OConnellYorMovingInverseMoments
public import HalfSpaceKPZ.Probability.InverseMomentLogIncrement

/-! # Even moments and logarithmic tails for moving-duration coalescing bridges -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

theorem eventually_oyMovingDuration_mem_compact {t B : ℝ} (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧
      ∀ c : ℝ, |c| ≤ B → t/2 ≤ t+c/√(N:ℝ) ∧ t+c/√(N:ℝ) ≤ 2*t := by
  have hS : Tendsto (fun N : ℕ ↦ √(N:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hS.eventually_ge_atTop (2*B/t),eventually_gt_atTop (0:ℕ)] with N hN hN₀
  refine ⟨hN₀,?_⟩
  intro c hc
  have hS₀ := sqrt_pos.mpr (Nat.cast_pos.mpr hN₀ : 0 < (N:ℝ))
  have hC : |c/√(N:ℝ)| ≤ t/2 := by
    rw [abs_div,abs_of_pos hS₀]
    apply (div_le_iff₀ hS₀).mpr
    have h := (div_le_iff₀ ht).mp hN
    linarith only [h,hc]
  constructor <;> linarith only [ht,(abs_le.mp hC).1,(abs_le.mp hC).2]

/-- Every even-moment norm of the normalized Wick increment is uniformly
controlled on a compact duration-offset interval. -/
theorem exists_eventually_lpIncrement_oyCoalescingWickPartition_duration
    (m : ℕ) {t R B : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (hB : 0 ≤ B) (p : ℕ) (hp : p ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ {k : ℕ}, k+m ≤ N^2 →
      |oyConsecutivePinCenter N t k| ≤ R →
      ∀ x y : ℝ, |x| ≤ B → |y| ≤ B → |x-y| ≤ 1 →
        HasLpIncrement whiteNoiseLaw ((2*p : ℕ) : ℝ≥0∞)
          (oyCoalescingWickPartition m N k (t+x/√(N:ℝ)))
          (oyCoalescingWickPartition m N k (t+y/√(N:ℝ)))
          (C*|x-y|^(oyConsecutiveEndpointMomentExponent (m+1)/2)) := by
  obtain ⟨ρ,hρ,hLift⟩ := exists_lpIncrement_of_geometric_orderedCoefficients p hp
  obtain ⟨D,hD,hCoeff⟩ := exists_eventually_norm_sq_oyCoalescingWick_coefficient_duration_sub_le_geometric
    m ht hR hB hρ
  obtain ⟨C,hC,hLp⟩ := hLift hD
  refine ⟨C,hC,?_⟩
  filter_upwards [hCoeff,eventually_oyMovingDuration_mem_compact (B := B) ht] with N hNN hDuration
  intro k hk hCenter x y hx hy hxy
  have hs := (half_pos ht).trans_le (hDuration.2 x hx).1
  have hs' := (half_pos ht).trans_le (hDuration.2 y hy).1
  have hN := hDuration.1
  have hZero := (orderedWienerCoefficient_zero_oyCoalescingWickPartition m N k hs hN hk).trans
    (orderedWienerCoefficient_zero_oyCoalescingWickPartition m N k hs' hN hk).symm
  exact hLp (abs_nonneg _) (hasSum_oyCoalescingWickPartition m N k hs hN hk)
    (hasSum_oyCoalescingWickPartition m N k hs' hN hk) hZero (hNN hk hCenter x y hx hy hxy)

/-- Every prescribed finite decay power is available for logarithm
increments at the indicated rescaled threshold. -/
theorem exists_eventually_tail_log_oyCoalescingWickPartition_duration
    (m : ℕ) {t R B a : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (hB : 0 ≤ B) (ha : 0 < a) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ N : ℕ in atTop, ∀ {k : ℕ}, k+m ≤ N^2 →
      |oyConsecutivePinCenter N t k| ≤ R →
      ∀ x y : ℝ, |x| ≤ B → |y| ≤ B → 0 < |x-y| → |x-y| ≤ 1 →
      whiteNoiseLaw {ω | |x-y|^(oyConsecutiveEndpointMomentExponent (m+1)/8) <
        dist (log (oyCoalescingWickPartition m N k (t+x/√(N:ℝ)) ω))
          (log (oyCoalescingWickPartition m N k (t+y/√(N:ℝ)) ω))} ≤ C*ENNReal.ofReal (|x-y|^a) := by
  let γ := oyConsecutiveEndpointMomentExponent (m+1)
  let ν := γ/8
  have hγ : 0 < γ := oyConsecutiveEndpointMomentExponent_pos _
  have hν : 0 < ν := by unfold ν; positivity
  obtain ⟨p,hp⟩ := exists_nat_gt (a/ν)
  have hp₀ : p ≠ 0 := by
    intro h
    rw [h,Nat.cast_zero] at hp
    exact hp.not_ge (div_nonneg ha.le hν.le)
  have hpa : a ≤ (p:ℝ)*ν := by
    have h := (div_lt_iff₀ hν).mp hp
    exact h.le
  obtain ⟨D,hD,hMom⟩ := exists_eventually_lpIncrement_oyCoalescingWickPartition_duration
    m ht hR hB p hp₀
  obtain ⟨E,hE,hInv⟩ := exists_eventually_inversePowerMoment_oyRescaledNonintersectingWickPartitionL2_duration_le
    (m := m+1) (R := R) (Nat.succ_pos m) ht
  let M := wickInverseMomentBound (E+1) (E+1) p
  let K := (2:ℝ≥0∞)*M+ENNReal.ofReal (D^(2*p))
  have hM : M ≠ ∞ := by unfold M wickInverseMomentBound; exact ENNReal.ofReal_ne_top
  refine ⟨K,ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hM,ENNReal.ofReal_ne_top⟩,?_⟩
  filter_upwards [hMom,hInv,eventually_oyMovingDuration_mem_compact (B := B) ht] with N hMomN hInvN hDur
  intro k hk hPin x y hx hy he he₁
  let e := |x-y|
  let X (z : ℝ) := oyCoalescingWickPartition m N k (t+z/√(N:ℝ))
  have hZ (z : ℝ) (hz : |z| ≤ B) : inversePowerMoment whiteNoiseLaw (p:ℝ) (⇑(X z)) ≤ M := by
    let s := t+z/√(N:ℝ)
    let α := s/t
    have hs : 0 < s := (half_pos ht).trans_le (hDur.2 z hz).1
    have hα : 0 < α := div_pos hs ht
    have hα₂ : α ≤ 2 := (div_le_iff₀ ht).2 (hDur.2 z hz).2
    have hTime : α*t = s := div_mul_cancel₀ s ht.ne'
    have h := hInvN k (N^2) hPin (by simpa only [Nat.add_sub_cancel] using hk) hα hα₂ p
    rw [hTime] at h
    exact h
  have hInc := hMomN hk hPin x y hx hy he₁
  have hη : 0 < e^ν := rpow_pos_of_pos he _
  have hTail := measure_lt_dist_log_le_of_lpIncrement_inverseMoments
    (Lp.stronglyMeasurable (X x)).measurable.aemeasurable
    (Lp.stronglyMeasurable (X y)).measurable.aemeasurable
    (Nat.mul_ne_zero (by decide) hp₀) hInc p (hZ x hx) (hZ y hy) hη hη
  refine hTail.trans ?_
  have hSmall : (ENNReal.ofReal (e^ν))^p ≤ ENNReal.ofReal (e^a) := by
    rw [← ENNReal.ofReal_pow hη.le,← Real.rpow_natCast,← Real.rpow_mul he.le]
    apply ENNReal.ofReal_le_ofReal
    exact rpow_le_rpow_of_exponent_ge he he₁ ((by rw [mul_comm]; exact hpa) : a ≤ ν*(p:ℝ))
  have hRaw : ENNReal.ofReal ((D*e^(γ/2))^(2*p)/(e^ν*e^ν)^(2*p)) ≤
      ENNReal.ofReal (D^(2*p))*ENNReal.ofReal (e^a) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hD.le _)]
    apply ENNReal.ofReal_le_ofReal
    have hR : (D*e^(γ/2))^(2*p)/(e^ν*e^ν)^(2*p) = D^(2*p)*e^((2*p:ℕ)*(γ/2-(ν+ν))) := by
      rw [mul_pow,mul_div_assoc,mul_pow,← Real.rpow_natCast (e^(γ/2)),← Real.rpow_natCast (e^ν),
        ← Real.rpow_mul he.le,← Real.rpow_mul he.le,← Real.rpow_add he,← Real.rpow_sub he]
      congr 2
      ring
    rw [hR]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hD.le _)
    apply rpow_le_rpow_of_exponent_ge he he₁
    have h := mul_nonneg (Nat.cast_nonneg p : 0 ≤ (p:ℝ)) hν.le
    change a ≤ ((2*p:ℕ):ℝ) * (γ/2-(ν+ν))
    push_cast
    unfold ν at *
    nlinarith only [hpa,h]
  unfold K
  rw [add_mul]
  exact add_le_add (by gcongr) hRaw

end HalfSpaceKPZ.Polymer

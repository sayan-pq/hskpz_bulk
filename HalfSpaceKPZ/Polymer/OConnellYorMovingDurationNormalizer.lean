module

public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingRankedNormalization
public import HalfSpaceKPZ.Polymer.OConnellYorHistoryClockDilation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The varying-duration Gaussian normalizer for consecutive OY pins -/

noncomputable section

public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The unnormalized bridge clock volume has degree equal to the common
number of jumps. -/
theorem oyNonintersectingClockVolume_dilation {w : ℕ} (a b : OYParticleConfiguration w)
    (L : ℕ) {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 ≤ t) :
    oyNonintersectingClockVolume a b L 0 (α*t) =
      α^((∑ i, b.level i)-(∑ i, a.level i)) * oyNonintersectingClockVolume a b L 0 t := by
  let V := α^((∑ i, b.level i)-(∑ i, a.level i))
  have hV : 0 < V := pow_pos hα _
  have h := congrArg (fun μ : Measure (OYHistoryClock a b) ↦ μ.real univ)
    (map_oyHistoryClockMeasure_dilation a b hα t)
  unfold Measure.real at h
  rw [Measure.map_apply (measurable_oyHistoryClockDilation α) MeasurableSet.univ,
    Set.preimage_univ,smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hV.le)] at h
  change (oyHistoryClockMeasure a b 0 t).real univ = V⁻¹ * (oyHistoryClockMeasure a b 0 (α*t)).real univ at h
  rw [oyHistoryClockMeasure_real_univ a b L ht,
    oyHistoryClockMeasure_real_univ a b L (mul_nonneg hα.le ht)] at h
  rw [h,← mul_assoc,mul_inv_cancel₀ hV.ne',one_mul]

/-- The exact finite effect of dilation separates the waiting-time
exponential and the common jump-clock power. -/
theorem oyCoalescingPoissonNormalizer_duration_mul (w N k : ℕ) (t : ℝ) (ht : 0 ≤ t)
    {α : ℝ} (hα : 0 < α) :
    oyCoalescingPoissonNormalizer w N k (α*t) =
      (exp (-(w:ℝ)*((N:ℝ)*t*(α-1)))*α^(w*k)) * oyCoalescingPoissonNormalizer w N k t := by
  let a := oyConsecutiveParticleConfiguration w 0
  let b := oyConsecutiveParticleConfiguration w k
  have hd : (∑ i, b.level i) - (∑ i, a.level i) = w*k := by
    simp only [a,b,oyConsecutiveParticleConfiguration,zero_add,sum_add_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Nat.add_sub_cancel]
  have hOld := oyPoissonNonintersectingTransition_eq_clockVolume a b 0 (N:ℝ≥0) ht
  have hNew := oyPoissonNonintersectingTransition_eq_clockVolume a b 0 (N:ℝ≥0) (mul_nonneg hα.le ht)
  rw [sub_zero,NNReal.coe_natCast,hd] at hOld hNew
  have hClock := oyNonintersectingClockVolume_dilation a b 0 hα ht
  rw [hd] at hClock
  have hExp : exp (-(w:ℝ)*((N:ℝ)*(α*t))) =
      exp (-(w:ℝ)*((N:ℝ)*t*(α-1))) * exp (-(w:ℝ)*((N:ℝ)*t)) := by
    rw [← exp_add]
    congr 1
    ring
  unfold oyCoalescingPoissonNormalizer
  change (_ * oyPoissonNonintersectingTransition (N:ℝ≥0) (α*t) a b) =
    (exp (-(w:ℝ)*((N:ℝ)*t*(α-1)))*α^(w*k)) *
      (_ * oyPoissonNonintersectingTransition (N:ℝ≥0) t a b)
  rw [hOld,hNew,hClock,hExp]
  ring

private theorem tendsto_log_duration_remainder {u a : ℕ → ℝ} {v : ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (ha : ∀ N, 0 ≤ a N)
    (hquad : Tendsto (fun N ↦ a N*u N^2) atTop (𝓝 v)) :
    Tendsto (fun N ↦ a N*(log (1+u N)-u N)) atTop (𝓝 (-v/2)) := by
  have hAbs : Tendsto (fun N ↦ |u N|) atTop (𝓝 0) := by simpa only [abs_zero] using hu.abs
  have hUpper : Tendsto (fun N ↦ 2*(a N*u N^2)*|u N|) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hquad.const_mul 2).mul hAbs
  have hErr : Tendsto (fun N ↦ a N*(log (1+u N)-u N+u N^2/2)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (g0 := hUpper)
    filter_upwards [hAbs.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with N hN
    have hTaylor := abs_log_sub_add_sum_range_le (x := -u N)
      (by rw [abs_neg]; linarith only [hN]) 2
    have hTail : |log (1+u N)-u N+u N^2/2| ≤ |u N|^3/(1-|u N|) := by
      convert hTaylor using 1
      · congr 1
        norm_num [Finset.sum_range_succ]
        ring
      · simp
    have hBound : |u N|^3/(1-|u N|) ≤ 2*|u N|^3 :=
      (div_le_iff₀ (by linarith : 0 < 1-|u N|)).mpr
        (by nlinarith [mul_nonneg (by positivity : 0 ≤ |u N|^3) (by linarith : 0 ≤ 1-2*|u N|)])
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (ha N)]
    calc
      _ ≤ a N*(2*|u N|^3) := mul_le_mul_of_nonneg_left (hTail.trans hBound) (ha N)
      _ = _ := by rw [pow_succ,sq_abs]; ring
  convert hErr.sub (hquad.div_const 2) using 1
  · ext N
    ring
  · ring_nf

private theorem heatKernel_sub_center {t : ℝ} (ht : 0 < t) (x c : ℝ) :
    heatKernel t.toNNReal (x-c) = exp (c*x/t-c^2/(2*t))*heatKernel t.toNNReal x := by
  rw [heatKernel_apply,heatKernel_apply,Real.coe_toNNReal _ ht.le]
  have hEq : exp (-(x-c)^2/(2*t)) = exp (c*x/t-c^2/(2*t))*exp (-x^2/(2*t)) := by
    rw [← exp_add]
    congr 1
    ring
  rw [hEq]
  ring

/-- A duration displacement c/√N shifts the limiting centered terminal
location from x to x−c in the deterministic Gaussian normalizer. -/
theorem tendsto_oyCoalescingPoissonNormalizer_duration_add (w : ℕ) {t x : ℝ} (c : ℝ)
    {k : ℕ → ℕ} (ht : 0 < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/(N:ℝ)) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun N ↦ oyCoalescingPoissonNormalizer w N (k N) (t+c/√(N:ℝ))) atTop
      (𝓝 (oyGaussianConsecutiveNormalizer w t (x-c))) := by
  let u (N : ℕ) := (c/t)*(√(N:ℝ))⁻¹
  let R := c*x/t-c^2/(2*t)
  have hn : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa only [u,Function.comp_apply,mul_zero] using
      (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp hn)).const_mul (c/t)
  have hQuad : Tendsto (fun N ↦ (k N:ℝ)*(u N)^2) atTop (𝓝 (c^2/t)) := by
    have h := hk.mul_const ((c/t)^2)
    have he : t*(c/t)^2 = c^2/t := by field_simp
    rw [he] at h
    apply h.congr'
    apply Eventually.of_forall
    intro N
    simp only [u,mul_pow,inv_pow,sq_sqrt (Nat.cast_nonneg N),div_eq_mul_inv]
    ring
  have hLog := tendsto_log_duration_remainder hu (fun N ↦ Nat.cast_nonneg (k N)) hQuad
  have hCenter : Tendsto (fun N ↦ ((k N:ℝ)-(N:ℝ)*t)*u N) atTop (𝓝 (c*x/t)) := by
    have h := hx.mul_const (c/t)
    convert h using 1
    · ext N
      unfold u
      ring
    · ring_nf
  have hExp : Tendsto (fun N ↦ exp ((w:ℝ)*((k N:ℝ)*(log (1+u N)-u N) +
      ((k N:ℝ)-(N:ℝ)*t)*u N))) atTop (𝓝 (exp ((w:ℝ)*R))) := by
    have he : (w:ℝ)*(-(c^2/t)/2+c*x/t) = (w:ℝ)*R := by unfold R; ring
    rw [← he]
    exact Real.continuous_exp.continuousAt.tendsto.comp ((hLog.add hCenter).const_mul (w:ℝ))
  have hOld := tendsto_oyCoalescingPoissonNormalizer w ht hk hx
  have hFinal : exp ((w:ℝ)*R) * oyGaussianConsecutiveNormalizer w t x =
      oyGaussianConsecutiveNormalizer w t (x-c) := by
    unfold oyGaussianConsecutiveNormalizer
    rw [heatKernel_sub_center ht, mul_pow,← exp_natCast_mul]
    ring
  have h := hExp.mul hOld
  rw [hFinal] at h
  apply h.congr'
  have hPos : ∀ᶠ N in atTop, 0 < 1+u N := by
    filter_upwards [hu.eventually_const_lt (by norm_num : (-1:ℝ)<0)] with N hN
    linarith only [hN]
  filter_upwards [hPos] with N hN
  have hTime : t+c/√(N:ℝ) = (1+u N)*t := by
    unfold u
    field_simp [ht.ne']
  rw [hTime,oyCoalescingPoissonNormalizer_duration_mul w N (k N) t ht.le hN]
  change exp (_) * _ = (exp (-(w:ℝ)*((N:ℝ)*t*(1+u N-1)))*(1+u N)^(w*k N)) * _
  congr 1
  have hPow : (1+u N)^(w*k N) = exp (((w*k N:ℕ):ℝ)*log (1+u N)) := by
    rw [exp_natCast_mul,exp_log hN]
  rw [hPow,← exp_add,Nat.cast_mul]
  congr 1
  ring

end HalfSpaceKPZ.Polymer

import SixVertexJams.GeometricRainsIdentity
import SixVertexJams.PhaseExpansion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Cubic normalization of the geometric Rains transform
-/

namespace SixVertexJams.GeometricLPP

open Set Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

/-- Log of the geometric normalizing denominator at exponential tilt. -/
def geometricLogNormalizer (q k : ℝ) : ℝ := -Real.log (1 - q * Real.exp k)

def geometricDiagonalSpeed (q : ℝ) : ℝ := 2 * q / (1 - q)

def geometricCubicCoefficient (q : ℝ) : ℝ := q * (1 + q) / (1 - q) ^ 3

def geometricCubicScale (q : ℝ) : ℝ := geometricCubicCoefficient q ^ (1 / 3 : ℝ)

def rainsCenteredExponent (q : ℝ) (n : ℕ) (k : ℝ) : ℝ :=
  (n : ℝ) * (geometricLogNormalizer q k - geometricLogNormalizer q (-k) -
    k * geometricDiagonalSpeed q)

private theorem geometricLogNormalizer_contDiffAt {q k : ℝ} (h : q * Real.exp k < 1)
    (m : WithTop ℕ∞) : ContDiffAt ℝ m (geometricLogNormalizer q) k := by
  unfold geometricLogNormalizer
  have hg : ContDiffAt ℝ m (fun s : ℝ => 1 - q * Real.exp s) k := by fun_prop
  exact ((Real.contDiffAt_log.mpr (sub_ne_zero.mpr h.ne')).comp k hg).neg

private theorem hasDerivAt_geometricLogNormalizer {q k : ℝ} (h : q * Real.exp k < 1) :
    HasDerivAt (geometricLogNormalizer q) (q * Real.exp k / (1 - q * Real.exp k)) k := by
  have hg := (Real.hasDerivAt_exp k).const_mul q
  have hden := (hasDerivAt_const k (1 : ℝ)).sub hg
  simpa only [geometricLogNormalizer, zero_sub, neg_div, neg_neg] using
    (hden.log (sub_ne_zero.mpr h.ne')).neg

private theorem hasDerivAt_geometricLogD₁ {q k : ℝ} (h : q * Real.exp k < 1) :
    HasDerivAt (fun z => q * Real.exp z / (1 - q * Real.exp z))
      (q * Real.exp k / (1 - q * Real.exp k) ^ 2) k := by
  have hg := (Real.hasDerivAt_exp k).const_mul q
  have hden := (hasDerivAt_const k (1 : ℝ)).sub hg
  apply (hg.div hden (sub_ne_zero.mpr h.ne')).congr_deriv
  congr 1
  simp only [Pi.sub_apply, zero_sub]
  ring

private theorem hasDerivAt_geometricLogD₂ {q k : ℝ} (h : q * Real.exp k < 1) :
    HasDerivAt (fun z => q * Real.exp z / (1 - q * Real.exp z) ^ 2)
      (q * Real.exp k * (1 + q * Real.exp k) / (1 - q * Real.exp k) ^ 3) k := by
  have hg := (Real.hasDerivAt_exp k).const_mul q
  have hden := (hasDerivAt_const k (1 : ℝ)).sub hg
  have hne : 1 - q * Real.exp k ≠ 0 := sub_ne_zero.mpr h.ne'
  apply (hg.div (hden.pow 2) (pow_ne_zero _ hne)).congr_deriv
  simp only [Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, zero_sub]
  field_simp
  ring

private theorem geometricLogNormalizer_iteratedDeriv₁ {q k : ℝ} (h : q * Real.exp k < 1) :
    iteratedDeriv 1 (geometricLogNormalizer q) k = q * Real.exp k / (1 - q * Real.exp k) := by
  rw [iteratedDeriv_one, (hasDerivAt_geometricLogNormalizer h).deriv]

private theorem geometricLogNormalizer_iteratedDeriv₂ {q k : ℝ} (h : q * Real.exp k < 1) :
    iteratedDeriv 2 (geometricLogNormalizer q) k = q * Real.exp k / (1 - q * Real.exp k) ^ 2 := by
  have hOpen : IsOpen {z : ℝ | q * Real.exp z < 1} :=
    isOpen_lt (continuous_const.mul Real.continuous_exp) continuous_const
  have he : deriv (geometricLogNormalizer q) =ᶠ[𝓝 k] fun z => q * Real.exp z / (1 - q * Real.exp z) := by
    filter_upwards [hOpen.mem_nhds h] with z hz
    exact (hasDerivAt_geometricLogNormalizer hz).deriv
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, he.deriv_eq,
    (hasDerivAt_geometricLogD₁ h).deriv]

private theorem geometricLogNormalizer_iteratedDeriv₃ {q k : ℝ} (h : q * Real.exp k < 1) :
    iteratedDeriv 3 (geometricLogNormalizer q) k =
      q * Real.exp k * (1 + q * Real.exp k) / (1 - q * Real.exp k) ^ 3 := by
  have hOpen : IsOpen {z : ℝ | q * Real.exp z < 1} :=
    isOpen_lt (continuous_const.mul Real.continuous_exp) continuous_const
  have he : iteratedDeriv 2 (geometricLogNormalizer q) =ᶠ[𝓝 k]
      fun z => q * Real.exp z / (1 - q * Real.exp z) ^ 2 := by
    filter_upwards [hOpen.mem_nhds h] with z hz
    exact geometricLogNormalizer_iteratedDeriv₂ hz
  rw [show (3 : ℕ) = 2 + 1 by rfl, iteratedDeriv_succ, he.deriv_eq,
    (hasDerivAt_geometricLogD₂ h).deriv]

theorem geometricCubicScale_pos {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    0 < geometricCubicScale q := by
  have hd : 0 < 1 - q := sub_pos.mpr hq₁
  unfold geometricCubicScale geometricCubicCoefficient
  positivity

theorem geometricCubicScale_cube {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    geometricCubicScale q ^ 3 = geometricCubicCoefficient q := by
  have hd : 0 < 1 - q := sub_pos.mpr hq₁
  have hc : 0 ≤ geometricCubicCoefficient q := by unfold geometricCubicCoefficient; positivity
  unfold geometricCubicScale
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc]
  norm_num

/-- The odd part of the log normalizer has the exact third-order coefficient
which survives the diagonal scaling. -/
theorem geometricLogNormalizer_cubic {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ k : ℝ, |k| ≤ δ →
      |geometricLogNormalizer q k - geometricLogNormalizer q (-k) -
        k * geometricDiagonalSpeed q - geometricCubicCoefficient q * k ^ 3 / 3| ≤ C * |k| ^ 4 := by
  let δ := -(Real.log q) / 2
  have hlog : Real.log q < 0 := Real.log_neg hq hq₁
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hInt : -δ < δ := by linarith
  have hzero : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have hExp (z : ℝ) (hz : z ∈ Icc (-δ) δ) : q * Real.exp z < 1 := by
    rw [← Real.exp_log hq, ← Real.exp_add, ← Real.exp_zero, Real.exp_lt_exp]
    linarith [hz.2, show δ = -(Real.log q) / 2 from rfl]
  let F := geometricLogNormalizer q
  have hCD (m : WithTop ℕ∞) (z : ℝ) (hz : z ∈ Icc (-δ) δ) : ContDiffAt ℝ m F z :=
    geometricLogNormalizer_contDiffAt (hExp z hz) m
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
    (continuousOn_iteratedDeriv_on_Icc hInt 4 (hCD _)).abs
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans
    (hC (mem_image_of_mem (fun z => |iteratedDeriv 4 F z|) hzero))
  refine ⟨2 * C, δ, by positivity, hδ, fun k hk => ?_⟩
  have h₁ : iteratedDeriv 1 F 0 = q / (1 - q) := by
    simpa only [Real.exp_zero, mul_one] using geometricLogNormalizer_iteratedDeriv₁ (hExp 0 hzero)
  have h₃ : iteratedDeriv 3 F 0 = geometricCubicCoefficient q := by
    simpa only [Real.exp_zero, mul_one, geometricCubicCoefficient] using
      geometricLogNormalizer_iteratedDeriv₃ (hExp 0 hzero)
  let P (z : ℝ) := F 0 + q / (1 - q) * z + iteratedDeriv 2 F 0 * z ^ 2 / 2 +
    geometricCubicCoefficient q * z ^ 3 / 6
  have hT (z : ℝ) (hz : z ∈ Icc (-δ) δ) : |F z - P z| ≤ C * |z| ^ 4 := by
    have h := abs_taylor_remainder_Icc (n := 3) hInt hzero hz (hCD _)
      (fun w hw => hC (mem_image_of_mem (fun x => |iteratedDeriv 4 F x|) hw))
    norm_num [Finset.sum_range_succ, iteratedDeriv_zero, h₁, h₃, Nat.factorial] at h
    convert h using 2
    dsimp only [P]
    ring
  have hp := hT k (abs_le.mp hk)
  have hn := hT (-k) (abs_le.mp (by rwa [abs_neg]))
  rw [abs_neg] at hn
  change |F k - F (-k) - k * geometricDiagonalSpeed q -
    geometricCubicCoefficient q * k ^ 3 / 3| ≤ _
  calc
    _ = |(F k - P k) - (F (-k) - P (-k))| := by
      congr 1
      unfold geometricDiagonalSpeed P
      ring
    _ ≤ |F k - P k| + |F (-k) - P (-k)| := abs_sub _ _
    _ ≤ C * |k| ^ 4 + C * |k| ^ 4 := add_le_add hp hn
    _ = _ := by ring

theorem rainsCenteredExponent_tendsto {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (r : ℝ) :
    Tendsto (fun n : ℕ => rainsCenteredExponent q n
      (r / geometricCubicScale q * (n : ℝ) ^ (-(1 / 3 : ℝ)))) atTop (𝓝 (r ^ 3 / 3)) := by
  let χ := geometricCubicScale q
  let ε (n : ℕ) := (n : ℝ) ^ (-(1 / 3 : ℝ))
  let k (n : ℕ) := (r / χ) * ε n
  have hχ : 0 < χ := geometricCubicScale_pos hq hq₁
  have hε : Tendsto ε atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hk : Tendsto k atTop (𝓝 0) := by simpa only [mul_zero] using hε.const_mul (r / χ)
  obtain ⟨C, δ, hC, hδ, hB⟩ := geometricLogNormalizer_cubic hq hq₁
  have hSmall : ∀ᶠ n : ℕ in atTop, |k n| ≤ δ := by
    filter_upwards [(continuous_abs.continuousAt.tendsto.comp hk).eventually (Iio_mem_nhds (by simpa using hδ))]
      with n hn
    exact hn.le
  change Tendsto (fun n => rainsCenteredExponent q n (k n)) atTop (𝓝 (r ^ 3 / 3))
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hUpper : Tendsto (fun n => C * |r / χ| ^ 4 * ε n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hε.const_mul (C * |r / χ| ^ 4)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hUpper
  filter_upwards [hSmall, eventually_ge_atTop 1] with n hn hn₁
  have hN : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn₁)
  have hε₀ : 0 ≤ ε n := Real.rpow_nonneg hN.le _
  have hε₃ : ε n ^ 3 = (n : ℝ)⁻¹ := by
    dsimp only [ε]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    norm_num [Real.rpow_neg hN.le]
  have hMain : (n : ℝ) * (geometricCubicCoefficient q * k n ^ 3 / 3) = r ^ 3 / 3 := by
    rw [← geometricCubicScale_cube hq hq₁]
    change (n : ℝ) * (χ ^ 3 * ((r / χ) * ε n) ^ 3 / 3) = _
    rw [mul_pow, div_pow, hε₃]
    field_simp
  rw [Real.norm_eq_abs, ← hMain, rainsCenteredExponent, ← mul_sub, abs_mul,
    abs_of_nonneg hN.le]
  refine (mul_le_mul_of_nonneg_left (hB (k n) hn) hN.le).trans_eq ?_
  dsimp only [k]
  rw [abs_mul, abs_of_nonneg hε₀, mul_pow, pow_succ (ε n) 3, hε₃]
  field_simp

/-- The exact finite law evaluated at the critical diagonal boundary
parameters. The height is centered at its deterministic first-order term. -/
theorem lastPassage_centered_mgf_eq_exp {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (n : ℕ) (k : ℝ) (hplus : q * Real.exp k < 1) (hminus : q * Real.exp (-k) < 1) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (k * ((lastPassage n n x : ℝ) -
      (n : ℝ) * geometricDiagonalSpeed q)))
      ∂rectangleLaw n n (ENNReal.ofReal (q * Real.exp (-k))) (ENNReal.ofReal q)
        (ENNReal.ofReal q * ENNReal.ofReal q)) =
      ENNReal.ofReal (Real.exp (rainsCenteredExponent q n k)) := by
  let Q := ENNReal.ofReal q
  let P := ENNReal.ofReal (q * Real.exp (-k))
  let θ := ENNReal.ofReal (Real.exp k)
  have hP : θ * P = Q := by
    change ENNReal.ofReal (Real.exp k) * ENNReal.ofReal (q * Real.exp (-k)) = ENNReal.ofReal q
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    rw [mul_comm q, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hQ : θ * Q = ENNReal.ofReal (q * Real.exp k) := by
    rw [mul_comm θ Q, ← ENNReal.ofReal_mul hq.le]
  have hltQ : Q < 1 := by
    exact ENNReal.ofReal_lt_one.2 hq₁
  have hltQ' : θ * Q < 1 := by
    rw [hQ]
    exact ENNReal.ofReal_lt_one.2 hplus
  have hmgf := lastPassage_mgf n n P Q θ hltQ (hP ▸ hltQ) hltQ'
  rw [hP] at hmgf
  let u := ((1 - q * Real.exp (-k)) / (1 - q))
  let v := ((1 - q) / (1 - q * Real.exp k))
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hminus.le) (sub_nonneg.mpr hq₁.le)
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hq₁.le) (sub_nonneg.mpr hplus.le)
  have hu' : geometricTiltFactor P θ = ENNReal.ofReal u := by
    unfold geometricTiltFactor
    rw [hP]
    change (1 - ENNReal.ofReal (q * Real.exp (-k))) / (1 - ENNReal.ofReal q) = _
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (mul_nonneg hq.le (Real.exp_nonneg _)),
      ← ENNReal.ofReal_sub 1 hq.le, ← ENNReal.ofReal_div_of_pos (sub_pos.mpr hq₁)]
  have hv' : geometricTiltFactor Q θ = ENNReal.ofReal v := by
    unfold geometricTiltFactor
    rw [hQ]
    change (1 - ENNReal.ofReal q) / (1 - ENNReal.ofReal (q * Real.exp k)) = _
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hq.le,
      ← ENNReal.ofReal_sub 1 (mul_nonneg hq.le (Real.exp_nonneg _)),
      ← ENNReal.ofReal_div_of_pos (sub_pos.mpr hplus)]
  let c := (n : ℝ) * geometricDiagonalSpeed q
  have hExp (x : Rectangle n n) :
      ENNReal.ofReal (Real.exp (k * ((lastPassage n n x : ℝ) - c))) =
        ENNReal.ofReal (Real.exp (-(k * c))) * θ ^ lastPassage n n x := by
    rw [show k * ((lastPassage n n x : ℝ) - c) =
      -(k * c) + (lastPassage n n x : ℝ) * k by ring,
      Real.exp_add, Real.exp_nat_mul, ENNReal.ofReal_mul (Real.exp_nonneg _),
      ENNReal.ofReal_pow (Real.exp_nonneg _)]
  change (∫⁻ x, ENNReal.ofReal (Real.exp (k * ((lastPassage n n x : ℝ) - c)))
    ∂rectangleLaw n n P Q (Q * Q)) = _
  simp_rw [hExp]
  rw [lintegral_const_mul _ (measurable_of_countable _), hmgf, hu', hv', ← ENNReal.ofReal_pow hu,
    ← ENNReal.ofReal_pow hv, ← ENNReal.ofReal_mul (pow_nonneg hu _), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hUV : u * v = Real.exp (geometricLogNormalizer q k - geometricLogNormalizer q (-k)) := by
    unfold geometricLogNormalizer
    rw [sub_neg_eq_add, Real.exp_add, Real.exp_neg, Real.exp_log (sub_pos.mpr hplus),
      Real.exp_log (sub_pos.mpr hminus)]
    dsimp only [u, v]
    field_simp [(sub_pos.mpr hq₁).ne', (sub_pos.mpr hplus).ne']
  rw [← mul_pow, hUV, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 2
  unfold rainsCenteredExponent c
  ring

/-- The centered finite square transforms tend to `exp (r³/3)`. -/
theorem lastPassage_centered_mgf_tendsto {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (r : ℝ) :
    let k (n : ℕ) := r / geometricCubicScale q * (n : ℝ) ^ (-(1 / 3 : ℝ))
    Tendsto (fun n : ℕ =>
      ∫⁻ x, ENNReal.ofReal (Real.exp (k n * ((lastPassage n n x : ℝ) -
        (n : ℝ) * geometricDiagonalSpeed q)))
        ∂rectangleLaw n n (ENNReal.ofReal (q * Real.exp (-(k n)))) (ENNReal.ofReal q)
          (ENNReal.ofReal q * ENNReal.ofReal q)) atTop (𝓝 (ENNReal.ofReal (Real.exp (r ^ 3 / 3)))) := by
  dsimp only
  let k (n : ℕ) := r / geometricCubicScale q * (n : ℝ) ^ (-(1 / 3 : ℝ))
  have hc : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hk : Tendsto k atTop (𝓝 0) := by simpa only [mul_zero] using hc.const_mul (r / geometricCubicScale q)
  have hK : Tendsto (fun n => q * Real.exp (k n)) atTop (𝓝 q) := by
    simpa only [Real.exp_zero, mul_one] using (Real.continuous_exp.continuousAt.tendsto.comp hk).const_mul q
  have hK' : Tendsto (fun n => q * Real.exp (-(k n))) atTop (𝓝 q) := by
    have hk' : Tendsto (fun n => -(k n)) atTop (𝓝 0) := by simpa only [neg_zero] using hk.neg
    simpa only [Real.exp_zero, mul_one] using (Real.continuous_exp.continuousAt.tendsto.comp hk').const_mul q
  have H := ENNReal.tendsto_ofReal (Real.continuous_exp.continuousAt.tendsto.comp
    (rainsCenteredExponent_tendsto hq hq₁ r))
  refine H.congr' ?_
  filter_upwards [hK.eventually (Iio_mem_nhds hq₁), hK'.eventually (Iio_mem_nhds hq₁)] with n hp hn
  exact (lastPassage_centered_mgf_eq_exp hq hq₁ n (k n) hp hn).symm

end

end SixVertexJams.GeometricLPP

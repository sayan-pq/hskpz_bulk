import SixVertexJams.ProbeCharacteristicExpansion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform local central limit theorem for the probe walk
-/

namespace SixVertexJams.Probe

open Set Filter MeasureTheory
open scoped BigOperators Topology Interval Real

noncomputable section

private theorem norm_pow_sub_pow_le_mul (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : a ^ (n + 1) - b ^ (n + 1) = a ^ n * (a - b) + (a ^ n - b ^ n) * b := by
      rw [pow_succ, pow_succ]
      ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    have hA : ‖a ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha
    have h₁ := mul_le_of_le_one_left (norm_nonneg (a - b)) hA
    have h₂ := (mul_le_of_le_one_right (norm_nonneg (a ^ n - b ^ n)) hb).trans ih
    rw [norm_mul, norm_mul, Nat.cast_succ, add_mul, one_mul]
    linarith only [h₁, h₂]

theorem exists_variance_bounds (W : Weights) {K : Set ℝ}
    (hK : IsCompact K) (hPos : K ⊆ Ioi 0) :
    ∃ m > 0, ∃ M > 0, ∀ lam ∈ K, rowVariance ((W.c / W.b) ^ 2) lam ∈ Icc m M := by
  let q := (W.c / W.b) ^ (2 : ℕ)
  have hq : 0 < q := pow_pos (div_pos W.c_pos W.b_pos) _
  by_cases hNE : K.Nonempty
  · have hC : ContinuousOn (rowVariance q) K := fun l hl =>
      (differentiableAt_rowVariance hq (hPos hl)).continuousAt.continuousWithinAt
    obtain ⟨a, ha, hA⟩ := hK.exists_isMinOn hNE hC
    obtain ⟨b, hb, hB⟩ := hK.exists_isMaxOn hNE hC
    exact ⟨_, rowVariance_pos hq (hPos ha), _, rowVariance_pos hq (hPos hb), fun l hl => ⟨hA hl, hB hl⟩⟩
  · exact ⟨1, one_pos, 1, one_pos, fun l hl => (hNE ⟨l, hl⟩).elim⟩

theorem tendsto_sqrt_nat_atTop : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop := by
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  simpa only [Function.comp_apply, Real.sqrt_eq_rpow] using! h

/-- The rescaled characteristic function, truncated at its lattice Fourier interval. -/
def truncatedProbeCharacteristic (W : Weights) (lam : ℝ) (n : ℕ) (u : ℝ) : ℂ :=
  if |u| ≤ Real.pi * Real.sqrt (n : ℝ) then (centeredStepCharacteristic W lam (u / Real.sqrt n)) ^ n else 0

/-- The centered Gaussian characteristic function with variance (ν). -/
def gaussianCharacteristic (ν u : ℝ) : ℂ := (Real.exp (-ν * u ^ 2 / 2) : ℝ)

private theorem gaussianCharacteristic_norm (ν u : ℝ) : ‖gaussianCharacteristic ν u‖ = Real.exp (-ν * u ^ 2 / 2) := by
  rw [gaussianCharacteristic, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]

private theorem continuous_gaussianCharacteristic (ν : ℝ) : Continuous (gaussianCharacteristic ν) := by
  unfold gaussianCharacteristic
  fun_prop

private theorem measurable_truncatedProbeCharacteristic (W : Weights) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    Measurable (truncatedProbeCharacteristic W lam n) := by
  have h : Continuous (fun u : ℝ => (centeredStepCharacteristic W lam (u / Real.sqrt (n : ℝ))) ^ n) :=
    ((continuous_centeredStepCharacteristic W hlam).comp (continuous_id.div_const _)).pow _
  exact h.measurable.piecewise (measurableSet_le continuous_abs.measurable measurable_const) measurable_const

private theorem truncation_scale_square {n : ℕ} (hn : 0 < n) (u : ℝ) :
    (n : ℝ) * (u / Real.sqrt (n : ℝ)) ^ 2 = u ^ 2 := by
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  field_simp

private theorem norm_truncatedProbeCharacteristic_le (W : Weights) {c lam : ℝ}
    (hC : ∀ t : ℝ, |t| ≤ Real.pi → ‖stepCharacteristic W lam t‖ ≤ Real.exp (-c * t ^ 2))
    {n : ℕ} (hn : 0 < n) (u : ℝ) :
    ‖truncatedProbeCharacteristic W lam n u‖ ≤ Real.exp (-c * u ^ 2) := by
  unfold truncatedProbeCharacteristic
  split_ifs with he
  · have hS : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hU : |u / Real.sqrt (n : ℝ)| ≤ Real.pi := by
      rwa [abs_div, abs_of_pos hS, div_le_iff₀ hS]
    rw [norm_pow, norm_centeredStepCharacteristic]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hC _ hU) n).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    have hs := truncation_scale_square hn u
    linear_combination -c * hs
  · rw [norm_zero]
    exact Real.exp_nonneg _

private theorem gaussianCharacteristic_power {ν u : ℝ} {n : ℕ} (hn : 0 < n) :
    (gaussianCharacteristic ν (u / Real.sqrt n)) ^ n = gaussianCharacteristic ν u := by
  rw [gaussianCharacteristic, gaussianCharacteristic, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
  congr 2
  linear_combination -ν / 2 * truncation_scale_square hn u

private theorem norm_gaussian_sub_quadratic {ν t M : ℝ} (hν : 0 ≤ ν) (hM : ν ≤ M)
    (hT1 : |t| ≤ 1) (hT2 : M * t ^ 2 / 2 ≤ 1) :
    ‖gaussianCharacteristic ν t - (1 - (ν : ℂ) * (t : ℂ) ^ 2 / 2)‖ ≤ (M ^ 2 / 4) * |t| ^ 3 := by
  let a := ν * t ^ 2 / 2
  have ha : 0 ≤ a := by positivity
  have hM' : 0 ≤ M := hν.trans hM
  have hA : a ≤ M * t ^ 2 / 2 := by dsimp [a]; gcongr
  have ha1 : |-a| ≤ 1 := by rw [abs_neg, abs_of_nonneg ha]; exact hA.trans hT2
  have h := Real.abs_exp_sub_one_sub_id_le ha1
  have hEq : gaussianCharacteristic ν t - (1 - (ν : ℂ) * (t : ℂ) ^ 2 / 2) =
      ((Real.exp (-a) - 1 - -a : ℝ) : ℂ) := by
    dsimp only [gaussianCharacteristic, a]
    push_cast
    ring
  rw [hEq, Complex.norm_real, Real.norm_eq_abs]
  refine h.trans ?_
  rw [neg_sq]
  have hsq := pow_le_pow_left₀ ha hA 2
  refine hsq.trans ?_
  have hP : |t| ^ 4 ≤ |t| ^ 3 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) hT1
  rw [show (M * t ^ 2 / 2) ^ 2 = (M ^ 2 / 4) * |t| ^ 4 by rw [show |t| ^ 4 = (|t| ^ 2) ^ 2 by ring, sq_abs]; ring]
  exact mul_le_mul_of_nonneg_left hP (by positivity)

private theorem tendsto_truncatedProbeCharacteristic_error (W : Weights) {K : Set ℝ}
    (hK : IsCompact K) (hPos : K ⊆ Ioi 0) (u : ℝ) :
    Tendsto (fun p : ℕ × ℝ => ‖truncatedProbeCharacteristic W p.2 p.1 u -
      gaussianCharacteristic (rowVariance ((W.c / W.b) ^ 2) p.2) u‖)
      (atTop ×ˢ 𝓟 K) (𝓝 0) := by
  obtain ⟨C, hC, hTaylor⟩ := exists_centeredStepCharacteristic_error W hK hPos
  obtain ⟨m, hm, M, hM, hBounds⟩ := exists_variance_bounds W hK hPos
  obtain ⟨c, hc, hDamp⟩ := exists_norm_stepCharacteristic_le_gaussian W hK hPos
  let s (n : ℕ) := Real.sqrt (n : ℝ)
  let T (n : ℕ) := u / s n
  have hT : Tendsto T atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp tendsto_sqrt_nat_atTop).const_mul u
    simpa only [T, s, Function.comp_apply, div_eq_mul_inv, mul_zero] using h
  have hSmall : ∀ᶠ n in atTop, |T n| ≤ 1 ∧ |T n| ≤ Real.pi ∧ M * (T n) ^ 2 / 2 ≤ 1 := by
    have hAbs : Tendsto (fun n => |T n|) atTop (𝓝 0) := by simpa only [abs_zero] using hT.abs
    have h1 := hAbs.eventually_lt_const zero_lt_one
    have hp := hAbs.eventually_lt_const Real.pi_pos
    have hM' := ((hT.pow 2).const_mul M).div_const 2
    have hLim : M * (0 : ℝ) ^ 2 / 2 = 0 := by ring
    rw [hLim] at hM'
    exact (h1.and (hp.and (hM'.eventually_lt_const zero_lt_one))).mono fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩
  have hUpper : Tendsto (fun p : ℕ × ℝ => ((C + M ^ 2 / 4) * |u| ^ 3) / s p.1)
      (atTop ×ˢ 𝓟 K) (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_sqrt_nat_atTop.comp (Filter.tendsto_fst (f := atTop) (g := 𝓟 K)))).const_mul
      ((C + M ^ 2 / 4) * |u| ^ 3)
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper (Eventually.of_forall fun _ => norm_nonneg _) ?_
  apply eventually_prod_iff.mpr
  refine ⟨fun n => 0 < n ∧ (|T n| ≤ 1 ∧ |T n| ≤ Real.pi ∧ M * T n ^ 2 / 2 ≤ 1),
    (eventually_gt_atTop (0 : ℕ)).and hSmall, fun l => l ∈ K, mem_principal.mpr le_rfl, ?_⟩
  intro n hn l hl
  let ν := rowVariance ((W.c / W.b) ^ 2) l
  have hν : 0 < ν := hm.trans_le (hBounds l hl).1
  have hνM : ν ≤ M := (hBounds l hl).2
  have hS : 0 < s n := Real.sqrt_pos.mpr (by exact_mod_cast hn.1)
  have ht : |u| ≤ Real.pi * s n := by
    have h := hn.2.2.1
    change |u / s n| ≤ Real.pi at h
    rwa [abs_div, abs_of_pos hS, div_le_iff₀ hS] at h
  have ha : ‖centeredStepCharacteristic W l (T n)‖ ≤ 1 := by
    rw [norm_centeredStepCharacteristic]
    exact (hDamp l hl _ hn.2.2.1).trans (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hc.le (sq_nonneg (T n))]))
  have hb : ‖gaussianCharacteristic ν (T n)‖ ≤ 1 := by
    rw [gaussianCharacteristic_norm]
    apply Real.exp_le_one_iff.mpr
    nlinarith only [mul_nonneg hν.le (sq_nonneg (T n))]
  have hQ := norm_gaussian_sub_quadratic hν.le hνM hn.2.1 hn.2.2.2
  have hTaylor' := hTaylor l hl (T n)
  have hErr : ‖centeredStepCharacteristic W l (T n) - gaussianCharacteristic ν (T n)‖ ≤
      (C + M ^ 2 / 4) * |T n| ^ 3 := by
    let z : ℂ := 1 - (ν : ℂ) * (T n : ℂ) ^ 2 / 2
    have h := norm_sub_le (centeredStepCharacteristic W l (T n) - z) (gaussianCharacteristic ν (T n) - z)
    rw [sub_sub_sub_cancel_right] at h
    exact h.trans (by rw [add_mul]; exact add_le_add hTaylor' hQ)
  change ‖truncatedProbeCharacteristic W l n u - gaussianCharacteristic ν u‖ ≤ _
  rw [truncatedProbeCharacteristic, if_pos ht, ← gaussianCharacteristic_power (ν := ν) (u := u) hn.1]
  refine (norm_pow_sub_pow_le_mul _ _ ha hb n).trans ?_
  refine (mul_le_mul_of_nonneg_left hErr (Nat.cast_nonneg n)).trans_eq ?_
  change (n : ℝ) * ((C + M ^ 2 / 4) * |u / s n| ^ 3) = ((C + M ^ 2 / 4) * |u| ^ 3) / s n
  rw [abs_div, abs_of_pos hS, div_pow]
  have hSq : (s n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  rw [← hSq]
  field_simp [hS.ne']

private theorem tendsto_integral_probeCharacteristic_error (W : Weights) {K : Set ℝ}
    (hK : IsCompact K) (hPos : K ⊆ Ioi 0) :
    Tendsto (fun p : ℕ × ℝ => ∫ u : ℝ, ‖truncatedProbeCharacteristic W p.2 p.1 u -
      gaussianCharacteristic (rowVariance ((W.c / W.b) ^ 2) p.2) u‖)
      (atTop ×ˢ 𝓟 K) (𝓝 0) := by
  obtain ⟨m, hm, M, hM, hBounds⟩ := exists_variance_bounds W hK hPos
  obtain ⟨c, hc, hDamp⟩ := exists_norm_stepCharacteristic_le_gaussian W hK hPos
  let B (u : ℝ) := Real.exp (-c * u ^ 2) + Real.exp (-(m / 2) * u ^ 2)
  have hI : Integrable B := (integrable_exp_neg_mul_sq hc).add (integrable_exp_neg_mul_sq (half_pos hm))
  let F (p : ℕ × ℝ) (u : ℝ) := ‖truncatedProbeCharacteristic W p.2 p.1 u -
    gaussianCharacteristic (rowVariance ((W.c / W.b) ^ 2) p.2) u‖
  have hMeas : ∀ᶠ p in atTop ×ˢ 𝓟 K, AEStronglyMeasurable (F p) volume := by
    apply eventually_prod_iff.mpr
    refine ⟨fun _ => True, Eventually.of_forall fun _ => trivial, fun l => l ∈ K, mem_principal.mpr le_rfl, ?_⟩
    intro n _ l hl
    exact ((measurable_truncatedProbeCharacteristic W (hPos hl) n).sub
      (continuous_gaussianCharacteristic _).measurable).norm.aestronglyMeasurable
  have hBound : ∀ᶠ p in atTop ×ˢ 𝓟 K, ∀ᵐ u ∂volume, ‖F p u‖ ≤ B u := by
    apply eventually_prod_iff.mpr
    refine ⟨fun n => 0 < n, eventually_gt_atTop 0, fun l => l ∈ K, mem_principal.mpr le_rfl, ?_⟩
    intro n hn l hl
    apply ae_of_all
    intro u
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (norm_sub_le _ _).trans (add_le_add (norm_truncatedProbeCharacteristic_le W (hDamp l hl) hn u) ?_)
    rw [gaussianCharacteristic_norm]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (hBounds l hl).1 (sq_nonneg u)
    linarith only [h]
  have hLim : ∀ᵐ u ∂volume, Tendsto (fun p => F p u) (atTop ×ˢ 𝓟 K) (𝓝 ((0 : ℝ → ℝ) u)) :=
    ae_of_all _ fun u => tendsto_truncatedProbeCharacteristic_error W hK hPos u
  have h := tendsto_integral_filter_of_dominated_convergence B hMeas hBound hI hLim
  simpa only [Pi.zero_apply, integral_zero] using h

private theorem probeWave_pow (t x : ℝ) (n : ℕ) : (probeWave t x) ^ n = probeWave t ((n : ℝ) * x) := by
  simp only [probeWave, ← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  ring

private theorem probeWave_scale (t x ρ : ℝ) : probeWave (t * ρ) x = probeWave t (ρ * x) := by
  unfold probeWave
  push_cast
  congr 1
  ring

private theorem truncatedProbeCharacteristic_rescale (W : Weights) {lam : ℝ} (hl : 0 < lam)
    {n : ℕ} (hn : 0 < n) (d : ℕ) :
    let ρ := Real.sqrt (n : ℝ)
    let β := ((d : ℝ) - (n : ℝ) * stepMean W lam) / ρ
    (∫ u : ℝ, truncatedProbeCharacteristic W lam n u * probeWave u (-β)) =
      (ρ : ℂ) * ((2 * Real.pi : ℂ) * (endpointMass W lam n d : ℂ)) := by
  let ρ := Real.sqrt (n : ℝ)
  let v := stepMean W lam
  let β := ((d : ℝ) - (n : ℝ) * v) / ρ
  let f (u : ℝ) := (centeredStepCharacteristic W lam (u / ρ)) ^ n * probeWave u (-β)
  let A := Icc (-Real.pi * ρ) (Real.pi * ρ)
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hA (u : ℝ) : u ∈ A ↔ |u| ≤ Real.pi * ρ := by
    change (-Real.pi) * ρ ≤ u ∧ u ≤ Real.pi * ρ ↔ |u| ≤ Real.pi * ρ
    rw [neg_mul]
    exact abs_le.symm
  have hF : (fun u : ℝ => truncatedProbeCharacteristic W lam n u * probeWave u (-β)) = A.indicator f := by
    funext u
    by_cases h : u ∈ A
    · rw [truncatedProbeCharacteristic, if_pos ((hA u).mp h), indicator_of_mem h]
    · rw [truncatedProbeCharacteristic, if_neg (fun h' => h ((hA u).mpr h')), indicator_of_notMem h, zero_mul]
  change (∫ u : ℝ, truncatedProbeCharacteristic W lam n u * probeWave u (-β)) =
    (ρ : ℂ) * ((2 * Real.pi : ℂ) * (endpointMass W lam n d : ℂ))
  rw [hF, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc]
  have hP : -Real.pi * ρ ≤ Real.pi * ρ := mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) hρ.le
  rw [← intervalIntegral.integral_of_le hP]
  have hSub := intervalIntegral.smul_integral_comp_mul_right (a := -Real.pi) (b := Real.pi) f ρ
  rw [← hSub, Complex.real_smul]
  have hEq (t : ℝ) : f (t * ρ) = (stepCharacteristic W lam t) ^ n * probeWave t (-(d : ℝ)) := by
    have hβ : ρ * -β = -((d : ℝ) - (n : ℝ) * v) := by
      dsimp only [β]
      field_simp [hρ.ne']
    unfold f
    rw [mul_div_cancel_right₀ _ hρ.ne', centeredStepCharacteristic, mul_pow, probeWave_pow, probeWave_scale, hβ,
      mul_assoc, ← probeWave_add]
    congr 2
    change (n : ℝ) * -v + -((d : ℝ) - (n : ℝ) * v) = -(d : ℝ)
    ring
  rw [show (fun t : ℝ => f (t * ρ)) = fun t => (stepCharacteristic W lam t) ^ n * probeWave t (-(d : ℝ)) from funext hEq,
    endpointMass_fourier W hl n d]

/-- The Gaussian density with variance (ν). -/
def gaussianDensity (ν x : ℝ) : ℝ := Real.exp (-x ^ 2 / (2 * ν)) / Real.sqrt (2 * Real.pi * ν)

private theorem gaussianCharacteristic_fourier {ν : ℝ} (hν : 0 < ν) (β : ℝ) :
    (∫ u : ℝ, gaussianCharacteristic ν u * probeWave u (-β)) =
      (2 * Real.pi : ℂ) * (gaussianDensity ν β : ℂ) := by
  let b := ν / 2
  have hb : 0 < b := half_pos hν
  have hF := fourierIntegral_gaussian (b := (b : ℂ)) (by simpa only [Complex.ofReal_re] using hb) ((-β : ℝ) : ℂ)
  have hEq (u : ℝ) : gaussianCharacteristic ν u * probeWave u (-β) =
      Complex.exp (Complex.I * ((-β : ℝ) : ℂ) * (u : ℂ)) * Complex.exp (-(b : ℂ) * (u : ℂ) ^ 2) := by
    have hW : (u : ℂ) * Complex.I * ((-β : ℝ) : ℂ) = Complex.I * ((-β : ℝ) : ℂ) * (u : ℂ) := by ring
    have hG : ((-ν * u ^ 2 / 2 : ℝ) : ℂ) = -(b : ℂ) * (u : ℂ) ^ 2 := by
      dsimp only [b]
      push_cast
      ring
    rw [gaussianCharacteristic, Complex.ofReal_exp, probeWave, hW, hG, mul_comm]
  rw [show (fun u : ℝ => gaussianCharacteristic ν u * probeWave u (-β)) = _ from funext hEq, hF]
  have hBase : (Real.pi : ℂ) / (b : ℂ) = ((Real.pi / b : ℝ) : ℂ) := Complex.ofReal_div _ _ |>.symm
  rw [hBase, ← show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) from by norm_num,
    ← Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hb.le), ← Real.sqrt_eq_rpow]
  have hE : (-(((-β : ℝ) : ℂ) ^ 2) / (4 * (b : ℂ))) = ((-β ^ 2 / (2 * ν) : ℝ) : ℂ) := by
    dsimp only [b]
    push_cast
    ring
  rw [hE, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  have hS : Real.sqrt (Real.pi / b) = (2 * Real.pi) / Real.sqrt (2 * Real.pi * ν) := by
    have hPi2 : 0 < 2 * Real.pi := by positivity
    have hSπ : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr hPi2
    have hSν : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
    have hArg : Real.pi / b = (2 * Real.pi) / ν := by dsimp only [b]; ring
    rw [hArg, Real.sqrt_div hPi2.le, Real.sqrt_mul hPi2.le]
    field_simp [hSπ.ne', hSν.ne']
    exact Real.sq_sqrt hPi2.le
  rw [hS, gaussianDensity]
  push_cast
  ring

/-- Uniform local central limit theorem, simultaneously for all endpoints and all tilts
in any compact positive interval. The normalization uses the actual one-step variance. -/
theorem endpointMass_uniform_localLimit (W : Weights) {K : Set ℝ}
    (hK : IsCompact K) (hPos : K ⊆ Ioi 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ lam ∈ K, ∀ d : ℕ,
      |Real.sqrt (n : ℝ) * endpointMass W lam n d -
        gaussianDensity (rowVariance ((W.c / W.b) ^ 2) lam)
          (((d : ℝ) - (n : ℝ) * stepMean W lam) / Real.sqrt (n : ℝ))| < ε := by
  have h2π : 0 < 2 * Real.pi := by positivity
  have hP := tendsto_integral_probeCharacteristic_error W hK hPos
  have he := hP.eventually_lt_const (mul_pos h2π hε)
  obtain ⟨pa, ha, pb, hb, h⟩ := eventually_prod_iff.mp he
  have hN := ha.and (eventually_gt_atTop (0 : ℕ))
  rw [eventually_atTop] at hN
  obtain ⟨N, hN⟩ := hN
  obtain ⟨c, hc, hDamp⟩ := exists_norm_stepCharacteristic_le_gaussian W hK hPos
  refine ⟨N, ?_⟩
  intro n hn l hl d
  have hn0 : 0 < n := (hN n hn).2
  have hl0 : 0 < l := hPos hl
  have hl' : pb l := (mem_principal.mp hb) hl
  let ν := rowVariance ((W.c / W.b) ^ 2) l
  let ρ := Real.sqrt (n : ℝ)
  let β := ((d : ℝ) - (n : ℝ) * stepMean W l) / ρ
  have hν : 0 < ν := rowVariance_pos (pow_pos (div_pos W.c_pos W.b_pos) _) hl0
  let f := truncatedProbeCharacteristic W l n
  let g := gaussianCharacteristic ν
  let wave (u : ℝ) := probeWave u (-β)
  have hf := measurable_truncatedProbeCharacteristic W hl0 n
  have hg := (continuous_gaussianCharacteristic ν).measurable
  have hw : Continuous wave := by unfold wave probeWave; fun_prop
  have hfI : Integrable (fun u => f u * wave u) := by
    apply (integrable_exp_neg_mul_sq hc).mono' (hf.mul hw.measurable).aestronglyMeasurable
    exact ae_of_all _ fun u => by
      rw [Pi.mul_apply, norm_mul, norm_probeWave, mul_one]
      exact norm_truncatedProbeCharacteristic_le W (hDamp l hl) hn0 u
  have hgI : Integrable (fun u => g u * wave u) := by
    apply (integrable_exp_neg_mul_sq (half_pos hν)).mono' (hg.mul hw.measurable).aestronglyMeasurable
    exact ae_of_all _ fun u => by
      rw [Pi.mul_apply, norm_mul, norm_probeWave, mul_one, gaussianCharacteristic_norm]
      apply le_of_eq
      congr 1
      ring
  have he' := h (hN n hn).1 hl'
  change (∫ u, ‖f u - g u‖) < (2 * Real.pi) * ε at he'
  have hI (u : ℝ) : ‖f u * wave u - g u * wave u‖ = ‖f u - g u‖ := by
    rw [← sub_mul, norm_mul, norm_probeWave, mul_one]
  have hNorm : ‖(∫ u, f u * wave u) - (∫ u, g u * wave u)‖ ≤ ∫ u, ‖f u - g u‖ := by
    rw [← integral_sub hfI hgI]
    have h := norm_integral_le_integral_norm (μ := volume) (fun u => f u * wave u - g u * wave u)
    simpa only [hI] using h
  rw [truncatedProbeCharacteristic_rescale W hl0 hn0 d, gaussianCharacteristic_fourier hν β] at hNorm
  have heq : (ρ : ℂ) * ((2 * Real.pi : ℂ) * (endpointMass W l n d : ℂ)) -
      (2 * Real.pi : ℂ) * (gaussianDensity ν β : ℂ) =
      ((2 * Real.pi * (ρ * endpointMass W l n d - gaussianDensity ν β) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos h2π] at hNorm
  exact (mul_lt_mul_iff_right₀ h2π).mp (hNorm.trans_lt he')

theorem gaussianDensity_scale {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    Real.sqrt ν * gaussianDensity ν x = gaussianDensity 1 (x / Real.sqrt ν) := by
  have hS : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  have hPi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  unfold gaussianDensity
  rw [div_pow, Real.sq_sqrt hν.le, mul_one, mul_one, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
  have h : -(x ^ 2 / ν) / 2 = -x ^ 2 / (2 * ν) := by ring
  rw [h]
  field_simp [hS.ne', hPi.ne']

/-- The displacement centered and rescaled by the standard deviation of the sum. -/
def standardizedEndpoint (W : Weights) (lam : ℝ) (n d : ℕ) : ℝ :=
  (((d : ℝ) - (n : ℝ) * stepMean W lam) / Real.sqrt (n : ℝ)) /
    Real.sqrt (rowVariance ((W.c / W.b) ^ 2) lam)

def standardizedEndpointMass (W : Weights) (lam : ℝ) (n d : ℕ) : ℝ :=
  Real.sqrt (rowVariance ((W.c / W.b) ^ 2) lam) * (Real.sqrt (n : ℝ) * endpointMass W lam n d)

theorem endpointMass_uniform_standardized_localLimit (W : Weights) {K : Set ℝ}
    (hK : IsCompact K) (hPos : K ⊆ Ioi 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ lam ∈ K, ∀ d : ℕ,
      |standardizedEndpointMass W lam n d - gaussianDensity 1 (standardizedEndpoint W lam n d)| < ε := by
  obtain ⟨m, hm, M, hM, hB⟩ := exists_variance_bounds W hK hPos
  have hS : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  obtain ⟨N, hN⟩ := endpointMass_uniform_localLimit W hK hPos (div_pos hε hS)
  refine ⟨N, fun n hn l hl d => ?_⟩
  let ν := rowVariance ((W.c / W.b) ^ 2) l
  have hν : 0 < ν := hm.trans_le (hB l hl).1
  have hM' : Real.sqrt ν ≤ Real.sqrt M := Real.sqrt_le_sqrt (hB l hl).2
  have h := hN n hn l hl d
  unfold standardizedEndpointMass standardizedEndpoint
  rw [← gaussianDensity_scale hν, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg ν)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hM' (abs_nonneg _))
  rw [mul_comm]
  exact (lt_div_iff₀ hS).mp h

theorem tendsto_standardizedEndpointMass (W : Weights) {K : Set ℝ}
    (hK : IsCompact K) (hPos : K ⊆ Ioi 0)
    (lam : ℕ → ℝ) (n d : ℕ → ℕ) {x : ℝ}
    (hLam : ∀ᶠ j in atTop, lam j ∈ K) (hn : Tendsto n atTop atTop)
    (hx : Tendsto (fun j => standardizedEndpoint W (lam j) (n j) (d j)) atTop (𝓝 x)) :
    Tendsto (fun j => standardizedEndpointMass W (lam j) (n j) (d j)) atTop (𝓝 (gaussianDensity 1 x)) := by
  let f (j : ℕ) := standardizedEndpointMass W (lam j) (n j) (d j)
  let g (j : ℕ) := gaussianDensity 1 (standardizedEndpoint W (lam j) (n j) (d j))
  have hE : Tendsto (fun j => f j - g j) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := endpointMass_uniform_standardized_localLimit W hK hPos hε
    filter_upwards [hLam, hn.eventually_ge_atTop N] with j hj hjN
    simpa only [Real.dist_eq, sub_zero, f, g] using hN (n j) hjN (lam j) hj (d j)
  have hC : Continuous (gaussianDensity 1) := by unfold gaussianDensity; fun_prop
  have h := hE.add (hC.continuousAt.tendsto.comp hx)
  rw [zero_add] at h
  exact h.congr fun j => sub_add_cancel (f j) (g j)

end

end SixVertexJams.Probe

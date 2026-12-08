import SixVertexJams.KernelComparison
import SixVertexJams.ContinuousBoundaryFreeEnergy
import SixVertexJams.CurveAtTilt
import SixVertexJams.AnalyticDivision

/-!
# The continuous mean rejection transform

Substitutes the off-pole comparison of Lemma 3.8 into the exact finite
identity (2.33). The main term is filled at the pole.
-/

namespace SixVertexJams.Spectral

open Set Filter MeasureTheory
open scoped Topology BigOperators

noncomputable section

/-- The exponential rate in Theorem 3.10 for regimes D and C. -/
def continuousRejectionRate (P : Parameters) (lam k : ℝ) : ℝ :=
  BoundaryTransform.boundaryFreeEnergyCandidate P (continuousHReal P) (lam + k) -
  BoundaryTransform.boundaryFreeEnergyCandidate P (continuousHReal P) lam - k

/-- The pole-canceling leading factor in (3.13) for regimes D and C. -/
def continuousRejectionPrefactor (P : Parameters) (δ : ℝ) : ℝ :=
  if δ = 0 then 1 else FramedHankel.poleFactor P δ / continuousHReal P δ

/-- The real ratio (φ) on positive tilts. -/
def continuousPhiReal (P : Parameters) (z : ℝ) : ℝ :=
  continuousHReal P z / continuousHReal P (P.gammaPlus + z)

private theorem continuousPhi_eq_ofReal (P : Parameters) (z : ℝ) :
    Reference.continuousPhi P z = (continuousPhiReal P z : ℂ) := by
  rw [Reference.continuousPhi, ← Complex.ofReal_add, BoundaryTransform.continuousH_ofReal,
    BoundaryTransform.continuousH_ofReal, ← Complex.ofReal_div]
  rfl

private theorem continuousPhiReal_pos (P : Parameters) {z : ℝ} (hz : z ∈ Ioo 0 P.gammaMinus) :
    0 < continuousPhiReal P z :=
  div_pos (continuousHReal_pos P ⟨hz.1, by linarith [hz.2, P.gammaPlus_pos]⟩)
    (continuousHReal_pos P ⟨add_pos P.gammaPlus_pos hz.1, by linarith [hz.2]⟩)

private theorem continuousPhiReal_complement (P : Parameters) (z : ℝ) :
    continuousPhiReal P (P.gammaMinus - z) = (continuousPhiReal P z)⁻¹ := by
  have reflect (x : ℝ) : continuousHReal P (P.gammaMinus + P.gammaPlus - x) =
      continuousHReal P x := by
    unfold continuousHReal
    rw [mul_sub, Reference.kappa_mul_gamma_sum, Real.sin_pi_sub]
  unfold continuousPhiReal
  rw [show P.gammaMinus - z = P.gammaMinus + P.gammaPlus - (P.gammaPlus + z) by ring,
    reflect, show P.gammaPlus + (P.gammaMinus + P.gammaPlus - (P.gammaPlus + z)) =
      P.gammaMinus + P.gammaPlus - z by ring, reflect, inv_div]

private theorem growthBase_pos (P : Parameters) {z : ℝ} (hz : z ∈ Ioo 0 P.gammaMinus) :
    0 < BoundaryTransform.boundaryGrowthBase P (continuousHReal P) z := by
  have hStrip : z ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hz.1, hz.2⟩
  have hH : 0 < continuousHReal P P.gammaPlus :=
    continuousHReal_pos P ⟨P.gammaPlus_pos, by linarith [P.gammaMinus_pos]⟩
  unfold BoundaryTransform.boundaryGrowthBase
  exact mul_pos (div_pos (P.bAt_pos hStrip) P.b_pos)
    (div_pos (mul_pos hH (continuousHReal_pos P ⟨hz.1, by linarith [hz.2, P.gammaPlus_pos]⟩))
      (mul_pos (Inhomogeneous.sine_positive_shift P hz)
        (continuousHReal_pos P ⟨add_pos P.gammaPlus_pos hz.1, by linarith [hz.2]⟩)))

private theorem continuousRejectionRate_exp (P : Parameters) {lam k : ℝ}
    (hLam : 0 < lam) (hShift : 0 < lam + k) :
    let ξ := P.inverse (lam + k)
    let ζ := P.gammaMinus - P.inverse lam
    Real.exp (continuousRejectionRate P lam k) =
      (P.aAt ξ * P.aAt ζ / (sine P.regime ξ * sine P.regime ζ)) *
        (continuousPhiReal P ξ * continuousPhiReal P ζ) := by
  let x := P.inverse lam
  let ξ := P.inverse (lam + k)
  let ζ := P.gammaMinus - x
  let G := BoundaryTransform.boundaryGrowthBase P (continuousHReal P)
  have hx : x ∈ Ioo 0 P.gammaMinus := P.inverse_mem_open hLam
  have hξ : ξ ∈ Ioo 0 P.gammaMinus := P.inverse_mem_open hShift
  have hxS : x ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hx.1, hx.2⟩
  have hξS : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hξ.1, hξ.2⟩
  have hH : continuousHReal P P.gammaPlus ≠ 0 :=
    (continuousHReal_pos P ⟨P.gammaPlus_pos, by linarith [P.gammaMinus_pos]⟩).ne'
  have ht (z : ℝ) :
      BoundaryTransform.boundaryGrowthBase P (continuousHReal P) z =
        (P.bAt z / P.b) * (continuousHReal P P.gammaPlus / sine P.regime z) *
        continuousPhiReal P z := by
    unfold BoundaryTransform.boundaryGrowthBase continuousPhiReal
    ring
  have hExpK : Real.exp (-k) =
      (P.aAt ξ / P.bAt ξ) / (P.aAt x / P.bAt x) := by
    rw [P.aAt_div_bAt hξS, P.aAt_div_bAt hxS, P.tilt_inverse hShift.le, P.tilt_inverse hLam.le,
      mul_div_mul_left _ _ (div_ne_zero P.a_pos.ne' P.b_pos.ne'), ← Real.exp_sub]
    congr 1
    ring
  have hAx : P.aAt ζ = sine P.regime x := by simp [ζ, Parameters.aAt]
  have hAz : sine P.regime ζ = P.aAt x := rfl
  change Real.exp (Real.log (G ξ) - Real.log (G x) - k) =
    (P.aAt ξ * P.aAt ζ / (sine P.regime ξ * sine P.regime ζ)) *
      (continuousPhiReal P ξ * continuousPhiReal P ζ)
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log (growthBase_pos P hξ),
    Real.exp_log (growthBase_pos P hx), div_eq_mul_inv _ (Real.exp k), ← Real.exp_neg,
    hExpK, ht ξ, ht x,
    hAx, hAz, continuousPhiReal_complement]
  have hF := (continuousPhiReal_pos P hx).ne'
  have hS := (Inhomogeneous.sine_positive_shift P hx).ne'
  have hS' := (Inhomogeneous.sine_positive_shift P hξ).ne'
  field_simp [hH, hF, hS, hS', P.b_pos.ne', (P.bAt_pos hxS).ne', (P.bAt_pos hξS).ne',
    (P.aAt_pos hxS).ne']

private theorem rejectionKernel_eq_real (P : Parameters) (n : ℕ) (ξ ζ : ℝ) :
    Reference.continuousRejectionKernel P n ξ ζ =
      (continuousPhiReal P ξ * continuousPhiReal P ζ) ^ n *
        (-1 / continuousHReal P (ξ + ζ - P.gammaMinus)) := by
  have h := Reference.continuousKernel_at_pole_shift P ((ξ + ζ - P.gammaMinus : ℝ) : ℂ)
  rw [show (P.gammaMinus : ℂ) + ((ξ + ζ - P.gammaMinus : ℝ) : ℂ) =
    (ξ : ℂ) + (ζ : ℂ) by push_cast; ring, BoundaryTransform.continuousH_ofReal] at h
  unfold Reference.continuousRejectionKernel
  rw [continuousPhi_eq_ofReal, continuousPhi_eq_ofReal, h]
  have hCast : (-1 / (continuousHReal P (ξ + ζ - P.gammaMinus) : ℂ)) =
      ((-1 / continuousHReal P (ξ + ζ - P.gammaMinus) : ℝ) : ℂ) := by push_cast; rfl
  rw [hCast, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]

theorem kernelRemainder_eq_Inhomogeneous (P : Parameters) (n : ℕ) (ξ ζ : ℝ) :
    kernelRemainder P n ξ ζ =
      P.kernel (ξ + ζ) - Inhomogeneous.orthogonalLaplaceSum P n ξ ζ := by
  unfold kernelRemainder Inhomogeneous.orthogonalLaplaceSum
  rw [← Fin.sum_univ_eq_sum_range (fun j => orthogonalLaplace P j ξ *
    orthogonalLaplace P j ζ / FramedHankel.monicOrthogonalNorm P j) n]
  rfl

private theorem abs_poleFactor_le (P : Parameters) (h : P.regime ≠ .antiferroelectric)
    {d : ℝ} (hd : |d| < P.gammaMinus) :
    |FramedHankel.poleFactor P d| ≤ (1 + (2 * P.gammaMinus + P.gammaPlus)) / P.c * |d| := by
  have hC := P.c_pos
  unfold FramedHankel.poleFactor
  rw [abs_div, abs_mul, abs_of_pos hC, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hC.le
  have hFactor : 0 ≤ |d| := abs_nonneg _
  cases hr : P.regime with
  | antiferroelectric => exact False.elim (h hr)
  | critical =>
    simp only [sine, id_eq]
    rw [mul_comm |d|]
    exact mul_le_mul_of_nonneg_right (by
      calc
        _ ≤ |P.gammaMinus + P.gammaPlus| + |d| := abs_add_le _ _
        _ ≤ _ := by rw [abs_of_pos (add_pos P.gammaMinus_pos P.gammaPlus_pos)]; linarith) hFactor
  | disordered =>
    simp only [sine]
    have hS : |Real.sin d| ≤ |d| := Real.abs_sin_le_abs
    have hBound : |Real.sin (P.gammaMinus + P.gammaPlus + d)| ≤ 1 := Real.abs_sin_le_one _
    have := mul_le_mul hS hBound (abs_nonneg _) hFactor
    exact (by simpa only [mul_one] using this : _ ≤ |d|).trans
      (le_mul_of_one_le_left hFactor (by linarith [P.gammaMinus_pos, P.gammaPlus_pos]))

/-- The quantitative estimate (3.13) in the continuous regimes, uniformly
for the two spectral arguments in a compact subset of the positive strip. -/
theorem continuous_meanRejection_estimate (P : Parameters) (hr : P.regime ≠ .antiferroelectric)
    (S : Set ℝ) (hS : IsCompact S) (hSub : S ⊆ Ioo 0 P.gammaMinus) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (lam k : ℝ), 0 < lam → 0 < lam + k →
      P.inverse (lam + k) ∈ S → P.gammaMinus - P.inverse lam ∈ S →
      |Real.exp (-(n + 1 : ℝ) * continuousRejectionRate P lam k) *
        Probe.meanRejectionTransform P.weights n lam k -
        continuousRejectionPrefactor P (P.inverse (lam + k) - P.inverse lam)| ≤
        (C / (n + 1 : ℝ)) * |P.inverse (lam + k) - P.inverse lam| := by
  obtain ⟨C, hC, hBound⟩ := Reference.continuousKernel_comparison_bound P hr S hS hSub
  let D := (1 + (2 * P.gammaMinus + P.gammaPlus)) / P.c
  have hD : 0 < D := by unfold D; exact div_pos (by linarith [P.gammaMinus_pos, P.gammaPlus_pos]) P.c_pos
  refine ⟨D * C, mul_pos hD hC, fun n lam k hLam hLamK hξS hζS => ?_⟩
  let ξ := P.inverse (lam + k)
  let ζ := P.gammaMinus - P.inverse lam
  let δ := ξ + ζ - P.gammaMinus
  have hδ : P.inverse (lam + k) - P.inverse lam = δ := by dsimp [δ, ξ, ζ]; ring
  rw [hδ]
  by_cases hZero : δ = 0
  · have hξeq : ξ = P.inverse lam := by unfold δ ζ at hZero; linarith
    have hkeq := congrArg P.tilt hξeq
    rw [show P.tilt ξ = lam + k from P.tilt_inverse hLamK.le, P.tilt_inverse hLam.le] at hkeq
    have hk0 : k = 0 := by linarith
    have hMean : Probe.meanRejectionTransform P.weights n lam k = 1 := by
      subst k
      simp [Probe.meanRejectionTransform, Probe.expRejectionTransform, Probe.sum_markMass,
        Probe.sum_cappedWalkMass P.weights hLam, Configuration.sum_probability]
    have hRate : continuousRejectionRate P lam k = 0 := by simp [continuousRejectionRate, hk0]
    rw [hMean, hRate, hZero]
    simp [continuousRejectionPrefactor]
  have hξ : ξ ∈ Ioo 0 P.gammaMinus := hSub hξS
  have hζ : ζ ∈ Ioo 0 P.gammaMinus := hSub hζS
  have hOff : ξ + ζ ≠ P.gammaMinus := by
    intro h
    exact hZero (sub_eq_zero.mpr h)
  have hδBound : |δ| < P.gammaMinus := by
    rw [abs_lt]
    constructor <;> linarith [hξ.1, hξ.2, hζ.1, hζ.2]
  let B := continuousPhiReal P ξ * continuousPhiReal P ζ
  let A := P.aAt ξ * P.aAt ζ / (sine P.regime ξ * sine P.regime ζ)
  let d := FramedHankel.poleFactor P δ
  let K := kernelRemainder P (n + 1) ξ ζ
  let R := Reference.continuousRejectionKernel P (n + 1) ξ ζ
  let Ψ := continuousRejectionRate P lam k
  have hExp : Real.exp Ψ = A * B := continuousRejectionRate_exp P hLam hLamK
  have hB : 0 < B := mul_pos (continuousPhiReal_pos P hξ) (continuousPhiReal_pos P hζ)
  have hA : 0 < A := pos_of_mul_pos_left (hExp ▸ Real.exp_pos Ψ) hB.le
  have hBn : 0 < B ^ (n + 1) := pow_pos hB _
  have hAn : 0 < A ^ (n + 1) := pow_pos hA _
  have hScale : Real.exp (-(n + 1 : ℝ) * Ψ) * A ^ (n + 1) =
      (B ^ (n + 1))⁻¹ := by
    rw [show -(n + 1 : ℝ) * Ψ = ((n + 1 : ℕ) : ℝ) * (-Ψ) by push_cast; ring,
      Real.exp_nat_mul, Real.exp_neg, hExp, inv_pow, mul_pow]
    field_simp [hAn.ne', hBn.ne']
  have hL : |K - R| ≤ (C / (n + 1 : ℝ)) * B ^ (n + 1) := by
    have h := hBound (n + 1) (Nat.succ_pos n) ξ hξS ζ hζS hOff
    have hAbsξ : |continuousPhiReal P ξ| = continuousPhiReal P ξ :=
      abs_of_pos (continuousPhiReal_pos P hξ)
    have hAbsζ : |continuousPhiReal P ζ| = continuousPhiReal P ζ :=
      abs_of_pos (continuousPhiReal_pos P hζ)
    simp only [continuousPhi_eq_ofReal, Complex.norm_real, Real.norm_eq_abs, hAbsξ,
      hAbsζ, Nat.cast_add, Nat.cast_one] at h
    exact h
  have hMean : Probe.meanRejectionTransform P.weights n lam k =
      A ^ (n + 1) * (-d * K) := by
    rw [Inhomogeneous.meanRejectionTransform_eq_laplaceKernel P n hLam hLamK hOff]
    rw [show K = _ from kernelRemainder_eq_Inhomogeneous P (n + 1) ξ ζ]
  have hPref : continuousRejectionPrefactor P δ = (B ^ (n + 1))⁻¹ * (-d * R) := by
    rw [continuousRejectionPrefactor, if_neg hZero]
    unfold R
    rw [rejectionKernel_eq_real]
    change d / continuousHReal P δ = (B ^ (n + 1))⁻¹ *
      (-d * (B ^ (n + 1) * (-1 / continuousHReal P δ)))
    calc
      _ = ((B ^ (n + 1))⁻¹ * B ^ (n + 1)) * (d / continuousHReal P δ) := by
        rw [inv_mul_cancel₀ hBn.ne', one_mul]
      _ = _ := by ring
  change |Real.exp (-(n + 1 : ℝ) * Ψ) * Probe.meanRejectionTransform P.weights n lam k -
      continuousRejectionPrefactor P δ| ≤ ((D * C) / (n + 1 : ℝ)) * |δ|
  rw [hMean, ← mul_assoc, hScale, hPref]
  rw [show (B ^ (n + 1))⁻¹ * (-d * K) - (B ^ (n + 1))⁻¹ * (-d * R) =
    ((B ^ (n + 1))⁻¹ * (-d)) * (K - R) by ring, abs_mul, abs_mul, abs_neg,
    abs_of_pos (inv_pos.mpr hBn)]
  calc
    _ ≤ (B ^ (n + 1))⁻¹ * |d| * ((C / (n + 1 : ℝ)) * B ^ (n + 1)) :=
      mul_le_mul_of_nonneg_left hL (mul_nonneg (inv_pos.mpr hBn).le (abs_nonneg _))
    _ = (C / (n + 1 : ℝ)) * |d| := by field_simp [hBn.ne']
    _ ≤ (C / (n + 1 : ℝ)) * (D * |δ|) :=
      mul_le_mul_of_nonneg_left (abs_poleFactor_le P hr hδBound) (by positivity)
    _ = _ := by ring

theorem poleFactor_hasDerivAt_zero (P : Parameters) :
    HasDerivAt (FramedHankel.poleFactor P) 1 0 := by
  let S := P.gammaMinus + P.gammaPlus
  have hShift : HasDerivAt (fun x => sine P.regime (S + x)) (cosine P.regime S) 0 := by
    simpa only [Function.comp_def, add_zero, mul_one] using
      (hasDerivAt_sine P.regime (S + 0)).comp 0 ((hasDerivAt_id' (0 : ℝ)).const_add S)
  have hC := ((hasDerivAt_sine P.regime 0).fun_mul hShift).div_const P.c
  have h0 : cosine P.regime 0 = 1 := by cases P.regime <;> simp [cosine]
  simpa only [FramedHankel.poleFactor, h0, sine_zero, zero_mul, one_mul, add_zero,
    Function.comp_apply, show sine P.regime S = P.c from rfl, div_self P.c_pos.ne'] using! hC

theorem analyticAt_continuousRejectionPrefactor_zero (P : Parameters) :
    AnalyticAt ℝ (continuousRejectionPrefactor P) 0 := by
  have hD : AnalyticAt ℝ (FramedHankel.poleFactor P) 0 := by
    unfold FramedHankel.poleFactor
    exact ((Reference.analyticAt_spectralSine P.regime 0).mul
      ((Reference.analyticAt_spectralSine P.regime _).comp (analyticAt_const.add analyticAt_id))).div
      analyticAt_const P.c_pos.ne'
  have hH : AnalyticAt ℝ (continuousHReal P) 0 := by
    unfold continuousHReal
    exact (Real.analyticAt_sin.comp (analyticAt_const.mul analyticAt_id)).div
      analyticAt_const (Reference.kappa_pos P).ne'
  have hdH : HasDerivAt (continuousHReal P) 1 0 := by
    simpa only [mul_zero, Real.cos_zero] using continuousHReal_hasDerivAt P 0
  simpa only [one_div, inv_one, continuousRejectionPrefactor] using! analyticAt_filledQuotient hD hH
    (by simp [FramedHankel.poleFactor]) (by simp [continuousHReal])
    (poleFactor_hasDerivAt_zero P) hdH one_ne_zero one_ne_zero

private theorem continuousHReal_odd (P : Parameters) (d : ℝ) :
    continuousHReal P (-d) = -continuousHReal P d := by
  simp [continuousHReal, Real.sin_neg, neg_div]

theorem continuousRejectionPrefactor_pos (P : Parameters)
    (hr : P.regime ≠ .antiferroelectric) {d : ℝ} (hd : |d| < P.gammaMinus) :
    0 < continuousRejectionPrefactor P d := by
  rcases lt_trichotomy d 0 with h | rfl | h
  · have hp := abs_lt.mp hd
    have hS : 0 < sine P.regime (-d) :=
      Inhomogeneous.sine_positive_shift P ⟨neg_pos.mpr h, by linarith [hp.1]⟩
    have hH : 0 < continuousHReal P (-d) :=
      continuousHReal_pos P ⟨neg_pos.mpr h, by linarith [hp.1, P.gammaPlus_pos]⟩
    rw [sine_neg] at hS
    rw [continuousHReal_odd] at hH
    have hB : 0 < sine P.regime (P.gammaMinus + P.gammaPlus + d) := by
      cases hReg : P.regime with
      | antiferroelectric => exact False.elim (hr hReg)
      | critical => simpa [sine] using (show 0 < P.gammaMinus + P.gammaPlus + d by
          linarith [hp.1, P.gammaPlus_pos])
      | disordered =>
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hp.1, P.gammaPlus_pos])
          (by linarith [P.gammaSum_lt_pi hReg])
    rw [continuousRejectionPrefactor, if_neg h.ne, FramedHankel.poleFactor]
    exact div_pos_of_neg_of_neg (div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_pos.mp hS) hB) P.c_pos) (neg_pos.mp hH)
  · simp [continuousRejectionPrefactor]
  · have hp := abs_lt.mp hd
    have hS : 0 < sine P.regime d := Inhomogeneous.sine_positive_shift P ⟨h, hp.2⟩
    have hH : 0 < continuousHReal P d :=
      continuousHReal_pos P ⟨h, by linarith [hp.2, P.gammaPlus_pos]⟩
    have hB : 0 < sine P.regime (P.gammaMinus + P.gammaPlus + d) := by
      cases hReg : P.regime with
      | antiferroelectric => exact False.elim (hr hReg)
      | critical => simpa [sine] using (show 0 < P.gammaMinus + P.gammaPlus + d by
          linarith [P.gammaMinus_pos, P.gammaPlus_pos])
      | disordered =>
        have hMax := le_max_left P.gammaMinus P.gammaPlus
        have hP := P.disordered_range hReg
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith [P.gammaMinus_pos, P.gammaPlus_pos])
          (by linarith [hp.2])
    rw [continuousRejectionPrefactor, if_neg h.ne', FramedHankel.poleFactor]
    exact div_pos (div_pos (mul_pos hS hB) P.c_pos) hH

end

end SixVertexJams.Spectral

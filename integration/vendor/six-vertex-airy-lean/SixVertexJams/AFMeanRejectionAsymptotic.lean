import SixVertexJams.AFBoundaryFreeEnergy
import SixVertexJams.MeanRejectionAsymptotic

/-!
# The antiferroelectric mean rejection transform

The signed, pole-canceling form of (3.13), including the positive theta
factor and the relative estimate at the freezing line.
-/

open Set Filter
open scoped Topology

namespace SixVertexJams.Spectral

noncomputable section

open BoundaryTransform Reference

/-- The exponential rate in Theorem 3.10 for regime AF. -/
def afRejectionRate (P : Parameters) (lam k : ℝ) : ℝ :=
  boundaryFreeEnergyCandidate P (afHReal P) (lam + k) -
  boundaryFreeEnergyCandidate P (afHReal P) lam - k

/-- The removable pole factor in (3.13), excluding the theta multiplier. -/
def afRejectionPrefactor (P : Parameters) (δ : ℝ) : ℝ :=
  if δ = 0 then 1 else FramedHankel.poleFactor P δ / afHReal P δ

/-- The leading real factor, with the degree index of the square. -/
def afRejectionLeading (P : Parameters) (N : ℕ) (δ : ℝ) : ℝ :=
  afRejectionPrefactor P δ * afThetaReal P N δ

def afPhiReal (P : Parameters) (ξ : ℝ) : ℝ :=
  afHReal P ξ / afHReal P (P.gammaPlus + ξ)

theorem afPhi_eq_ofReal (P : Parameters) (ξ : ℝ) :
    afPhi P (ξ : ℂ) = (afPhiReal P ξ : ℂ) :=
  afPhi_ofReal P ξ

theorem afPhiReal_pos (P : Parameters) {ξ : ℝ} (hξ : ξ ∈ Ioo (0 : ℝ) P.gammaMinus) :
    0 < afPhiReal P ξ := by
  have h := afPhi_re_pos P hξ
  rwa [afPhi_eq_ofReal, Complex.ofReal_re] at h

theorem afHReal_reflect (P : Parameters) (x : ℝ) :
    afHReal P (P.gammaMinus + P.gammaPlus - x) = afHReal P x := by
  have h := congrArg Complex.re (afH_reflect P (x : ℂ))
  have hArg : (2 : ℂ) * (gamma P : ℂ) - (x : ℂ) =
      ((P.gammaMinus + P.gammaPlus - x : ℝ) : ℂ) := by
    have hP : (2 : ℂ) * (gamma P : ℂ) = (P.gammaMinus : ℂ) + (P.gammaPlus : ℂ) := by
      exact_mod_cast two_mul_gamma P
    rw [hP]
    push_cast
    rfl
  rw [hArg] at h
  exact h

theorem afPhiReal_complement (P : Parameters) (ξ : ℝ) :
    afPhiReal P (P.gammaMinus - ξ) = (afPhiReal P ξ)⁻¹ := by
  unfold afPhiReal
  rw [show P.gammaMinus - ξ = P.gammaMinus + P.gammaPlus - (P.gammaPlus + ξ) by ring,
    afHReal_reflect,
    show P.gammaPlus + (P.gammaMinus + P.gammaPlus - (P.gammaPlus + ξ)) =
      P.gammaMinus + P.gammaPlus - ξ by ring, afHReal_reflect, inv_div]

private theorem af_growthBase_pos (P : Parameters) {z : ℝ} (hz : z ∈ Ioo 0 P.gammaMinus) :
    0 < boundaryGrowthBase P (afHReal P) z := by
  have hStrip : z ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hz.1, hz.2⟩
  have hH : 0 < afHReal P P.gammaPlus :=
    afHReal_pos P ⟨P.gammaPlus_pos, by linarith [P.gammaMinus_pos]⟩
  unfold boundaryGrowthBase
  exact mul_pos (div_pos (P.bAt_pos hStrip) P.b_pos)
    (div_pos (mul_pos hH (afHReal_pos P ⟨hz.1, by linarith [hz.2, P.gammaPlus_pos]⟩))
      (mul_pos (Inhomogeneous.sine_positive_shift P hz)
        (afHReal_pos P ⟨add_pos P.gammaPlus_pos hz.1, by linarith [hz.2]⟩)))

private theorem afRejectionRate_exp (P : Parameters) {lam k : ℝ}
    (hLam : 0 < lam) (hShift : 0 < lam + k) :
    let ξ := P.inverse (lam + k)
    let ζ := P.gammaMinus - P.inverse lam
    Real.exp (afRejectionRate P lam k) =
      (P.aAt ξ * P.aAt ζ / (sine P.regime ξ * sine P.regime ζ)) *
        (afPhiReal P ξ * afPhiReal P ζ) := by
  let x := P.inverse lam
  let ξ := P.inverse (lam + k)
  let ζ := P.gammaMinus - x
  let G := BoundaryTransform.boundaryGrowthBase P (afHReal P)
  have hx : x ∈ Ioo 0 P.gammaMinus := P.inverse_mem_open hLam
  have hξ : ξ ∈ Ioo 0 P.gammaMinus := P.inverse_mem_open hShift
  have hxS : x ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hx.1, hx.2⟩
  have hξS : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hξ.1, hξ.2⟩
  have hH : afHReal P P.gammaPlus ≠ 0 :=
    (afHReal_pos P ⟨P.gammaPlus_pos, by linarith [P.gammaMinus_pos]⟩).ne'
  have ht (z : ℝ) :
      BoundaryTransform.boundaryGrowthBase P (afHReal P) z =
        (P.bAt z / P.b) * (afHReal P P.gammaPlus / sine P.regime z) *
        afPhiReal P z := by
    unfold BoundaryTransform.boundaryGrowthBase afPhiReal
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
      (afPhiReal P ξ * afPhiReal P ζ)
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log (af_growthBase_pos P hξ),
    Real.exp_log (af_growthBase_pos P hx), div_eq_mul_inv _ (Real.exp k), ← Real.exp_neg,
    hExpK, ht ξ, ht x,
    hAx, hAz, afPhiReal_complement]
  have hF := (afPhiReal_pos P hx).ne'
  have hS := (Inhomogeneous.sine_positive_shift P hx).ne'
  have hS' := (Inhomogeneous.sine_positive_shift P hξ).ne'
  field_simp [hH, hF, hS, hS', P.b_pos.ne', (P.bAt_pos hxS).ne', (P.bAt_pos hξS).ne',
    (P.aAt_pos hxS).ne']

theorem afThetaReal_cast (P : Parameters) (n : ℕ) (ξ : ℝ) :
    (afThetaReal P n ξ : ℂ) = afTheta P n (ξ : ℂ) := by
  rw [afThetaReal_eq_ratio, Complex.ofReal_div, thetaFourProduct_ofReal_re,
    thetaFourProduct_ofReal_re]
  unfold afTheta
  push_cast
  rfl
where
  thetaFourProduct_ofReal_re (P : Parameters) (x : ℝ) :
      ((thetaFourProduct P (x : ℂ)).re : ℂ) = thetaFourProduct P (x : ℂ) := by
    rw [thetaFourProduct_real, Complex.ofReal_re]

theorem af_rejectionKernel_eq_real (P : Parameters) (h : P.regime = .antiferroelectric)
    (n : ℕ) (ξ ζ : ℝ) :
    (afKernelSystem P h).rejectionKernel n ξ ζ =
      (afPhiReal P ξ * afPhiReal P ζ) ^ n *
        (-afThetaReal P n (ξ + ζ - P.gammaMinus) / afHReal P (ξ + ζ - P.gammaMinus)) := by
  have hPole := afK_pole_shift P n ((ξ + ζ - P.gammaMinus : ℝ) : ℂ)
  rw [show (P.gammaMinus : ℂ) + ((ξ + ζ - P.gammaMinus : ℝ) : ℂ) = (ξ : ℂ) + (ζ : ℂ) by
    push_cast; ring] at hPole
  change ((afPhi P (ξ : ℂ) * afPhi P (ζ : ℂ)) ^ n * afK P n ((ξ : ℂ) + (ζ : ℂ))).re = _
  rw [afPhi_eq_ofReal, afPhi_eq_ofReal, hPole, ← afThetaReal_cast,
    ← afH_ofReal_re P (ξ + ζ - P.gammaMinus), ← Complex.ofReal_neg,
    ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

private theorem abs_poleFactor_af_le (P : Parameters) (hr : P.regime = .antiferroelectric)
    {d : ℝ} (hd : |d| < P.gammaMinus) :
    |FramedHankel.poleFactor P d| ≤
      (Real.cosh P.gammaMinus * Real.sinh (2 * P.gammaMinus + P.gammaPlus) / P.c) * |d| := by
  have hS : Real.sinh |d| ≤ Real.cosh P.gammaMinus * |d| := by
    by_cases hd0 : |d| = 0
    · simp [hd0]
    have hPos := lt_of_le_of_ne (abs_nonneg d) (Ne.symm hd0)
    obtain ⟨t, ht, htEq⟩ := exists_deriv_eq_slope Real.sinh hPos
      Real.continuous_sinh.continuousOn
      (fun x _ => (Real.hasDerivAt_sinh x).differentiableAt.differentiableWithinAt)
    rw [Real.deriv_sinh, Real.sinh_zero, sub_zero, sub_zero] at htEq
    apply (div_le_iff₀ hPos).mp
    rw [← htEq, Real.cosh_le_cosh, abs_of_pos ht.1, abs_of_pos P.gammaMinus_pos]
    exact ht.2.le.trans hd.le
  have hQ : 0 < P.gammaMinus + P.gammaPlus + d := by
    linarith [(abs_lt.mp hd).1, P.gammaPlus_pos]
  have hU : Real.sinh (P.gammaMinus + P.gammaPlus + d) ≤ Real.sinh (2 * P.gammaMinus + P.gammaPlus) :=
    Real.sinh_strictMono.monotone (by linarith [(abs_lt.mp hd).2])
  unfold FramedHankel.poleFactor
  rw [hr]
  change |Real.sinh d * Real.sinh (P.gammaMinus + P.gammaPlus + d) / P.c| ≤ _
  rw [abs_div, abs_mul, Real.abs_sinh, abs_of_pos (Real.sinh_pos_iff.mpr hQ), abs_of_pos P.c_pos]
  calc
    _ ≤ ((Real.cosh P.gammaMinus * |d|) * Real.sinh (2 * P.gammaMinus + P.gammaPlus)) / P.c :=
      div_le_div_of_nonneg_right (mul_le_mul hS hU (Real.sinh_pos_iff.mpr hQ).le (by positivity)) P.c_pos.le
    _ = _ := by ring

theorem afRejectionPrefactor_pos (P : Parameters) (hr : P.regime = .antiferroelectric)
    {d : ℝ} (hd : |d| < P.gammaMinus) :
    0 < afRejectionPrefactor P d := by
  have hQ : 0 < P.gammaMinus + P.gammaPlus + d := by
    linarith [(abs_lt.mp hd).1, P.gammaPlus_pos]
  have hH {x : ℝ} (hx : 0 < x) (hx' : x < P.gammaMinus) : 0 < afHReal P x :=
    afHReal_pos P ⟨hx, by linarith [P.gammaPlus_pos]⟩
  have hOdd : afHReal P (-d) = -afHReal P d := by simp [afHReal, afH_neg]
  rcases lt_trichotomy d 0 with h | rfl | h
  · have hN : afHReal P d < 0 := by
      have h := hH (neg_pos.mpr h) (by linarith [(abs_lt.mp hd).1])
      rw [hOdd] at h
      linarith
    rw [afRejectionPrefactor, if_neg h.ne, FramedHankel.poleFactor, hr]
    change 0 < (Real.sinh d * Real.sinh (P.gammaMinus + P.gammaPlus + d) / P.c) / afHReal P d
    exact div_pos_of_neg_of_neg (div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (Real.sinh_neg_iff.mpr h) (Real.sinh_pos_iff.mpr hQ)) P.c_pos) hN
  · simp [afRejectionPrefactor]
  · rw [afRejectionPrefactor, if_neg h.ne', FramedHankel.poleFactor, hr]
    change 0 < (Real.sinh d * Real.sinh (P.gammaMinus + P.gammaPlus + d) / P.c) / afHReal P d
    exact div_pos (div_pos (mul_pos (Real.sinh_pos_iff.mpr h)
      (Real.sinh_pos_iff.mpr hQ)) P.c_pos) (hH h (abs_lt.mp hd).2)

theorem analyticAt_afRejectionPrefactor_zero (P : Parameters) : AnalyticAt ℝ (afRejectionPrefactor P) 0 := by
  have hD : AnalyticAt ℝ (FramedHankel.poleFactor P) 0 := by
    unfold FramedHankel.poleFactor
    exact ((Reference.analyticAt_spectralSine P.regime 0).mul
      ((Reference.analyticAt_spectralSine P.regime _).comp (analyticAt_const.add analyticAt_id))).div
      analyticAt_const P.c_pos.ne'
  simpa only [one_div, inv_one, afRejectionPrefactor] using! analyticAt_filledQuotient hD
    (analyticAt_afHReal P 0) (by simp [FramedHankel.poleFactor])
    (by simp [afHReal, afH_zero]) (poleFactor_hasDerivAt_zero P) (afHReal_hasDerivAt_zero P)
    one_ne_zero one_ne_zero

theorem afRejectionLeading_zero (P : Parameters) (n : ℕ) :
    afRejectionLeading P n 0 = 1 := by
  simp [afRejectionLeading, afRejectionPrefactor, afThetaReal, afTheta_zero]

theorem afRejectionLeading_pos (P : Parameters) (hr : P.regime = .antiferroelectric)
    (n : ℕ) {d : ℝ} (hd : |d| < P.gammaMinus) :
    0 < afRejectionLeading P n d := by
  obtain ⟨lo, hi, hLo, hBounds⟩ := afThetaReal_uniform_bounds P
  exact mul_pos (afRejectionPrefactor_pos P hr hd) (hLo.trans_le (hBounds n d).1)

/-- The quantitative estimate (3.13) in regime AF, uniformly
for the two spectral arguments in a compact subset of the positive strip. -/
theorem af_meanRejection_estimate (P : Parameters) (hr : P.regime = .antiferroelectric)
    (S : Set ℝ) (hS : IsCompact S) (hSub : S ⊆ Ioo 0 P.gammaMinus) :
    ∃ C > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ (n : ℕ) (lam k : ℝ), 0 < lam → 0 < lam + k →
      P.inverse (lam + k) ∈ S → P.gammaMinus - P.inverse lam ∈ S →
      |Real.exp (-(n + 1 : ℝ) * afRejectionRate P lam k) *
        Probe.meanRejectionTransform P.weights n lam k -
        afRejectionLeading P (n + 1) (P.inverse (lam + k) - P.inverse lam)| ≤
        (C * r ^ (2 * (n + 1))) * |P.inverse (lam + k) - P.inverse lam| := by
  obtain ⟨C, hC, r, hrange, hBound⟩ := af_kernel_comparison P hr S hS hSub
  let D := Real.cosh P.gammaMinus * Real.sinh (2 * P.gammaMinus + P.gammaPlus) / P.c
  have hD : 0 < D := div_pos (mul_pos (Real.cosh_pos _)
    (Real.sinh_pos_iff.mpr (by linarith [P.gammaMinus_pos, P.gammaPlus_pos]))) P.c_pos
  refine ⟨D * C, mul_pos hD hC, r, hrange, fun n lam k hLam hLamK hξS hζS => ?_⟩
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
    have hRate : afRejectionRate P lam k = 0 := by simp [afRejectionRate, hk0]
    rw [hMean, hRate, hZero]
    simp [afRejectionLeading_zero]
  have hξ : ξ ∈ Ioo 0 P.gammaMinus := hSub hξS
  have hζ : ζ ∈ Ioo 0 P.gammaMinus := hSub hζS
  have hOff : ξ + ζ ≠ P.gammaMinus := by
    intro h
    exact hZero (sub_eq_zero.mpr h)
  have hδBound : |δ| < P.gammaMinus := by
    rw [abs_lt]
    constructor <;> linarith [hξ.1, hξ.2, hζ.1, hζ.2]
  let B := afPhiReal P ξ * afPhiReal P ζ
  let A := P.aAt ξ * P.aAt ζ / (sine P.regime ξ * sine P.regime ζ)
  let d := FramedHankel.poleFactor P δ
  let K := kernelRemainder P (n + 1) ξ ζ
  let R := (afKernelSystem P hr).rejectionKernel (n + 1) ξ ζ
  let Ψ := afRejectionRate P lam k
  have hExp : Real.exp Ψ = A * B := afRejectionRate_exp P hLam hLamK
  have hB : 0 < B := mul_pos (afPhiReal_pos P hξ) (afPhiReal_pos P hζ)
  have hA : 0 < A := pos_of_mul_pos_left (hExp ▸ Real.exp_pos Ψ) hB.le
  have hBn : 0 < B ^ (n + 1) := pow_pos hB _
  have hAn : 0 < A ^ (n + 1) := pow_pos hA _
  have hScale : Real.exp (-(n + 1 : ℝ) * Ψ) * A ^ (n + 1) =
      (B ^ (n + 1))⁻¹ := by
    rw [show -(n + 1 : ℝ) * Ψ = ((n + 1 : ℕ) : ℝ) * (-Ψ) by push_cast; ring,
      Real.exp_nat_mul, Real.exp_neg, hExp, inv_pow, mul_pow]
    field_simp [hAn.ne', hBn.ne']
  have hL : |K - R| ≤ (C * r ^ (2 * (n + 1))) * B ^ (n + 1) := by
    have h := hBound (n + 1) (Nat.succ_pos n) ξ hξS ζ hζS hOff
    have hAbsξ : |afPhiReal P ξ| = afPhiReal P ξ :=
      abs_of_pos (afPhiReal_pos P hξ)
    have hAbsζ : |afPhiReal P ζ| = afPhiReal P ζ :=
      abs_of_pos (afPhiReal_pos P hζ)
    simp only [afPhi_eq_ofReal, Complex.norm_real, Real.norm_eq_abs, hAbsξ,
      hAbsζ] at h
    exact h
  have hMean : Probe.meanRejectionTransform P.weights n lam k =
      A ^ (n + 1) * (-d * K) := by
    rw [Inhomogeneous.meanRejectionTransform_eq_laplaceKernel P n hLam hLamK hOff]
    rw [show K = _ from kernelRemainder_eq_Inhomogeneous P (n + 1) ξ ζ]
  have hPref : afRejectionLeading P (n + 1) δ = (B ^ (n + 1))⁻¹ * (-d * R) := by
    rw [afRejectionLeading, afRejectionPrefactor, if_neg hZero]
    unfold R
    rw [af_rejectionKernel_eq_real]
    change (d / afHReal P δ) * afThetaReal P (n + 1) δ = (B ^ (n + 1))⁻¹ *
      (-d * (B ^ (n + 1) * (-afThetaReal P (n + 1) δ / afHReal P δ)))
    calc
      _ = ((B ^ (n + 1))⁻¹ * B ^ (n + 1)) *
          ((d / afHReal P δ) * afThetaReal P (n + 1) δ) := by
        rw [inv_mul_cancel₀ hBn.ne', one_mul]
      _ = _ := by ring
  change |Real.exp (-(n + 1 : ℝ) * Ψ) * Probe.meanRejectionTransform P.weights n lam k -
      afRejectionLeading P (n + 1) δ| ≤ ((D * C) * r ^ (2 * (n + 1))) * |δ|
  rw [hMean, ← mul_assoc, hScale, hPref]
  rw [show (B ^ (n + 1))⁻¹ * (-d * K) - (B ^ (n + 1))⁻¹ * (-d * R) =
    ((B ^ (n + 1))⁻¹ * (-d)) * (K - R) by ring, abs_mul, abs_mul, abs_neg,
    abs_of_pos (inv_pos.mpr hBn)]
  calc
    _ ≤ (B ^ (n + 1))⁻¹ * |d| * ((C * r ^ (2 * (n + 1))) * B ^ (n + 1)) :=
      mul_le_mul_of_nonneg_left hL (mul_nonneg (inv_pos.mpr hBn).le (abs_nonneg _))
    _ = (C * r ^ (2 * (n + 1))) * |d| := by field_simp [hBn.ne']
    _ ≤ (C * r ^ (2 * (n + 1))) * (D * |δ|) :=
      mul_le_mul_of_nonneg_left (abs_poleFactor_af_le P hr hδBound)
        (mul_nonneg hC.le (pow_nonneg hrange.1.le _))
    _ = _ := by ring

end

end SixVertexJams.Spectral

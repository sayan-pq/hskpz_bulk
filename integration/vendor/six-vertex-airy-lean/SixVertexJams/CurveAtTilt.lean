import SixVertexJams.CurveCoordinates

/-!
# The arctic curve in the row-walk parameter

The change of coordinate from a spectral shift to the walk tilt produces
the derivatives in (3.18) and the anti-diagonal relation (3.19).
-/

namespace SixVertexJams.Spectral

open Set Filter
open scoped Topology

noncomputable section

/-- The first derivative of the boundary free-energy formula, as a spectral expectation. -/
def secantMeanAtTilt (P : Parameters) (lam : ℝ) : ℝ :=
  spectralMoment P (secantPayoff P) 0 (P.inverse lam)

/-- The second derivative of the boundary free-energy formula. -/
def secantMeanDerivativeAtTilt (P : Parameters) (lam : ℝ) : ℝ :=
  momentCovariance P (secantPayoff P) (P.inverse lam) / P.kernel (P.inverse lam)

theorem hasDerivAt_secantMeanAtTilt (P : Parameters) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (secantMeanAtTilt P) (secantMeanDerivativeAtTilt P lam) lam := by
  have h0 := hasDerivAt_spectralMoment P (P.inverse_mem_open hlam) (HasSpectralGrowth.secantPayoff P) 0
  exact (h0.comp lam (P.hasDerivAt_inverse hlam)).congr_deriv (by
    rfl)

theorem hasDerivAt_continuous_boundaryFreeEnergy (P : Parameters)
    (hr : P.regime ≠ .antiferroelectric) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (BoundaryTransform.boundaryFreeEnergyCandidate P (continuousHReal P))
      (secantMeanAtTilt P lam) lam := by
  simpa only [secantMeanAtTilt, spectralMoment, pow_zero, one_mul, secantPayoff] using
    hasDerivAt_boundaryFreeEnergyCandidate_continuous P hlam hr

/-- Arctic height, with the argument equal to the row-walk tilt. -/
def curveHeightAtTilt (P : Parameters) (lam : ℝ) : ℝ :=
  spectralCurveHeight P (P.inverse lam)

/-- Arctic abscissa, with the argument equal to the row-walk tilt. -/
def curveAbscissaAtTilt (P : Parameters) (lam : ℝ) : ℝ :=
  spectralCurveAbscissa P (P.inverse lam)

private theorem spectralMoment_exponential_eq_stepMean (P : Parameters) {xi : ℝ}
    (hxi : xi ∈ Ioo 0 P.gammaMinus) :
    spectralMoment P (spectralExponential P) 0 xi = stepMean P.weights (P.tilt xi) := by
  simpa only [spectralMoment, pow_zero, one_mul] using spectralExpectation_exponential_eq_stepMean P hxi

theorem curveHeightAtTilt_eq_arcticHeight (P : Parameters) {lam : ℝ} (hlam : 0 < lam) :
    curveHeightAtTilt P lam =
      arcticHeight ((P.weights.c / P.weights.b) ^ 2) (secantMeanDerivativeAtTilt P) lam := by
  let xi := P.inverse lam
  have hxi : xi ∈ Ioo 0 P.gammaMinus := P.inverse_mem_open hlam
  have hx := rowVariance_eq_covariance P hxi
  rw [← momentCovariance_eq_covariance P hxi (HasSpectralGrowth.exponential P),
    P.tilt_inverse hlam.le] at hx
  have hM : P.kernel xi ≠ 0 :=
    (P.kernel_pos ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hxi.1, hxi.2⟩).ne'
  have hMoment := (momentCovariance_exponential_neg P hxi).ne
  change -momentCovariance P (secantPayoff P) xi / momentCovariance P (spectralExponential P) xi =
    (momentCovariance P (secantPayoff P) xi / P.kernel xi) /
      rowVariance ((P.weights.c / P.weights.b) ^ 2) lam
  rw [hx.1]
  field_simp [hM, hMoment]

theorem curveAbscissaAtTilt_eq_arcticAbscissa (P : Parameters) {lam : ℝ} (hlam : 0 < lam) :
    curveAbscissaAtTilt P lam =
      arcticAbscissa ((P.weights.c / P.weights.b) ^ 2)
        (secantMeanAtTilt P) (secantMeanDerivativeAtTilt P) lam := by
  have hxi := P.inverse_mem_open hlam
  unfold arcticAbscissa tangentLine
  rw [← curveHeightAtTilt_eq_arcticHeight P hlam]
  change secantMeanAtTilt P lam + curveHeightAtTilt P lam *
      spectralMoment P (spectralExponential P) 0 (P.inverse lam) =
    secantMeanAtTilt P lam + _ * _
  rw [spectralMoment_exponential_eq_stepMean P hxi, P.tilt_inverse hlam.le,
    stepMean_eq_rowSlope]
  ring

/-- The positive height derivative and the horizontal derivative (v y') in (3.18). -/
theorem curveAtTilt_derivatives (P : Parameters) {lam : ℝ} (hlam : 0 < lam) :
    ∃ dy : ℝ, 0 < dy ∧ HasDerivAt (curveHeightAtTilt P) dy lam ∧
      HasDerivAt (curveAbscissaAtTilt P) (stepMean P.weights lam * dy) lam := by
  let xi := P.inverse lam
  have hxi : xi ∈ Ioo 0 P.gammaMinus := P.inverse_mem_open hlam
  have hp := P.kernel_pos ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hxi.1, hxi.2⟩
  obtain ⟨d, hd, hY, hX⟩ := spectralCurve_derivatives P hxi
  refine ⟨d * (P.kernel xi)⁻¹, mul_pos hd (inv_pos.mpr hp),
    hY.comp lam (P.hasDerivAt_inverse hlam), ?_⟩
  convert hX.comp lam (P.hasDerivAt_inverse hlam) using 1
  · rfl
  · rw [spectralMoment_exponential_eq_stepMean P hxi, P.tilt_inverse hlam.le]
    ring

private theorem continuousHReal_reflect (P : Parameters) (x : ℝ) :
    continuousHReal P (P.gammaMinus + P.gammaPlus - x) = continuousHReal P x := by
  unfold continuousHReal
  rw [mul_sub, Reference.kappa_mul_gamma_sum, Real.sin_pi_sub]

private theorem growthBase_complement_product (P : Parameters) (H : ℝ → ℝ)
    (hPos : ∀ x ∈ Ioo 0 (P.gammaMinus + P.gammaPlus), 0 < H x)
    (hReflect : ∀ x, H (P.gammaMinus + P.gammaPlus - x) = H x)
    {xi : ℝ} (hxi : xi ∈ Ioo 0 P.gammaMinus) :
    BoundaryTransform.boundaryGrowthBase P H xi *
      BoundaryTransform.boundaryGrowthBase P H (P.gammaMinus - xi) =
      (H P.gammaPlus / P.a) ^ 2 * Real.exp (P.tilt xi + P.tilt (P.gammaMinus - xi)) := by
  let ze := P.gammaMinus - xi
  have hze : ze ∈ Ioo 0 P.gammaMinus := P.complement_mem hxi
  have hxStrip : xi ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hxi.1, hxi.2⟩
  have hzStrip : ze ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hze.1, hze.2⟩
  have hHx : H xi ≠ 0 := (hPos xi ⟨hxi.1, by linarith [hxi.2, P.gammaPlus_pos]⟩).ne'
  have hHz : H ze ≠ 0 := (hPos ze ⟨hze.1, by linarith [hze.2, P.gammaPlus_pos]⟩).ne'
  have hH1 : H (P.gammaPlus + xi) = H ze := by
    rw [← hReflect ze, show P.gammaMinus + P.gammaPlus - ze = P.gammaPlus + xi by
      dsimp [ze]; ring]
  have hH2 : H (P.gammaPlus + ze) = H xi := by
    rw [← hReflect xi, show P.gammaMinus + P.gammaPlus - xi = P.gammaPlus + ze by
      dsimp [ze]; ring]
  have hAx : sine P.regime xi = P.aAt ze := by simp [ze, Parameters.aAt]
  have hAz : sine P.regime ze = P.aAt xi := rfl
  have hExp (z : ℝ) (hz : z ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
      Real.exp (P.tilt z) = P.a * P.bAt z / (P.b * P.aAt z) := by
    rw [Parameters.tilt, Real.exp_log (P.tiltArg_pos hz)]
    rfl
  change BoundaryTransform.boundaryGrowthBase P H xi *
      BoundaryTransform.boundaryGrowthBase P H ze =
    (H P.gammaPlus / P.a) ^ 2 * Real.exp (P.tilt xi + P.tilt ze)
  unfold BoundaryTransform.boundaryGrowthBase
  rw [hH1, hH2, hAx, hAz, Real.exp_add, hExp xi hxStrip, hExp ze hzStrip]
  field_simp [hHx, hHz, P.a_pos.ne', P.b_pos.ne', (P.aAt_pos hxStrip).ne',
    (P.aAt_pos hzStrip).ne']

/-- The free-energy reflection rule (3.20) for a positive reference function
having the paper's real reflection symmetry. -/
theorem boundaryFreeEnergyCandidate_reflection (P : Parameters) (H : ℝ → ℝ)
    (hPos : ∀ x ∈ Ioo 0 (P.gammaMinus + P.gammaPlus), 0 < H x)
    (hReflect : ∀ x, H (P.gammaMinus + P.gammaPlus - x) = H x)
    {lam : ℝ} (hlam : 0 < lam) :
    BoundaryTransform.boundaryFreeEnergyCandidate P H lam +
      BoundaryTransform.boundaryFreeEnergyCandidate P H (rowFreeEnergy P.weights lam) =
    lam + rowFreeEnergy P.weights lam + 2 * Real.log (H P.gammaPlus / P.a) := by
  let xi := P.inverse lam
  let ze := P.gammaMinus - xi
  have hxi := P.inverse_mem_open hlam
  have hze : ze ∈ Ioo 0 P.gammaMinus := P.complement_mem hxi
  have hH0 := hPos P.gammaPlus ⟨P.gammaPlus_pos, by linarith [P.gammaMinus_pos]⟩
  have hBase (z : ℝ) (hz : z ∈ Ioo 0 P.gammaMinus) :
      0 < BoundaryTransform.boundaryGrowthBase P H z := by
    have hStrip : z ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
      ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hz.1, hz.2⟩
    exact mul_pos (div_pos (P.bAt_pos hStrip) P.b_pos)
      (div_pos (mul_pos hH0 (hPos z ⟨hz.1, by linarith [hz.2, P.gammaPlus_pos]⟩))
        (mul_pos (Inhomogeneous.sine_positive_shift P hz)
          (hPos _ ⟨add_pos P.gammaPlus_pos hz.1, by linarith [hz.2]⟩)))
  unfold BoundaryTransform.boundaryFreeEnergyCandidate
  rw [P.inverse_rowFreeEnergy hlam]
  change Real.log (BoundaryTransform.boundaryGrowthBase P H xi) +
      Real.log (BoundaryTransform.boundaryGrowthBase P H ze) = _
  rw [← Real.log_mul (hBase xi hxi).ne' (hBase ze hze).ne',
    growthBase_complement_product P H hPos hReflect hxi,
    Real.log_mul (pow_ne_zero _ (div_pos hH0 P.a_pos).ne') (Real.exp_ne_zero _),
    Real.log_pow, Real.log_exp, P.tilt_complement hxi, P.tilt_inverse hlam.le]
  ring

theorem curveAtTilt_reflection_of_candidate (P : Parameters) (H : ℝ → ℝ)
    (hPos : ∀ x ∈ Ioo 0 (P.gammaMinus + P.gammaPlus), 0 < H x)
    (hReflect : ∀ x, H (P.gammaMinus + P.gammaPlus - x) = H x)
    (hD : ∀ l, 0 < l → HasDerivAt (BoundaryTransform.boundaryFreeEnergyCandidate P H)
      (secantMeanAtTilt P l) l)
    {lam : ℝ} (hlam : 0 < lam) :
    curveAbscissaAtTilt P (rowFreeEnergy P.weights lam) = 1 - curveHeightAtTilt P lam ∧
      curveHeightAtTilt P (rowFreeEnergy P.weights lam) = 1 - curveAbscissaAtTilt P lam := by
  have hQ : 0 < (P.weights.c / P.weights.b) ^ (2 : ℕ) :=
    pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  have hLam : 0 < rowFreeEnergy P.weights lam := rowEnergy_pos hQ hlam
  rw [curveAbscissaAtTilt_eq_arcticAbscissa P hLam, curveHeightAtTilt_eq_arcticHeight P hlam,
    curveHeightAtTilt_eq_arcticHeight P hLam, curveAbscissaAtTilt_eq_arcticAbscissa P hlam]
  exact arctic_reflection hQ hlam
    hD
    (fun _ hz => hasDerivAt_secantMeanAtTilt P hz)
    (fun _ hz => boundaryFreeEnergyCandidate_reflection P H hPos hReflect hz)

/-- The anti-diagonal relation (3.19) in regimes D and C. -/
theorem continuous_curveAtTilt_reflection (P : Parameters) (hr : P.regime ≠ .antiferroelectric)
    {lam : ℝ} (hlam : 0 < lam) :
    curveAbscissaAtTilt P (rowFreeEnergy P.weights lam) = 1 - curveHeightAtTilt P lam ∧
      curveHeightAtTilt P (rowFreeEnergy P.weights lam) = 1 - curveAbscissaAtTilt P lam :=
  curveAtTilt_reflection_of_candidate P (continuousHReal P)
    (fun _ hx => continuousHReal_pos P hx) (continuousHReal_reflect P)
    (fun _ hz => hasDerivAt_continuous_boundaryFreeEnergy P hr hz) hlam

end

end SixVertexJams.Spectral

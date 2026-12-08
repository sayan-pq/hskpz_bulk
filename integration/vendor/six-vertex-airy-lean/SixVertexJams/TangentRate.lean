import SixVertexJams.TangentAnalytic
import SixVertexJams.SampledRowConcentration
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The closed form, area and derivatives of the arctic large-deviation rate
-/

namespace SixVertexJams.Probe

open Set Filter Spectral BoundaryTransform
open scoped Topology Interval

noncomputable section

/-- The boundary free energy (F) with the choice of kernel for each regime. -/
def boundaryFreeEnergyForRegime (P : Parameters) : ℝ → ℝ :=
  if P.regime = .antiferroelectric then boundaryFreeEnergyCandidate P (afHReal P)
  else boundaryFreeEnergyCandidate P (continuousHReal P)

theorem hasDerivAt_boundaryFreeEnergyForRegime (P : Parameters) {l : ℝ} (hl : 0 < l) :
    HasDerivAt (boundaryFreeEnergyForRegime P) (secantMeanAtTilt P l) l := by
  by_cases hr : P.regime = .antiferroelectric
  · simpa only [boundaryFreeEnergyForRegime, if_pos hr] using hasDerivAt_af_boundaryFreeEnergy P hr hl
  · simpa only [boundaryFreeEnergyForRegime, if_neg hr] using hasDerivAt_continuous_boundaryFreeEnergy P hr hl

theorem analyticAt_boundaryFreeEnergyForRegime (P : Parameters) {l : ℝ} (hl : 0 < l) :
    AnalyticAt ℝ (boundaryFreeEnergyForRegime P) l := by
  by_cases hr : P.regime = .antiferroelectric
  · rw [boundaryFreeEnergyForRegime, if_pos hr]
    exact analyticAt_boundaryFreeEnergyCandidate_pos P _ (analyticAt_afHReal P)
      (fun _ hx => afHReal_pos P hx) hl
  · rw [boundaryFreeEnergyForRegime, if_neg hr]
    apply analyticAt_boundaryFreeEnergyCandidate_pos P _ _ (fun _ hx => continuousHReal_pos P hx) hl
    intro a
    exact (Real.analyticAt_sin.comp (analyticAt_const.mul analyticAt_id)).div
      analyticAt_const (Reference.kappa_pos P).ne'

/-- The closed form (4.1) of the large-deviation rate at spatial point (x,y). -/
def arcticRate (P : Parameters) (z : ℝ × ℝ) : ℝ :=
  let a := leftTangentTilt P z
  let b := rightTangentTilt P z
  (b - a) * z.1 + z.2 * (rowFreeEnergy P.weights b - rowFreeEnergy P.weights a) -
    boundaryFreeEnergyForRegime P b + boundaryFreeEnergyForRegime P a

/-- The rate is the phase drop (1.15) between its two critical points. -/
theorem arcticRate_eq_phase_sub (P : Parameters) (z : ℝ × ℝ) :
    arcticRate P z =
      phase ((P.weights.c / P.weights.b) ^ 2) (boundaryFreeEnergyForRegime P) z.1 z.2 (leftTangentTilt P z) -
      phase ((P.weights.c / P.weights.b) ^ 2) (boundaryFreeEnergyForRegime P) z.1 z.2 (rightTangentTilt P z) := by
  simp only [arcticRate, phase, rowFreeEnergy_eq_rowEnergy]
  ring

private theorem phase_sub_eq_tangentArea_of_derivative {q x y a b : ℝ} {F F₁ : ℝ → ℝ}
    (hq : 0 < q) (ha : 0 < a) (hab : a ≤ b) (hF : ∀ l > 0, HasDerivAt F (F₁ l) l)
    (hL : ContinuousOn (tangentLine q F₁ y) (Ioi 0)) :
    phase q F x y a - phase q F x y b = ∫ l in a..b, x - tangentLine q F₁ y l := by
  let f := phase q F x y
  let g (l : ℝ) := x - tangentLine q F₁ y l
  have hD (l : ℝ) (hl : l ∈ uIcc a b) : HasDerivAt (fun l => -f l) (g l) l := by
    rw [uIcc_of_le hab] at hl
    have hl0 := ha.trans_le hl.1
    have h : HasDerivAt f (tangentLine q F₁ y l - x) l := hasDerivAt_phase hq hl0 (hF l hl0)
    simpa only [g, neg_sub] using h.neg
  have hC : ContinuousOn g (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_const.sub (hL.mono fun _ h => ha.trans_le h.1)
  change f a - f b = ∫ l in a..b, g l
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hC.intervalIntegrable, neg_sub_neg]

theorem phase_sub_eq_tangentArea (P : Parameters) (z : ℝ × ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    phase ((P.weights.c / P.weights.b) ^ 2) (boundaryFreeEnergyForRegime P) z.1 z.2 a -
      phase ((P.weights.c / P.weights.b) ^ 2) (boundaryFreeEnergyForRegime P) z.1 z.2 b =
      ∫ l in a..b, z.1 - tangentAtTilt P z.2 l :=
  phase_sub_eq_tangentArea_of_derivative (pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _)
    ha hab (fun _ hl => hasDerivAt_boundaryFreeEnergyForRegime P hl) (continuousOn_tangentAtTilt P z.2)

theorem arcticRate_eq_tangentArea (P : Parameters) {z : ℝ × ℝ} (hz : z ∈ largeDeviationDomain P) :
    arcticRate P z = ∫ l in leftTangentTilt P z..rightTangentTilt P z, z.1 - tangentAtTilt P z.2 l := by
  rw [arcticRate_eq_phase_sub]
  exact phase_sub_eq_tangentArea P z (leftTangentTilt_spec P hz).1.1
    ((leftTangentTilt_spec P hz).1.2.trans (rightTangentTilt_spec P hz).1).le

/-- The tangent-area integrand is positive strictly between the two roots. -/
theorem tangentAtTilt_lt_abscissa_iff (P : Parameters) {z : ℝ × ℝ} (hz : z ∈ largeDeviationDomain P)
    {l : ℝ} (hl : 0 < l) :
    tangentAtTilt P z.2 l < z.1 ↔ l ∈ Ioo (leftTangentTilt P z) (rightTangentTilt P z) := by
  let a := leftTangentTilt P z
  let b := rightTangentTilt P z
  let c := curveTiltAtHeight P z.2
  obtain ⟨⟨ha, hac⟩, hA⟩ := leftTangentTilt_spec P hz
  obtain ⟨hcb, hB⟩ := rightTangentTilt_spec P hz
  change c < b at hcb
  have hL := tangentAtTilt_strictAntiOn_left P hz.1
  have hR := tangentAtTilt_strictMonoOn_right P hz.1
  by_cases hc : l ≤ c
  · rw [← hA]
    have hla : tangentAtTilt P z.2 l < tangentAtTilt P z.2 a ↔ a < l :=
      hL.lt_iff_gt ⟨hl, hc⟩ ⟨ha, hac.le⟩
    exact hla.trans ⟨fun h => ⟨h, hc.trans_lt hcb⟩, fun h => h.1⟩
  · have hc' : c < l := lt_of_not_ge hc
    rw [← hB]
    have hlb : tangentAtTilt P z.2 l < tangentAtTilt P z.2 b ↔ l < b :=
      hR.lt_iff_lt hc'.le hcb.le
    exact hlb.trans ⟨fun h => ⟨hac.trans hc', h⟩, fun h => h.2⟩

theorem arcticRate_pos (P : Parameters) {z : ℝ × ℝ} (hz : z ∈ largeDeviationDomain P) :
    0 < arcticRate P z := by
  let a := leftTangentTilt P z
  let b := rightTangentTilt P z
  obtain ⟨⟨ha, hac⟩, hA⟩ := leftTangentTilt_spec P hz
  obtain ⟨hcb, hB⟩ := rightTangentTilt_spec P hz
  have hab : a < b := hac.trans hcb
  rw [arcticRate_eq_tangentArea P hz]
  apply intervalIntegral.integral_pos hab
  · exact continuousOn_const.sub ((continuousOn_tangentAtTilt P z.2).mono fun _ h => ha.trans_le h.1)
  · intro l hl
    rcases hl.2.eq_or_lt with he | hb
    · change l = b at he
      simp [he, b, hB]
    · exact sub_nonneg.mpr ((tangentAtTilt_lt_abscissa_iff P hz (ha.trans hl.1)).mpr ⟨hl.1, hb⟩).le
  · refine ⟨curveTiltAtHeight P z.2, ⟨hac.le, le_of_lt hcb⟩, ?_⟩
    rw [tangentAtTilt_curveTiltAtHeight P hz.1]
    exact sub_pos.mpr hz.2.1

private theorem sampledRowTilt_jointTangentParameters (P : Parameters) {z : ℝ × ℝ}
    (hz : z ∈ largeDeviationDomain P) :
    sampledRowTilt ((P.weights.c / P.weights.b) ^ 2)
      (jointTangentParameters P z).1 (jointTangentParameters P z).2 = leftTangentTilt P z := by
  let q := (P.weights.c / P.weights.b) ^ (2 : ℕ)
  have hq : 0 < q := pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  let p := jointTangentParameters P z
  let a := leftTangentTilt P z
  let b := rightTangentTilt P z
  have hp := jointTangentParameters_mapsTo P hz
  have ha := (leftTangentTilt_spec P hz).1.1
  have hSum : a + p.1 = b := by change a + (b - a) = b; ring
  apply (samplingEnergyDifference_strictMonoOn hq hp.1).injOn (sampledRowTilt_pos hq hp.1 hp.2) ha
  change rowEnergy q (sampledRowTilt q p.1 p.2 + p.1) - rowEnergy q (sampledRowTilt q p.1 p.2) =
    rowEnergy q (a + p.1) - rowEnergy q a
  rw [sampledRowTilt_solves hq hp.1 hp.2, hSum]
  rfl

theorem jointRowRateForRegime_eq_boundaryEnergyDiff (P : Parameters) (k h : ℝ) :
    jointRowRateForRegime P k h = jointRowRate P (boundaryFreeEnergyForRegime P) k h := by
  by_cases hr : P.regime = .antiferroelectric <;>
    simp [jointRowRateForRegime, boundaryFreeEnergyForRegime, continuousJointRowRate, afJointRowRate, hr]

/-- The Legendre expression at the matching sampled-row parameters. -/
theorem arcticRate_eq_legendre (P : Parameters) {z : ℝ × ℝ} (hz : z ∈ largeDeviationDomain P) :
    arcticRate P z = z.1 * (jointTangentParameters P z).1 + z.2 * (jointTangentParameters P z).2 -
      jointRowRateForRegime P (jointTangentParameters P z).1 (jointTangentParameters P z).2 := by
  rw [jointRowRateForRegime_eq_boundaryEnergyDiff, jointRowRate]
  rw [sampledRowTilt_jointTangentParameters P hz]
  have hSum : leftTangentTilt P z + (jointTangentParameters P z).1 = rightTangentTilt P z := by
    dsimp [jointTangentParameters]
    ring
  rw [hSum, arcticRate, jointTangentParameters]
  ring

theorem analyticAt_arcticRate (P : Parameters) {z : ℝ × ℝ} (hz : z ∈ largeDeviationDomain P) :
    AnalyticAt ℝ (arcticRate P) z := by
  have hA := analyticAt_leftTangentTilt P hz
  have hB := analyticAt_rightTangentTilt P hz
  have ha := (leftTangentTilt_spec P hz).1.1
  have hb := (curveTiltAtHeight_pos P hz.1).trans (rightTangentTilt_spec P hz).1
  have hU := ((analyticAt_rowFreeEnergy P.weights hb).comp hB).sub
    ((analyticAt_rowFreeEnergy P.weights ha).comp hA)
  exact ((((hB.sub hA).mul analyticAt_fst).add (analyticAt_snd.mul hU)).sub
    ((analyticAt_boundaryFreeEnergyForRegime P hb).comp hB)).add
      ((analyticAt_boundaryFreeEnergyForRegime P ha).comp hA)

/-- Equation (1.17) as a derivative on spatial coordinates. -/
theorem hasFDerivAt_arcticRate (P : Parameters) {z : ℝ × ℝ} (hz : z ∈ largeDeviationDomain P) :
    HasFDerivAt (arcticRate P)
      ((jointTangentParameters P z).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (jointTangentParameters P z).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  let p := jointTangentParameters P
  let J (q : ℝ × ℝ) := jointRowRateForRegime P q.1 q.2
  have hp : p z ∈ sampledRowTransformDomain := jointTangentParameters_mapsTo P hz
  have hD := (analyticAt_jointTangentParameters P hz).differentiableAt.hasFDerivAt
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
  have hPx := (hasFDerivAt_fst (𝕜 := ℝ) (p := p z)).comp z hD
  have hPy := (hasFDerivAt_snd (𝕜 := ℝ) (p := p z)).comp z hD
  have hJ := (hasFDerivAt_jointRowRate P hp).comp z hD
  have h := ((hx.fun_mul hPx).add (hy.fun_mul hPy)).sub hJ
  have hEq : (fun w : ℝ × ℝ => w.1 * (p w).1 + w.2 * (p w).2 - J (p w)) =ᶠ[𝓝 z] arcticRate P :=
    ((isOpen_largeDeviationDomain P).eventually_mem hz).mono fun _ hw => (arcticRate_eq_legendre P hw).symm
  refine (h.congr_of_eventuallyEq hEq.symm).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro t
  let D := fderiv ℝ p z t
  have hP := jointGradientPoint_jointTangentParameters P hz
  have hX : jointRowGradientAbscissa P (p z).1 (p z).2 = z.1 := congrArg Prod.fst hP
  have hY : jointRowGradientHeight P (p z).1 (p z).2 = z.2 := congrArg Prod.snd hP
  change (z.1 * D.1 + (p z).1 * t.1) + (z.2 * D.2 + (p z).2 * t.2) -
    (jointRowGradientAbscissa P (p z).1 (p z).2 * D.1 + jointRowGradientHeight P (p z).1 (p z).2 * D.2) =
    (p z).1 * t.1 + (p z).2 * t.2
  rw [hX, hY]
  ring

theorem hasDerivAt_arcticRate_abscissa (P : Parameters) {x y : ℝ}
    (hz : (x, y) ∈ largeDeviationDomain P) :
    HasDerivAt (fun w => arcticRate P (w, y)) (rightTangentTilt P (x, y) - leftTangentTilt P (x, y)) x := by
  have hL := (hasDerivAt_id' x).hasFDerivAt.prodMk (hasDerivAt_const x y).hasFDerivAt
  have h := ((hasFDerivAt_arcticRate P hz).comp x hL).hasDerivAt
  simpa [jointTangentParameters] using h

theorem hasDerivAt_arcticRate_height (P : Parameters) {x y : ℝ}
    (hz : (x, y) ∈ largeDeviationDomain P) :
    HasDerivAt (fun w => arcticRate P (x, w))
      (rowFreeEnergy P.weights (rightTangentTilt P (x, y)) - rowFreeEnergy P.weights (leftTangentTilt P (x, y))) y := by
  have hL := (hasDerivAt_const y x).hasFDerivAt.prodMk (hasDerivAt_id' y).hasFDerivAt
  have h := ((hasFDerivAt_arcticRate P hz).comp y hL).hasDerivAt
  simpa [jointTangentParameters] using h

end

end SixVertexJams.Probe

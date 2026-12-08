import SixVertexJams.CurveDerivative
import SixVertexJams.CurveConvexity

/-!
# The spectral arctic-curve residual

The strict convexity of (3.15) and the support of the spectral measure
supply the positive second moment used in Proposition 3.12.
-/

namespace SixVertexJams.Spectral

open Set Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

/-- The test function (f_\beta(X)) from (3.15). -/
def secantPayoff (P : Parameters) (h : ℝ) : ℝ :=
  powerSecant (spectralBeta P) (spectralExponential P h)

theorem secantPayoff_pos_lt_one (P : Parameters) (h : ℝ) :
    0 < secantPayoff P h ∧ secantPayoff P h < 1 :=
  powerSecant_pos_lt_one (spectralBeta_gt_one P) (Real.exp_pos _)

theorem continuous_spectralExponential (P : Parameters) : Continuous (spectralExponential P) := by
  unfold spectralExponential
  fun_prop

theorem strictAnti_spectralExponential (P : Parameters) : StrictAnti (spectralExponential P) := by
  intro x y hxy
  exact Real.exp_strictMono (mul_lt_mul_of_neg_left hxy (neg_lt_zero.mpr P.gammaPlus_pos))

theorem continuous_secantPayoff (P : Parameters) : Continuous (secantPayoff P) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hX : 0 < spectralExponential P x := Real.exp_pos _
  exact (analyticAt_powerSecant (spectralBeta_gt_one P) hX).continuousAt.comp
    (continuous_spectralExponential P).continuousAt

/-- The residual of the affine fit to the secant payoff in the coordinate (X). -/
def arcticResidual (P : Parameters) (x y : ℝ) (h : ℝ) : ℝ :=
  secantPayoff P h - x + y * spectralExponential P h

theorem continuous_arcticResidual (P : Parameters) (x y : ℝ) :
    Continuous (arcticResidual P x y) :=
  ((continuous_secantPayoff P).sub continuous_const).add
    (continuous_const.mul (continuous_spectralExponential P))

private theorem affine_convexOn (x y : ℝ) :
    ConvexOn ℝ (Ioi 0) (fun u : ℝ => -x + y * u) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro a _ b _ v w _ _ h
  simp only [smul_eq_mul]
  linarith [congrArg (fun t : ℝ => t * x) h]

theorem arcticResidual_between_lt_max (P : Parameters) (x y : ℝ) {a b c : ℝ}
    (hab : a < b) (hbc : b < c) :
    arcticResidual P x y b < max (arcticResidual P x y a) (arcticResidual P x y c) := by
  let f (u : ℝ) := powerSecant (spectralBeta P) u + (-x + y * u)
  let X := spectralExponential P
  have hF : StrictConvexOn ℝ (Ioi 0) f :=
    (strictConvexOn_powerSecant (spectralBeta_gt_one P)).add_convexOn (affine_convexOn x y)
  have hba : X b < X a := strictAnti_spectralExponential P hab
  have hcb : X c < X b := strictAnti_spectralExponential P hbc
  have hIn : X b ∈ openSegment ℝ (X c) (X a) := by
    rw [openSegment_eq_Ioo (hcb.trans hba)]
    exact ⟨hcb, hba⟩
  have hLt := hF.lt_on_openSegment (x := X c) (y := X a) (z := X b)
    (show X c ∈ Ioi 0 from Real.exp_pos _) (show X a ∈ Ioi 0 from Real.exp_pos _)
    (hcb.trans hba).ne hIn
  have hEq (h : ℝ) : f (X h) = arcticResidual P x y h := by
    unfold f X arcticResidual secantPayoff
    ring
  rw [hEq, hEq, hEq, max_comm] at hLt
  exact hLt

theorem base_ae_of_spectralProbability_ae {P : Parameters} {u : ℝ}
    (hu : u ∈ Ioo (-P.gammaPlus) P.gammaMinus) {p : ℝ → Prop}
    (hp : ∀ᵐ x ∂spectralProbability P u, p x) : ∀ᵐ x ∂baseMeasure P, p x := by
  have ha := (absolutelyContinuous_tilted (integrable_exp_momentMeasure P hu)).ae_le hp
  have hImp := (ae_withDensity_iff (Reference.measurable_density P).ennreal_ofReal).mp ha
  exact hImp.mono fun x hx => hx (ENNReal.ofReal_ne_zero_iff.mpr
    (Reference.density_pos P x))

theorem arcticResidual_not_ae_zero (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo (-P.gammaPlus) P.gammaMinus) (x y : ℝ) :
    ¬ arcticResidual P x y =ᵐ[spectralProbability P u] 0 := by
  let R := arcticResidual P x y
  intro h
  have hB : ∀ᵐ z ∂baseMeasure P, R z = 0 := base_ae_of_spectralProbability_ae hu h
  have hCont := continuous_arcticResidual P x y
  by_cases hAF : P.regime = .antiferroelectric
  · have hMeas : MeasurableSet {z | R z = 0} :=
      hCont.measurable (measurableSet_singleton 0)
    rw [baseMeasure, if_pos hAF, Measure.ae_ennreal_smul_measure_iff (by norm_num),
      ae_map_iff measurable_evenSite.aemeasurable hMeas, Measure.ae_count_iff] at hB
    have hLt := arcticResidual_between_lt_max P x y
      (a := evenSite 0) (b := evenSite 1) (c := evenSite 2) (by norm_num [evenSite])
      (by norm_num [evenSite])
    change R (evenSite 1) < max (R (evenSite 0)) (R (evenSite 2)) at hLt
    rw [hB, hB, hB, max_self] at hLt
    exact (lt_irrefl _) hLt
  · rw [baseMeasure, if_neg hAF] at hB
    have hAll : R = (0 : ℝ → ℝ) := Measure.eq_of_ae_eq hB hCont continuous_const
    have hLt := arcticResidual_between_lt_max P x y (a := 0) (b := 1) (c := 2)
      (by norm_num) (by norm_num)
    change R 1 < max (R 0) (R 2) at hLt
    simp [hAll] at hLt

theorem abs_arcticResidual_le (P : Parameters) (x y h : ℝ) :
    |arcticResidual P x y h| ≤ (1 + |x| + |y|) * (1 + spectralExponential P h) := by
  let X := spectralExponential P h
  have hX : 0 < X := Real.exp_pos _
  have hF := secantPayoff_pos_lt_one P h
  have hTri : |arcticResidual P x y h| ≤ 1 + |x| + |y| * X := by
    unfold arcticResidual
    calc
      _ ≤ |secantPayoff P h - x| + |y * X| := abs_add_le _ _
      _ ≤ (|secantPayoff P h| + |x|) + |y * X| := add_le_add_left (abs_sub _ _) _
      _ ≤ _ := by
        rw [abs_of_pos hF.1, abs_mul, abs_of_pos hX]
        exact add_le_add_left (add_le_add_left hF.2.le _) _
  refine hTri.trans ?_
  calc
    _ ≤ (1 + |x| + |y|) + (1 + |x| + |y|) * X := by
      exact add_le_add (by linarith [abs_nonneg y])
        (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg x]) hX.le)
    _ = _ := by change _ = (1 + |x| + |y|) * (1 + X); ring

theorem integrable_arcticResidual_moment (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo 0 P.gammaMinus) (x y : ℝ) (n : ℕ) :
    Integrable (fun h => h ^ n * arcticResidual P x y h) (spectralProbability P u) := by
  have hU : u ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hu.1, hu.2⟩
  apply (integrable_tilted_iff (integrable_exp_momentMeasure P hU) _).mpr
  have hB (h : ℝ) : |arcticResidual P x y h| ≤
      (1 + |x| + |y|) * (1 + spectralExponential P h) * (1 + |h| ^ (0 : ℕ)) := by
    refine (abs_arcticResidual_le P x y h).trans (le_mul_of_one_le_right ?_ ?_)
    · have hX : 0 < spectralExponential P h := Real.exp_pos _
      positivity
    · simp
  have hInt := integrable_testFunction_moment P hu (continuous_arcticResidual P x y).measurable hB n
  simpa only [smul_eq_mul, mul_comm (Real.exp _)] using hInt

/-- The strict moment inequality in the concavity proof of Proposition 3.12. -/
theorem arcticResidual_secondMoment_pos (P : Parameters) {u : ℝ}
    (hu : u ∈ Ioo 0 P.gammaMinus) (x y : ℝ)
    (hZero : ∫ h, arcticResidual P x y h ∂spectralProbability P u = 0)
    (hFirst : ∫ h, h * arcticResidual P x y h ∂spectralProbability P u = 0) :
    0 < ∫ h, h ^ 2 * arcticResidual P x y h ∂spectralProbability P u := by
  have hU : u ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hu.1, hu.2⟩
  apply secondMoment_pos_of_convex_residual (continuous_arcticResidual P x y)
    (fun _ _ _ hab hbc => arcticResidual_between_lt_max P x y hab hbc) _ _ _
    hZero hFirst (arcticResidual_not_ae_zero P hU x y)
  · simpa only [pow_zero, one_mul] using integrable_arcticResidual_moment P hu x y 0
  · simpa only [pow_one] using integrable_arcticResidual_moment P hu x y 1
  · exact integrable_arcticResidual_moment P hu x y 2

end

end SixVertexJams.Spectral

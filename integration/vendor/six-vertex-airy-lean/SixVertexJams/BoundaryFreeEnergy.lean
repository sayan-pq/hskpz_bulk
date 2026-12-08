import SixVertexJams.PartitionMoments
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Boundary free energy and exponential tilting
-/

open Filter Set
open scoped BigOperators Topology

namespace SixVertexJams.BoundaryTransform

noncomputable section

/-- The boundary log moment-generating function per vertex of the side. -/
def normalizedBoundaryLogMoment (W : Weights) (n : ℕ) (u : ℝ) : ℝ :=
  Real.log (boundaryMoment W n u) / (n + 1 : ℝ)

theorem boundaryMoment_pos (W : Weights) (n : ℕ) (u : ℝ) : 0 < boundaryMoment W n u := by
  unfold boundaryMoment
  exact Finset.sum_pos (fun σ _ => mul_pos (Configuration.probability_pos W σ) (Real.exp_pos _))
    ⟨⟨Edges.staircase (n + 1), Edges.staircase_domainWall (n + 1)⟩, Finset.mem_univ _⟩

/-- The exponential tilt of the finite six-vertex Gibbs law. -/
def tiltedProbability {n : ℕ} (W : Weights) (u : ℝ) (σ : Configuration (n + 1)) : ℝ :=
  Configuration.probability W σ * Real.exp (u * bottomExit σ) / boundaryMoment W n u

theorem tiltedProbability_nonneg {n : ℕ} (W : Weights) (u : ℝ) (σ : Configuration (n + 1)) :
    0 ≤ tiltedProbability W u σ :=
  div_nonneg (mul_nonneg (Configuration.probability_pos W σ).le (Real.exp_pos _).le)
    (boundaryMoment_pos W n u).le

theorem sum_tiltedProbability (W : Weights) (n : ℕ) (u : ℝ) :
    ∑ σ : Configuration (n + 1), tiltedProbability W u σ = 1 := by
  simp only [tiltedProbability, ← Finset.sum_div]
  exact div_self (boundaryMoment_pos W n u).ne'

/-- The tilted expectation of the boundary exit position divided by the side length. -/
def normalizedTiltedMean (W : Weights) (n : ℕ) (u : ℝ) : ℝ :=
  ∑ σ : Configuration (n + 1), tiltedProbability W u σ * (bottomExit σ / (n + 1 : ℝ))

theorem hasDerivAt_normalizedBoundaryLogMoment (W : Weights) (n : ℕ) (u : ℝ) :
    HasDerivAt (normalizedBoundaryLogMoment W n) (normalizedTiltedMean W n u) u := by
  have hMoment : HasDerivAt (boundaryMoment W n)
      (∑ σ : Configuration (n + 1), Configuration.probability W σ *
        (Real.exp (u * bottomExit σ) * bottomExit σ)) u := by
    unfold boundaryMoment
    apply HasDerivAt.fun_sum
    intro σ _
    simpa only [id_eq, one_mul] using
      (((hasDerivAt_id u).mul_const (bottomExit σ : ℝ)).exp).const_mul (Configuration.probability W σ)
  convert ((hMoment.log (boundaryMoment_pos W n u).ne').div_const (n + 1 : ℝ)) using 1
  · rfl
  unfold normalizedTiltedMean tiltedProbability
  rw [Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  ring

theorem tiltedProbability_moment (W : Weights) (n : ℕ) (u t : ℝ) :
    (∑ σ : Configuration (n + 1), tiltedProbability W u σ * Real.exp (t * bottomExit σ)) =
      boundaryMoment W n (u + t) / boundaryMoment W n u := by
  unfold tiltedProbability boundaryMoment
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  rw [add_mul, Real.exp_add]
  ring

theorem exp_normalizedBoundaryLogMoment_difference (W : Weights) (n : ℕ) (u t : ℝ) :
    Real.exp ((n + 1 : ℝ) * (normalizedBoundaryLogMoment W n (u + t) -
      normalizedBoundaryLogMoment W n u)) =
      boundaryMoment W n (u + t) / boundaryMoment W n u := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  unfold normalizedBoundaryLogMoment
  rw [← sub_div, mul_comm, div_mul_cancel₀ _ hn, Real.exp_sub,
    Real.exp_log (boundaryMoment_pos W n (u + t)), Real.exp_log (boundaryMoment_pos W n u)]

/-- The tangent-line inequality for the normalized log moment-generating
function, obtained directly from Jensen under the finite tilted law. -/
theorem tiltedMean_mul_le_logMoment_difference (W : Weights) (n : ℕ) (u t : ℝ) :
    t * normalizedTiltedMean W n u ≤
      normalizedBoundaryLogMoment W n (u + t) - normalizedBoundaryLogMoment W n u := by
  have hJensen := convexOn_exp.map_sum_le
    (t := Finset.univ) (w := fun σ : Configuration (n + 1) => tiltedProbability W u σ)
    (p := fun σ => t * (bottomExit σ : ℝ))
    (fun σ _ => tiltedProbability_nonneg W u σ) (sum_tiltedProbability W n u)
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, tiltedProbability_moment, ← exp_normalizedBoundaryLogMoment_difference,
    Real.exp_le_exp] at hJensen
  have hn : 0 < (n + 1 : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hn
  convert hJensen using 1
  unfold normalizedTiltedMean
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  field_simp

private theorem exists_pos_secant_lt {F : ℝ → ℝ} {u d a : ℝ}
    (hD : HasDerivAt F d u) (ha : d < a) :
    ∃ t > 0, (F (u + t) - F u) / t < a := by
  have hSlope := hD.tendsto_slope_zero_right.eventually_lt_const ha
  have hSide : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hs⟩ := (hSide.and hSlope).exists
  exact ⟨t, ht, by simpa [smul_eq_mul, div_eq_inv_mul] using hs⟩

private theorem exists_neg_secant_gt {F : ℝ → ℝ} {u d a : ℝ}
    (hu : 0 < u) (hD : HasDerivAt F d u) (ha : a < d) :
    ∃ t < 0, 0 < u + t ∧ a < (F (u + t) - F u) / t := by
  have hSlope := hD.tendsto_slope_zero_left.eventually_const_lt ha
  have hSide : ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 := self_mem_nhdsWithin
  have hDom : ∀ᶠ t : ℝ in 𝓝[<] 0, -u < t :=
    (eventually_gt_nhds (neg_lt_zero.mpr hu)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, hdom, hs⟩ := (hSide.and (hDom.and hSlope)).exists
  exact ⟨t, ht, by linarith, by simpa [smul_eq_mul, div_eq_inv_mul] using hs⟩

private theorem logMoment_secant_tendsto (W : Weights) {F : ℝ → ℝ} {u t : ℝ}
    (hLim : ∀ v > 0, Tendsto (fun n : ℕ => normalizedBoundaryLogMoment W n v) atTop (𝓝 (F v)))
    (hu : 0 < u) (hut : 0 < u + t) :
    Tendsto (fun n : ℕ => (normalizedBoundaryLogMoment W n (u + t) -
      normalizedBoundaryLogMoment W n u) / t) atTop (𝓝 ((F (u + t) - F u) / t)) :=
  ((hLim (u + t) hut).sub (hLim u hu)).div_const t

/-- Pointwise convergence of the normalized log moment-generating functions on
positive tilts to a differentiable function implies convergence of the tilted mean. -/
theorem tendsto_normalizedTiltedMean (W : Weights) {F : ℝ → ℝ} {u d : ℝ}
    (hu : 0 < u) (hD : HasDerivAt F d u)
    (hLim : ∀ v > 0, Tendsto (fun n : ℕ => normalizedBoundaryLogMoment W n v) atTop (𝓝 (F v))) :
    Tendsto (fun n : ℕ => normalizedTiltedMean W n u) atTop (𝓝 d) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨t, ht, hut, hs⟩ := exists_neg_secant_gt hu hD ha
    filter_upwards [(logMoment_secant_tendsto W hLim hu hut).eventually_const_lt hs] with n hn
    exact hn.trans_le ((div_le_iff_of_neg' ht).mpr (tiltedMean_mul_le_logMoment_difference W n u t))
  · intro a ha
    obtain ⟨t, ht, hs⟩ := exists_pos_secant_lt hD ha
    filter_upwards [(logMoment_secant_tendsto W hLim hu (add_pos hu ht)).eventually_lt_const hs] with n hn
    exact ((le_div_iff₀' ht).mpr (tiltedMean_mul_le_logMoment_difference W n u t)).trans_lt hn

/-- The probability of a finite event under the tilted model. -/
def tiltedMass (W : Weights) (n : ℕ) (u : ℝ) (A : Finset (Configuration (n + 1))) : ℝ :=
  ∑ σ ∈ A, tiltedProbability W u σ

private theorem tiltedMass_le_exponential (W : Weights) (n : ℕ) (u t a : ℝ)
    (A : Finset (Configuration (n + 1))) (hA : ∀ σ ∈ A, a ≤ t * (bottomExit σ : ℝ)) :
    tiltedMass W n u A ≤ Real.exp ((n + 1 : ℝ) * (normalizedBoundaryLogMoment W n (u + t) -
      normalizedBoundaryLogMoment W n u) - a) := by
  rw [Real.exp_sub, exp_normalizedBoundaryLogMoment_difference]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  rw [tiltedMass, Finset.sum_mul, ← tiltedProbability_moment]
  calc
    _ ≤ ∑ σ ∈ A, tiltedProbability W u σ * Real.exp (t * bottomExit σ) :=
      Finset.sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (hA σ hσ)) (tiltedProbability_nonneg W u σ)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun σ _ _ =>
      mul_nonneg (tiltedProbability_nonneg W u σ) (Real.exp_pos _).le

private theorem tiltedMass_upperTail_le (W : Weights) (n : ℕ) (u t a : ℝ) (ht : 0 ≤ t) :
    tiltedMass W n u (Finset.univ.filter (fun σ => a ≤ bottomExit σ / (n + 1 : ℝ))) ≤
      Real.exp ((n + 1 : ℝ) * (normalizedBoundaryLogMoment W n (u + t) -
        normalizedBoundaryLogMoment W n u - t * a)) := by
  rw [mul_sub]
  apply tiltedMass_le_exponential
  intro σ hσ
  have h := (Finset.mem_filter.mp hσ).2
  rw [le_div_iff₀ (by positivity : 0 < (n + 1 : ℝ))] at h
  calc
    _ = t * (a * (n + 1 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h ht

private theorem tiltedMass_lowerTail_le (W : Weights) (n : ℕ) (u t a : ℝ) (ht : t ≤ 0) :
    tiltedMass W n u (Finset.univ.filter (fun σ => bottomExit σ / (n + 1 : ℝ) ≤ a)) ≤
      Real.exp ((n + 1 : ℝ) * (normalizedBoundaryLogMoment W n (u + t) -
        normalizedBoundaryLogMoment W n u - t * a)) := by
  rw [mul_sub]
  apply tiltedMass_le_exponential
  intro σ hσ
  have h := (Finset.mem_filter.mp hσ).2
  rw [div_le_iff₀ (by positivity : 0 < (n + 1 : ℝ))] at h
  calc
    _ = t * (a * (n + 1 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonpos_left h ht

/-- The normalized boundary position concentrates exponentially at the derivative
of the limiting free energy under the tilted Gibbs law. -/
theorem tiltedMass_deviation_le_exponential (W : Weights) {F : ℝ → ℝ} {u d eps : ℝ}
    (hu : 0 < u) (hD : HasDerivAt F d u) (hEps : 0 < eps)
    (hLim : ∀ v > 0, Tendsto (fun n : ℕ => normalizedBoundaryLogMoment W n v) atTop (𝓝 (F v))) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      tiltedMass W n u (Finset.univ.filter (fun σ => eps ≤ |bottomExit σ / (n + 1 : ℝ) - d|)) ≤
        2 * Real.exp (-c * (n + 1 : ℝ)) := by
  obtain ⟨tP, htP, hsP⟩ := exists_pos_secant_lt hD (by linarith : d < d + eps / 2)
  obtain ⟨tM, htM, hDom, hsM⟩ := exists_neg_secant_gt hu hD (by linarith : d - eps / 2 < d)
  let c := min (tP * (eps / 2)) (-tM * (eps / 2))
  have hc : 0 < c := lt_min (mul_pos htP (by positivity)) (mul_pos (neg_pos.mpr htM) (by positivity))
  refine ⟨c, hc, ?_⟩
  filter_upwards [(logMoment_secant_tendsto W hLim hu (add_pos hu htP)).eventually_lt_const hsP,
    (logMoment_secant_tendsto W hLim hu hDom).eventually_const_lt hsM] with n hnP hnM
  let A := Finset.univ.filter (fun σ : Configuration (n + 1) => d + eps ≤ bottomExit σ / (n + 1 : ℝ))
  let B := Finset.univ.filter (fun σ : Configuration (n + 1) => bottomExit σ / (n + 1 : ℝ) ≤ d - eps)
  have hSize : 0 < (n + 1 : ℝ) := by positivity
  have hA : tiltedMass W n u A ≤ Real.exp (-c * (n + 1 : ℝ)) := by
    refine (tiltedMass_upperTail_le W n u tP (d + eps) htP.le).trans (Real.exp_le_exp.mpr ?_)
    have hSmall := (div_lt_iff₀ htP).mp hnP
    have hRate : c ≤ tP * (eps / 2) := min_le_left _ _
    rw [mul_comm (-c)]
    apply mul_le_mul_of_nonneg_left _ hSize.le
    nlinarith
  have hB : tiltedMass W n u B ≤ Real.exp (-c * (n + 1 : ℝ)) := by
    refine (tiltedMass_lowerTail_le W n u tM (d - eps) htM.le).trans (Real.exp_le_exp.mpr ?_)
    have hSmall := (lt_div_iff_of_neg htM).mp hnM
    have hRate : c ≤ -tM * (eps / 2) := min_le_right _ _
    rw [mul_comm (-c)]
    apply mul_le_mul_of_nonneg_left _ hSize.le
    nlinarith
  have hEvents : Finset.univ.filter (fun σ : Configuration (n + 1) =>
      eps ≤ |bottomExit σ / (n + 1 : ℝ) - d|) = A ∪ B := by
    ext σ
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, abs_eq_max_neg,
      le_max_iff]
    constructor <;> rintro (h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rw [hEvents, two_mul]
  refine le_trans ?_ (add_le_add hA hB)
  have hDisjoint : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro σ hσA hσB
    have h₁ := (Finset.mem_filter.mp hσA).2
    have h₂ := (Finset.mem_filter.mp hσB).2
    linarith
  unfold tiltedMass
  exact le_of_eq (Finset.sum_union hDisjoint)

open Spectral

/-- The base of the (N)-th power in (3.12), expressed in the spectral coordinate. -/
def boundaryGrowthBase (P : Parameters) (H : ℝ → ℝ) (xi : ℝ) : ℝ :=
  (P.bAt xi / P.b) * (H P.gammaPlus * H xi / (sine P.regime xi * H (P.gammaPlus + xi)))

/-- The explicit spectral prefactor in (3.12). -/
def boundaryGrowthPrefactor (P : Parameters) (H : ℝ → ℝ) (xi : ℝ) : ℝ :=
  (P.bAt xi / P.b) * (sine P.regime xi / H xi)

/-- The closed reference polynomial norm in (3.6). -/
def referenceNormValue (P : Parameters) (H : ℝ → ℝ) (K : ℕ → ℝ → ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) ^ 2 * K n 0 / H P.gammaPlus ^ (2 * n)

/-- The closed reference polynomial Laplace transform in (3.6). -/
def referenceLaplaceValue (P : Parameters) (H : ℝ → ℝ) (K : ℕ → ℝ → ℝ) (n : ℕ) (xi : ℝ) : ℝ :=
  (n.factorial : ℝ) * (H xi / H (P.gammaPlus + xi)) ^ n * K n xi / H P.gammaPlus ^ n

/-- The exact relative error contributed by replacing the norm and the Laplace transform
by their reference values. -/
def orthogonalComparisonFactor (P : Parameters) (H : ℝ → ℝ) (K : ℕ → ℝ → ℝ) (n : ℕ) (xi : ℝ) : ℝ :=
  (Inhomogeneous.orthogonalLaplace P n xi / referenceLaplaceValue P H K n xi) /
    (FramedHankel.monicOrthogonalNorm P n / referenceNormValue P H K n)

private theorem referenceBoundary_algebra (P : Parameters) (H : ℝ → ℝ) (K : ℕ → ℝ → ℝ)
    (n : ℕ) {xi theta : ℝ} (hS : sine P.regime xi ≠ 0)
    (hG : H P.gammaPlus ≠ 0) (hX : H xi ≠ 0) (hH : H (P.gammaPlus + xi) ≠ 0) (hK : K n 0 ≠ 0)
    (hTheta : K n xi / K n 0 = H P.gammaPlus / H (P.gammaPlus + xi) * theta) :
    (n.factorial : ℝ) / referenceNormValue P H K n * (P.bAt xi / P.b) ^ (n + 2) /
      sine P.regime xi ^ n * referenceLaplaceValue P H K n xi =
    boundaryGrowthBase P H xi ^ (n + 1) * boundaryGrowthPrefactor P H xi * theta := by
  have hFac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hKxi : K n xi = K n 0 * (H P.gammaPlus / H (P.gammaPlus + xi) * theta) := by
    rw [mul_comm]
    exact (div_eq_iff hK).mp hTheta
  unfold referenceNormValue referenceLaplaceValue boundaryGrowthBase boundaryGrowthPrefactor
  rw [hKxi, Nat.mul_comm 2 n, pow_add (P.bAt xi / P.b) n 2, pow_succ _ n]
  simp only [pow_mul, mul_pow, div_pow]
  field_simp [hFac, P.b_pos.ne', hG, hX, hH, hK, hS]

/-- Substitution of the exact finite formula (2.34) into the prospective
asymptotic formula (3.12), retaining the actual comparison factor. -/
theorem boundaryMoment_eq_referenceGrowth (P : Parameters) (H : ℝ → ℝ) (K : ℕ → ℝ → ℝ)
    (n : ℕ) {xi theta : ℝ} (hXi : xi ∈ Ioo 0 P.gammaMinus)
    (hG : H P.gammaPlus ≠ 0) (hX : H xi ≠ 0) (hH : H (P.gammaPlus + xi) ≠ 0)
    (hK : K n 0 ≠ 0) (hKxi : K n xi ≠ 0)
    (hTheta : K n xi / K n 0 = H P.gammaPlus / H (P.gammaPlus + xi) * theta) :
    boundaryMoment P.weights n (P.tilt xi) =
      (boundaryGrowthBase P H xi ^ (n + 1) * boundaryGrowthPrefactor P H xi * theta) *
        orthogonalComparisonFactor P H K n xi := by
  have hFac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hRefNorm : referenceNormValue P H K n ≠ 0 := by
    unfold referenceNormValue
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hFac) hK) (pow_ne_zero _ hG)
  have hRefLaplace : referenceLaplaceValue P H K n xi ≠ 0 := by
    unfold referenceLaplaceValue
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hFac (pow_ne_zero _ (div_ne_zero hX hH))) hKxi)
      (pow_ne_zero _ hG)
  have hNorm := (FramedHankel.monicOrthogonalNorm_pos P n).ne'
  rw [Inhomogeneous.boundaryMoment_eq_orthogonalLaplace P n hXi, ← referenceBoundary_algebra P H K n
    (Inhomogeneous.sine_positive_shift P hXi).ne' hG hX hH hK hTheta]
  unfold orthogonalComparisonFactor
  field_simp [hRefNorm, hRefLaplace, hNorm]

theorem abs_orthogonalComparisonFactor_sub_one_le (P : Parameters) (H : ℝ → ℝ)
    (K : ℕ → ℝ → ℝ) (n : ℕ) (xi e : ℝ) (hSmall : e ≤ 1 / 2)
    (hNorm : |FramedHankel.monicOrthogonalNorm P n / referenceNormValue P H K n - 1| ≤ e)
    (hLaplace : |Inhomogeneous.orthogonalLaplace P n xi / referenceLaplaceValue P H K n xi - 1| ≤ e) :
    |orthogonalComparisonFactor P H K n xi - 1| ≤ 4 * e := by
  let a := Inhomogeneous.orthogonalLaplace P n xi / referenceLaplaceValue P H K n xi
  let b := FramedHankel.monicOrthogonalNorm P n / referenceNormValue P H K n
  change |a / b - 1| ≤ 4 * e
  have he := (abs_nonneg _).trans hNorm
  have hb : 1 / 2 ≤ b := by
    have hb := (abs_le.mp hNorm).1
    change -e ≤ b - 1 at hb
    linarith
  have hb0 : 0 < b := by linarith
  rw [← div_self hb0.ne', ← sub_div, abs_div, abs_of_pos hb0]
  apply (div_le_iff₀ hb0).mpr
  have hSub : |a - b| ≤ 2 * e := by
    rw [show a - b = (a - 1) + -(b - 1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, two_mul]
    exact add_le_add hLaplace hNorm
  exact hSub.trans (by nlinarith [mul_nonneg he (show 0 ≤ b - 1 / 2 by linarith)])

/-- Quantitative form of (3.12), conditional on the norm and Laplace estimates of
Proposition 3.7 at the stated point. The bound accepts either rate from that proposition. -/
theorem boundaryMoment_referenceGrowth_error (P : Parameters) (H : ℝ → ℝ) (K : ℕ → ℝ → ℝ)
    (n : ℕ) {xi theta e : ℝ} (hXi : xi ∈ Ioo 0 P.gammaMinus)
    (hG : H P.gammaPlus ≠ 0) (hX : H xi ≠ 0) (hH : H (P.gammaPlus + xi) ≠ 0)
    (hK : K n 0 ≠ 0) (hKxi : K n xi ≠ 0)
    (hTheta : K n xi / K n 0 = H P.gammaPlus / H (P.gammaPlus + xi) * theta)
    (hSmall : e ≤ 1 / 2)
    (hNorm : |FramedHankel.monicOrthogonalNorm P n / referenceNormValue P H K n - 1| ≤ e)
    (hLaplace : |Inhomogeneous.orthogonalLaplace P n xi / referenceLaplaceValue P H K n xi - 1| ≤ e) :
    ∃ error : ℝ, |error| ≤ 4 * e ∧ boundaryMoment P.weights n (P.tilt xi) =
      boundaryGrowthBase P H xi ^ (n + 1) * boundaryGrowthPrefactor P H xi * theta * (1 + error) := by
  refine ⟨orthogonalComparisonFactor P H K n xi - 1,
    abs_orthogonalComparisonFactor_sub_one_le P H K n xi e hSmall hNorm hLaplace, ?_⟩
  rw [boundaryMoment_eq_referenceGrowth P H K n hXi hG hX hH hK hKxi hTheta]
  ring

private theorem abs_normalizedBoundaryLogMoment_sub_le (W : Weights) (n : ℕ) (u : ℝ)
    {a r lo hi : ℝ} (ha : 0 < a) (hlo : 0 < lo) (hrlo : lo ≤ r) (hrhi : r ≤ hi)
    (hGrowth : boundaryMoment W n u = a ^ (n + 1) * r) :
    |normalizedBoundaryLogMoment W n u - Real.log a| ≤
      max |Real.log lo| |Real.log hi| / (n + 1 : ℝ) := by
  have hr := hlo.trans_le hrlo
  have hloglo := Real.log_le_log hlo hrlo
  have hloghi := Real.log_le_log hr hrhi
  have hn : 0 < (n + 1 : ℝ) := by positivity
  have hEq : normalizedBoundaryLogMoment W n u - Real.log a = Real.log r / (n + 1 : ℝ) := by
    unfold normalizedBoundaryLogMoment
    rw [hGrowth, Real.log_mul (pow_ne_zero _ ha.ne') hr.ne', Real.log_pow, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  rw [hEq, abs_div, abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ hn.le
  apply abs_le.mpr
  constructor
  · calc
      _ ≤ -|Real.log lo| := neg_le_neg (le_max_left _ _)
      _ ≤ Real.log lo := neg_abs_le _
      _ ≤ Real.log r := hloglo
  · exact hloghi.trans ((le_abs_self _).trans (le_max_right _ _))

/-- Uniform convergence of the normalized log-MGF from uniform positive bounds
on the explicit growth remainder, as in the proof of Theorem 3.9. -/
theorem tendstoUniformlyOn_normalizedBoundaryLogMoment_of_growth (W : Weights) (I : Set ℝ)
    (base : ℝ → ℝ) (remainder : ℕ → ℝ → ℝ) (lo hi : ℝ) (hlo : 0 < lo)
    (hBase : ∀ u ∈ I, 0 < base u)
    (hGrowth : ∀ᶠ n : ℕ in atTop, ∀ u ∈ I,
      boundaryMoment W n u = base u ^ (n + 1) * remainder n u ∧
      lo ≤ remainder n u ∧ remainder n u ≤ hi) :
    TendstoUniformlyOn (fun n u => normalizedBoundaryLogMoment W n u)
      (fun u => Real.log (base u)) atTop I := by
  have hRate : Tendsto (fun n : ℕ => max |Real.log lo| |Real.log hi| / (n + 1 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (max |Real.log lo| |Real.log hi|)).comp (tendsto_add_atTop_nat 1)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eps hEps
  filter_upwards [hGrowth, hRate.eventually_lt_const hEps] with n hn hRateN u hu
  obtain ⟨hEq, hLo, hHi⟩ := hn u hu
  rw [Real.dist_eq, abs_sub_comm]
  exact (abs_normalizedBoundaryLogMoment_sub_le W n u (hBase u hu) hlo hLo hHi hEq).trans_lt hRateN

/-- The free-energy expression of (3.12) at positive tilt. -/
def boundaryFreeEnergyCandidate (P : Parameters) (H : ℝ → ℝ) (u : ℝ) : ℝ :=
  Real.log (boundaryGrowthBase P H (P.inverse u))

/-- The locally uniform free-energy limit from the explicit reference formulas
and quantitative orthogonal-polynomial comparison on a set of positive tilts. -/
theorem tendstoUniformlyOn_boundaryFreeEnergy_of_reference_estimates
    (P : Parameters) (H : ℝ → ℝ) (K theta : ℕ → ℝ → ℝ) (I : Set ℝ) (error : ℕ → ℝ)
    (hI : ∀ u ∈ I, 0 < u)
    (hH : ∀ x ∈ Ioo 0 (P.gammaPlus + P.gammaMinus), 0 < H x)
    {pLo pHi tLo tHi : ℝ} (hpLo : 0 < pLo) (htLo : 0 < tLo)
    (hPrefactor : ∀ u ∈ I, pLo ≤ boundaryGrowthPrefactor P H (P.inverse u) ∧
      boundaryGrowthPrefactor P H (P.inverse u) ≤ pHi)
    (hReference : ∀ᶠ n : ℕ in atTop, ∀ u ∈ I,
      let xi := P.inverse u
      K n 0 ≠ 0 ∧ K n xi ≠ 0 ∧ K n xi / K n 0 = H P.gammaPlus / H (P.gammaPlus + xi) * theta n xi ∧
      tLo ≤ theta n xi ∧ theta n xi ≤ tHi)
    (hError : Tendsto error atTop (𝓝 0))
    (hCompare : ∀ᶠ n : ℕ in atTop, ∀ u ∈ I,
      let xi := P.inverse u
      |FramedHankel.monicOrthogonalNorm P n / referenceNormValue P H K n - 1| ≤ error n ∧
      |Inhomogeneous.orthogonalLaplace P n xi / referenceLaplaceValue P H K n xi - 1| ≤ error n) :
    TendstoUniformlyOn (fun n => normalizedBoundaryLogMoment P.weights n)
      (boundaryFreeEnergyCandidate P H) atTop I := by
  have hG := hH P.gammaPlus ⟨P.gammaPlus_pos, by linarith [P.gammaMinus_pos]⟩
  have hXp {xi : ℝ} (hXi : xi ∈ Ioo 0 P.gammaMinus) : 0 < H xi :=
    hH xi ⟨hXi.1, by linarith [hXi.2, P.gammaPlus_pos]⟩
  have hHp {xi : ℝ} (hXi : xi ∈ Ioo 0 P.gammaMinus) : 0 < H (P.gammaPlus + xi) :=
    hH (P.gammaPlus + xi) ⟨add_pos P.gammaPlus_pos hXi.1, add_lt_add_right hXi.2 _⟩
  let base := fun u => boundaryGrowthBase P H (P.inverse u)
  let r := fun n u => boundaryGrowthPrefactor P H (P.inverse u) * theta n (P.inverse u) *
    orthogonalComparisonFactor P H K n (P.inverse u)
  change TendstoUniformlyOn (fun n => normalizedBoundaryLogMoment P.weights n)
    (fun u => Real.log (base u)) atTop I
  apply tendstoUniformlyOn_normalizedBoundaryLogMoment_of_growth P.weights I base r
    (pLo * tLo * (1 / 2)) (pHi * tHi * (3 / 2)) (by positivity)
  · intro u hu
    have hXi := P.inverse_mem_open (hI u hu)
    unfold base boundaryGrowthBase
    refine mul_pos (div_pos (P.bAt_pos ?_) P.b_pos)
      (div_pos (mul_pos hG (hXp hXi)) (mul_pos (Inhomogeneous.sine_positive_shift P hXi) (hHp hXi)))
    exact ⟨(neg_neg_of_pos P.gammaPlus_pos).trans hXi.1, hXi.2⟩
  filter_upwards [hReference, hCompare, hError.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 8)]
    with n hnReference hnCompare hnError u hu
  let xi := P.inverse u
  have hXi := P.inverse_mem_open (hI u hu)
  obtain ⟨hK, hKxi, hTheta, htL, htH⟩ := hnReference u hu
  obtain ⟨hnNorm, hnLaplace⟩ := hnCompare u hu
  obtain ⟨hpL, hpH⟩ := hPrefactor u hu
  have hComp := abs_le.mp (abs_orthogonalComparisonFactor_sub_one_le P H K n xi (error n)
    (by linarith) hnNorm hnLaplace)
  have hCompL : 1 / 2 ≤ orthogonalComparisonFactor P H K n xi := by linarith [hComp.1]
  have hCompH : orthogonalComparisonFactor P H K n xi ≤ 3 / 2 := by linarith [hComp.2]
  refine ⟨?_, ?_, ?_⟩
  · rw [← P.tilt_inverse (hI u hu).le,
      boundaryMoment_eq_referenceGrowth P H K n hXi hG.ne' (hXp hXi).ne' (hHp hXi).ne' hK hKxi hTheta]
    change _ = boundaryGrowthBase P H (P.inverse (P.tilt xi)) ^ (n + 1) *
      (boundaryGrowthPrefactor P H (P.inverse (P.tilt xi)) * theta n (P.inverse (P.tilt xi)) *
        orthogonalComparisonFactor P H K n (P.inverse (P.tilt xi)))
    rw [P.inverse_tilt ⟨hXi.1.le, hXi.2⟩]
    ring
  · exact mul_le_mul (mul_le_mul hpL htL htLo.le (hpLo.le.trans hpL)) hCompL
      (by norm_num) (mul_nonneg (hpLo.le.trans hpL) (htLo.le.trans htL))
  · exact mul_le_mul (mul_le_mul hpH htH (htLo.le.trans htL) (hpLo.le.trans (hpL.trans hpH))) hCompH
      (by linarith) (mul_nonneg (hpLo.le.trans (hpL.trans hpH)) (htLo.le.trans (htL.trans htH)))

theorem tendsto_referenceH_div_sine_at_zero (r : Regime) {H : ℝ → ℝ}
    (hH0 : H 0 = 0) (hH : HasDerivAt H 1 0) :
    Tendsto (fun x : ℝ => H x / sine r x) (𝓝[>] 0) (𝓝 1) := by
  have hS : HasDerivAt (sine r) 1 0 := by
    have h := hasDerivAt_sine r 0
    cases r <;> simpa [cosine] using h
  have hH' : Tendsto (fun x : ℝ => H x / x) (𝓝[>] 0) (𝓝 1) := by
    simpa [hH0, smul_eq_mul, div_eq_inv_mul] using hH.tendsto_slope_zero_right
  have hS' : Tendsto (fun x : ℝ => sine r x / x) (𝓝[>] 0) (𝓝 1) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using hS.tendsto_slope_zero_right
  have h := hH'.div hS' one_ne_zero
  rw [div_self one_ne_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact div_div_div_cancel_right₀ (ne_of_gt (show 0 < x from hx)) _ _

theorem tendsto_spectralInverse_at_zero (P : Parameters) :
    Tendsto P.inverse (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
  have hPos : ∀ᶠ u : ℝ in 𝓝[>] 0, P.inverse u ∈ Ioi 0 := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (P.inverse_mem_open hu).1
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_, ?_⟩, hPos⟩
  · intro a ha
    exact hPos.mono fun _ h => ha.trans h
  · intro a ha
    let z := min a P.gammaMinus / 2
    have hz : 0 < z := div_pos (lt_min ha P.gammaMinus_pos) (by norm_num)
    have hzA : z < a := by dsimp [z]; linarith [min_le_left a P.gammaMinus]
    have hzG : z < P.gammaMinus := by dsimp [z]; linarith [min_le_right a P.gammaMinus, P.gammaMinus_pos]
    have hTilt := P.tilt_strictMonoOn
      (show (0 : ℝ) ∈ Ico 0 P.gammaMinus from ⟨le_rfl, P.gammaMinus_pos⟩)
      (show z ∈ Ico 0 P.gammaMinus from ⟨hz.le, hzG⟩) hz
    rw [P.tilt_zero] at hTilt
    filter_upwards [(eventually_lt_nhds hTilt).filter_mono
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds), self_mem_nhdsWithin] with u hu hu_pos
    have hu0 : 0 ≤ u := le_of_lt (show 0 < u from hu_pos)
    have hz' : P.inverse u < z :=
      (P.tilt_strictMonoOn.lt_iff_lt (P.inverse_mem hu0) ⟨hz.le, hzG⟩).mp
        (by rwa [P.tilt_inverse hu0])
    exact hz'.trans hzA

/-- The free energy in (3.12) has the right-hand value (F(0)=0). -/
theorem tendsto_boundaryFreeEnergyCandidate_at_zero (P : Parameters) {H : ℝ → ℝ}
    (hH0 : H 0 = 0) (hH : HasDerivAt H 1 0) (hG : H P.gammaPlus ≠ 0)
    (hCont : ContinuousAt H P.gammaPlus) :
    Tendsto (boundaryFreeEnergyCandidate P H) (𝓝[>] 0) (𝓝 0) := by
  have hB : Continuous P.bAt :=
    (Inhomogeneous.continuous_spectralSine P.regime).comp (continuous_const.add continuous_id)
  have hRatioB : Tendsto (fun x : ℝ => P.bAt x / P.b) (𝓝[>] 0) (𝓝 1) := by
    simpa only [show P.bAt 0 = P.b from rfl, div_self P.b_pos.ne'] using
      (hB.continuousAt.tendsto.div_const P.b).mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hGT : Tendsto (fun x : ℝ => H (P.gammaPlus + x)) (𝓝[>] 0) (𝓝 (H P.gammaPlus)) := by
    have hAdd : Tendsto (fun x : ℝ => P.gammaPlus + x) (𝓝[>] 0) (𝓝 P.gammaPlus) := by
      simpa only [add_zero, id_eq] using
        (tendsto_const_nhds.add (tendsto_id (α := ℝ))).mono_left
          (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    exact hCont.tendsto.comp hAdd
  have hRatioG : Tendsto (fun x : ℝ => H P.gammaPlus / H (P.gammaPlus + x)) (𝓝[>] 0) (𝓝 1) := by
    have hConst : Tendsto (fun _ : ℝ => H P.gammaPlus) (𝓝[>] 0) (𝓝 (H P.gammaPlus)) :=
      tendsto_const_nhds
    simpa only [Pi.div_apply, div_self hG] using! hConst.div hGT hG
  have hBase : Tendsto (boundaryGrowthBase P H) (𝓝[>] 0) (𝓝 1) := by
    have h := (hRatioB.mul (tendsto_referenceH_div_sine_at_zero P.regime hH0 hH)).mul hRatioG
    simp only [mul_one] at h
    refine h.congr' (Filter.Eventually.of_forall fun x => ?_)
    unfold boundaryGrowthBase
    ring
  have hLog := (Real.continuousAt_log one_ne_zero).tendsto.comp
    (hBase.comp (tendsto_spectralInverse_at_zero P))
  simpa only [Real.log_one] using! hLog

end

end SixVertexJams.BoundaryTransform

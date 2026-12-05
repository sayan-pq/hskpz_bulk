module

public import HalfSpaceKPZ.Polymer.LineEnsembleBoundaryExit
public import HalfSpaceKPZ.Polymer.OConnellYorAnnealed
public import HalfSpaceKPZ.Probability.BrownianGrowth

/-! # Existence of tilted boundary exits for the two-sided Brownian array -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

theorem ae_twoSidedBrownianPath_abs_le_past_linear (t : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᵐ p ∂brownianPathPairLaw, ∃ C ≥ (0:ℝ), ∀ x ≤ t, |twoSidedBrownianPath p x| ≤ C+η*|x| := by
  have hGrowth := (measurePreserving_snd (μ := brownianPathLaw) (ν := brownianPathLaw)).quasiMeasurePreserving.ae
    (ae_tendsto_brownian_div_time isBrownianReal_eval_brownianPathLaw)
  filter_upwards [hGrowth] with p hp
  have hSmall : ∀ᶠ u : ℝ≥0 in atTop, |p.2 u/(u:ℝ)| < η := by
    simpa only [Real.dist_eq,sub_zero] using Metric.tendsto_nhds.mp hp η hη
  obtain ⟨r,hr⟩ := eventually_atTop.mp hSmall
  let a := min (-((max r 1:ℝ≥0):ℝ)) t
  have hat : a ≤ t := min_le_right _ _
  obtain ⟨v,hv,hMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hat)
    (twoSidedBrownianPath p).continuous.abs.continuousOn
  let C := max |twoSidedBrownianPath p v| |p.2 0|
  refine ⟨C,(abs_nonneg _).trans (le_max_left _ _),fun x hx ↦ ?_⟩
  by_cases hax : a ≤ x
  · exact (hMax ⟨hax,hx⟩).trans ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity)))
  · have hLeft : x ≤ -((max r 1:ℝ≥0):ℝ) := (le_of_not_ge hax).trans (min_le_left _ _)
    have hx₀ : x ≤ 0 := hLeft.trans (neg_nonpos.mpr (max r 1).coe_nonneg)
    let q := (-x).toNNReal
    have hq : (q:ℝ) = -x := Real.coe_toNNReal _ (neg_nonneg.mpr hx₀)
    have hqr : max r 1 ≤ q := NNReal.coe_le_coe.mp (by rw [hq]; linarith only [hLeft])
    have hq₀ : (0:ℝ) < q := NNReal.coe_pos.mpr (zero_lt_one.trans_le ((le_max_right _ _).trans hqr))
    have hSmallQ := hr q ((le_max_left _ _).trans hqr)
    rw [abs_div,abs_of_pos hq₀] at hSmallQ
    have hVal : |p.2 q| ≤ η*|x| := by
      rw [abs_of_nonpos hx₀,← hq]
      exact ((div_lt_iff₀ hq₀).mp hSmallQ).le
    have hxQ : x = -(q:ℝ) := by rw [hq,neg_neg]
    rw [hxQ,twoSidedBrownianPath_nonpos,← hxQ]
    exact (abs_sub _ _).trans (by linarith only [hVal,le_max_right |twoSidedBrownianPath p v| |p.2 0|])

/-- A distinct driving Brownian path supplies the boundary profile.
Every fixed positive boundary tilt has a finite optimizing exit on
the actual independent two-sided Brownian array. -/
theorem ae_oyBrownianBoundaryReward_coercive (base k : ℕ) {θ : ℝ} (hθ : 0 < θ) (t : ℝ) :
    ∀ᵐ p ∂oyBrownianLaw,
      Tendsto (lineEnsembleBoundaryReward (fun i ↦ oyBrownianLines p (i+1)) base k
        (oyBrownianLines p 0) θ t) atBot atBot := by
  let w : ℝ := 2*((k:ℝ)+1)+1
  let η := θ/(2*w)
  have hw : 0 < w := by dsimp only [w]; positivity
  have hη : 0 < η := div_pos hθ (by positivity)
  have hRate : w*η < θ := by
    have hEq : w*η = θ/2 := by dsimp only [η]; field_simp [hw.ne']
    rw [hEq]
    linarith only [hθ]
  have hDrivers (i : ℕ) : ∀ᵐ p ∂oyBrownianLaw, ∃ C ≥ (0:ℝ), ∀ x ≤ t,
      |oyBrownianLines p i x| ≤ C+η*|x| :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ brownianPathPairLaw) i).quasiMeasurePreserving.ae
      (ae_twoSidedBrownianPath_abs_le_past_linear t hη)
  filter_upwards [ae_all_iff.mpr hDrivers] with p hp
  choose C hC hP using hp
  let M := ∑ j ∈ Finset.range (base+k+2), C j
  have hDominates (j : ℕ) (hj : j < base+k+2) : C j ≤ M :=
    Finset.single_le_sum (fun i _ ↦ hC i) (Finset.mem_range.mpr hj)
  apply tendsto_lineEnsembleBoundaryReward_atBot_of_past_envelope _ base k _ θ t M η hη.le hRate
  · intro x hx
    exact (le_abs_self _).trans ((hP 0 x hx).trans
      (add_le_add_left (hDominates 0 (by omega)) (η*|x|)))
  · intro i hi x hx
    exact (hP (base+i+1) x hx).trans
      (add_le_add_left (hDominates (base+i+1) (by omega)) (η*|x|))

end HalfSpaceKPZ.Polymer

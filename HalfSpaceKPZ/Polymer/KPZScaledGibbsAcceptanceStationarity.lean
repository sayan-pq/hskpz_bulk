module

public import HalfSpaceKPZ.Polymer.KPZScaledGibbsAcceptanceCriterion
public import HalfSpaceKPZ.Polymer.KPZRankedLargeDuration
public import HalfSpaceKPZ.Probability.BrownianSoftAcceptanceAffine

/-! # The actual Gibbs normalizing mass is spatially stationary -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The normalizing mass for the scaled top block in the fixed window. -/
@[expose] def kpzScaledWindowAcceptance (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0)
    (f : ℕ → C(ℝ,ℝ)) : ℝ≥0∞ :=
  brownianSoftNearestLowerAcceptance m (Real.sqrt 2) hT
    (scaledPrefactorExponentialBridgeHamiltonian 2 c) (kpzScaledGibbsAcceptanceParameters m a T f)

theorem measurable_kpzScaledWindowAcceptance (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0) :
    Measurable (kpzScaledWindowAcceptance m a hT c) :=
  (measurable_brownianSoftNearestLowerAcceptance _ _ _ _).comp
    (continuous_kpzScaledGibbsAcceptanceParameters m a T).measurable

/-- The normalizing mass depends on the window length but its law is
independent of the window location. -/
theorem map_oyLargeDurationRankedPaths_acceptance_spatial_shift {t : ℝ} {ht : 0 < t}
    (G : OYGaussianRankedPathVersion t ht) (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    let c := (landscapeSHEInverseTemperature t).toNNReal
    whiteNoiseLaw.map (fun ω ↦ kpzScaledWindowAcceptance m a hT c (oyLargeDurationRankedPaths G ω)) =
      whiteNoiseLaw.map (fun ω ↦ kpzScaledWindowAcceptance m 0 hT c (oyLargeDurationRankedPaths G ω)) := by
  intro c
  let strip (f : ℕ → C(ℝ,ℝ)) (i : ℕ) : C(ℝ,ℝ) :=
    ⟨fun x ↦ f i x-x^2,by fun_prop⟩
  have mStrip : Measurable strip := Measurable.of_eval fun i ↦
    ContinuousMap.measurable_iff_eval.mpr fun x ↦
      ((ContinuousMap.measurable_eval x).comp (measurable_pi_apply i)).sub_const _
  let A := kpzScaledWindowAcceptance m 0 hT c ∘ strip
  have mA : Measurable A := (measurable_kpzScaledWindowAcceptance m 0 hT c).comp mStrip
  have hP (b : ℝ) (ω : NoiseTests → ℝ) :
      kpzScaledGibbsAcceptanceParameters m 0 T (strip (oyLargeDurationRestoredRankedPaths G b ω)) =
        brownianCompactOneLowerAffineShift (b^2) (2*b)
          (kpzScaledGibbsAcceptanceParameters m b T (oyLargeDurationRankedPaths G ω)) := by
    have hAt (i : ℕ) (x : ℝ) :
        strip (oyLargeDurationRestoredRankedPaths G b ω) i x =
          oyLargeDurationRankedPaths G ω i (b+x)+b^2+(2*b)*x := by
      change oyLargeDurationRankedPaths G ω i (x+b)+(x+b)^2-x^2 = _
      rw [add_comm x b]
      ring
    apply Prod.ext
    · apply Prod.ext <;> funext i
      · change strip (oyLargeDurationRestoredRankedPaths G b ω) i.val 0 =
          oyLargeDurationRankedPaths G ω i.val b+b^2
        simp [hAt]
      · change strip (oyLargeDurationRestoredRankedPaths G b ω) i.val (0+(T:ℝ)) =
          oyLargeDurationRankedPaths G ω i.val (b+(T:ℝ))+b^2+(2*b)*(T:ℝ)
        simpa only [zero_add] using hAt i.val (T:ℝ)
    · ext s
      change strip (oyLargeDurationRestoredRankedPaths G b ω) (m+1+0) (0+(s.val:ℝ)) =
        oyLargeDurationRankedPaths G ω (m+1+0) (b+(s.val:ℝ))+b^2+(2*b)*(s.val:ℝ)
      simpa only [zero_add] using hAt (m+1+0) (s.val:ℝ)
  have hA (b : ℝ) : (fun ω ↦ kpzScaledWindowAcceptance m b hT c (oyLargeDurationRankedPaths G ω)) =
      A ∘ oyLargeDurationRestoredRankedPaths G b := by
    funext ω
    change brownianSoftNearestLowerAcceptance _ _ _ _ _ = brownianSoftNearestLowerAcceptance _ _ _ _ _
    rw [hP,brownianSoftNearestLowerAcceptance_affine (Real.sqrt_pos.mpr (by norm_num : 0<(2:ℝ))).ne']
  have mR (b : ℝ) : Measurable (oyLargeDurationRestoredRankedPaths G b) :=
    Measurable.of_eval fun i ↦ ContinuousMap.measurable_iff_eval.mpr fun x ↦
      ((ContinuousMap.measurable_eval (x+b)).comp
        ((measurable_pi_apply i).comp (measurable_oyLargeDurationRankedPaths G))).add_const _
  rw [hA a,hA 0,← Measure.map_map mA (mR a),← Measure.map_map mA (mR 0),
    map_oyLargeDurationRestoredRankedPaths_spatial_shift]

end HalfSpaceKPZ.Polymer

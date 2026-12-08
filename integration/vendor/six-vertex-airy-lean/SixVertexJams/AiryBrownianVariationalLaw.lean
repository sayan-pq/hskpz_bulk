import SixVertexJams.StationaryAiryExistence

/-!
# The Airy–Brownian variational height in Equation (6.6)
-/

namespace SixVertexJams

open Set Filter MeasureTheory Probe Brownian LineEnsemble
open scoped ENNReal Topology

noncomputable section

namespace Probe

/-- The real supremum corresponding to the positive exponential used in the
probe. At the almost surely finite arguments its logarithm inverts the tilt. -/
def probeVariationalHeight (r : ℝ) (z : ContinuousPath × ContinuousPath) : ℝ :=
  Real.log (continuumProbeSup r z.1 z.2).toReal / r

theorem measurable_probeVariationalHeight (r : ℝ) :
    Measurable (probeVariationalHeight r) :=
  (Real.measurable_log.comp (ENNReal.measurable_toReal.comp (measurable_continuumProbeSup r))).div_const _

theorem continuumProbeSup_pos (r : ℝ) (z : ContinuousPath × ContinuousPath) :
    0 < continuumProbeSup r z.1 z.2 :=
  (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le
    (le_iSup (continuumProbeAt r z.1 z.2) (0 : ℝ))

theorem ofReal_exp_probeVariationalHeight {r : ℝ} (hr : 0 < r)
    (z : ContinuousPath × ContinuousPath) (hTop : continuumProbeSup r z.1 z.2 ≠ ∞) :
    ENNReal.ofReal (Real.exp (r * probeVariationalHeight r z)) = continuumProbeSup r z.1 z.2 := by
  rw [probeVariationalHeight, mul_div_cancel₀ _ hr.ne',
    Real.exp_log (ENNReal.toReal_pos (continuumProbeSup_pos r z).ne' hTop), ENNReal.ofReal_toReal hTop]

def probeMeshExponential (r : ℝ) (F : Finset ℝ) (z : ContinuousPath × ContinuousPath) : ℝ≥0∞ :=
  F.sup (continuumProbeAt r z.1 z.2)

theorem measurable_probeMeshExponential (r : ℝ) (F : Finset ℝ) :
    Measurable (probeMeshExponential r F) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    change Measurable (fun _ : ContinuousPath × ContinuousPath => (0 : ℝ≥0∞))
    exact measurable_const
  | @insert x F hx ih =>
    have h : probeMeshExponential r (insert x F) =
        fun z => continuumProbeAt r z.1 z.2 x ⊔ probeMeshExponential r F z := by
      funext z
      exact Finset.sup_insert
    rw [h]
    exact (measurable_continuumProbeAt r x).sup ih

def probeMeshHeight (r : ℝ) (F : Finset ℝ) (z : ContinuousPath × ContinuousPath) : ℝ :=
  Real.log (probeMeshExponential r F z).toReal / r

theorem measurable_probeMeshHeight (r : ℝ) (F : Finset ℝ) :
    Measurable (probeMeshHeight r F) :=
  (Real.measurable_log.comp (ENNReal.measurable_toReal.comp (measurable_probeMeshExponential r F))).div_const _

/-- The logarithm of the finite probe transform is the ordinary finite maximum. -/
theorem probeMeshHeight_eq_max {r : ℝ} (hr : 0 < r) {F : Finset ℝ} (hF : F.Nonempty)
    (z : ContinuousPath × ContinuousPath) :
    probeMeshHeight r F z =
      F.sup' hF (fun t => z.1 t + Real.sqrt 2 * z.2 t - 2 * r * max (-t) 0) := by
  let score (t : ℝ) := z.1 t + Real.sqrt 2 * z.2 t - 2 * r * max (-t) 0
  obtain ⟨t, ht, hMax⟩ := Finset.exists_mem_eq_sup' hF score
  have hAt (s : ℝ) : continuumProbeAt r z.1 z.2 s =
      ENNReal.ofReal (Real.exp (r * score s)) := rfl
  have hExp : probeMeshExponential r F z = ENNReal.ofReal (Real.exp (r * score t)) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro s hs
      have hs' := Finset.le_sup' score hs
      rw [hMax] at hs'
      rw [hAt]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs' hr.le))
    · rw [← hAt]
      exact Finset.le_sup (f := continuumProbeAt r z.1 z.2) ht
  rw [probeMeshHeight, hExp, ENNReal.toReal_ofReal (Real.exp_nonneg _), Real.log_exp,
    mul_div_cancel_left₀ _ hr.ne', hMax]

/-- Increasing finite meshes of dense union approximate the actual
continuous path supremum. -/
theorem tendsto_probeMeshHeight (r : ℝ) (F : ℕ → Finset ℝ)
    (hF : Monotone F) (hD : Dense (⋃ n, (F n : Set ℝ)))
    (z : ContinuousPath × ContinuousPath) (hFin : continuumProbeSup r z.1 z.2 ≠ ∞) :
    Tendsto (fun n => probeMeshHeight r (F n) z) atTop (𝓝 (probeVariationalHeight r z)) := by
  let g (t : ℝ) := continuumProbeAt r z.1 z.2 t
  let M (n : ℕ) := probeMeshExponential r (F n) z
  have hM : Monotone M := fun _ _ hn => Finset.sup_mono (hF hn)
  have hEq : (⨆ n, M n) = continuumProbeSup r z.1 z.2 := by
    apply le_antisymm
    · exact iSup_le fun n => Finset.sup_le fun t _ => le_iSup g t
    · apply iSup_le
      intro t
      have hSub : (⋃ n, (F n : Set ℝ)) ⊆ {s : ℝ | g s ≤ ⨆ n, M n} := by
        intro s hs
        obtain ⟨n, hn⟩ := mem_iUnion.mp hs
        exact (Finset.le_sup (f := g) hn).trans (le_iSup M n)
      exact closure_minimal hSub (isClosed_le (continuous_continuumProbeAt r z.1 z.2)
        continuous_const) (hD t)
  have hL := tendsto_atTop_iSup hM
  rw [hEq] at hL
  have hReal := (ENNReal.continuousAt_toReal hFin).tendsto.comp hL
  have hPos : 0 < (continuumProbeSup r z.1 z.2).toReal :=
    ENNReal.toReal_pos (continuumProbeSup_pos r z).ne' hFin
  exact ((Real.continuousAt_log hPos.ne').tendsto.comp hReal).div_const r

end Probe

namespace Airy

def parabolicTopWithBrownian (A : ProbabilityMeasure Ensemble) :
    ProbabilityMeasure (ContinuousPath × ContinuousPath) :=
  (A.map (((measurable_pi_apply 0).sub measurable_const :
      Measurable (fun L : Ensemble => L 0 - parabolaPath))).aemeasurable).prod
    ⟨twoSidedBrownianMeasure, inferInstance⟩

/-- The distribution of the supremum in the Brownian variational formula. -/
def brownianVariationalLaw (A : ProbabilityMeasure Ensemble) (r : ℝ) : ProbabilityMeasure ℝ :=
  (parabolicTopWithBrownian A).map (measurable_probeVariationalHeight r).aemeasurable

theorem ae_continuumProbeSup_ne_top {A : ProbabilityMeasure Ensemble}
    (hA : IsStationaryAiryLaw (A : Measure Ensemble)) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ z ∂(parabolicTopWithBrownian A : Measure (ContinuousPath × ContinuousPath)),
      continuumProbeSup r z.1 z.2 ≠ ∞ := by
  exact (ae_lt_top (measurable_continuumProbeSup r)
    (lintegral_stationaryAiryProbeSup_lt_top hA hr).ne).mono fun _ h => h.ne

/-- The manuscript's Airy probe expectation is the centered exponential
moment of the variational height. -/
theorem lintegral_continuumProbe_eq_variational_moment {A : ProbabilityMeasure Ensemble}
    (hA : IsStationaryAiryLaw (A : Measure Ensemble)) {r : ℝ} (hr : 0 < r) :
    (∫⁻ f, continuumProbe twoSidedBrownianMeasure r f
      ∂((A : Measure Ensemble).map (fun L : Ensemble => L 0 - parabolaPath))) =
      ENNReal.ofReal (Real.exp (-r ^ 3 / 3)) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (r * x)) ∂(brownianVariationalLaw A r : Measure ℝ) := by
  let ν := (A : Measure Ensemble).map (fun L : Ensemble => L 0 - parabolaPath)
  have hM : Measurable (fun f => ∫⁻ B, continuumProbeSup r f B ∂twoSidedBrownianMeasure) :=
    (measurable_continuumProbeSup r).lintegral_prod_right
  have hE : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (r * x))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id).exp
  change (∫⁻ f, ENNReal.ofReal (Real.exp (-r ^ 3 / 3)) *
    (∫⁻ B, continuumProbeSup r f B ∂twoSidedBrownianMeasure) ∂ν) = _
  rw [lintegral_const_mul _ hM, ← lintegral_prod _ (measurable_continuumProbeSup r).aemeasurable]
  change _ = _ * ∫⁻ x, ENNReal.ofReal (Real.exp (r * x)) ∂(ν.prod twoSidedBrownianMeasure).map _
  rw [lintegral_map hE (measurable_probeVariationalHeight r)]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_continuumProbeSup_ne_top hA hr] with z hz
  exact (ofReal_exp_probeVariationalHeight hr z hz).symm

/-- The finite mesh variational laws converge to the stated Airy–Brownian law. -/
theorem tendsto_brownianVariational_mesh {A : ProbabilityMeasure Ensemble}
    (hA : IsStationaryAiryLaw (A : Measure Ensemble)) {r : ℝ} (hr : 0 < r)
    (F : ℕ → Finset ℝ) (hF : Monotone F) (hD : Dense (⋃ n, (F n : Set ℝ))) :
    Tendsto (fun n => (parabolicTopWithBrownian A).map (measurable_probeMeshHeight r (F n)).aemeasurable)
      atTop (𝓝 (brownianVariationalLaw A r)) := by
  let ν := (parabolicTopWithBrownian A : Measure (ContinuousPath × ContinuousPath))
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  have he (n : ℕ) : (∫ x, g x ∂((parabolicTopWithBrownian A).map
      (measurable_probeMeshHeight r (F n)).aemeasurable : Measure ℝ)) =
    ∫ z, g (probeMeshHeight r (F n) z) ∂ν := by
    exact integral_map (measurable_probeMeshHeight r (F n)).aemeasurable g.continuous.aestronglyMeasurable
  have hE : (∫ x, g x ∂(brownianVariationalLaw A r : Measure ℝ)) =
    ∫ z, g (probeVariationalHeight r z) ∂ν := by
    exact integral_map (measurable_probeVariationalHeight r).aemeasurable g.continuous.aestronglyMeasurable
  simp_rw [he, hE]
  apply tendsto_integral_filter_of_norm_le_const
  · exact Eventually.of_forall fun n => (g.continuous.measurable.comp
      (measurable_probeMeshHeight r (F n))).aestronglyMeasurable
  · exact ⟨‖g‖, Eventually.of_forall fun n => ae_of_all _ fun z => g.norm_coe_le_norm _⟩
  · filter_upwards [ae_continuumProbeSup_ne_top hA hr] with z hz
    exact g.continuous.continuousAt.tendsto.comp (tendsto_probeMeshHeight r F hF hD z hz)

end Airy

end

end SixVertexJams

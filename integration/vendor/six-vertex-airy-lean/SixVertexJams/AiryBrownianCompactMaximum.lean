import SixVertexJams.AiryBrownianVariationalLaw
import SixVertexJams.CompactMeshMaximum

/-!
# Compact-window Airy–Brownian maxima and their mesh limits
-/

namespace SixVertexJams

open Set Filter MeasureTheory Probe Brownian LineEnsemble
open scoped ENNReal Topology

noncomputable section

namespace Probe

/-- The enlarged bulk is evaluated at its own space and height scales,
while the boundary noise stays at the original scales. -/
def deformedProbeWindow (r T c s : ℝ) (z : ContinuousPath × ContinuousPath) :
    C(Icc (-T) T, ℝ) :=
  ⟨fun t => c * z.1 (s * (t : ℝ)) + Real.sqrt 2 * z.2 t - 2*r * max (-(t : ℝ)) 0,
    by fun_prop⟩

theorem continuous_deformedProbeWindow (r T : ℝ) :
    Continuous (fun w : (ℝ × ℝ) × (ContinuousPath × ContinuousPath) =>
      deformedProbeWindow r T w.1.1 w.1.2 w.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun w : ((ℝ × ℝ) × (ContinuousPath × ContinuousPath)) × Icc (-T) T =>
    w.1.1.1 * w.1.2.1 (w.1.1.2 * (w.2 : ℝ)) +
      Real.sqrt 2 * w.1.2.2 w.2 - 2*r * max (-(w.2 : ℝ)) 0)
  fun_prop

theorem continuous_deformedProbeWindow_fixed (r T c s : ℝ) :
    Continuous (deformedProbeWindow r T c s) := by
  have h : Continuous (fun z : ContinuousPath × ContinuousPath => ((c,s), z)) :=
    continuous_const.prodMk continuous_id
  exact (continuous_deformedProbeWindow r T).comp h

def probeCompactHeight (r T : ℝ) (z : ContinuousPath × ContinuousPath) : ℝ :=
  ⨆ t : Icc (-T) T, deformedProbeWindow r T 1 1 z t

theorem continuous_probeCompactHeight (r : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    Continuous (probeCompactHeight r T) := by
  letI : Nonempty (Icc (-T) T) := ⟨⟨0, by constructor <;> linarith⟩⟩
  exact lipschitzWith_compactSup.continuous.comp
    (continuous_deformedProbeWindow_fixed r T 1 1)

theorem deformedProbeWindow_one (r T : ℝ) (z : ContinuousPath × ContinuousPath) (t : Icc (-T) T) :
    deformedProbeWindow r T 1 1 z t = continuumProbeHeight r z t := by
  simp [deformedProbeWindow, continuumProbeHeight]

theorem ofReal_exp_probeCompactHeight (r : ℝ) (hr : 0 ≤ r) {T : ℝ} (hT : 0 ≤ T)
    (z : ContinuousPath × ContinuousPath) :
    ENNReal.ofReal (Real.exp (r * probeCompactHeight r T z)) =
      truncatedContinuumProbeSup r T z.1 z.2 := by
  have h := ofReal_continuumProbeWindowValue r hr hT z.1 z.2
  rw [continuumProbeWindowValue, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)] at h
  have hc : ENNReal.ofReal (Real.exp (-(r^3)/3)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hC : ENNReal.ofReal (Real.exp (-(r^3)/3)) ≠ ∞ := ENNReal.ofReal_ne_top
  rw [ENNReal.mul_right_inj hc hC] at h
  unfold probeCompactHeight
  simp_rw [deformedProbeWindow_one]
  exact h

theorem probeCompactHeight_eq_log {r : ℝ} (hr : 0 < r) {T : ℝ} (hT : 0 ≤ T)
    (z : ContinuousPath × ContinuousPath) :
    probeCompactHeight r T z =
      Real.log (truncatedContinuumProbeSup r T z.1 z.2).toReal / r := by
  rw [← ofReal_exp_probeCompactHeight r hr.le hT, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    Real.log_exp, mul_div_cancel_left₀ _ hr.ne']

theorem tendsto_probeCompactHeight_atTop {r : ℝ} (hr : 0 < r) (z : ContinuousPath × ContinuousPath)
    (hFin : continuumProbeSup r z.1 z.2 ≠ ∞) :
    Tendsto (fun n : ℕ => probeCompactHeight r n z) atTop (𝓝 (probeVariationalHeight r z)) := by
  let M (n : ℕ) := truncatedContinuumProbeSup r n z.1 z.2
  have hM : Monotone M := by
    intro n m hnm
    dsimp only [M]
    rw [truncatedContinuumProbeSup_eq _ (Nat.cast_nonneg _),
      truncatedContinuumProbeSup_eq _ (Nat.cast_nonneg _)]
    refine iSup_le fun t => ?_
    have h : (n : ℝ) ≤ m := by exact_mod_cast hnm
    exact le_iSup (fun s : Icc (-(m : ℝ)) m => continuumProbeAt r z.1 z.2 s)
      ⟨t, ⟨(neg_le_neg h).trans t.prop.1, t.prop.2.trans h⟩⟩
  have he : (⨆ n, M n) = continuumProbeSup r z.1 z.2 := by
    apply le_antisymm
    · apply iSup_le
      intro n
      dsimp only [M]
      rw [truncatedContinuumProbeSup_eq _ (Nat.cast_nonneg _)]
      exact iSup_le fun t => le_iSup (continuumProbeAt r z.1 z.2) t
    · apply iSup_le
      intro t
      obtain ⟨n, hn⟩ := exists_nat_ge |t|
      apply le_trans ?_ (le_iSup M n)
      dsimp only [M]
      rw [truncatedContinuumProbeSup_eq _ (Nat.cast_nonneg _)]
      exact le_iSup (fun s : Icc (-(n : ℝ)) n => continuumProbeAt r z.1 z.2 s) ⟨t, abs_le.mp hn⟩
  have hL := tendsto_atTop_iSup hM
  rw [he] at hL
  have hP := ENNReal.toReal_pos (continuumProbeSup_pos r z).ne' hFin
  apply (((Real.continuousAt_log hP.ne').tendsto.comp
    ((ENNReal.continuousAt_toReal hFin).tendsto.comp hL)).div_const r).congr
  intro n
  exact (probeCompactHeight_eq_log hr (Nat.cast_nonneg _) z).symm

end Probe

namespace Airy

def brownianVariationalWindowLaw (A : ProbabilityMeasure Ensemble) (r : ℝ)
    {T : ℝ} (hT : 0 ≤ T) : ProbabilityMeasure ℝ :=
  (parabolicTopWithBrownian A).map (continuous_probeCompactHeight r hT).measurable.aemeasurable

theorem tendsto_brownianVariationalWindowLaw {A : ProbabilityMeasure Ensemble}
    (hA : IsStationaryAiryLaw (A : Measure Ensemble)) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => brownianVariationalWindowLaw A r (T := n) (Nat.cast_nonneg _))
      atTop (𝓝 (brownianVariationalLaw A r)) := by
  let ν := (parabolicTopWithBrownian A : Measure (ContinuousPath × ContinuousPath))
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  have he (n : ℕ) : (∫ x, g x ∂(brownianVariationalWindowLaw A r (T := n) (Nat.cast_nonneg _) :
      Measure ℝ)) = ∫ z, g (probeCompactHeight r n z) ∂ν := by
    exact integral_map ((continuous_probeCompactHeight r (Nat.cast_nonneg _)).measurable.aemeasurable)
      g.continuous.aestronglyMeasurable
  have hE : (∫ x, g x ∂(brownianVariationalLaw A r : Measure ℝ)) =
    ∫ z, g (probeVariationalHeight r z) ∂ν :=
    integral_map (measurable_probeVariationalHeight r).aemeasurable g.continuous.aestronglyMeasurable
  simp_rw [he, hE]
  apply tendsto_integral_filter_of_norm_le_const
  · exact Eventually.of_forall fun n => (g.continuous.comp
      (continuous_probeCompactHeight r (Nat.cast_nonneg _))).aestronglyMeasurable
  · exact ⟨‖g‖, Eventually.of_forall fun n => ae_of_all _ fun z => g.norm_coe_le_norm _⟩
  · filter_upwards [ae_continuumProbeSup_ne_top hA hr] with z hz
    exact g.continuous.continuousAt.tendsto.comp (tendsto_probeCompactHeight_atTop hr z hz)

def brownianVariationalWindowMeshLaw (A : ProbabilityMeasure Ensemble)
    (r T c s : ℝ) (F : Finset (Icc (-T) T)) (hF : F.Nonempty) : ProbabilityMeasure ℝ :=
  let g (z : ContinuousPath × ContinuousPath) := F.sup' hF (deformedProbeWindow r T c s z)
  have hg : Continuous g := Continuous.finset_sup'_apply hF fun i _ =>
    (continuous_eval_const i).comp (continuous_deformedProbeWindow_fixed r T c s)
  (parabolicTopWithBrownian A).map hg.measurable.aemeasurable

/-- The continuous maximum on a compact window is also the limit of
deformed finite meshes when the enlargement tends to zero. -/
theorem tendsto_brownianVariationalWindowMeshLaw (A : ProbabilityMeasure Ensemble)
    (r : ℝ) {T : ℝ} (hT : 0 ≤ T) (F : ℕ → Finset (Icc (-T) T))
    (hF : ∀ n, (F n).Nonempty) (hMono : Monotone F) (hD : Dense (⋃ n, (F n : Set (Icc (-T) T))))
    (c s : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 1)) (hs : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun n => brownianVariationalWindowMeshLaw A r T (c n) (s n) (F n) (hF n))
      atTop (𝓝 (brownianVariationalWindowLaw A r hT)) := by
  letI : Nonempty (Icc (-T) T) := ⟨⟨0, by constructor <;> linarith⟩⟩
  let ν := (parabolicTopWithBrownian A : Measure (ContinuousPath × ContinuousPath))
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let g (n : ℕ) (z : ContinuousPath × ContinuousPath) :=
    (F n).sup' (hF n) (deformedProbeWindow r T (c n) (s n) z)
  have hg (n : ℕ) : Continuous (g n) := Continuous.finset_sup'_apply (hF n) fun i _ =>
    (continuous_eval_const i).comp (continuous_deformedProbeWindow_fixed r T (c n) (s n))
  have he (n : ℕ) : (∫ x, f x ∂(brownianVariationalWindowMeshLaw A r T (c n) (s n) (F n) (hF n) :
      Measure ℝ)) = ∫ z, f (g n z) ∂ν :=
    integral_map ((hg n).measurable.aemeasurable) f.continuous.aestronglyMeasurable
  have hE : (∫ x, f x ∂(brownianVariationalWindowLaw A r hT : Measure ℝ)) =
    ∫ z, f (probeCompactHeight r T z) ∂ν :=
    integral_map ((continuous_probeCompactHeight r hT).measurable.aemeasurable) f.continuous.aestronglyMeasurable
  simp_rw [he, hE]
  apply tendsto_integral_filter_of_norm_le_const
  · exact Eventually.of_forall fun n => (f.continuous.comp (hg n)).aestronglyMeasurable
  · exact ⟨‖f‖, Eventually.of_forall fun n => ae_of_all _ fun z => f.norm_coe_le_norm _⟩
  · exact ae_of_all _ fun z => f.continuous.continuousAt.tendsto.comp
      (tendsto_sup'_dense_mesh_of_uniform F hF hMono hD
        ((continuous_deformedProbeWindow r T).continuousAt.tendsto.comp
          ((hc.prodMk_nhds hs).prodMk_nhds tendsto_const_nhds)))

end Airy

end

end SixVertexJams

import SixVertexJams.BrownianTube
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Uniform Brownian bridge tube probabilities

Compactness of the centered Lipschitz class makes the positive tube
probabilities uniform. Translating the affine chord reduces bridges
with prescribed bounded endpoints to this class.
-/

namespace SixVertexJams.Brownian

open Set MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

noncomputable section

/-- Centered paths with a common Lipschitz bound form a compact set. -/
theorem isCompact_centeredLipschitz (L : ℝ≥0) :
    IsCompact { f : UnitPath | LipschitzWith L f ∧ f unitTimeZero = 0 ∧ f unitTimeOne = 0 } := by
  let A : Set (BoundedContinuousFunction UnitTime ℝ) :=
    { f | LipschitzWith L f ∧ f unitTimeZero = 0 ∧ f unitTimeOne = 0 }
  have hcoe : Continuous (fun f : BoundedContinuousFunction UnitTime ℝ => (f : UnitTime → ℝ)) :=
    continuous_pi fun t => (BoundedContinuousFunction.lipschitz_eval_const t).continuous
  have hA : IsClosed A := by
    exact ((isClosed_setOf_lipschitzWith L).preimage hcoe).inter
      ((isClosed_eq ((BoundedContinuousFunction.lipschitz_eval_const unitTimeZero).continuous)
        continuous_const).inter
          (isClosed_eq ((BoundedContinuousFunction.lipschitz_eval_const unitTimeOne).continuous)
            continuous_const))
  have hI (f : BoundedContinuousFunction UnitTime ℝ) (t : UnitTime) (hf : f ∈ A) : f t ∈ Icc (-(L : ℝ)) L := by
    apply abs_le.mp
    have he := hf.1.dist_le_mul t unitTimeZero
    rw [hf.2.1, Real.dist_eq, sub_zero] at he
    have hd : dist t unitTimeZero ≤ 1 := by
      change |(t : ℝ) - 0| ≤ 1
      rw [sub_zero, abs_of_nonneg t.property.1]
      exact t.property.2
    exact he.trans ((mul_le_mul_of_nonneg_left hd L.property).trans_eq (mul_one _))
  have hE : Equicontinuous ((↑) : A → UnitTime → ℝ) :=
    (LipschitzWith.uniformEquicontinuous ((↑) : A → UnitTime → ℝ) L (fun f => f.property.1)).equicontinuous
  have hK := BoundedContinuousFunction.arzela_ascoli₂ _ isCompact_Icc A hA hI hE
  let e := ContinuousMap.isometryEquivBoundedOfCompact UnitTime ℝ
  have h := hK.image e.symm.continuous
  have he : e.symm '' A = { f : UnitPath | LipschitzWith L f ∧ f unitTimeZero = 0 ∧ f unitTimeOne = 0 } := by
    ext f
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro hf
      exact ⟨e f, hf, e.symm_apply_apply f⟩
  rwa [he] at h

/-- Standard bridge tube mass is bounded uniformly below on a centered
Lipschitz class. -/
theorem brownianUnitBridgeMeasure_lipschitz_tube_uniform (L : ℝ≥0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ q : ℝ≥0∞, 0 < q ∧
      ∀ f : UnitPath, LipschitzWith L f → f unitTimeZero = 0 → f unitTimeOne = 0 →
        q ≤ brownianUnitBridgeMeasure (Metric.ball f ε) := by
  let A : Set UnitPath := { f | LipschitzWith L f ∧ f unitTimeZero = 0 ∧ f unitTimeOne = 0 }
  have hA : IsCompact A := isCompact_centeredLipschitz L
  have hε' : 0 < ε / 2 := by positivity
  obtain ⟨S, hSA, hS, hcover⟩ := hA.finite_cover_balls hε'
  let T := hS.toFinset
  let M : UnitPath → ℝ≥0∞ := fun f => brownianUnitBridgeMeasure (Metric.ball f (ε / 2))
  have hM (f : UnitPath) (hf : f ∈ T) : 0 < M f := by
    have he : f ∈ A := hSA (hS.mem_toFinset.mp hf)
    exact brownianUnitBridgeMeasure_lipschitz_tube_pos f he.1 he.2.1 he.2.2 hε'
  refine ⟨T.inf M, (Finset.lt_inf_iff (by simp)).2 hM, fun f hf h0 h1 => ?_⟩
  obtain ⟨g, hg, hgf⟩ := mem_iUnion₂.mp (hcover (show f ∈ A from ⟨hf, h0, h1⟩))
  have hg' : g ∈ T := hS.mem_toFinset.mpr hg
  refine (Finset.inf_le hg').trans (measure_mono ?_)
  intro p hp
  have hpg : dist p g < ε / 2 := hp
  have hgf' : dist g f < ε / 2 := by simpa only [Metric.mem_ball, dist_comm g] using hgf
  exact (dist_triangle p g f).trans_lt (by linarith)

private theorem lipschitzWith_unitChord (x y : ℝ) :
    LipschitzWith ‖y - x‖₊ (unitChord x y) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq, unitChord_apply, unitChord_apply,
    show x + (y - x) * (s : ℝ) - (x + (y - x) * (t : ℝ)) =
      (y - x) * ((s : ℝ) - (t : ℝ)) by ring, abs_mul]
  rfl

private theorem bridgeFromTo_tube_eq_centered (x y : ℝ) (f : UnitPath) (ε : ℝ) :
    brownianUnitBridgeFromTo x y (Metric.ball f ε) =
      brownianUnitBridgeMeasure (Metric.ball (f - unitChord x y) ε) := by
  have hF : Measurable (fun g : UnitPath => g + unitChord x y) :=
    (continuous_id.add continuous_const).measurable
  rw [brownianUnitBridgeFromTo, Measure.map_apply hF Metric.isOpen_ball.measurableSet]
  apply congrArg (fun s => brownianUnitBridgeMeasure s)
  ext g
  change dist (g + unitChord x y) f < ε ↔ dist g (f - unitChord x y) < ε
  rw [dist_eq_norm, dist_eq_norm, show g + unitChord x y - f = g - (f - unitChord x y) by abel]

/-- For bounded endpoints, a common Lipschitz bound and a positive radius,
the affine Brownian bridge tube probability has a fixed positive lower
bound. The center path is required to share those endpoints. -/
theorem brownianUnitBridgeFromTo_lipschitz_tube_uniform (M L : ℝ≥0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℝ≥0∞, 0 < q ∧
      ∀ (x y : ℝ), |x| ≤ (M : ℝ) → |y| ≤ (M : ℝ) →
      ∀ f : UnitPath, LipschitzWith L f → f unitTimeZero = x → f unitTimeOne = y →
        q ≤ brownianUnitBridgeFromTo x y (Metric.ball f ε) := by
  obtain ⟨q, hq, h⟩ := brownianUnitBridgeMeasure_lipschitz_tube_uniform (L + 2 * M) hε
  refine ⟨q, hq, fun x y hx hy f hf h0 h1 => ?_⟩
  have hbound : ‖y - x‖₊ ≤ 2 * M := by
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_mul, NNReal.coe_ofNat, coe_nnnorm, Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith)
  have hf' : LipschitzWith (L + 2 * M) (f - unitChord x y : UnitPath) :=
    (hf.sub (lipschitzWith_unitChord x y)).weaken (add_le_add_right hbound _)
  rw [bridgeFromTo_tube_eq_centered]
  apply h _ hf'
  · change f unitTimeZero - unitChord x y unitTimeZero = 0
    rw [h0, unitChord_apply]
    simp [unitTimeZero]
  · change f unitTimeOne - unitChord x y unitTimeOne = 0
    rw [h1, unitChord_apply]
    simp [unitTimeOne]

end

end SixVertexJams.Brownian

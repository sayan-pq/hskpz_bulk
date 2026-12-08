import SixVertexJams.WeakTubeTransfer
import SixVertexJams.BrownianTubeUniform

namespace SixVertexJams.Brownian

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal

noncomputable section

private theorem continuous_unitChord : Continuous (fun p : ℝ × ℝ => unitChord p.1 p.2) := by
  unfold unitChord
  exact (ContinuousMap.continuous_const'.comp continuous_fst).add
    ((continuous_snd.sub continuous_fst).smul continuous_const)

private theorem chord_lipschitz_bounded (M : ℝ≥0) {a b : ℝ}
    (ha : |a| ≤ (M : ℝ)) (hb : |b| ≤ (M : ℝ)) :
    LipschitzWith (2 * M) (unitChord a b) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have h : |b - a| ≤ 2 * (M : ℝ) :=
    (abs_sub _ _).trans (by linarith only [ha, hb])
  simp only [Real.dist_eq, unitChord_apply, NNReal.coe_mul, NNReal.coe_ofNat]
  rw [show a + (b - a) * (s : ℝ) - (a + (b - a) * (t : ℝ)) =
    (b - a) * ((s : ℝ) - (t : ℝ)) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

/-- Uniform positive tube probabilities for approximating bridge laws,
given sequential weak convergence at every limit of bounded endpoints. -/
theorem exists_eventually_uniform_affine_bridge_tube (M L : ℝ≥0)
    (law : ℕ → (ℝ × ℝ) → ProbabilityMeasure UnitPath)
    (hWeak : ∀ (q : ℕ → ℕ) (p : ℕ → ℝ × ℝ) (p₀ : ℝ × ℝ),
      Tendsto q atTop atTop →
      (∀ n, |(p n).1| ≤ (M : ℝ) ∧ |(p n).2| ≤ (M : ℝ)) →
      Tendsto p atTop (𝓝 p₀) →
      Tendsto (fun n => law (q n) (p n)) atTop
        (𝓝 (⟨brownianUnitBridgeFromTo p₀.1 p₀.2, inferInstance⟩ : ProbabilityMeasure UnitPath)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ≥0∞, 0 < κ ∧ ∀ᶠ n in atTop, ∀ a b : ℝ,
      |a| ≤ (M : ℝ) → |b| ≤ (M : ℝ) →
      ∀ f : UnitPath, LipschitzWith L f → f unitTimeZero = a → f unitTimeOne = b →
        κ ≤ (law n (a, b) : Measure UnitPath) (Metric.ball f ε) := by
  let P : Set (ℝ × ℝ) := Icc (-(M : ℝ)) (M : ℝ) ×ˢ Icc (-(M : ℝ)) (M : ℝ)
  let C : Set UnitPath := {f | LipschitzWith (L + 2 * M) f ∧
    f unitTimeZero = 0 ∧ f unitTimeOne = 0}
  let A (p : (ℝ × ℝ) × UnitPath) : (ℝ × ℝ) × UnitPath :=
    (p.1, p.2 + unitChord p.1.1 p.1.2)
  let K := A '' (P ×ˢ C)
  let μ (p : ℝ × ℝ) : ProbabilityMeasure UnitPath :=
    ⟨brownianUnitBridgeFromTo p.1 p.2, inferInstance⟩
  have hK : IsCompact K := ((isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_centeredLipschitz (L + 2 * M))).image
      (continuous_fst.prodMk (continuous_snd.add (continuous_unitChord.comp continuous_fst)))
  have hP (p : (ℝ × ℝ) × UnitPath) (hp : p ∈ K) : |p.1.1| ≤ (M : ℝ) ∧ |p.1.2| ≤ (M : ℝ) := by
    obtain ⟨r, hr, rfl⟩ := hp
    obtain ⟨⟨hL, hR⟩, -⟩ := hr
    exact ⟨abs_le.mpr hL, abs_le.mpr hR⟩
  obtain ⟨δ, hδ, hBound⟩ := brownianUnitBridgeFromTo_lipschitz_tube_uniform M
    (L + 2 * M + 2 * M) (half_pos hε)
  have hTube (p : (ℝ × ℝ) × UnitPath) (hp : p ∈ K) :
      0 < (μ p.1 : Measure UnitPath) (Metric.ball p.2 (ε / 2)) := by
    have ⟨hL, hR⟩ := hP p hp
    obtain ⟨r, hr, rfl⟩ := hp
    have hC : r.2 ∈ C := hr.2
    have hf : LipschitzWith (L + 2 * M + 2 * M) (A r).2 :=
      hC.1.add (chord_lipschitz_bounded M hL hR)
    apply hδ.trans_le
    apply hBound r.1.1 r.1.2 hL hR _ hf
    · change r.2 unitTimeZero + unitChord r.1.1 r.1.2 unitTimeZero = r.1.1
      rw [hC.2.1]
      simp [unitChord_apply, unitTimeZero]
    · change r.2 unitTimeOne + unitChord r.1.1 r.1.2 unitTimeOne = r.1.2
      rw [hC.2.2]
      simp [unitChord_apply, unitTimeOne]
  obtain ⟨κ, hκ, hTail⟩ := exists_uniform_eventually_measure_ball_pos K hK law μ
    (fun q u p hq hu _ hlim => hWeak q (fun n => (u n).1) p.1 hq
      (fun n => hP (u n) (hu n)) ((continuous_fst.tendsto p).comp hlim)) hε hTube
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [hTail] with n hn
  intro a b ha hb f hf h0 h1
  apply hn ((a, b), f)
  refine ⟨((a, b), f - unitChord a b), ?_, ?_⟩
  · refine ⟨⟨abs_le.mp ha, abs_le.mp hb⟩, hf.sub (chord_lipschitz_bounded M ha hb), ?_, ?_⟩
    · change f unitTimeZero - unitChord a b unitTimeZero = 0
      rw [h0]
      simp [unitChord_apply, unitTimeZero]
    · change f unitTimeOne - unitChord a b unitTimeOne = 0
      rw [h1]
      simp [unitChord_apply, unitTimeOne]
  · simp [A]

end

end SixVertexJams.Brownian

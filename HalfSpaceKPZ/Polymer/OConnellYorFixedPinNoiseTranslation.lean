module

public import HalfSpaceKPZ.Polymer.OConnellYorFixedPinSheetTest
public import HalfSpaceKPZ.Probability.WienerSymmetry

/-! # Moving the common source clock on the actual white noise -/

noncomputable section
public section

open MeasureTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Physical translation that sends the original raw strips to those
with indices shifted by `j` and moves the raw clock by `s`. -/
@[expose] def oyFixedPinNoisePoint (N : ℕ) (j : ℤ) (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1+((j:ℝ)+(N:ℝ)*s)/√(N:ℝ),p.2+s)

theorem measurePreserving_oyFixedPinNoisePoint (N : ℕ) (j : ℤ) (s : ℝ) :
    MeasurePreserving (oyFixedPinNoisePoint N j s) volume volume :=
  measurePreserving_spaceTimeTranslate _ _

/-- Translation of each actual rescaled white-noise strip rectangle. -/
theorem oyDiffusiveNoisePullback_strip_translate {N : ℕ} (hN : 0 < N) (b c : ℕ) (s u v : ℝ) :
    Lp.compMeasurePreserving _ (measurePreserving_oyFixedPinNoisePoint N ((b:ℤ)-c) s)
      (oyDiffusiveNoisePullback N (oyStripIncrementTest b (s+u) (s+v))) =
    oyDiffusiveNoisePullback N (oyStripIncrementTest c u v) := by
  let P := oyDiffusivePoint N
  let Q := oyFixedPinNoisePoint N ((b:ℤ)-c) s
  let hQ := measurePreserving_oyFixedPinNoisePoint N ((b:ℤ)-c) s
  let A := oyStripIncrementTest b (s+u) (s+v)
  let B := oyStripIncrementTest c u v
  have hP : QuasiMeasurePreserving P (volume : Measure (ℝ × ℝ)) volume :=
    ⟨(measurable_oyDiffusivePoint N).aemeasurable,
      (map_volume_oyDiffusivePoint hN).symm ▸ Measure.smul_absolutelyContinuous⟩
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (oyDiffusiveNoisePullback N A) hQ,
    hQ.quasiMeasurePreserving.ae (coeFn_oyDiffusiveNoisePullback N A),
    coeFn_oyDiffusiveNoisePullback N B,
    (hP.comp hQ.quasiMeasurePreserving).ae (coeFn_oyStripIncrementTest b (s+u) (s+v)),
    hP.ae (coeFn_oyStripIncrementTest c u v)] with p h₁ h₂ h₃ h₄ h₅
  simp only [Function.comp_apply] at *
  rw [h₁,h₂,h₃]
  change oyDiffusiveTemperature N * A (P (Q p)) = oyDiffusiveTemperature N * B (P p)
  rw [show A (P (Q p)) = _ from h₄,show B (P p) = _ from h₅]
  have he : P (Q p) = ((P p).1+((b:ℤ)-c:ℤ),p.2+s) := oyDiffusivePoint_fixedPin_translate hN _ _ _
  rw [he]
  have hT : ((P p).1+((b:ℤ)-c:ℤ),p.2+s) ∈ oySpatialStrip b ×ˢ Ioc (s+u) (s+v) ↔
      P p ∈ oySpatialStrip c ×ˢ Ioc u v := by
    simp only [mem_prod,oySpatialStrip,mem_Ico,mem_Ioc,Int.cast_sub,Int.cast_natCast]
    change (_ ∧ _) ∧ (_ < p.2+s ∧ p.2+s ≤ _) ↔ (_ ∧ _) ∧ (u < p.2 ∧ p.2 ≤ v)
    constructor <;> rintro ⟨⟨h₀,h₁⟩,⟨h₂,h₃⟩⟩ <;>
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  by_cases hp : P p ∈ oySpatialStrip c ×ˢ Ioc u v
  · rw [indicator_of_mem (hT.mpr hp),indicator_of_mem hp]
  · rw [indicator_of_notMem (hT.not.mpr hp),indicator_of_notMem hp]

/-- Every point of a translated positive-time Brownian strip on the shared
noise has the correct translated realization, on one full-measure event. -/
theorem ae_oyFixedPinExponentLines_translate {N : ℕ} (hN : 0 < N) (b c : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    let e := reindexWhiteNoise (measurePreserving_oyFixedPinNoisePoint N ((b:ℤ)-c) s)
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ i : ℕ, ∀ u : ℝ, 0 ≤ u →
      oyFixedPinExponentLines N b (e ω) i (s+u)-oyFixedPinExponentLines N b (e ω) i s =
      oyFixedPinExponentLines N c ω i u := by
  intro e
  let hE := measurePreserving_reindexWhiteNoise (measurePreserving_oyFixedPinNoisePoint N ((b:ℤ)-c) s)
  let hP := measurePreserving_oyDiffusiveNoiseReindex hN
  have hPoint (i : ℕ) {u : ℝ} (hu : 0 ≤ u) : ∀ᵐ ω ∂whiteNoiseLaw,
      oyFixedPinExponentLines N b (e ω) i (s+u)-oyFixedPinExponentLines N b (e ω) i s =
      oyFixedPinExponentLines N c ω i u := by
    let a := oyStripIncrementTest (b+i) s (s+u)
    let d := oyStripIncrementTest (c+i) 0 u
    have hb := (hP.comp hE).quasiMeasurePreserving.ae_eq_comp
      (ae_oyWhiteNoiseSample_increment (b+i) hs (le_add_of_nonneg_right hu))
    have hc := hP.quasiMeasurePreserving.ae_eq_comp (ae_oyWhiteNoiseSample_increment (c+i) (by norm_num) hu)
    have ha := (hP.comp hE).quasiMeasurePreserving.ae_eq_comp (coeFn_whiteNoiseIntegral a)
    have hd := hP.quasiMeasurePreserving.ae_eq_comp (coeFn_whiteNoiseIntegral d)
    have hTest := oyDiffusiveNoisePullback_strip_translate hN (b+i) (c+i) s 0 u
    rw [add_zero] at hTest
    have hCast : (((b+i:ℕ):ℤ)-(c+i:ℕ)) = ((b:ℤ)-c) := by push_cast; ring
    simp only [hCast] at hTest
    filter_upwards [hb,hc,ha,hd] with ω hb hc ha hd
    simp only [Function.comp_apply] at hb hc ha hd
    change oyBrownianLines (oyWhiteNoiseSample (oyDiffusiveNoiseReindex N (e ω))) (b+i) (s+u) -
      oyBrownianLines (oyWhiteNoiseSample (oyDiffusiveNoiseReindex N (e ω))) (b+i) s = _ at hb
    change oyBrownianLines (oyWhiteNoiseSample (oyDiffusiveNoiseReindex N ω)) (c+i) u -
      oyBrownianLines (oyWhiteNoiseSample (oyDiffusiveNoiseReindex N ω)) (c+i) 0 = _ at hc
    rw [show oyBrownianLines (oyWhiteNoiseSample (oyDiffusiveNoiseReindex N ω)) (c+i) 0 = 0 from
      twoSidedBrownianPath_zero _,sub_zero] at hc
    simp only [oyFixedPinExponentLines,smul_apply,smul_eq_mul,← mul_sub,hb,hc]
    change whiteNoiseIntegral a (oyDiffusiveNoiseReindex N (e ω)) = _ at ha
    change whiteNoiseIntegral d (oyDiffusiveNoiseReindex N ω) = _ at hd
    rw [ha,hd]
    change oyDiffusiveTemperature N * ω (Lp.compMeasurePreserving _
      (measurePreserving_oyFixedPinNoisePoint N ((b:ℤ)-c) s) (oyDiffusiveNoisePullback N a)) =
      oyDiffusiveTemperature N * ω (oyDiffusiveNoisePullback N d)
    rw [hTest]
  have hr (i : ℕ) (q : ℚ) : ∀ᵐ ω ∂whiteNoiseLaw, 0 ≤ (q:ℝ) →
      oyFixedPinExponentLines N b (e ω) i (s+q)-oyFixedPinExponentLines N b (e ω) i s =
      oyFixedPinExponentLines N c ω i q := by
    by_cases h : 0 ≤ (q:ℝ)
    · exact (hPoint i h).mono fun ω hω _ ↦ hω
    · exact ae_of_all _ fun _ h' ↦ (h h').elim
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hr i)] with ω hω i u hu
  let A (v : ℝ) := oyFixedPinExponentLines N b (e ω) i (s+v)-oyFixedPinExponentLines N b (e ω) i s
  let D (v : ℝ) := oyFixedPinExponentLines N c ω i v
  let S := Set.range (fun q : {q : ℚ // 0 ≤ (q:ℝ)} ↦ (q.val:ℝ))
  have hS : EqOn A D S := by
    rintro _ ⟨q,rfl⟩
    exact hω i q q.property
  have hA : Continuous A := ((oyFixedPinExponentLines N b (e ω) i).continuous.comp
    (continuous_const.add continuous_id)).sub continuous_const
  have hD : Continuous D := (oyFixedPinExponentLines N c ω i).continuous
  apply hS.closure hA hD
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q,h₀,h₁⟩ := exists_rat_btwn (lt_add_of_pos_right u hε)
  refine ⟨q,⟨⟨q,hu.trans h₀.le⟩,rfl⟩,?_⟩
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr h₀),neg_sub]
  linarith

/-- Moving the entrance clock and raw rank on the actual fixed-pin
partition amounts to a deterministic white-noise translation. -/
theorem compMeasurePreserving_oyFixedPinWickTest_translate {N : ℕ} (hN : 0 < N) (b c k : ℕ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    let he := measurePreserving_reindexWhiteNoise (measurePreserving_oyFixedPinNoisePoint N ((b:ℤ)-c) s)
    Lp.compMeasurePreserving _ he (oyFixedPinWickTest N b k s (s+t)) =
      oyFixedPinWickTest N c k 0 t := by
  intro he
  let e := reindexWhiteNoise (measurePreserving_oyFixedPinNoisePoint N ((b:ℤ)-c) s)
  let X := oyFixedPinWickTest N b k s (s+t)
  change Lp.compMeasurePreserving e he X = _
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving X he,
    he.quasiMeasurePreserving.ae_eq_comp (oyFixedPinWickTest_ae_normalized hN b k hs (lt_add_of_pos_right s ht)),
    oyFixedPinWickTest_ae_normalized hN c k le_rfl ht,
    ae_oyFixedPinExponentLines_translate hN b c hs] with ω hX hB hC hω
  rw [hX]
  simp only [Function.comp_apply] at hB ⊢
  change X (e ω) = _
  unfold X
  rw [hB,hC,add_sub_cancel_left,sub_zero]
  congr 1
  let F := oyFixedPinExponentLines N b (e ω)
  let G (i : ℕ) := (F i).comp ⟨fun u ↦ s+u,continuous_const.add continuous_id⟩
  have h := oyPartition_translateTime 1 F 0 k s ht.le
  rw [add_zero] at h
  change oyPartition 1 G 0 k 0 t = oyPartition 1 F 0 k s (s+t) at h
  change oyPartition 1 F 0 k s (s+t) = _
  rw [←h]
  apply oyPartition_eq_of_lineIncrements 1 _ _ 0 k ht
  intro i _ u hu v hv
  have h₁ := hω i v hv.1
  have h₂ := hω i u hu.1
  change F i (s+v)-F i (s+u) = _
  change F i (s+v)-F i s = _ at h₁
  change F i (s+u)-F i s = _ at h₂
  linarith

end HalfSpaceKPZ.Polymer

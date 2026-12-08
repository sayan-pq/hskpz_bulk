import AHPortCompat
import AggarwalHuang.HermitianBridgeSharpSpectrumTail
import AggarwalHuang.LogCubeTail
import AggarwalHuang.ReferenceBridgeTail
import AggarwalHuang.ThreePointEstimate
import AggarwalHuang.TopBridgeNormalization

/-!
# Low intervals in the Brownian Gibbs ensemble

Lemma 6.4 uses the zero-endpoint Hermitian bridge identity and a
uniform spectral bound. The exponential error in the number of
bridges suffices for the logarithmic bound used in Proposition 6.3.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

private def lowCenteredEvent (m : ℕ) (T : ℝ) : Set Ensemble :=
  let r := onScaleTime (m+2)
  let a := T-4*r
  let b := T+4*r
  let c := (1 - 16 / Real.sqrt 2)*r^2
  {L | L 0 a ≤ c ∧ L 0 b ≤ c ∧
    ∀ t ∈ Icc a b, L (m+1) t ≤ parabolicHeight (t-T) - 20*r^2}

private theorem measurableSet_lowCenteredEvent_exterior (m : ℕ) (T : ℝ) :
    MeasurableSet[exteriorSigma 0 m (T-4*onScaleTime (m+2)) (T+4*onScaleTime (m+2))]
      (lowCenteredEvent m T) := by
  let r := onScaleTime (m+2)
  let a := T-4*r
  let b := T+4*r
  let c := (1 - 16 / Real.sqrt 2)*r^2
  let w := fun t : ℝ => parabolicHeight (t-T) - 20*r^2
  let D := Icc a b
  obtain ⟨s,hsD,hs,hDs⟩ := (TopologicalSpace.IsSeparable.of_separableSpace D).exists_countable_dense_subset
  have hw : Continuous w :=
    (((continuous_id.sub continuous_const).pow 2).neg.div_const _).sub continuous_const
  have he : {L : Ensemble | ∀ t ∈ D, L (m+1) t ≤ w t} =
      ⋂ t ∈ s, {L : Ensemble | L (m+1) t ≤ w t} := by
    ext L
    simp only [mem_setOf_eq, mem_iInter]
    exact ⟨fun h t ht => h t (hsD ht),fun h t ht =>
      closure_minimal (t := {v | L (m+1) v ≤ w v}) (fun v hv => h v hv)
        (isClosed_le (L (m+1)).continuous hw) (hDs ht)⟩
  change MeasurableSet[exteriorSigma 0 m a b]
    ({L | L 0 a ≤ c} ∩ ({L | L 0 b ≤ c} ∩ {L | ∀ t ∈ D, L (m+1) t ≤ w t}))
  rw [he]
  exact (measurableSet_le (measurable_eval_exterior 0 m 0 a b a (by simp)) measurable_const).inter
    ((measurableSet_le (measurable_eval_exterior 0 m 0 a b b (by simp)) measurable_const).inter
      (MeasurableSet.biInter hs fun t _ => measurableSet_le
        (measurable_eval_exterior 0 m (m+1) a b t (fun h => (Nat.not_succ_le_self m) (by simpa using h.1.2)))
        measurable_const))

private theorem lowReferenceMargin (m : ℕ) :
    let r := onScaleTime (m+2)
    let R := 13/4 * Real.sqrt ((m+1 : ℕ) : ℝ)
    Real.sqrt (8*r) * R ≤ (221/24:ℝ)*r^2 := by
  intro r R
  have hr : 0 < r := onScaleTime_pos (by omega)
  have hN : ((m+1:ℕ):ℝ) ≤ r^3 := by
    rw [show r^3 = (m+2:ℕ) from onScaleTime_cube _]
    exact_mod_cast Nat.le_add_right (m+1) 1
  have h8 : Real.sqrt 8 ≤ 17/6 := Real.sqrt_le_iff.mpr (by norm_num)
  have h := Real.sqrt_le_sqrt hN
  have hrN : Real.sqrt r * Real.sqrt (r^3) = r^2 := by
    rw [← Real.sqrt_mul hr.le, show r * r^3 = (r^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)]
  unfold R
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 8)]
  calc
    _ ≤ (Real.sqrt 8 * Real.sqrt r) * (13/4*Real.sqrt (r^3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num)) (by positivity)
    _ = (13/4*Real.sqrt 8)*(Real.sqrt r * Real.sqrt (r^3)) := by ring
    _ ≤ _ := by
      rw [hrN]
      exact mul_le_mul_of_nonneg_right (show 13/4*Real.sqrt 8 ≤ 221/24 by linarith only [h8])
        (sq_nonneg _)

private theorem lowCoefficients : (221/24:ℝ) ≤ 16 / Real.sqrt 2 - 2 ∧
    (221/24:ℝ) ≤ 21 - 16 / Real.sqrt 2 := by
  have h : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hu : Real.sqrt 2 ≤ 17/12 := Real.sqrt_le_iff.mpr (by norm_num)
  have hl : 7/5 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h₁ : 192/17 ≤ 16 / Real.sqrt 2 := (le_div_iff₀ h).mpr (by linarith only [hu])
  have h₂ : 16 / Real.sqrt 2 ≤ 80/7 := (div_le_iff₀ h).mpr (by linarith only [hl])
  exact ⟨by linarith only [h₁], by linarith only [h₂]⟩

private theorem lowCentered_of_gibbs
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hGibbs : HasBrownianGibbs 1 μ)
    {C c : ℝ} (hC : 0 < C)
    (hTail : ∀ n : ℕ, hermitianBridgeEigenMeasure n {p | 3*Real.sqrt (n:ℝ) < ‖p‖} ≤
      ENNReal.ofReal (C*Real.exp (-c*n))) (m : ℕ) (T : ℝ) :
    let r := onScaleTime (m+2)
    μ (lowCenteredEvent m T ∩ {L | -r^2 ≤ L 0 T}) ≤
      ENNReal.ofReal (4*C*Real.exp (-c*((m+1 : ℕ) : ℝ))) := by
  intro r
  have hr : 0 < r := onScaleTime_pos (by omega)
  let a := T-4*r
  let b := T+4*r
  let M := (1 - 16 / Real.sqrt 2)*r^2
  let D := Real.sqrt (b-a)
  let R := 13/4*Real.sqrt ((m+1:ℕ):ℝ)
  let e := C * Real.exp (-c*((m+1:ℕ):ℝ))
  have he : 0 < e := mul_pos hC (Real.exp_pos _)
  have hab : a < b := by dsimp only [a,b]; linarith only [hr]
  have hD : 0 < D := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  have hlen : b-a = 8*r := by dsimp only [a,b]; ring
  have hR : D*R ≤ 221/24*r^2 := by
    dsimp only [D]
    rw [hlen]
    exact lowReferenceMargin m
  have hRise : (3:ℝ)*Real.sqrt ((m+1:ℕ):ℝ) < R := by
    have h := Real.sqrt_pos.mpr (show 0 < ((m+1:ℕ):ℝ) by positivity)
    dsimp only [R]
    linarith only [h]
  have heq : 4*C*Real.exp (-c*((m+1:ℕ):ℝ)) = 4*e := by dsimp only [e]; ring
  rw [heq]
  by_cases he' : e < 1/4
  · obtain ⟨y, hy, hY, hRef, hRefTail⟩ := exists_smallPositiveReferenceEndpoints_tail
      hRise he he' zero_lt_one (hTail (m+1))
    let t₀ : UnitTime := ⟨1/2, by norm_num, by norm_num⟩
    have hMid : physicalTime a b t₀ = T := by
      rw [physicalTime_apply, hlen]
      change T-4*r + 8*r*(1/2) = T
      ring
    let θ := (-r^2-M)/D
    let fl (u : UnitTime) : EReal :=
      (((parabolicHeight (physicalTime a b u-T) - 20*r^2 - M)/D : ℝ) : EReal)
    have hp : Continuous (fun u => parabolicHeight (physicalTime a b u-T)) :=
      (((physicalTime a b).continuous.sub continuous_const).pow 2).neg.div_const _
    have hfl : Continuous fl :=
      continuous_coe_real_ereal.comp (((hp.sub continuous_const).sub continuous_const).div_const _)
    have hFloor (u : UnitTime) : fl u ≤ ((-R : ℝ) : EReal) := by
      change (((parabolicHeight (physicalTime a b u-T)-20*r^2-M)/D : ℝ) : EReal) ≤ _
      apply EReal.coe_le_coe
      apply (div_le_iff₀ hD).mpr
      have hp : parabolicHeight (physicalTime a b u-T) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (Real.sqrt_nonneg _)
      have h := mul_le_mul_of_nonneg_right lowCoefficients.2 (sq_nonneg r)
      dsimp only [M]
      nlinarith only [hp,h,hR]
    have hTopR : R ≤ θ := by
      apply (le_div_iff₀ hD).mpr
      have h := mul_le_mul_of_nonneg_right lowCoefficients.1 (sq_nonneg r)
      dsimp only [θ,M]
      nlinarith only [h,hR]
    obtain ⟨hRefPos,hRefQ⟩ := reference_avoidance_upperTail_le y hy hfl 0 t₀ hTopR hFloor hRef
    let E := lowCenteredEvent m T
    let F : Set (Block m) := {Z | -r^2 ≤ Z 0 t₀}
    have hF : MeasurableSet F :=
      measurableSet_le measurable_const ((continuous_eval_const _).measurable.comp (measurable_pi_apply 0))
    let H : Set (Block m) := {Z | θ ≤ Z 0 t₀}
    have hH : MeasurableSet H :=
      measurableSet_le measurable_const ((continuous_eval_const _).measurable.comp (measurable_pi_apply 0))
    have hF' : F = normalizeTopBlock a b M ⁻¹' H := by
      ext Z
      simp only [F, H, mem_preimage, mem_setOf_eq, normalizeTopBlock_apply]
      change _ ↔ (-r^2-M)/D ≤ (Z 0 t₀ - M)/D
      rw [div_le_div_iff_of_pos_right hD, sub_le_sub_iff_right]
    have hExt : MeasurableSet[exteriorSigma 0 m a b] E := measurableSet_lowCenteredEvent_exterior m T
    have hExt' := exteriorSigma_le 0 m a b E hExt
    obtain ⟨hAcc,hResampling⟩ := hGibbs.2.2 a b 0 m hab
    have hResult (L : Ensemble) (hO : StrictlyOrdered L)
        (hA : 0 < blockBridgeMeasure 1 a b 0 m L {Z | AcceptsBlock a b 0 m L Z})
        (hL : L ∈ E) : avoidanceBlockMeasure 1 a b 0 m L F ≤ ENNReal.ofReal (4*e) := by
      have hanti (s : ℝ) : Antitone (fun i : ℕ => L i s) :=
        (strictAnti_nat_of_succ_lt (fun i => hO i s)).antitone
      have hLeft (i : Fin (m+1)) : normalizedEndpoint a b M a m L i ≤ y i :=
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((hanti a (Nat.zero_le i.val)).trans hL.1))
          hD.le).trans (hY i).1
      have hRight (i : Fin (m+1)) : normalizedEndpoint a b M b m L i ≤ y i :=
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((hanti b (Nat.zero_le i.val)).trans hL.2.1))
          hD.le).trans (hY i).1
      have hlo (u : UnitTime) : normalizedFloor a b M m L u ≤ fl u := by
        apply EReal.coe_le_coe
        apply div_le_div_of_nonneg_right _ hD.le
        have htu : physicalTime a b u ∈ Icc a b := by
          rw [physicalTime_apply]
          exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab.le) u.property.1),
            by linarith only [mul_le_of_le_one_right (sub_nonneg.mpr hab.le) u.property.2]⟩
        exact sub_le_sub_right (hL.2.2 _ htu) _
      have hcomp := unitBridgeAvoidance_upperTail_compare hLeft hRight
        (continuous_normalizedFloor a b M m L) hfl continuous_const continuous_const hlo le_rfl
        0 t₀ θ (normalizedTopBridge_pos hab M m L hA) hRefPos
      rw [hF', avoidanceBlockMeasure_normalized_preimage hab M m L hH]
      refine hcomp.trans (hRefQ.trans ((mul_le_mul_right hRefTail 2).trans_eq ?_))
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    have hSub : E ∩ {L | -r^2 ≤ L 0 T} = E ∩ extractBlock a b 0 m ⁻¹' F := by
      ext L
      simp only [mem_inter_iff, mem_setOf_eq, mem_preimage, F, extractBlock,
        ContinuousMap.comp_apply, zero_add, Fin.val_zero, hMid]
    change μ (E ∩ _) ≤ ENNReal.ofReal (4*e)
    rw [hSub, (hResampling F hF).2 E hExt]
    calc
      _ ≤ ∫⁻ _ in E, ENNReal.ofReal (4*e) ∂μ := by
        apply setLIntegral_mono_ae' hExt'
        filter_upwards [hGibbs.2.1, hAcc] with L hO hA hL
        exact hResult L hO hA hL
      _ ≤ _ := by rw [setLIntegral_const]; exact mul_le_of_le_one_right' prob_le_one
  · have h : 1 ≤ 4*e := by linarith only [le_of_not_gt he']
    have hprob : μ (lowCenteredEvent m T ∩ {L | -r^2 ≤ L 0 T}) ≤ (1 : ℝ≥0∞) := prob_le_one
    exact hprob.trans (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h)

/-- Line i stays below the parabolic curve shifted down by d. -/
def lowLineOn (i : ℕ) (d : ℝ) (D : Set ℝ) : Set Ensemble :=
  {L | ∀ t ∈ D, L i t ≤ parabolicHeight t-d}

private theorem affineShift_centered_parabola (T : ℝ) (L : Ensemble) (i : ℕ) (t : ℝ) :
    affineShift (2*T/Real.sqrt 2) (-T^2/Real.sqrt 2) L i t =
      L i t - parabolicHeight t + parabolicHeight (t-T) := by
  simp only [affineShift_apply, parabolicHeight]
  ring

/-- Lemma 6.4 with an exponential bound in the rank. -/
theorem exists_lowInterval_with_top_le_of_gibbs
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ) :
    ∃ C > 0, ∃ c > 0, ∀ k : ℕ, 0 < k → ∀ T : ℝ,
      let r := onScaleTime k
      let a := T-4*r
      let b := T+4*r
      μ (lowLineOn (k-1) (20*r^2) (Icc a b) ∩ topEvent (r^2) {a,T,b}) ≤
        ENNReal.ofReal (C*Real.exp (-c*k)) := by
  obtain ⟨C,c,hC,hc,hTail⟩ := exists_hermitianBridgeEigenMeasure_sharpSpectrumTail
  let C' := 4*C * Real.exp c
  refine ⟨C', by dsimp only [C']; positivity, c, hc, ?_⟩
  intro k hk T
  by_cases hk' : k = 1
  · subst k
    intro r a b
    have hr : 0 < r := onScaleTime_pos (by omega)
    have hEmpty : lowLineOn (1-1) (20*r^2) (Icc a b) ∩ topEvent (r^2) {a,T,b} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro L ⟨hL,hR⟩
      have h₁ := hL T ⟨by dsimp only [a]; linarith only [hr],by dsimp only [b]; linarith only [hr]⟩
      have h₂ := (abs_le.mp (mem_topEvent.mp hR T (by simp))).1
      rw [parabolicResidual_eq_sub] at h₂
      change L 0 T ≤ parabolicHeight T - 20*r^2 at h₁
      nlinarith only [h₁,h₂,sq_pos_of_pos hr]
    rw [hEmpty, measure_empty]
    exact zero_le
  · let m := k-2
    have hk'' : m+2 = k := by dsimp only [m]; omega
    rw [← hk'']
    intro r a b
    let M := (1 - 16 / Real.sqrt 2)*r^2
    let p := affineShift (2*T/Real.sqrt 2) (-T^2/Real.sqrt 2)
    let ν := μ.map p
    have hp : Measurable p := measurable_affineShift _ _
    haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hp.aemeasurable
    have hν : HasBrownianGibbs 1 ν := hG.add_affine _ _
    let E := lowCenteredEvent m T ∩ {L | -r^2 ≤ L 0 T}
    have hE : MeasurableSet E :=
      (exteriorSigma_le 0 m a b _ (measurableSet_lowCenteredEvent_exterior m T)).inter
        (measurableSet_le measurable_const (measurable_eval 0 T))
    have hsub : lowLineOn (m+2-1) (20*r^2) (Icc a b) ∩ topEvent (r^2) {a,T,b} ⊆ p ⁻¹' E := by
      rintro L ⟨hL,hR⟩
      have he (t : ℝ) (ht : t ∈ ({a,T,b} : Set ℝ)) : |L 0 t - parabolicHeight t| ≤ r^2 := by
        simpa only [parabolicResidual_eq_sub] using mem_topEvent.mp hR t ht
      have hu (t : ℝ) (ht : t ∈ ({a,T,b} : Set ℝ)) :
          p L 0 t ≤ parabolicHeight (t-T)+r^2 := by
        change affineShift (2*T/Real.sqrt 2) (-T^2/Real.sqrt 2) L 0 t ≤ _
        rw [affineShift_centered_parabola]
        linarith only [(abs_le.mp (he t ht)).2]
      change (p L ∈ lowCenteredEvent m T ∧ -r^2 ≤ p L 0 T)
      refine ⟨⟨(hu a (by simp)).trans_eq ?_, (hu b (by simp)).trans_eq ?_, ?_⟩,?_⟩
      · simp only [a, sub_sub_cancel_left, parabolicHeight]
        ring
      · simp only [b, add_sub_cancel_left, parabolicHeight]
        ring
      · intro t ht
        have hh := hL t ht
        change L (m+1) t ≤ parabolicHeight t - 20*r^2 at hh
        change affineShift (2*T/Real.sqrt 2) (-T^2/Real.sqrt 2) L (m+1) t ≤ _
        rw [affineShift_centered_parabola]
        linarith only [hh]
      · change -r^2 ≤ affineShift (2*T/Real.sqrt 2) (-T^2/Real.sqrt 2) L 0 T
        rw [affineShift_centered_parabola, sub_self T]
        have hz : parabolicHeight 0 = 0 := by simp [parabolicHeight]
        rw [hz]
        linarith only [(abs_le.mp (he T (by simp))).1]
    refine (measure_mono hsub).trans ?_
    rw [← Measure.map_apply hp hE]
    exact (lowCentered_of_gibbs hν hC hTail m T).trans_eq (by
      congr 1
      unfold C'
      rw [mul_assoc _ (Real.exp c), ← Real.exp_add]
      push_cast
      congr 2
      ring)

/-- The bound of Lemma 6.4 with the printed logarithmic rate. -/
theorem exists_lowInterval_with_top_logCubeTail
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ) :
    ∃ C > 1, ∀ k : ℕ, 0 < k → ∀ T : ℝ,
      let r := onScaleTime k
      let a := T-4*r
      let b := T+4*r
      μ (lowLineOn (k-1) (20*r^2) (Icc a b) ∩ topEvent (r^2) {a,T,b}) ≤
        ENNReal.ofReal (C*Real.exp (-((Real.log (k:ℝ))^3))) := by
  obtain ⟨C,hC,c,hc,hB⟩ := exists_lowInterval_with_top_le_of_gibbs hG
  obtain ⟨K,hK,hB'⟩ := exists_exp_le_exp_neg_logCube_tail hc
  refine ⟨C*K+2, by nlinarith only [mul_pos hC (zero_lt_one.trans_le hK)],?_⟩
  intro k hk T
  refine (hB k hk T).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ C*(K*Real.exp (-((Real.log (k:ℝ))^3))) := mul_le_mul_of_nonneg_left (hB' k) hC.le
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)

end

end AggarwalHuang

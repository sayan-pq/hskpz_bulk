import AggarwalHuang.TallRectangleQuantileLimit
import AggarwalHuang.RecenteringBridgeLimit

/-!
# A measurable profile event for Proposition 16.1

Compact coefficient ranges give a closed block profile event. The
integrated Brownian Gibbs identity converts a uniform conditional
failure estimate on an exterior event into the claimed probability.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

abbrev TallAiryCoefficientBox (C : ℝ) :=
  Icc (-C) C × Icc (-C) C × Icc C⁻¹ C

/-- Profile fitting for the top part of a block on the physical interval
from minus twice to plus twice the on-scale time. -/
def tallAiryBlockProfileEvent (k m : ℕ) (C θ : ℝ) : Set (Block m) :=
  {p | ∃ a : TallAiryCoefficientBox C,
    ∀ i : Fin (m+1), i.val < ⌊θ^3*(k:ℝ)⌋₊ → ∀ s ∈ Icc (-θ) θ,
      |p i (tallBridgeUnitTime s)/onScaleTime k^2 -
        normalizedAiryProfile a.1 a.2.1 a.2.2 s (tallRectangleRank k i.val)| ≤ C*θ^3}

theorem isClosed_tallAiryBlockProfileEvent (k m : ℕ) {C θ : ℝ} (hC : 1 < C) :
    IsClosed (tallAiryBlockProfileEvent k m C θ) := by
  let P := TallAiryCoefficientBox C
  let I := {i : Fin (m+1) // i.val < ⌊θ^3*(k:ℝ)⌋₊}
  let S := Icc (-θ) θ
  let G (i : I) (s : S) (p : Block m × P) : ℝ :=
    p.1 i.val (tallBridgeUnitTime s)/onScaleTime k^2 -
      normalizedAiryProfile p.2.1 p.2.2.1 p.2.2.2 s (tallRectangleRank k i.val.val)
  letI : CompactSpace (Icc (-C) C) := isCompact_iff_compactSpace.mp isCompact_Icc
  letI : CompactSpace (Icc C⁻¹ C) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hG (i : I) (s : S) : Continuous (G i s) := by
    have hEval : Continuous (fun p : Block m × P =>
        p.1 i.val (tallBridgeUnitTime s)/onScaleTime k^2) :=
      ((continuous_eval_const (x := tallBridgeUnitTime s)).comp
        ((continuous_apply i.val).comp continuous_fst)).div_const _
    have h₁ : Continuous (fun p : Block m × P => (p.2.1:ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    have h₂ : Continuous (fun p : Block m × P => (p.2.2.1:ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
    have h₃ : Continuous (fun p : Block m × P => (p.2.2.2:ℝ)) :=
      continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
    have hDepth : Continuous (fun p : Block m × P => localAiryDepth p.2.2.2) := by
      apply continuous_iff_continuousAt.mpr
      intro p
      have hp : 0 < (p.2.2.2:ℝ) :=
        (inv_pos.mpr (by linarith : 0 < C)).trans_le p.2.2.2.property.1
      exact (continuousAt_localAiryDepth hp).comp'
        (f := fun p : Block m × P => (p.2.2.2:ℝ)) h₃.continuousAt
    exact hEval.sub (((h₁.add (h₂.mul continuous_const)).sub
      (h₃.mul continuous_const)).sub (hDepth.mul continuous_const))
  let A : Set (Block m × P) := ⋂ i : I, ⋂ s : S, {p | |G i s p| ≤ C*θ^3}
  have hA : IsClosed A :=
    isClosed_iInter fun i => isClosed_iInter fun s => isClosed_le (hG i s).abs continuous_const
  have hEq : tallAiryBlockProfileEvent k m C θ = Prod.fst '' A := by
    ext p
    constructor
    · rintro ⟨a,ha⟩
      refine ⟨(p,a),mem_iInter.mpr fun i => mem_iInter.mpr fun s => ?_,rfl⟩
      exact ha i.val i.property s.val s.property
    · rintro ⟨⟨p,a⟩,hp,rfl⟩
      exact ⟨a,fun i hi s hs => mem_iInter.mp (mem_iInter.mp hp ⟨i,hi⟩) ⟨s,hs⟩⟩
  rw [hEq]
  exact isClosedMap_fst_of_compactSpace _ hA

theorem extractBlock_tallBridgeUnitTime {k m : ℕ} {X : Ensemble} {s : ℝ}
    (hs : s ∈ Icc (-2:ℝ) 2) (i : Fin (m+1)) :
    extractBlock (-2*onScaleTime k) (2*onScaleTime k) 0 m X i (tallBridgeUnitTime s) =
      X i.val (s*onScaleTime k) := by
  simp only [extractBlock,zero_add,ContinuousMap.comp_apply,physicalTime_apply,
    tallBridgeUnitTime_coe_of_mem hs]
  congr 1
  ring

private theorem fitted_profile_of_extractBlock
    {k m : ℕ} {C θ : ℝ} {X : Ensemble} (hk : 0 < k)
    (hθ : θ ∈ Ioo (0:ℝ) (1/2)) (hRank : ⌊θ^3*(k:ℝ)⌋₊ ≤ m+1)
    (hFit : extractBlock (-2*onScaleTime k) (2*onScaleTime k) 0 m X ∈
      tallAiryBlockProfileEvent k m C θ) :
    ∃ a b c : ℝ, c ∈ Icc C⁻¹ C ∧
      ∀ i : Fin ⌊θ^3*(k:ℝ)⌋₊, ∀ t ∈ onScaleInterval k θ,
        |X i.val t-localAiryProfile k a b c i.val t| ≤ C*θ^3*onScaleTime k^2 := by
  obtain ⟨c,hc⟩ := hFit
  let T := onScaleTime k
  have hT : 0 < T := onScaleTime_pos hk
  refine ⟨c.1,c.2.1,c.2.2,c.2.2.property,?_⟩
  intro i t ht
  let j : Fin (m+1) := ⟨i.val,i.isLt.trans_le hRank⟩
  let s := t/T
  have hs : s ∈ Icc (-θ) θ := by
    exact ⟨(le_div_iff₀ hT).mpr ht.1,(div_le_iff₀ hT).mpr ht.2⟩
  have hs₂ : s ∈ Icc (-2:ℝ) 2 :=
    ⟨by linarith only [hs.1,hθ.2],by linarith only [hs.2,hθ.2]⟩
  have hV := hc j i.isLt s hs
  rw [extractBlock_tallBridgeUnitTime hs₂] at hV
  have hP := localAiryProfile_dilated k (c.1:ℝ) (c.2.1:ℝ) (c.2.2:ℝ) i.val s
  have hRankEq := tallRectangleRank_power hk i.val
  have hArg : s*T = t := div_mul_cancel₀ _ hT.ne'
  change |X i.val (s*T)/T^2 -
    normalizedAiryProfile c.1 c.2.1 c.2.2 s (tallRectangleRank k i.val)| ≤ C*θ^3 at hV
  have hId : T^2*normalizedAiryProfile c.1 c.2.1 c.2.2 s (tallRectangleRank k i.val) =
      localAiryProfile k c.1 c.2.1 c.2.2 i.val t := by
    rw [← hArg] 
    change _ = localAiryProfile k (c.1:ℝ) (c.2.1:ℝ) (c.2.2:ℝ) i.val (s*onScaleTime k)
    rw [hP,← onScaleTime_sq,normalizedAiryProfile]
    change T^2*((c.1:ℝ)+(c.2.1:ℝ)*s-(c.2.2:ℝ)*s^2-
      localAiryDepth c.2.2*(tallRectangleRank k i.val)^(2/3:ℝ)) =
      T^2*((c.1:ℝ)+(c.2.1:ℝ)*s-(c.2.2:ℝ)*s^2)-localAiryDepth c.2.2*onScaleRankHeight i.val
    rw [← hRankEq]
    ring
  have hSq : 0 < T^2 := sq_pos_of_pos hT
  have hEq : X i.val t-localAiryProfile k c.1 c.2.1 c.2.2 i.val t =
      (X i.val (s*T)/T^2 - normalizedAiryProfile c.1 c.2.1 c.2.2 s
        (tallRectangleRank k i.val))*T^2 := by
    rw [sub_mul,div_mul_cancel₀ _ hSq.ne',hArg,mul_comm _ (T^2),hId]
  rw [hEq,abs_mul,abs_of_pos hSq]
  exact mul_le_mul_of_nonneg_right hV hSq.le

/-- Integrating the conditional profile estimate on the local GAP event
gives Proposition 16.1 once the exterior and GAP error bounds hold. -/
theorem localAiryProfileGood_of_conditional_gapFit
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {k m : ℕ} {C θ ϖ : ℝ} (hk : 0 < k) (hC : 1 < C)
    (hθ : θ ∈ Ioo (0:ℝ) (1/2)) (hϖ : 0 ≤ ϖ) (hRank : ⌊θ^3*(k:ℝ)⌋₊ ≤ m+1)
    {D : Set Ensemble} {J : Set (Block m)} (hJ : MeasurableSet J)
    (hD : MeasurableSet[exteriorSigma 0 m (-2*onScaleTime k) (2*onScaleTime k)] D)
    (hPr : μ Dᶜ ≤ ENNReal.ofReal (3*ϖ/2))
    (hGapPr : μ (extractBlock (-2*onScaleTime k) (2*onScaleTime k) 0 m ⁻¹' J)ᶜ ≤ ENNReal.ofReal ϖ)
    (hConditional : ∀ᵐ X ∂μ.restrict D,
      avoidanceBlockMeasure 1 (-2*onScaleTime k) (2*onScaleTime k) 0 m X
        (J ∩ (tallAiryBlockProfileEvent k m C θ)ᶜ) ≤ ENNReal.ofReal (ϖ/2)) :
    LocalAiryProfileGood μ C θ ϖ k := by
  let a := -2*onScaleTime k
  let b := 2*onScaleTime k
  let F := tallAiryBlockProfileEvent k m C θ
  let E := D ∩ extractBlock a b 0 m ⁻¹' (J ∩ F)
  have hab : a < b := by dsimp [a,b]; linarith only [onScaleTime_pos hk]
  have hDM : MeasurableSet D := exteriorSigma_le _ _ _ _ D hD
  have hFM : MeasurableSet F := (isClosed_tallAiryBlockProfileEvent _ _ hC).measurableSet
  have hGood : μ (D ∩ extractBlock a b 0 m ⁻¹' (J ∩ Fᶜ)) ≤ ENNReal.ofReal (ϖ/2) := by
    rw [((hG.2.2 a b 0 m hab).2 (J ∩ Fᶜ) (hJ.inter hFM.compl)).2 D hD]
    refine (lintegral_mono_ae hConditional).trans ?_
    simp only [lintegral_const,Measure.restrict_apply_univ]
    exact mul_le_of_le_one_right' (prob_le_one : μ D ≤ 1)
  have hS : Eᶜ ⊆ Dᶜ ∪ ((extractBlock a b 0 m ⁻¹' J)ᶜ ∪
      (D ∩ extractBlock a b 0 m ⁻¹' (J ∩ Fᶜ))) := by
    intro X hX
    by_cases hXD : X ∈ D
    · by_cases hXJ : extractBlock a b 0 m X ∈ J
      · exact Or.inr (Or.inr ⟨hXD,hXJ,fun hf => hX ⟨hXD,hXJ,hf⟩⟩)
      · exact Or.inr (Or.inl hXJ)
    · exact Or.inl hXD
  refine ⟨E,hDM.inter ((measurable_extractBlock _ _ _ _) (hJ.inter hFM)),?_,?_⟩
  · refine (measure_mono hS).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add hPr ((measure_union_le _ _).trans (add_le_add hGapPr hGood))).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),show 3*ϖ/2+(ϖ+ϖ/2)=3*ϖ by ring]
  · exact fun X hX => fitted_profile_of_extractBlock hk hθ hRank hX.2.2

/-- The part of the GAP event read inside the resampled block. -/
def tallBlockGapEvent (m N : ℕ) (θ R : ℝ) : Set (Block m) :=
  {p | ∀ i j : Fin (m+1), i < j → ∀ s ∈ Icc (-θ) θ,
    p i (tallBridgeUnitTime s)-p j (tallBridgeUnitTime s) ≤ gapAllowance N R i.val j.val}

theorem isClosed_tallBlockGapEvent (m N : ℕ) (θ R : ℝ) :
    IsClosed (tallBlockGapEvent m N θ R) := by
  let I := {ij : Fin (m+1) × Fin (m+1) // ij.1 < ij.2}
  let S := Icc (-θ) θ
  let H (ij : I) (s : S) (p : Block m) :=
    p ij.val.1 (tallBridgeUnitTime s)-p ij.val.2 (tallBridgeUnitTime s)
  have hH (ij : I) (s : S) : Continuous (H ij s) :=
    ((continuous_eval_const (x := tallBridgeUnitTime s)).comp (continuous_apply ij.val.1)).sub
      ((continuous_eval_const (x := tallBridgeUnitTime s)).comp (continuous_apply ij.val.2))
  have he : tallBlockGapEvent m N θ R =
      ⋂ ij : I, ⋂ s : S, {p | H ij s p ≤ gapAllowance N R ij.val.1.val ij.val.2.val} := by
    ext p
    simp only [tallBlockGapEvent,mem_setOf_eq,mem_iInter]
    exact ⟨fun h ij s => h _ _ ij.2 s s.2,fun h i j hij s hs => h ⟨(i,j),hij⟩ ⟨s,hs⟩⟩
  rw [he]
  exact isClosed_iInter fun ij => isClosed_iInter fun s => isClosed_le (hH ij s) continuous_const

theorem extractBlock_mem_tallBlockGapEvent
    {X : Ensemble} {k m N : ℕ} {θ R : ℝ}
    (hk : 0 < k) (hm : m+1 ≤ N) (hθ : θ ∈ Ioo (0:ℝ) (1/2))
    (hGAP : X ∈ onScaleGapEvent N (onScaleInterval k 4) R) :
    extractBlock (-2*onScaleTime k) (2*onScaleTime k) 0 m X ∈ tallBlockGapEvent m N θ R := by
  intro i j hij s hs
  have hs₂ : s ∈ Icc (-2:ℝ) 2 := ⟨by linarith only [hs.1,hθ.2],by linarith only [hs.2,hθ.2]⟩
  have hT := onScaleTime_pos hk
  have hs₄ : s*onScaleTime k ∈ onScaleInterval k 4 := by
    change -4*onScaleTime k ≤ s*onScaleTime k ∧ s*onScaleTime k ≤ 4*onScaleTime k
    exact ⟨mul_le_mul_of_nonneg_right (by linarith only [hs₂.1]) hT.le,
      mul_le_mul_of_nonneg_right (by linarith only [hs₂.2]) hT.le⟩
  rw [extractBlock_tallBridgeUnitTime hs₂,extractBlock_tallBridgeUnitTime hs₂]
  exact hGAP i.val j.val hij (j.isLt.trans_le hm) _ hs₄

/-- Equation (16.29), adapted to the smaller measurable gap event on
the resampled block. -/
theorem extractBlock_fit_of_tallQuantileBounds
    {X : Ensemble} {k m M N : ℕ} {θ e U R C a b c : ℝ} {H : ℝ → ℝ → ℝ}
    (hk : 0 < k) (hMN : M ≤ N) (hM : k ≤ M) (hm : M ≤ m+1)
    (hθ : θ ∈ Ioo (0:ℝ) (1/2)) (he : e ≤ θ^4) (hR : 0 ≤ R)
    (hU : U+(R+3)+localAiryDepth c ≤ C)
    (ha : a ∈ Icc (-C) C) (hb : b ∈ Icc (-C) C) (hc : c ∈ Icc C⁻¹ C)
    (hEdge : ∀ t ∈ Icc (-θ) θ, ∀ y ∈ Icc 0 (2*θ^3),
      |H t y - normalizedAiryProfile a b c t y| ≤ U*θ^3)
    (hQuant : TallRectangleQuantileBounds X H k M θ e)
    (hLog : (Real.log (N:ℝ))^25 ≤ θ^4*onScaleTime k^2)
    (hG : extractBlock (-2*onScaleTime k) (2*onScaleTime k) 0 m X ∈ tallBlockGapEvent m N θ R) :
    extractBlock (-2*onScaleTime k) (2*onScaleTime k) 0 m X ∈ tallAiryBlockProfileEvent k m C θ := by
  have hT : 0 < onScaleTime k := onScaleTime_pos hk
  have hGap : ∀ i j : ℕ, i < j → j < M → ∀ t ∈ onScaleInterval k θ,
      X i t-X j t ≤ gapAllowance N R i j := by
    intro i j hij hjM t ht
    let l : Fin (m+1) := ⟨i,hij.trans (hjM.trans_le hm)⟩
    let r : Fin (m+1) := ⟨j,hjM.trans_le hm⟩
    let s := t/onScaleTime k
    have hs : s ∈ Icc (-θ) θ := ⟨(le_div_iff₀ hT).mpr ht.1,(div_le_iff₀ hT).mpr ht.2⟩
    have hs₂ : s ∈ Icc (-2:ℝ) 2 := ⟨by linarith only [hs.1,hθ.2],by linarith only [hs.2,hθ.2]⟩
    have hr : s*onScaleTime k = t := div_mul_cancel₀ _ hT.ne'
    have h := hG l r hij s hs
    rw [extractBlock_tallBridgeUnitTime hs₂,extractBlock_tallBridgeUnitTime hs₂,hr] at h
    exact h
  let T := onScaleTime k
  have hS : 0 < T^2 := sq_pos_of_pos hT
  have h := localAiryProfile_of_quantileBounds_of_localGap hk hMN hM hθ he hR hEdge hQuant hGap hLog
  refine ⟨⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩,?_⟩
  intro i hi s hs
  let j : Fin ⌊θ^3*(k:ℝ)⌋₊ := ⟨i.val,hi⟩
  have hsₒ : s*T ∈ onScaleInterval k θ :=
    ⟨mul_le_mul_of_nonneg_right hs.1 hT.le,mul_le_mul_of_nonneg_right hs.2 hT.le⟩
  have hs₂ : s ∈ Icc (-2:ℝ) 2 := ⟨by linarith only [hs.1,hθ.2],by linarith only [hs.2,hθ.2]⟩
  have bound := (h j (s*T) hsₒ).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hU (pow_nonneg hθ.1.le 3)) hS.le)
  have hProfile : localAiryProfile k a b c i.val (s*T) =
      normalizedAiryProfile a b c s (tallRectangleRank k i.val)*T^2 := by
    rw [show s*T = s*onScaleTime k from rfl,localAiryProfile_dilated,← onScaleTime_sq]
    change T^2*(a+b*s-c*s^2)-localAiryDepth c*onScaleRankHeight i.val = _
    rw [← tallRectangleRank_power hk i.val,normalizedAiryProfile]
    ring
  change |X i.val (s*T)-localAiryProfile k a b c i.val (s*T)| ≤ C*θ^3*T^2 at bound
  rw [extractBlock_tallBridgeUnitTime hs₂]
  change |X i.val (s*T)/T^2-normalizedAiryProfile a b c s (tallRectangleRank k i.val)| ≤ C*θ^3
  have heq : |X i.val (s*T)/T^2-normalizedAiryProfile a b c s (tallRectangleRank k i.val)| * T^2 =
      |X i.val (s*T)-localAiryProfile k a b c i.val (s*T)| := by
    have hE : (X i.val (s*T)/T^2-normalizedAiryProfile a b c s (tallRectangleRank k i.val))*T^2 =
        X i.val (s*T)-localAiryProfile k a b c i.val (s*T) := by
      rw [sub_mul,div_mul_cancel₀ _ hS.ne',← hProfile]
    rw [← hE,abs_mul,abs_of_pos hS]
  apply (mul_le_mul_iff_of_pos_right hS).mp
  rwa [heq]

/-- The block event to be integrated has no greater failure mass than
the conditional quantile estimate on its full-ensemble extension. -/
theorem measure_blockGap_without_profile_le_quantile_failure
    {μ : Measure Ensemble} {k m M N : ℕ} {θ e U R C a b c : ℝ} {H : ℝ → ℝ → ℝ}
    (hk : 0 < k) (hMN : M ≤ N) (hM : k ≤ M) (hm : M ≤ m+1)
    (hC : 1 < C) (hθ : θ ∈ Ioo (0:ℝ) (1/2)) (he : e ≤ θ^4) (hR : 0 ≤ R)
    (hU : U+(R+3)+localAiryDepth c ≤ C)
    (ha : a ∈ Icc (-C) C) (hb : b ∈ Icc (-C) C) (hc : c ∈ Icc C⁻¹ C)
    (hEdge : ∀ t ∈ Icc (-θ) θ, ∀ y ∈ Icc 0 (2*θ^3),
      |H t y - normalizedAiryProfile a b c t y| ≤ U*θ^3)
    (hLog : (Real.log (N:ℝ))^25 ≤ θ^4*onScaleTime k^2) :
    (μ.map (extractBlock (-2*onScaleTime k) (2*onScaleTime k) 0 m))
      (tallBlockGapEvent m N θ R ∩ (tallAiryBlockProfileEvent k m C θ)ᶜ) ≤
      μ {X | TallRectangleQuantileBounds X H k M θ e}ᶜ := by
  rw [Measure.map_apply (measurable_extractBlock _ _ _ _)
    ((isClosed_tallBlockGapEvent _ _ _ _).measurableSet.inter
      (isClosed_tallAiryBlockProfileEvent _ _ hC).measurableSet.compl)]
  apply measure_mono
  rintro X ⟨hGap,hX⟩ hQuant
  exact hX (extractBlock_fit_of_tallQuantileBounds hk hMN hM hm hθ he hR hU ha hb hc hEdge hQuant hLog hGap)

end

end AggarwalHuang

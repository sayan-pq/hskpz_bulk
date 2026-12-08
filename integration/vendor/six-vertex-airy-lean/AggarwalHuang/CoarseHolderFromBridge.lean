import AggarwalHuang.BridgeHolderTail
import AggarwalHuang.CenteredBottomBridgeTails
import AggarwalHuang.RecenteringCoarseHolder
import AggarwalHuang.MediumScaleArithmetic

/-!
# Coarse regularity on the mesoscopic Gibbs window

The proof of Proposition 7.1 only needs an eventual one-third
Hölder estimate on the smaller centered window. The normalized
interior bound is sufficient with a cutoff of order k².
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

private theorem eventually_centeredHolder_coefficient (A M₀ : ℝ)
    (hA : 1 ≤ A) (hM₀ : 0 ≤ M₀) :
    ∀ᶠ i : ℕ in atTop,
      let S := onScaleTime (i+1)
      let D := 6*A*S
      let k := (i:ℝ)+1
      let M := M₀*S^2
      let Q := k^2
      Real.sqrt D * (18*(Q+(M+2*Q)/(1/6))) ≤ k^5*D^(1/3:ℝ) := by
  let C := 18*(13+6*M₀)*(6*A)
  have hAsix : 1 ≤ 6*A := by linarith only [hA]
  have hk : Tendsto (fun i : ℕ => ((i:ℝ)+1)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [hk.eventually_ge_atTop C] with i hi
  intro S D k M Q
  have hS : 1 ≤ S := one_le_onScaleTime (Nat.succ_pos i)
  have hS' : S ≤ k := by
    simpa only [S,Nat.cast_add,Nat.cast_one] using onScaleTime_le_natCast (i+1)
  have hk₁ : 1 ≤ k := by dsimp only [k]; linarith only [Nat.cast_nonneg (α := ℝ) i]
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hAsix hS
  have hM : M ≤ M₀*Q := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans hS) hS' 2) hM₀
  have hD' : D ≤ 6*A*k := mul_le_mul_of_nonneg_left hS' (zero_le_one.trans hAsix)
  have hDe : 0 ≤ D := zero_le_one.trans hD
  have hSqrt : Real.sqrt D ≤ D := (Real.sqrt_le_iff.mpr
    ⟨hDe,by nlinarith only [mul_nonneg (sub_nonneg.mpr hD) hDe]⟩)
  have hP : 18*(Q+(M+2*Q)/(1/6)) ≤ 18*(13+6*M₀)*Q := by
    nlinarith only [hM]
  have hQ : 0 ≤ Q := sq_nonneg k
  have hN : 0 ≤ 18*(Q+(M+2*Q)/(1/6)) := by
    dsimp only [M]
    positivity
  have hi' : C ≤ k^2 := hi
  calc
    _ ≤ (6*A*k)*(18*(13+6*M₀)*Q) :=
      mul_le_mul (hSqrt.trans hD') hP hN (by positivity)
    _ = C*k^3 := by dsimp only [C,Q]; ring
    _ ≤ k^5 := by
      have h := mul_le_mul_of_nonneg_right hi' (pow_nonneg (zero_le_one.trans hk₁) 3)
      simpa only [← pow_add] using h
    _ ≤ _ := le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hk₁) 5)
      (Real.one_le_rpow hD (by norm_num))

set_option maxHeartbeats 1450000 in
private theorem normalizedCenteredCoarseBlock_le {C : ℝ} {Q₀ : ℝ}
    (hH : ∀ (m : ℕ) (x y : Fin (m+1) → ℝ) (f : UnitPath),
      x (Fin.last m)=0 → y (Fin.last m)=0 →
      ∀ κ M : ℝ, 0 < κ → κ < 1/2 → 0 ≤ M → (∀ t, f t ≤ M) →
      0 < SixVertexJams.Dyson.independentUnitBridges x y
        (unitBridgeAvoidanceEvent (fun t => (f t:EReal)) (fun _ => ⊤)) →
      ∀ Q ≥ Q₀, normalizedRestriction (SixVertexJams.Dyson.independentUnitBridges x y)
        (unitBridgeAvoidanceEvent (fun t => (f t:EReal)) (fun _ => ⊤))
        {p | ∃ s t : UnitTime, κ ≤ (s:ℝ) ∧ (s:ℝ) < t ∧ (t:ℝ) ≤ 1-κ ∧
          18*(Q+(M+2*Q)/κ)*((t:ℝ)-(s:ℝ))^(1/3:ℝ) < |p (Fin.last m) t-p (Fin.last m) s|} ≤
        ENNReal.ofReal (C*Real.exp (5*((m+1:ℕ):ℝ)-Q^2/16)))
    {i : ℕ} {A M₀ : ℝ} (hA : 1 ≤ A) (hM₀ : 0 ≤ M₀)
    (hQ : Q₀ ≤ ((i:ℝ)+1)^2)
    (hCoef : let S := onScaleTime (i+1)
      let D := 6*A*S
      let k := (i:ℝ)+1
      let M := M₀*S^2
      let Q := k^2
      Real.sqrt D*(18*(Q+(M+2*Q)/(1/6))) ≤ k^5*D^(1/3:ℝ))
    {L : Ensemble}
    (hLeft : L i (-(3*A)*onScaleTime (i+1)) = 0)
    (hRight : L i ((3*A)*onScaleTime (i+1)) = 0)
    (hFloor : ∀ t ∈ onScaleInterval (i+1) (3*A),
      L (i+1) t ≤ M₀*onScaleTime (i+1)^2*Real.sqrt (6*A*onScaleTime (i+1)))
    (hAcc : let a := -(3*A)*onScaleTime (i+1)
      let b := (3*A)*onScaleTime (i+1)
      0 < blockBridgeMeasure 1 a b 0 i L {Z | AcceptsBlock a b 0 i L Z}) :
    avoidanceBlockMeasure 1 (-(3*A)*onScaleTime (i+1)) ((3*A)*onScaleTime (i+1)) 0 i L
      (centeredCoarseBlockEvent i A)ᶜ ≤
      ENNReal.ofReal (C*Real.exp (5*((i+1:ℕ):ℝ)-(((i:ℝ)+1)^2)^2/16)) := by
  let S := onScaleTime (i+1)
  let a := -(3*A)*S
  let b := (3*A)*S
  let D := b-a
  let σ := Real.sqrt D
  let M := M₀*S^2
  let Q := ((i:ℝ)+1)^2
  let F := (centeredCoarseBlockEvent i A)ᶜ
  let N := normalizeTopBlock a b 0 (m := i)
  let f : UnitPath := ⟨fun t => (L (i+1) (physicalTime a b t))/σ, by fun_prop⟩
  let x := normalizedEndpoint a b 0 a i L
  let y := normalizedEndpoint a b 0 b i L
  have hD : D = 6*A*S := by dsimp only [D,a,b]; ring
  have hS : 0 < S := onScaleTime_pos (Nat.succ_pos i)
  have hDp : 0 < D := by rw [hD]; positivity
  have hab : a < b := sub_pos.mp hDp
  have hσ : 0 < σ := Real.sqrt_pos.mpr hDp
  have hM : 0 ≤ M := mul_nonneg hM₀ (sq_nonneg _)
  have hx : x (Fin.last i)=0 := by simp only [x,normalizedEndpoint,Fin.val_last,a,S,hLeft,sub_zero,zero_div]
  have hy : y (Fin.last i)=0 := by simp only [y,normalizedEndpoint,Fin.val_last,b,S,hRight,sub_zero,zero_div]
  have hI (t : UnitTime) : physicalTime a b t ∈ onScaleInterval (i+1) (3*A) := by
    have h₁ := mul_nonneg hDp.le t.property.1
    have h₂ := mul_le_of_le_one_right hDp.le t.property.2
    change a ≤ physicalTime a b t ∧ physicalTime a b t ≤ b
    rw [physicalTime_apply]
    change a ≤ a+D*(t:ℝ) ∧ a+D*(t:ℝ) ≤ b
    have h₃ : a+D=b := by dsimp only [D]; ring
    constructor <;> linarith only [h₁,h₂,h₃]
  have hf (t : UnitTime) : f t ≤ M := by
    change L (i+1) (physicalTime a b t)/σ ≤ M
    apply (div_le_iff₀ hσ).mpr
    have h := hFloor _ (hI t)
    change L (i+1) (physicalTime a b t) ≤ M*Real.sqrt (6*A*S) at h
    rw [← hD] at h
    exact h
  have hfNorm : normalizedFloor a b 0 i L = fun t => (f t:EReal) := by
    funext t
    simp [normalizedFloor, f, σ, D]
  have hPos : 0 < SixVertexJams.Dyson.independentUnitBridges x y
      (unitBridgeAvoidanceEvent (fun t => (f t:EReal)) (fun _ => ⊤)) := by
    rw [← hfNorm]
    exact normalizedTopBridge_pos hab 0 i L hAcc
  let G : Set (Block i) :=
    {p | ∃ s t : UnitTime, 1/6 ≤ (s:ℝ) ∧ (s:ℝ) < t ∧ (t:ℝ) ≤ 1-1/6 ∧
      18*(Q+(M+2*Q)/(1/6))*((t:ℝ)-(s:ℝ))^(1/3:ℝ) < |p (Fin.last i) t-p (Fin.last i) s|}
  let K := {t : UnitTime | (t:ℝ) ∈ Icc (1/6:ℝ) (1-1/6)}
  have hG : MeasurableSet G := by
    let g (p : Block i) (st : UnitTime × UnitTime) :=
      |p (Fin.last i) st.2 - p (Fin.last i) st.1| -
        18*(Q+(M+2*Q)/(1/6))*|(st.2:ℝ)-(st.1:ℝ)|^(1/3:ℝ)
    let J := {st : UnitTime × UnitTime | st.1 ∈ K ∧ st.2 ∈ K ∧ st.1 ≤ st.2}
    have he : G = {p | ∀ st ∈ J, g p st ≤ 0}ᶜ := by
      ext p
      simp only [G, J, K, mem_setOf_eq, mem_compl_iff, not_forall, not_le, g, sub_pos]
      constructor
      · rintro ⟨u,v,hu,huv,hv,h⟩
        exact ⟨(u,v),⟨⟨hu,huv.le.trans hv⟩,⟨hu.trans huv.le,hv⟩,huv.le⟩,
          by simpa only [abs_of_pos (sub_pos.mpr huv)] using h⟩
      · rintro ⟨⟨u,v⟩,⟨hu,hv,huv⟩,h⟩
        have hne : u ≠ v := by
          rintro rfl
          simp at h
        have hlt : (u:ℝ) < v := lt_of_le_of_ne (show (u:ℝ) ≤ v from huv) (fun h => hne (Subtype.ext h))
        exact ⟨u,v,hu.1,hlt,hv.2,by simpa only [abs_of_pos (sub_pos.mpr hlt)] using h⟩
    have hC (p : Block i) : Continuous (g p) := by
      have ht : Continuous (fun st : UnitTime × UnitTime => |(st.2:ℝ)-(st.1:ℝ)|) :=
        ((continuous_subtype_val.comp continuous_snd).sub
          (continuous_subtype_val.comp continuous_fst)).abs
      exact ((((p (Fin.last i)).continuous.comp continuous_snd).sub
        ((p (Fin.last i)).continuous.comp continuous_fst)).abs).sub
          (continuous_const.mul ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)).comp ht))
    have hM (st : UnitTime × UnitTime) : Measurable (fun p : Block i => g p st) :=
      (((bridgeBottom_eval_measurable i st.2).sub (bridgeBottom_eval_measurable i st.1)).abs).sub_const _
    rw [he]
    exact (measurableSet_forall_continuous_nonpos_on J g hC hM).compl
  have hCoef' : σ*(18*(Q+(M+2*Q)/(1/6))) ≤ ((i:ℝ)+1)^5*D^(1/3:ℝ) := by
    dsimp only [σ]
    rw [hD]
    exact hCoef
  have hSub : F ⊆ N ⁻¹' G := by
    intro p hp
    let J := physicalTime a b ⁻¹' onScaleInterval (i+1) (2*A)
    change ¬ (∀ u ∈ J, ∀ v ∈ J, |p (Fin.last i) v-p (Fin.last i) u| ≤
      ((i:ℝ)+1)^5*|physicalTime a b v-physicalTime a b u|^(1/3:ℝ)) at hp
    push_neg at hp
    obtain ⟨u,hu,v,hv,hBad⟩ := hp
    have hK (t : UnitTime) (ht : t ∈ J) : (t:ℝ) ∈ Icc (1/6:ℝ) (1-1/6) := by
      have hLo := ht.1
      have hHi := ht.2
      change -(2*A)*S ≤ a+D*(t:ℝ) at hLo
      change a+D*(t:ℝ) ≤ (2*A)*S at hHi
      change (1/6:ℝ) ≤ t ∧ (t:ℝ) ≤ 1-1/6
      constructor
      · apply (mul_le_mul_iff_right₀ hDp).mp
        change D*(1/6:ℝ) ≤ D*(t:ℝ)
        rw [hD] at hLo ⊢
        dsimp only [a] at hLo
        nlinarith only [hLo]
      · apply (mul_le_mul_iff_right₀ hDp).mp
        change D*(t:ℝ) ≤ D*(1-1/6)
        rw [hD] at hHi ⊢
        dsimp only [a] at hHi
        nlinarith only [hHi]
    have hne : u ≠ v := by
      rintro rfl
      simp at hBad
    have hUse (s t : UnitTime) (hs : s ∈ J) (ht : t ∈ J) (hst : (s:ℝ) < t)
        (h : ((i:ℝ)+1)^5*|physicalTime a b t-physicalTime a b s|^(1/3:ℝ) <
          |p (Fin.last i) t-p (Fin.last i) s|) :
        N p ∈ G := by
      refine ⟨s,t,(hK s hs).1,hst,(hK t ht).2,?_⟩
      have hDist : |physicalTime a b t-physicalTime a b s| = D*((t:ℝ)-(s:ℝ)) := by
        rw [physicalTime_apply,physicalTime_apply,show a+D*(t:ℝ)-(a+D*(s:ℝ))=
          D*((t:ℝ)-(s:ℝ)) by ring,abs_of_pos (mul_pos hDp (sub_pos.mpr hst))]
      rw [hDist,Real.mul_rpow hDp.le (sub_nonneg.mpr hst.le)] at h
      change _ < |normalizeTopBlock a b 0 p (Fin.last i) t-normalizeTopBlock a b 0 p (Fin.last i) s|
      rw [normalizeTopBlock_apply,normalizeTopBlock_apply,sub_zero,sub_zero,← sub_div,abs_div,abs_of_pos hσ]
      apply (lt_div_iff₀ hσ).mpr
      have h' := mul_le_mul_of_nonneg_right hCoef'
        (Real.rpow_nonneg (sub_nonneg.mpr hst.le) (1/3:ℝ))
      nlinarith only [h,h']
    rcases lt_or_gt_of_ne hne with h | h
    · exact hUse u v hu hv h hBad
    · apply hUse v u hv hu h
      rwa [abs_sub_comm (physicalTime a b u) (physicalTime a b v),
        abs_sub_comm (p (Fin.last i) u) (p (Fin.last i) v)]
  refine (measure_mono hSub).trans ?_
  change avoidanceBlockMeasure 1 a b 0 i L (normalizeTopBlock a b 0 ⁻¹' G) ≤ _
  rw [avoidanceBlockMeasure_normalized_preimage hab 0 i L hG]
  have h := hH i x y f hx hy (1/6) M (by norm_num) (by norm_num) hM hf hPos Q hQ
  change normalizedRestriction _ _ G ≤ _ at h
  rw [normalizedRestriction_apply_ratio _ _ hG] at h
  rw [hfNorm]
  exact h

set_option maxHeartbeats 1900000 in
/-- The coarse regularity estimate of Section 7 for every Brownian
Gibbs ensemble. The proof needs the bottom curve only. -/
theorem hasCoarseRegularity_of_brownianGibbs
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ) :
    HasCoarseRegularity μ := by
  obtain ⟨Q₀,_hQ₀,C,hC,hH⟩ := exists_avoidingUnitBridge_bottom_holder
  intro A hA B hB
  refine ⟨1+C,lt_add_of_pos_right _ hC,1/32,by norm_num,?_⟩
  let M₀ := 9*A^2+2*B+1
  have hM₀ : 0 ≤ M₀ := by dsimp only [M₀]; nlinarith only [sq_nonneg A,hB]
  have hk : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hQ : Tendsto (fun i : ℕ => ((i:ℝ)+1)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hk
  filter_upwards [eventually_centeredHolder_coefficient A M₀ hA hM₀,
    eventually_slope_regularAllowance hA hB, hQ.eventually_ge_atTop Q₀,
    hk.eventually_ge_atTop (160:ℝ)] with i hCoef hSlope hQ hLarge
  let S := onScaleTime (i+1)
  let a := -(3*A)*S
  let b := (3*A)*S
  let k := (i:ℝ)+1
  let E := coarseEndpointExterior i A B
  let F := (centeredCoarseBlockEvent i A)ᶜ
  have hS : 0 < S := onScaleTime_pos (Nat.succ_pos i)
  have hD : b-a = 6*A*S := by dsimp only [a,b]; ring
  have hab : a < b := by
    have hPos : 0 < 6*A*S := mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hA)) hS
    exact sub_pos.mp (hD.symm ▸ hPos)
  have hE : MeasurableSet[exteriorSigma 0 i a b] E := measurableSet_coarseEndpointExterior i A B
  have hE' : MeasurableSet E := exteriorSigma_le 0 i a b _ hE
  have hF : MeasurableSet F := (measurableSet_centeredCoarseBlockEvent i A).compl
  let p := removeChordSlope i a b
  let q := removeChordIntercept i a b
  have hp : Measurable[exteriorSigma 0 i a b] p :=
    ((measurable_eval_exterior 0 i i a b a (by simp)).sub
      (measurable_eval_exterior 0 i i a b b (by simp))).div_const _
  have hq : Measurable[exteriorSigma 0 i a b] q :=
    (measurable_eval_exterior 0 i i a b a (by simp)).neg.sub (hp.mul_const a)
  let sample (L : Ensemble) := extractBlock a b 0 i (chordCentered i a b L)
  have hLaw := (hG.conditional_affineShift hab 0 i hp hq hF).2 E hE
  let ε := ENNReal.ofReal (C*Real.exp (5*k-(k^2)^2/16))
  have hBound : ∀ᵐ L ∂(μ.restrict E),
      avoidanceBlockMeasure 1 a b 0 i (chordCentered i a b L) F ≤ ε := by
    filter_upwards [ae_restrict_of_ae (hG.2.2 a b 0 i hab).1, ae_restrict_of_ae hG.2.1,
      ae_restrict_mem hE'] with L hP hO hIn
    obtain ⟨ha,hb⟩ := chordCentered_endpoints i hab L
    have hP' : 0 < blockBridgeMeasure 1 a b 0 i (chordCentered i a b L)
        {Z | AcceptsBlock a b 0 i (chordCentered i a b L) Z} := by
      simpa only [chordCentered,blockBridgeMeasure_acceptance_affineShift] using hP
    have hFloor := coarseEndpoint_floorEnvelope hA hB hO hIn
    have hFloor' : ∀ t ∈ onScaleInterval (i+1) (3*A),
      chordCentered i a b L (i+1) t ≤ M₀*S^2*Real.sqrt (6*A*S) := by
      intro t ht
      rw [← hD]
      exact hFloor t ht
    have h := normalizedCenteredCoarseBlock_le hH hA hM₀ hQ hCoef ha hb hFloor' hP'
    simpa only [ε,k,Nat.cast_add,Nat.cast_one] using h
  have hProb : μ (E ∩ sample ⁻¹' F) ≤ ε := by
    change μ (E ∩ sample ⁻¹' F) =
      ∫⁻ L in E, avoidanceBlockMeasure 1 a b 0 i (chordCentered i a b L) F ∂μ at hLaw
    rw [hLaw]
    refine (lintegral_mono_ae hBound).trans ?_
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact mul_le_of_le_one_right' prob_le_one
  have hSub : (coarseRegularEvent i A)ᶜ ∩ E ⊆ (E ∩ sample ⁻¹' F) ∪ {L | ¬StrictlyOrdered L} := by
    rintro L ⟨hBad,hIn⟩
    by_cases hO : StrictlyOrdered L
    · exact Or.inl ⟨hIn,fun h => hBad (centeredCoarseBlockEvent_imp_coarse hA hB hSlope hO hIn h)⟩
    · exact Or.inr hO
  change μ ((coarseRegularEvent i A)ᶜ ∩
    topEvent (S^2) (onScaleEndpoints (i+1) (3*A)) ∩ _) ≤ _
  rw [inter_assoc]
  refine ((measure_mono hSub).trans (measure_union_le _ _)).trans ?_
  rw [ae_iff.mp hG.2.1,add_zero]
  refine hProb.trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hk' : (160:ℝ) ≤ k := hLarge
  have hk₁ : 1 ≤ k := (by norm_num : (1:ℝ) ≤ 160).trans hk'
  have hk₀ : 0 ≤ k := zero_le_one.trans hk₁
  have hLarge' : 160*k ≤ k^4 := by
    have hP : k ≤ k^3 := by
      have hh := mul_le_mul_of_nonneg_left (one_le_pow₀ hk₁ (n := 2)) hk₀
      nlinarith only [hh]
    have hT : 160 ≤ k^3 := hk'.trans hP
    exact (mul_le_mul_of_nonneg_right hT hk₀).trans_eq (by ring)
  have hExp : 5*k-(k^2)^2/16 ≤ -(1/32)*k^4 := by nlinarith only [hLarge']
  simpa only [k,Nat.cast_add,Nat.cast_one] using
    mul_le_mul (le_add_of_nonneg_left zero_le_one : C ≤ 1+C)
      (Real.exp_le_exp.mpr hExp) (Real.exp_nonneg _) (by positivity)

theorem hasRegularEstimates_of_brownianGibbs {μ : Measure Ensemble}
    [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ) : HasRegularEstimates μ :=
  hasRegularEstimates_of_onePair_and_coarse hG.2.1
    (hasOnePairRegularity_of_brownianGibbs hG)
    (hasCoarseRegularity_of_brownianGibbs hG)

end

end AggarwalHuang

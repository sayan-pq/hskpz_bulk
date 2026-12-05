module

public import HalfSpaceKPZ.Polymer.AiryBrownianGibbs
public import HalfSpaceKPZ.Probability.BrownianCompactTube

/-! # Two-rank gap comparisons at deterministic Airy window boundaries -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

private theorem scaledBrownianBridgePath_sub_eq (σ : ℝ) {T : ℝ≥0}
    (hσ : 0 < σ) (x₁ x₂ y₁ y₂ : ℝ) (p q : C(ℝ≥0,ℝ)) :
    scaledBrownianBridgePath σ T x₁ y₁ p - scaledBrownianBridgePath σ T x₂ y₂ q =
      scaledBrownianBridgePath (σ*√2) T (x₁-x₂) (y₁-y₂) ((√2)⁻¹ • (p-q)) := by
  have hS : 0 < (√2:ℝ) := by positivity
  ext t
  simp only [scaledBrownianBridgePath,sub_apply,smul_apply,smul_eq_mul,
    brownianBridgePath,ContinuousMap.coe_mk,bridge,centeredBridge]
  field_simp
  ring

private theorem measurableSet_all_gap_ge {n : ℕ} (T : ℝ≥0) (i j : Fin n) (b : ℝ) :
    MeasurableSet {p : BrownianBridgeFamily n | ∀ t ≤ T, b ≤ p i t-p j t} := by
  have h : {p : BrownianBridgeFamily n | ∀ t ≤ T, b ≤ p i t-p j t} =
      ⋂ t : Iic T, {p | b ≤ p i t.val-p j t.val} := by
    ext p
    simp only [mem_ofPred_eq,mem_iInter,Subtype.forall,mem_Iic]
  rw [h]
  exact (isClosed_iInter fun (t : Iic T) ↦ isClosed_le continuous_const
    (((continuous_eval_const t.val).comp (continuous_apply i)).sub
      ((continuous_eval_const t.val).comp (continuous_apply j)))).measurableSet

/-- The gap of two independent pins with variance σ² has the exact
reflection probability of one bridge with variance 2σ². -/
theorem brownianBridgeFamilyReferenceKernel_gap_ge {n l u : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeBandParameters n l u)
    (i j : Fin n) (hij : i ≠ j) (b : ℝ) :
    brownianBridgeFamilyReferenceKernel σ hT p {w | ∀ t ≤ T, b ≤ w i t-w j t} =
      if b < min (p.1 i-p.1 j) (p.2.1 i-p.2.1 j) then
        1-ENNReal.ofReal (exp (-2*(p.1 i-p.1 j-b)*(p.2.1 i-p.2.1 j-b)/((σ*√2)^2*(T:ℝ))))
      else 0 := by
  let Ω := C(ℝ≥0,ℝ)
  let ν : Measure (BrownianBridgeFamily n) := Measure.pi fun _ ↦ brownianPathLaw
  let F (w : BrownianBridgeFamily n) (r : Fin n) :=
    scaledBrownianBridgePath σ T (p.1 r) (p.2.1 r) (w r)
  let G (w : BrownianBridgeFamily n) : Ω × Ω := (w i,w j)
  let D (q : Ω × Ω) : Ω := (√2)⁻¹ • (q.1-q.2)
  let E : Set Ω := {q | ∀ t ≤ T, b ≤ scaledBrownianBridgePath (σ*√2) T (p.1 i-p.1 j) (p.2.1 i-p.2.1 j) q t}
  have mF : Measurable F := Measurable.of_eval fun r ↦
    ((measurable_brownianBridgePath T (p.1 r/σ) (p.2.1 r/σ)).const_smul σ).comp (measurable_pi_apply r)
  have mG : Measurable G := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have mD : Measurable D := ContinuousMap.measurable_iff_eval.mpr fun t ↦
    (((ContinuousMap.measurable_eval t).comp measurable_fst).sub
      ((ContinuousMap.measurable_eval t).comp measurable_snd)).const_mul _
  have mE : MeasurableSet E := by
    let L (q : Ω) := scaledBrownianBridgePath (σ*√2) T (p.1 i-p.1 j) (p.2.1 i-p.2.1 j) q
    have mL : Measurable L := by
      unfold L scaledBrownianBridgePath
      exact (measurable_brownianBridgePath T ((p.1 i-p.1 j)/(σ*√2))
        ((p.2.1 i-p.2.1 j)/(σ*√2))).const_smul (σ*√2)
    have hEq : E = ⋂ t : Iic T, {q | b ≤ L q t.val} := by
      ext q
      simp only [E,mem_ofPred_eq,mem_iInter,Subtype.forall,mem_Iic,L]
    have hB : MeasurableSet (⋂ t : Iic T, {q : Ω | b ≤ q t.val}) :=
      (isClosed_iInter fun (t : Iic T) ↦ isClosed_le continuous_const
        (continuous_eval_const t.val)).measurableSet
    rw [hEq]
    simpa only [preimage_iInter,preimage_ofPred_eq,L] using hB.preimage mL
  have hG : ν.map G = brownianPathLaw.prod brownianPathLaw := by
    have hEval (r : Fin n) : ν.map (fun w ↦ w r) = brownianPathLaw := by
      unfold ν
      rw [Measure.pi_map_eval]
      simp
    have hInd := iIndepFun_pi (μ := fun _ : Fin n ↦ brownianPathLaw) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
    change ν.map (fun w ↦ (w i,w j)) = _
    rw [(hInd.indepFun hij).map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable,hEval,hEval]
  rw [brownianBridgeFamilyReferenceKernel_apply]
  change (ν.map F) {w | ∀ t ≤ T, b ≤ w i t-w j t} = _
  rw [Measure.map_apply mF (measurableSet_all_gap_ge T i j b)]
  have hPre : F ⁻¹' {w | ∀ t ≤ T, b ≤ w i t-w j t} = G ⁻¹' (D ⁻¹' E) := by
    ext w
    change (∀ t ≤ T, b ≤ F w i t-F w j t) ↔
      ∀ t ≤ T, b ≤ scaledBrownianBridgePath (σ*√2) T (p.1 i-p.1 j) (p.2.1 i-p.2.1 j) (D (G w)) t
    apply forall_congr' fun t ↦ forall_congr' fun _ ↦ ?_
    have he := congrArg (fun f : C(ℝ≥0,ℝ) ↦ f t)
      (scaledBrownianBridgePath_sub_eq σ (T := T) hσ (p.1 i) (p.1 j) (p.2.1 i) (p.2.1 j) (w i) (w j))
    simp only [sub_apply] at he
    change b ≤ scaledBrownianBridgePath σ T (p.1 i) (p.2.1 i) (w i) t -
      scaledBrownianBridgePath σ T (p.1 j) (p.2.1 j) (w j) t ↔ _
    rw [he]
  rw [hPre,← Measure.map_apply mG (mD mE),hG,← Measure.map_apply mD mE]
  change ((brownianPathLaw.prod brownianPathLaw).map (fun q : Ω × Ω ↦ (√2)⁻¹ • (q.1-q.2))) E = _
  rw [map_brownianPathLaw_prod_normalized_difference]
  exact measure_scaledBrownianBridgePath_ge (mul_pos hσ (by positivity)) hT b

/-- At either pinned endpoint, a pair gap in a hard-conditioned Brownian
bridge ensemble almost surely dips below its endpoint value. -/
theorem brownianAvoidingBridgeFamilyKernel_gap_ge_endpoint_null {n l u : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeBandParameters n l u)
    (i j : Fin n) (hij : i ≠ j) (b : ℝ)
    (hb : b = p.1 i-p.1 j ∨ b = p.2.1 i-p.2.1 j) :
    brownianAvoidingBridgeFamilyKernel σ hT p {w | ∀ t ≤ T, b ≤ w i t-w j t} = 0 := by
  let Q : Set (BrownianBridgeFamily n) := {w | ∀ t ≤ T, b ≤ w i t-w j t}
  let μ := brownianBridgeFamilyReferenceKernel σ hT p
  let A := brownianBridgeBandEvent (n := n) T p.2.2.1 p.2.2.2
  have hb' : ¬ b < min (p.1 i-p.1 j) (p.2.1 i-p.2.1 j) := by
    rcases hb with hb | hb
    · exact not_lt.mpr (hb ▸ min_le_left _ _)
    · exact not_lt.mpr (hb ▸ min_le_right _ _)
  have h0 : μ Q = 0 := by
    change brownianBridgeFamilyReferenceKernel σ hT p _ = 0
    rw [brownianBridgeFamilyReferenceKernel_gap_ge hσ hT p i j hij,ite_eq_right hb']
  have mQ : MeasurableSet Q := measurableSet_all_gap_ge T i j b
  change (if μ A = 0 then μ else (μ A)⁻¹ • μ.restrict A) Q = 0
  split
  · exact h0
  · rw [smul_apply,smul_eq_mul,Measure.restrict_apply mQ,measure_mono_null inter_subset_left h0,mul_zero]

/-- For an actual parabolic Airy pair, its difference takes a smaller value
on each deterministic window than its value at either prescribed endpoint. -/
theorem ae_parabolicAiryGap_dips_below_endpoint (i j : ℕ) (hij : i ≠ j)
    (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (v : ℝ) (hv : v = a ∨ v = a+(T:ℝ)) :
    ∀ᵐ f ∂parabolicAiryRankedPathLaw, ∃ t : Iic T,
      f i (a+(t.val:ℝ))-f j (a+(t.val:ℝ)) < f i v-f j v := by
  let m := max i j
  let I : Fin (m+1) := ⟨i,Nat.lt_succ_of_le (le_max_left _ _)⟩
  let J : Fin (m+1) := ⟨j,Nat.lt_succ_of_le (le_max_right _ _)⟩
  let X := AiryTopBlockExterior m a T
  let Y := AiryTopBlockWindow m T
  let B := airyTopBlockBridgeParameters m a T
  let E := airyTopBlockExterior m a T
  let P := airyTopBlockWindow m a T
  let s : (Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ) := ⟨v,by
    rcases hv with rfl | rfl
    · exact Or.inl le_rfl
    · exact Or.inr le_rfl⟩
  let b (z : X) := z.2 I s-z.2 J s
  let Q : Set (X × Y) := {q | ∀ t : Iic T, b q.1 ≤ q.2 I t-q.2 J t}
  let D (w : BrownianBridgeFamily (m+1)) : Y := fun i ↦ (w i).restrict (Iic T)
  let K := airyTopBlockBridgeKernel m a hT
  let : LocallyCompactSpace (Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ) :=
    (isClosed_Iic.union isClosed_Ici).locallyCompactSpace
  let : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace
  have cB : Continuous b :=
    (((continuous_apply I).comp continuous_snd).eval_const s).sub
      (((continuous_apply J).comp continuous_snd).eval_const s)
  have mQ : MeasurableSet Q := by
    have hQ : Q = ⋂ t : Iic T, {q : X × Y | b q.1 ≤ q.2 I t-q.2 J t} := by
      ext q
      simp only [Q,mem_ofPred_eq,mem_iInter]
    rw [hQ]
    exact (isClosed_iInter fun (t : Iic T) ↦ isClosed_le (cB.comp continuous_fst)
      ((((continuous_apply I).comp continuous_snd).eval_const t).sub
        (((continuous_apply J).comp continuous_snd).eval_const t))).measurableSet
  have mD : Measurable D := Measurable.of_eval fun r ↦
    ContinuousMap.measurable_iff_eval.mpr fun t ↦
      (ContinuousMap.measurable_eval t.val).comp (measurable_pi_apply r)
  have hNull : (parabolicAiryRankedPathLaw.map (fun f ↦ (E f,P f))) Q = 0 := by
    have hLaw : parabolicAiryRankedPathLaw.map (fun f ↦ (E f,P f)) =
        (parabolicAiryRankedPathLaw.map E) ⊗ₘ K := parabolicAiryTopBlockBrownianGibbs m a T hT
    rw [hLaw,Measure.compProd_apply mQ]
    rw [← lintegral_zero (μ := parabolicAiryRankedPathLaw.map E)]
    apply lintegral_congr
    intro z
    have hK : K z = (brownianAvoidingBridgeFamilyKernel (√2) hT (B z)).map D := by
      unfold K airyTopBlockBridgeKernel
      rw [Kernel.map_apply _ mD,Kernel.comap_apply]
    have hSec : MeasurableSet (Prod.mk z ⁻¹' Q) := measurable_prodMk_left mQ
    rw [hK,Measure.map_apply mD hSec]
    have hPre : D ⁻¹' (Prod.mk z ⁻¹' Q) = {p : BrownianBridgeFamily (m+1) | ∀ t ≤ T, b z ≤ p I t-p J t} := by
      ext p
      simp only [Q,mem_preimage,mem_ofPred_eq,Subtype.forall,mem_Iic]
      rfl
    rw [hPre]
    apply brownianAvoidingBridgeFamilyKernel_gap_ge_endpoint_null (by positivity) hT _ I J
      (fun h ↦ hij (congrArg Fin.val h))
    rcases hv with h | h
    · left
      have hs : s = ⟨a,Or.inl le_rfl⟩ := Subtype.ext h
      unfold b
      rw [hs]
      rfl
    · right
      have hs : s = ⟨a+(T:ℝ),Or.inr le_rfl⟩ := Subtype.ext h
      unfold b
      rw [hs]
      rfl
  have hAE := measure_eq_zero_iff_ae_notMem.mp hNull
  have mObs : Measurable (fun f ↦ (E f,P f)) :=
    (continuous_airyTopBlockExterior m a T).measurable.prodMk
      (continuous_airyTopBlockWindow m a T).measurable
  filter_upwards [ae_of_ae_map mObs.aemeasurable hAE] with f hf
  change ¬ ∀ t : Iic T, f i v-f j v ≤ f i (a+(t.val:ℝ))-f j (a+(t.val:ℝ)) at hf
  push Not at hf
  exact hf

/-- At any deterministic time, the gap between distinct parabolic Airy
ranks dips below that time's value arbitrarily close on the left. -/
theorem ae_parabolicAiryGap_dips_below_from_left (i j : ℕ) (hij : i ≠ j) (y : ℝ) :
    ∀ᵐ f ∂parabolicAiryRankedPathLaw, ∀ a < y, ∃ s ∈ Ioo a y,
      f i s-f j s < f i y-f j y := by
  have hQ (a : {q : ℚ // (q:ℝ) < y}) :
      ∀ᵐ f ∂parabolicAiryRankedPathLaw, ∃ s, (a.val:ℝ) ≤ s ∧ s < y ∧
        f i s-f j s < f i y-f j y := by
    let T := (y-(a.val:ℝ)).toNNReal
    have hT : 0 < T := Real.toNNReal_pos.mpr (sub_pos.mpr a.property)
    have he : (a.val:ℝ)+(T:ℝ) = y := by
      unfold T
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr a.property.le)]
      ring
    filter_upwards [ae_parabolicAiryGap_dips_below_endpoint i j hij (a.val:ℝ) hT y (Or.inr he.symm)] with f hf
    obtain ⟨t,ht⟩ := hf
    let s : ℝ := (a.val:ℝ)+(t.val:ℝ)
    have hs : s ≤ y := by
      have hle : (t.val:ℝ) ≤ (T:ℝ) := NNReal.coe_le_coe.mpr t.property
      linarith only [hle,he]
    change f i s-f j s < f i y-f j y at ht
    have hs' : s ≠ y := by
      intro e
      rw [e] at ht
      exact (lt_irrefl _) ht
    exact ⟨s,le_add_of_nonneg_right t.val.coe_nonneg,lt_of_le_of_ne hs hs',ht⟩
  filter_upwards [ae_all_iff.mpr hQ] with f hf
  intro a ha
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn ha
  obtain ⟨s,hs₁,hs₂,hs₃⟩ := hf ⟨r,hr'⟩
  exact ⟨s,⟨hr.trans_le hs₁,hs₂⟩,hs₃⟩

/-- Each left neighborhood of a deterministic observation time contains
both a smaller and a larger gap than the observed pair gap. -/
theorem ae_parabolicAiryGap_oscillates_from_left (i j : ℕ) (hij : i ≠ j) (y : ℝ) :
    ∀ᵐ f ∂parabolicAiryRankedPathLaw, ∀ a < y,
      (∃ s ∈ Ioo a y, f i s-f j s < f i y-f j y) ∧
      (∃ t ∈ Ioo a y, f i y-f j y < f i t-f j t) := by
  filter_upwards [ae_parabolicAiryGap_dips_below_from_left i j hij y,
    ae_parabolicAiryGap_dips_below_from_left j i hij.symm y] with f h₁ h₂
  intro a ha
  obtain ⟨t,ht,hGt⟩ := h₂ a ha
  exact ⟨h₁ a ha,⟨t,ht,by linarith only [hGt]⟩⟩

end HalfSpaceKPZ.Polymer

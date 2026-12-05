module

public import HalfSpaceKPZ.Polymer.AiryBridgeRepresentation
import HalfSpaceKPZ.Probability.BrownianBridgeLowerProbe
import Mathlib.MeasureTheory.OuterMeasure.Basic

/-! # Brownian tube estimates for well-separated bridge pins -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators

namespace HalfSpaceKPZ.Polymer

theorem isOpen_bridgeStaysInTube (T : ℝ≥0) (a b w : ℝ) :
    IsOpen {f : C(ℝ≥0,ℝ) | bridgeStaysInTube T a b w f} := by
  let c : C(ℝ≥0,ℝ) := ⟨bridgePinLine T a b,
    continuous_const.add ((NNReal.continuous_coe.div_const _).mul_const _)⟩
  have hK : IsCompact (Iic T) := by
    simpa only [Icc_bot] using (isCompact_Icc (a := (⊥ : ℝ≥0)) (b := T))
  have hOpen := (ContinuousMap.isOpen_setOfPred_mapsTo (Y := ℝ) hK
    (isOpen_Ioo (a := -w) (b := w))).preimage (continuous_id.sub (continuous_const (y := c)))
  convert hOpen using 1
  ext p
  change (∀ s ≤ T, |p s-c s| < w) ↔ ∀ s ∈ Iic T, (p-c) s ∈ Ioo (-w) w
  simp only [sub_apply,mem_Iic,mem_Ioo,abs_lt]

private theorem scaledBrownianBridgePath_sub_pinLine {σ : ℝ} (hσ : 0 < σ) (T : ℝ≥0)
    (a b : ℝ) (p : C(ℝ≥0,ℝ)) (s : ℝ≥0) :
    scaledBrownianBridgePath σ T a b p s-bridgePinLine T a b s = scaledBrownianBridgePath σ T 0 0 p s := by
  simp only [scaledBrownianBridgePath,smul_apply,smul_eq_mul,brownianBridgePath,ContinuousMap.coe_mk,
    bridge,bridgePinLine,zero_div,sub_zero,mul_zero,add_zero]
  field_simp
  ring

/-- A centered tube estimate for one free bridge. Using half the tube
width in the reflection formula accommodates the strict tube event. -/
theorem scaledBrownianBridgeReferenceMeasure_tube_compl_le
    {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T) (a b : ℝ) {w : ℝ} (hw : 0 < w) :
    scaledBrownianBridgeReferenceMeasure σ T a b {f | ¬ bridgeStaysInTube T a b w f} ≤
      2*ENNReal.ofReal (Real.exp (-(w^2)/(2*σ^2*(T:ℝ)))) := by
  let μ := brownianPathLaw
  let p₀ (p : C(ℝ≥0,ℝ)) := scaledBrownianBridgePath σ T 0 0 p
  let D := brownianBridgeDip σ T 0 0 (-(w/2))
  have mD : MeasurableSet D := measurableSet_brownianBridgeDip σ T 0 0 (-(w/2))
  let e := ENNReal.ofReal (Real.exp (-(w^2)/(2*σ^2*(T:ℝ))))
  have hBad : μ D = e := by
    unfold D μ e
    rw [measure_brownianBridgeDip hσ hT (by linarith : -(w/2) < (0:ℝ)) (by linarith : -(w/2) < (0:ℝ))]
    congr 2
    field_simp
    ring
  have hNeg : μ ((fun p : C(ℝ≥0,ℝ) ↦ -p) ⁻¹' D) = e := by
    rw [← Measure.map_apply measurePreserving_neg_brownianPath.measurable mD,
      measurePreserving_neg_brownianPath.map_eq,hBad]
  have hp₀ (p : C(ℝ≥0,ℝ)) (s : ℝ≥0) : p₀ (-p) s = -(p₀ p s) := by
    simp only [p₀,scaledBrownianBridgePath,brownianBridgePath,ContinuousMap.coe_mk,bridge,centeredBridge,
      smul_apply,smul_eq_mul,neg_apply,zero_div,sub_zero,mul_zero,add_zero]
    ring
  unfold scaledBrownianBridgeReferenceMeasure
  have mf : Measurable (scaledBrownianBridgePath σ T a b) :=
    (measurable_brownianBridgePath T (a/σ) (b/σ)).const_smul σ
  have mS : MeasurableSet {f | ¬ bridgeStaysInTube T a b w f} :=
    (isOpen_bridgeStaysInTube T a b w).measurableSet.compl
  rw [Measure.map_apply mf mS]
  calc
    _ ≤ μ (D ∪ (fun p : C(ℝ≥0,ℝ) ↦ -p) ⁻¹' D) := by
      apply measure_mono
      intro p hp
      by_contra h
      have h₀ : p ∉ D := fun hD ↦ h (Or.inl hD)
      have h₁ : -p ∉ D := fun hD ↦ h (Or.inr hD)
      apply hp
      intro s hs
      rw [scaledBrownianBridgePath_sub_pinLine hσ,abs_lt]
      have hlo : -(w/2) ≤ p₀ p s := le_of_not_gt (fun hp' ↦ h₀ ⟨s,hs,hp'⟩)
      have hhi : -(w/2) ≤ p₀ (-p) s := le_of_not_gt (fun hp' ↦ h₁ ⟨s,hs,hp'⟩)
      rw [hp₀] at hhi
      exact ⟨by linarith,by linarith⟩
    _ ≤ μ D + μ ((fun p : C(ℝ≥0,ℝ) ↦ -p) ⁻¹' D) := measure_union_le _ _
    _ = _ := by rw [hBad,hNeg,two_mul]

/-- Tube failure for a family of free bridges is bounded by adding the
individual reflection bounds. -/
theorem measure_bridgeFamily_leaving_tubes {n l u : ℕ}
    {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeBandParameters n l u)
    {w : ℝ} (hw : 0 < w) :
    brownianBridgeFamilyReferenceKernel σ hT p {f | ¬ ∀ i, bridgeStaysInTube T (p.1 i) (p.2.1 i) w (f i)} ≤
      (n:ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (-(w^2)/(2*σ^2*(T:ℝ))))) := by
  let E (i : Fin n) : Set C(ℝ≥0,ℝ) := {f | ¬ bridgeStaysInTube T (p.1 i) (p.2.1 i) w f}
  have mE (i : Fin n) : MeasurableSet (E i) := (isOpen_bridgeStaysInTube T _ _ w).measurableSet.compl
  rw [brownianBridgeFamilyReferenceKernel_apply_pi]
  change (Measure.pi (fun i ↦ scaledBrownianBridgeReferenceMeasure σ T (p.1 i) (p.2.1 i)))
    {f | ¬ ∀ i, bridgeStaysInTube T (p.1 i) (p.2.1 i) w (f i)} ≤ _
  let ν := Measure.pi (fun i ↦ scaledBrownianBridgeReferenceMeasure σ T (p.1 i) (p.2.1 i))
  have he : {f : BrownianBridgeFamily n | ¬ ∀ i, bridgeStaysInTube T (p.1 i) (p.2.1 i) w (f i)} =
      ⋃ i, (fun f : BrownianBridgeFamily n ↦ f i) ⁻¹' E i := by
    ext f
    simp only [mem_ofPred_eq, mem_iUnion, mem_preimage, E, not_forall]
  rw [he]
  calc
    _ ≤ ∑ i, ν ((fun f : BrownianBridgeFamily n ↦ f i) ⁻¹' E i) := measure_iUnion_fintype_le ν _
    _ ≤ ∑ _ : Fin n, 2*ENNReal.ofReal (Real.exp (-(w^2)/(2*σ^2*(T:ℝ)))) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := measurePreserving_eval (fun j ↦ scaledBrownianBridgeReferenceMeasure σ T (p.1 j) (p.2.1 j)) i
      rw [hi.measure_preimage (mE i).nullMeasurableSet]
      exact scaledBrownianBridgeReferenceMeasure_tube_compl_le hσ hT _ _ hw
    _ = _ := by simp

/-- Free tubes around well-separated pins imply strict nonintersection
and avoidance of a lower wall. This is the deterministic inclusion
used before applying the union bound in DV equation (61). -/
theorem brownianBridgeBandEvent_of_tubes {n l : ℕ} {T : ℝ≥0} (hT : 0 < T)
    {w : ℝ} (p : BrownianBridgeBandParameters n l 0) {f : BrownianBridgeFamily n}
    (h₀ : ∀ i j : Fin n, i < j → 2*w ≤ p.1 i-p.1 j)
    (h₁ : ∀ i j : Fin n, i < j → 2*w ≤ p.2.1 i-p.2.1 j)
    (hWall : ∀ (i : Fin n) (j : Fin l) s, s ≤ T →
      p.2.2.1 j s ≤ bridgePinLine T (p.1 i) (p.2.1 i) s-w)
    (h : ∀ i, bridgeStaysInTube T (p.1 i) (p.2.1 i) w (f i)) :
    f ∈ brownianBridgeBandEvent T p.2.2.1 p.2.2.2 := by
  refine ⟨fun i j hij s hs ↦ ?_,fun i j s hs ↦ ?_,fun _ j ↦ j.elim0⟩
  · linarith only [(abs_lt.mp (h j s hs)).2,(abs_lt.mp (h i s hs)).1,
      le_sub_bridgePinLine hT hs (h₀ i j hij) (h₁ i j hij)]
  · linarith only [(abs_lt.mp (h i s hs)).1,hWall i j s hs]

/-- When all the tubes satisfy the hard constraints, conditioning on
acceptance can only decrease the probability of leaving the tubes. -/
theorem measure_avoidingBridge_leaving_tubes_le {n l : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeBandParameters n l 0)
    {w : ℝ} (hw : 0 < w)
    (h₀ : ∀ i j : Fin n, i < j → 2*w ≤ p.1 i-p.1 j)
    (h₁ : ∀ i j : Fin n, i < j → 2*w ≤ p.2.1 i-p.2.1 j)
    (hWall : ∀ (i : Fin n) (j : Fin l) s, s ≤ T →
      p.2.2.1 j s ≤ bridgePinLine T (p.1 i) (p.2.1 i) s-w) :
    brownianAvoidingBridgeFamilyKernel σ hT p
      {f | ¬ ∀ i, bridgeStaysInTube T (p.1 i) (p.2.1 i) w (f i)} ≤
        (n:ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (-(w^2)/(2*σ^2*(T:ℝ))))) := by
  let μ := brownianBridgeFamilyReferenceKernel σ hT p
  let A : Set (BrownianBridgeFamily n) := brownianBridgeBandEvent T p.2.2.1 p.2.2.2
  let R : Set (BrownianBridgeFamily n) := {f | ∀ i, bridgeStaysInTube T (p.1 i) (p.2.1 i) w (f i)}
  have hRA : R ⊆ A := fun _ h ↦ brownianBridgeBandEvent_of_tubes hT p h₀ h₁ hWall h
  have mR : MeasurableSet R := by
    have he : R = ⋂ i : Fin n, (fun f : BrownianBridgeFamily n ↦ f i) ⁻¹'
        {g | bridgeStaysInTube T (p.1 i) (p.2.1 i) w g} := by
      ext f
      simp only [R,mem_ofPred_eq,mem_iInter,mem_preimage]
    rw [he]
    exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i
      (isOpen_bridgeStaysInTube T _ _ w).measurableSet
  let ν := brownianAvoidingBridgeFamilyKernel σ hT p
  have hR : μ R ≤ ν R := by
    change μ R ≤ (if μ A = 0 then μ else (μ A)⁻¹ • μ.restrict A) R
    split_ifs with hA
    · exact le_rfl
    · rw [smul_apply,smul_eq_mul,Measure.restrict_apply mR,inter_eq_left.mpr hRA]
      have hInv : 1 ≤ (μ A)⁻¹ :=
        by simpa only [inv_one] using ENNReal.inv_le_inv.mpr (prob_le_one (μ := μ) (s := A))
      calc
        μ R = 1*μ R := (one_mul _).symm
        _ ≤ _ := by gcongr
  calc
    ν Rᶜ ≤ μ Rᶜ := by
      rw [prob_compl_eq_one_sub mR,prob_compl_eq_one_sub mR]
      exact tsub_le_tsub_left hR _
    _ ≤ _ := measure_bridgeFamily_leaving_tubes hσ hT p hw

/-- For separated pins above the wall, the same reflection bound controls
the failure of clearance under the accepted bridge law. This is the
free-sampling estimate in DV Lemma 7.3, Step 3. -/
theorem measure_avoidingBridge_clearance_failure_le {n l : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeBandParameters n l 0)
    {w : ℝ} (hw : 0 < w) (i : Fin n) (a b clearance : ℝ)
    (h₀ : ∀ i j : Fin n, i < j → 2*w ≤ p.1 i-p.1 j)
    (h₁ : ∀ i j : Fin n, i < j → 2*w ≤ p.2.1 i-p.2.1 j)
    (hWall : ∀ (i : Fin n) (j : Fin l) s, s ≤ T →
      p.2.2.1 j s ≤ bridgePinLine T (p.1 i) (p.2.1 i) s-w)
    (ha : clearance+w ≤ a-p.1 i) (hb : clearance+w ≤ b-p.2.1 i) :
    brownianAvoidingBridgeFamilyKernel σ hT p
      {f | ¬ ∀ s ≤ T, f i s ≤ bridgePinLine T a b s-clearance} ≤
        (n:ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (-(w^2)/(2*σ^2*(T:ℝ))))) := by
  refine le_trans (measure_mono ?_) (measure_avoidingBridge_leaving_tubes_le hσ hT p hw h₀ h₁ hWall)
  intro f hf hTube
  apply hf
  intro s hs
  have hGap := le_sub_bridgePinLine hT hs ha hb
  linarith only [hGap,(abs_lt.mp (hTube i s hs)).2]

end HalfSpaceKPZ.Polymer

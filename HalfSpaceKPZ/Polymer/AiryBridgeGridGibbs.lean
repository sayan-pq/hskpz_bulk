module

public import HalfSpaceKPZ.Polymer.AiryBridgeAiryLaw
public import HalfSpaceKPZ.Polymer.AiryConditionedBridgeTube
public import HalfSpaceKPZ.Polymer.BrownianBridgeGridSegments
import HalfSpaceKPZ.Polymer.AiryConsecutiveBlockGibbs
import HalfSpaceKPZ.Polymer.HermiteTopBlockActualGibbs
import HalfSpaceKPZ.Polymer.HermiteEdgeWindowBridgeReadout

/-! # Disintegration at a deterministic grid of Airy bridge times -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

private def bridgeGridTime {m : ℕ} (T : ℝ≥0) (j : Fin (m+1)) : ℝ≥0 := j.val*T

private theorem strictMono_bridgeGridTime {m : ℕ} {T : ℝ≥0} (hT : 0 < T) :
    StrictMono (bridgeGridTime (m := m) T) :=
  fun _ _ hij ↦ mul_lt_mul_of_pos_right (by exact_mod_cast (show _ < _ from hij)) hT

private theorem bridgeGridTime_diff {m : ℕ} (T : ℝ≥0) (r : Fin m) :
    bridgeGridTime T r.succ-bridgeGridTime T r.castSucc = T := by
  simp [bridgeGridTime,Nat.cast_succ,add_mul,add_tsub_cancel_left]

private def bridgeGridExterior {n m : ℕ} (T : ℝ≥0) (wall : C(ℝ≥0,ℝ))
    (g : BrownianBridgeFamily (n+1)) : AiryBridgeExterior n m :=
  (fun j i ↦ g i (bridgeGridTime T j),fun r ↦
    wall.comp ⟨fun s ↦ bridgeGridTime T r.castSucc+s,by fun_prop⟩)

private theorem measurable_bridgeGridExterior {n m : ℕ} (T : ℝ≥0) :
    Measurable (fun q : C(ℝ≥0,ℝ) × BrownianBridgeFamily (n+1) ↦
      bridgeGridExterior (m := m) T q.1 q.2) := by
  apply Measurable.prodMk
  · exact Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
      (ContinuousMap.measurable_eval (bridgeGridTime T j)).comp ((measurable_pi_apply i).comp measurable_snd)
  · exact Measurable.of_eval fun r ↦
      (ContinuousMap.continuous_precomp ⟨fun s ↦ bridgeGridTime T r.castSucc+s,by fun_prop⟩).measurable.comp
        measurable_fst

/-- Restrict the original bridge to a slab and extend it affinely after
the right endpoint as in `brownianBridgePath`. -/
private def bridgeGridSegments {n m : ℕ} (T : ℝ≥0)
    (g : BrownianBridgeFamily (n+1)) : AiryBridgeSlabs n m :=
  fun r i ↦ ⟨fun s ↦ g i (bridgeGridTime T r.castSucc+min s T) +
    ((s:ℝ)-((min s T : ℝ≥0):ℝ))/(T:ℝ) *
    (g i (bridgeGridTime T r.succ)-g i (bridgeGridTime T r.castSucc)),by fun_prop⟩

private theorem measurable_bridgeGridSegments {n m : ℕ} (T : ℝ≥0) :
    Measurable (bridgeGridSegments (n := n) (m := m) T) := by
  apply Measurable.of_eval
  intro r
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  have ev (u : ℝ≥0) : Measurable (fun g : BrownianBridgeFamily (n+1) ↦ g i u) :=
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  exact (ev _).add (((ev _).sub (ev _)).const_mul _)

private def bridgeGridReconstruct {n m : ℕ} (T : ℝ≥0) (σ : ℝ)
    (z : AiryBridgeExterior n m) (v : AiryBridgeSlabs n m) : AiryBridgeSlabs n m :=
  fun r i ↦ ⟨fun s ↦ σ*v r i s+bridgePinLine T (z.1 r.castSucc i) (z.1 r.succ i) s,
    ((v r i).continuous.const_mul _).add
      (continuous_const.add ((NNReal.continuous_coe.div_const _).mul_const _))⟩

private theorem measurable_bridgeGridReconstruct {n m : ℕ} (T : ℝ≥0) (σ : ℝ) :
    Measurable (fun q : AiryBridgeJoint n m ↦ bridgeGridReconstruct T σ q.1 q.2) := by
  apply Measurable.of_eval
  intro r
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  have ev (j : Fin (m+1)) : Measurable (fun q : AiryBridgeJoint n m ↦ q.1.1 j i) :=
    (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_fst.fst)
  exact (((ContinuousMap.measurable_eval s).comp
    ((measurable_pi_apply i).comp ((measurable_pi_apply r).comp measurable_snd))).const_mul σ).add
    ((ev _).add (((ev _).sub (ev _)).const_mul _))

private theorem bridgeGridReconstruct_eq_segments {n m : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (σ : ℝ) (wall : C(ℝ≥0,ℝ)) (x y : Fin (n+1) → ℝ) (p : BrownianBridgeFamily (n+1)) :
    let τ := bridgeGridTime (m := m) T
    let g (i : Fin (n+1)) := σ • brownianBridgePath (τ (Fin.last m)) (x i) (y i) (p i)
    bridgeGridReconstruct T σ (bridgeGridExterior T wall g)
      (fun r i ↦ gridCenteredBrownianSegment τ r (p i)) = bridgeGridSegments T g := by
  dsimp only
  funext r i
  ext s
  let τ := bridgeGridTime (m := m) T
  have hΔ : τ r.succ-τ r.castSucc = T := bridgeGridTime_diff T r
  have he := brownianBridgePath_eq_gridCenteredBrownianSegment_add_affine τ
    (strictMono_bridgeGridTime hT) r (τ (Fin.last m)) (x i) (y i) (p i)
    (show min s T ≤ τ r.succ-τ r.castSucc by rw [hΔ]; exact min_le_right _ _)
  have hclamp : gridCenteredBrownianSegment τ r (p i) (min s T) = gridCenteredBrownianSegment τ r (p i) s := by
    simp only [gridCenteredBrownianSegment,continuousCenteredBrownianBridge,ContinuousMap.coe_mk,hΔ,
      min_assoc,min_self]
  simp only [bridgeGridReconstruct,bridgeGridSegments,bridgeGridExterior,bridgePinLine,
    ContinuousMap.coe_mk,smul_apply,smul_eq_mul]
  change _ = σ * brownianBridgePath (τ (Fin.last m)) (x i) (y i) (p i) (τ r.castSucc+min s T)+_
  rw [he,hΔ,hclamp]
  ring

private def bridgeGridNormalize {n m : ℕ} (T : ℝ≥0) (z : AiryBridgeExterior n m)
    (g : AiryBridgeSlabs n m) : AiryBridgeSlabs n m :=
  fun r i ↦ ⟨fun s ↦ g r i (min s T) + ((s:ℝ)-((min s T : ℝ≥0):ℝ))/(T:ℝ) *
    (z.1 r.succ i-z.1 r.castSucc i),by fun_prop⟩

private theorem measurable_bridgeGridNormalize {n m : ℕ} (T : ℝ≥0) :
    Measurable (fun q : AiryBridgeJoint n m ↦ bridgeGridNormalize T q.1 q.2) := by
  apply Measurable.of_eval
  intro r
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  have ev (j : Fin (m+1)) : Measurable (fun q : AiryBridgeJoint n m ↦ q.1.1 j i) :=
    (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_fst.fst)
  exact ((ContinuousMap.measurable_eval (min s T)).comp
    ((measurable_pi_apply i).comp ((measurable_pi_apply r).comp measurable_snd))).add
    (((ev _).sub (ev _)).const_mul _)

private theorem map_bridgeGridReconstruct_reference {n m : ℕ} {T : ℝ≥0} (hT : 0 < T)
    {σ : ℝ} (hσ : 0 < σ) (z : AiryBridgeExterior n m) :
    (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin (n+1) ↦
      brownianPathLaw.map (continuousCenteredBrownianBridge T)).map (bridgeGridReconstruct T σ z) =
      (airyBridgeReferenceKernel n m σ hT z).map (bridgeGridNormalize T z) := by
  have mC := measurable_continuousCenteredBrownianBridge T
  have : IsProbabilityMeasure (brownianPathLaw.map (continuousCenteredBrownianBridge T)) :=
    (Measure.isProbabilityMeasure_map_iff mC.aemeasurable).mpr inferInstance
  let f (r : Fin m) (i : Fin (n+1)) (p : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
    ⟨fun s ↦ σ*p s+bridgePinLine T (z.1 r.castSucc i) (z.1 r.succ i) s,
      (p.continuous.const_mul _).add (continuous_const.add ((NNReal.continuous_coe.div_const _).mul_const _))⟩
  have mf (r : Fin m) (i : Fin (n+1)) : Measurable (f r i) :=
    ContinuousMap.measurable_iff_eval.mpr fun s ↦ ((ContinuousMap.measurable_eval s).const_mul σ).add_const _
  let g (r : Fin m) (i : Fin (n+1)) (p : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
    ⟨fun s ↦ p (min s T)+((s:ℝ)-((min s T : ℝ≥0):ℝ))/(T:ℝ) *
      (z.1 r.succ i-z.1 r.castSucc i),by fun_prop⟩
  have mg (r : Fin m) (i : Fin (n+1)) : Measurable (g r i) :=
    ContinuousMap.measurable_iff_eval.mpr fun s ↦ (ContinuousMap.measurable_eval (min s T)).add_const _
  have he (r : Fin m) (i : Fin (n+1)) :
      (brownianPathLaw.map (continuousCenteredBrownianBridge T)).map (f r i) =
        (scaledBrownianBridgeReferenceMeasure σ T (z.1 r.castSucc i) (z.1 r.succ i)).map (g r i) := by
    have ms : Measurable (scaledBrownianBridgePath σ T (z.1 r.castSucc i) (z.1 r.succ i)) :=
      (measurable_brownianBridgePath T (z.1 r.castSucc i/σ) (z.1 r.succ i/σ)).const_smul σ
    rw [Measure.map_map (mf r i) mC,scaledBrownianBridgeReferenceMeasure,Measure.map_map (mg r i) ms]
    congr 1
    funext p
    ext s
    simp only [f,g,Function.comp_apply,continuousCenteredBrownianBridge,scaledBrownianBridgePath,
      brownianBridgePath,ContinuousMap.coe_mk,smul_apply,smul_eq_mul,bridge,centeredBridge,bridgePinLine]
    field_simp
    ring
  have hprob (r : Fin m) (i : Fin (n+1)) :
      IsProbabilityMeasure ((brownianPathLaw.map (continuousCenteredBrownianBridge T)).map (f r i)) :=
    (Measure.isProbabilityMeasure_map_iff (mf r i).aemeasurable).mpr inferInstance
  let μ := brownianPathLaw.map (continuousCenteredBrownianBridge T)
  let ν (r : Fin m) (i : Fin (n+1)) :=
    scaledBrownianBridgeReferenceMeasure σ T (z.1 r.castSucc i) (z.1 r.succ i)
  have hpi (M : Fin m → Fin (n+1) → Measure C(ℝ≥0,ℝ))
      [∀ r i, IsProbabilityMeasure (M r i)]
      (G : Fin m → Fin (n+1) → C(ℝ≥0,ℝ) → C(ℝ≥0,ℝ)) (mG : ∀ r i, Measurable (G r i)) :
      (Measure.pi fun r ↦ Measure.pi (M r)).map (fun p r i ↦ G r i (p r i)) =
        Measure.pi (fun r ↦ Measure.pi (fun i ↦ (M r i).map (G r i))) := by
    have hp (r : Fin m) (i : Fin (n+1)) : IsProbabilityMeasure ((M r i).map (G r i)) :=
      (Measure.isProbabilityMeasure_map_iff (mG r i).aemeasurable).mpr inferInstance
    have h (r : Fin m) :=
      Measure.pi_map_pi (μ := M r) (fun i ↦ (mG r i).aemeasurable)
    have hp' (r : Fin m) :
        IsProbabilityMeasure ((Measure.pi (M r)).map (fun p i ↦ G r i (p i))) :=
      h r ▸ inferInstance
    rw [Measure.pi_map_pi (μ := fun r ↦ Measure.pi (M r))
      (f := fun r p i ↦ G r i (p i))
      (fun r ↦ (Measurable.of_eval fun i ↦ (mG r i).comp (measurable_pi_apply i)).aemeasurable)]
    simp_rw [h]
  rw [airyBridgeReferenceKernel_apply_pi]
  simp_rw [brownianBridgeFamilyReferenceKernel_apply_pi]
  change (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin (n+1) ↦ μ).map
      (fun p r i ↦ f r i (p r i)) = (Measure.pi fun r ↦ Measure.pi (ν r)).map (fun p r i ↦ g r i (p r i))
  rw [hpi (fun _ _ ↦ μ) f mf,hpi ν g mg]
  exact congrArg (fun v : Fin m → Fin (n+1) → Measure C(ℝ≥0,ℝ) ↦
    Measure.pi fun r ↦ Measure.pi (v r)) (funext fun r ↦ funext fun i ↦ he r i)

/-- The independent full-window bridges split, conditionally on their
grid pins, into independent bridges on successive slabs. -/
private theorem map_bridgeFamilyReference_grid {n m : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (hD : 0 < (m:ℝ≥0)*T) {σ : ℝ} (hσ : 0 < σ)
    (p : BrownianBridgeBandParameters (n+1) 1 0) :
    let μ := brownianBridgeFamilyReferenceKernel σ hD p
    let E := bridgeGridExterior (m := m) T (p.2.2.1 0)
    μ.map (fun g ↦ (E g,bridgeGridSegments T g)) =
      ((μ.map E) ⊗ₘ airyBridgeReferenceKernel n m σ hT).map
        (fun q ↦ (q.1,bridgeGridNormalize T q.1 q.2)) := by
  let D := (m:ℝ≥0)*T
  let τ := bridgeGridTime (m := m) T
  let μ := Measure.pi fun _ : Fin (n+1) ↦ brownianPathLaw
  let G (g : BrownianBridgeFamily (n+1)) (i : Fin (n+1)) :=
    σ • brownianBridgePath D (p.1 i/σ) (p.2.1 i/σ) (g i)
  let L (g : BrownianBridgeFamily (n+1)) (i : Fin (n+1)) (j : Fin (m+1)) :=
    brownianBridgePath D (p.1 i/σ) (p.2.1 i/σ) (g i) (τ j)
  let V (g : BrownianBridgeFamily (n+1)) (r : Fin m) (i : Fin (n+1)) :=
    gridCenteredBrownianSegment τ r (g i)
  let B (x : Fin (n+1) → Fin (m+1) → ℝ) : AiryBridgeExterior n m :=
    (fun j i ↦ σ*x i j,fun r ↦ (p.2.2.1 0).comp ⟨fun s ↦ τ r.castSucc+s,by fun_prop⟩)
  let F (q : (Fin (n+1) → Fin (m+1) → ℝ) × AiryBridgeSlabs n m) :
      AiryBridgeJoint n m := (B q.1,bridgeGridReconstruct T σ (B q.1) q.2)
  let N (q : AiryBridgeJoint n m) : AiryBridgeJoint n m := (q.1,bridgeGridNormalize T q.1 q.2)
  let E := bridgeGridExterior (n := n) (m := m) T (p.2.2.1 0)
  have mE : Measurable E := (measurable_bridgeGridExterior T).comp measurable_prodMk_left
  have mN : Measurable N := measurable_fst.prodMk (measurable_bridgeGridNormalize T)
  have mG : Measurable G := Measurable.of_eval fun i ↦
    ((measurable_brownianBridgePath D (p.1 i/σ) (p.2.1 i/σ)).const_smul σ).comp (measurable_pi_apply i)
  have mL : Measurable L := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (ContinuousMap.measurable_eval (τ j)).comp
      ((measurable_brownianBridgePath _ _ _).comp (measurable_pi_apply i))
  have mV : Measurable V := Measurable.of_eval fun r ↦ Measurable.of_eval fun i ↦
    (measurable_gridCenteredBrownianSegment τ r).comp (measurable_pi_apply i)
  have mB : Measurable B := by
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro j
      apply Measurable.of_eval
      intro i
      have mi : Measurable (fun x : Fin (n+1) → Fin (m+1) → ℝ ↦ x i) := measurable_pi_apply i
      exact ((measurable_pi_apply j).comp mi).const_mul σ
    · exact measurable_const
  have mF : Measurable F := (mB.comp measurable_fst).prodMk
    ((measurable_bridgeGridReconstruct T σ).comp ((mB.comp measurable_fst).prodMk measurable_snd))
  have hLast : τ (Fin.last m) = D := rfl
  have he : (fun g ↦ (E g,bridgeGridSegments T g)) ∘ G = F ∘ (fun g ↦ (L g,V g)) := by
    funext g
    exact Prod.ext rfl (bridgeGridReconstruct_eq_segments hT σ (p.2.2.1 0) _ _ g).symm
  have hE : E ∘ G = B ∘ L := rfl
  have hGrid : μ.map (fun g ↦ (L g,V g)) = (μ.map L).prod
      (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin (n+1) ↦
        brownianPathLaw.map (continuousCenteredBrownianBridge T)) := by
    rw [show μ.map (fun g ↦ (L g,V g)) = _ from
      map_brownianBridgeFamilyGrid_knots_and_centeredSegments τ (strictMono_bridgeGridTime hT) hLast
        (fun i ↦ p.1 i/σ) (fun i ↦ p.2.1 i/σ)]
    have hΔ (r : Fin m) : τ r.succ-τ r.castSucc = T := bridgeGridTime_diff T r
    simp_rw [hΔ]
    rfl
  change (brownianBridgeFamilyReferenceKernel σ hD p).map (fun g ↦ (E g,bridgeGridSegments T g)) =
    (((brownianBridgeFamilyReferenceKernel σ hD p).map E) ⊗ₘ airyBridgeReferenceKernel n m σ hT).map N
  rw [show brownianBridgeFamilyReferenceKernel σ hD p = μ.map G from brownianBridgeFamilyReferenceKernel_apply σ hD p,
    Measure.map_map (mE.prodMk (measurable_bridgeGridSegments T)) mG,
    he,← Measure.map_map mF (mL.prodMk mV),hGrid,
    Measure.map_map mE mG,hE,← Measure.map_map mB mL]
  ext Q mQ
  rw [Measure.map_apply mF mQ,Measure.map_apply mN mQ,Measure.prod_apply (mF mQ),
    Measure.compProd_apply (mN mQ),lintegral_map (Kernel.measurable_kernel_prodMk_left (mN mQ)) mB]
  apply lintegral_congr
  intro x
  have hRef := map_bridgeGridReconstruct_reference hT hσ (B x)
  have mR : Measurable (bridgeGridReconstruct T σ (B x)) :=
    (measurable_bridgeGridReconstruct T σ).comp measurable_prodMk_left
  have mG' : Measurable (bridgeGridNormalize T (B x)) :=
    (measurable_bridgeGridNormalize T).comp measurable_prodMk_left
  have he := congrArg (fun μ : Measure (AiryBridgeSlabs n m) ↦ μ (Prod.mk (B x) ⁻¹' Q)) hRef
  simp only [Measure.map_apply mR (measurable_prodMk_left mQ),
    Measure.map_apply mG' (measurable_prodMk_left mQ)] at he
  exact he

private theorem bridgeGridTime_covers {m : ℕ} {T s : ℝ≥0}
    (hs : s ≤ ((m+1:ℕ):ℝ≥0)*T) :
    ∃ r : Fin (m+1), bridgeGridTime T r.castSucc ≤ s ∧ s ≤ bridgeGridTime T r.succ := by
  induction m with
  | zero => exact ⟨0,by simp [bridgeGridTime],by simpa [bridgeGridTime] using hs⟩
  | succ m ih =>
    by_cases h : s ≤ ((m+1:ℕ):ℝ≥0)*T
    · obtain ⟨r,hr⟩ := ih h
      exact ⟨r.castSucc,hr⟩
    · exact ⟨Fin.last (m+1),le_of_not_ge h,hs⟩

private theorem bridgeGridSegments_eval {n m : ℕ} (T : ℝ≥0)
    (g : BrownianBridgeFamily (n+1)) (r : Fin m) (i : Fin (n+1)) {s : ℝ≥0} (hs : s ≤ T) :
    bridgeGridSegments T g r i s = g i (bridgeGridTime T r.castSucc+s) := by
  simp only [bridgeGridSegments,ContinuousMap.coe_mk,min_eq_left hs,sub_self,zero_div,zero_mul,add_zero]

private theorem bridgeGridFullEvent_preimage {n m : ℕ} (T : ℝ≥0) (wall : C(ℝ≥0,ℝ)) :
    (fun g ↦ (bridgeGridExterior T wall g,bridgeGridSegments T g)) ⁻¹'
        airyBridgeFullEvent n (m+1) T =
      brownianBridgeBandEvent (((m+1:ℕ):ℝ≥0)*T) (fun _ : Fin 1 ↦ wall) (Fin.elim0) := by
  ext g
  let D := ((m+1:ℕ):ℝ≥0)*T
  let τ := bridgeGridTime (m := m+1) T
  change airyBridgeFullOrder T (bridgeGridExterior T wall g).2 (bridgeGridSegments T g) ↔ _
  have hRight (r : Fin (m+1)) {s : ℝ≥0} (hs : s ≤ T) : τ r.castSucc+s ≤ D := by
    have ht : τ r.castSucc+T = τ r.succ := by
      rw [← show τ r.succ-τ r.castSucc = T from bridgeGridTime_diff T r]
      apply add_tsub_cancel_of_le
      change (r.val:ℝ≥0)*T ≤ ((r.val+1:ℕ):ℝ≥0)*T
      gcongr
      exact Nat.le_succ _
    calc
      τ r.castSucc+s ≤ τ r.castSucc+T := add_le_add_right hs _
      _ = τ r.succ := ht
      _ ≤ D := by
        change ((r.val+1:ℕ):ℝ≥0)*T ≤ ((m+1:ℕ):ℝ≥0)*T
        gcongr
        exact Nat.le_of_lt_succ r.isLt
  constructor
  · intro h
    have hAt (s : ℝ≥0) (hs : s ≤ D) :
        StrictAnti (fun i : Fin (n+1) ↦ g i s) ∧ wall s < g (Fin.last n) s := by
      obtain ⟨r,hl,hu⟩ := bridgeGridTime_covers hs
      change τ r.castSucc ≤ s at hl
      change s ≤ τ r.succ at hu
      have hΔ : τ r.succ-τ r.castSucc = T := bridgeGridTime_diff T r
      have hv : s-τ r.castSucc ≤ T := hΔ ▸ tsub_le_tsub_right hu _
      have he (i : Fin (n+1)) : bridgeGridSegments T g r i (s-τ r.castSucc) = g i s := by
        rw [bridgeGridSegments_eval _ _ _ _ hv,add_tsub_cancel_of_le hl]
      refine ⟨Fin.strictAnti_iff_succ_lt.mpr fun i ↦ ?_,?_⟩
      · simpa only [he] using h.1 r i _ hv
      · have hWall := h.2 r _ hv
        change wall (τ r.castSucc+(s-τ r.castSucc)) < bridgeGridSegments T g r (Fin.last n) (s-τ r.castSucc) at hWall
        rw [add_tsub_cancel_of_le hl,he] at hWall
        exact hWall
    exact ⟨fun i j hij s hs ↦ (hAt s hs).1 hij,
      fun i _ s hs ↦ (hAt s hs).2.trans_le ((hAt s hs).1.antitone (Fin.le_last i)),
      fun _ j ↦ j.elim0⟩
  · intro h
    refine ⟨fun r i s hs ↦ ?_,fun r s hs ↦ ?_⟩
    · simp only [bridgeGridSegments_eval _ _ _ _ hs]
      exact h.1 _ _ Fin.castSucc_lt_succ _ (hRight r hs)
    · simp only [bridgeGridExterior,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
        bridgeGridSegments_eval _ _ _ _ hs]
      exact h.2.1 (Fin.last n) 0 _ (hRight r hs)

private theorem bridgeGridNormalize_fullEvent_preimage {n m : ℕ} (T : ℝ≥0) :
    (fun q : AiryBridgeJoint n m ↦ (q.1,bridgeGridNormalize T q.1 q.2)) ⁻¹'
      airyBridgeFullEvent n m T = airyBridgeFullEvent n m T := by
  ext q
  simp only [mem_preimage,airyBridgeFullEvent,mem_ofPred_eq,airyBridgeFullOrder]
  have he (r : Fin m) (i : Fin (n+1)) {s : ℝ≥0} (hs : s ≤ T) :
      bridgeGridNormalize T q.1 q.2 r i s = q.2 r i s := by
    simp only [bridgeGridNormalize,ContinuousMap.coe_mk,min_eq_left hs,sub_self,zero_div,zero_mul,add_zero]
  exact and_congr (forall_congr' fun r ↦ forall_congr' fun i ↦ forall_congr' fun s ↦
    imp_congr_right fun hs ↦ by rw [he _ _ hs,he _ _ hs])
    (forall_congr' fun r ↦ forall_congr' fun s ↦ imp_congr_right fun hs ↦ by rw [he _ _ hs])

private theorem map_cond_preimage {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (mf : Measurable f) {A : Set Y} (mA : MeasurableSet A) :
    (μ[|f ⁻¹' A]).map f = (μ.map f)[|A] := by
  change (((μ (f ⁻¹' A))⁻¹) • μ.restrict (f ⁻¹' A)).map f =
    (((μ.map f) A)⁻¹) • (μ.map f).restrict A
  rw [Measure.map_smul _ mf.aemeasurable,Measure.map_apply mf mA,Measure.restrict_map mf mA]

private theorem map_avoidingBridgeFamily_grid {n m : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (hD : 0 < ((m+1:ℕ):ℝ≥0)*T) (p : BrownianBridgeBandParameters (n+1) 1 0)
    (hPos : brownianBridgeFamilyReferenceKernel (Real.sqrt 2) hD p
      (brownianBridgeBandEvent (((m+1:ℕ):ℝ≥0)*T) p.2.2.1 p.2.2.2) ≠ 0) :
    let ρ := brownianAvoidingBridgeFamilyKernel (Real.sqrt 2) hD p
    let E := bridgeGridExterior (m := m+1) T (p.2.2.1 0)
    ρ.map (fun g ↦ (E g,bridgeGridSegments T g)) = ((ρ.map E) ⊗ₘ airyFullBridgeKernel n (m+1) hT).map
      (fun q ↦ (q.1,bridgeGridNormalize T q.1 q.2)) := by
  let μ := brownianBridgeFamilyReferenceKernel (Real.sqrt 2) hD p
  let ρ := brownianAvoidingBridgeFamilyKernel (Real.sqrt 2) hD p
  let E := bridgeGridExterior (n := n) (m := m+1) T (p.2.2.1 0)
  let F (g : BrownianBridgeFamily (n+1)) : AiryBridgeJoint n (m+1) := (E g,bridgeGridSegments T g)
  let N (q : AiryBridgeJoint n (m+1)) := (q.1,bridgeGridNormalize T q.1 q.2)
  let A := airyBridgeFullEvent n (m+1) T
  let θ := (μ.map E) ⊗ₘ airyBridgeReferenceKernel n (m+1) (Real.sqrt 2) hT
  have mE : Measurable E := (measurable_bridgeGridExterior T).comp measurable_prodMk_left
  have mF : Measurable F := mE.prodMk (measurable_bridgeGridSegments T)
  have mN : Measurable N := measurable_fst.prodMk (measurable_bridgeGridNormalize T)
  have mA : MeasurableSet A := measurableSet_airyBridgeFullEvent n (m+1) T
  have hFA : F ⁻¹' A = brownianBridgeBandEvent (((m+1:ℕ):ℝ≥0)*T) p.2.2.1 p.2.2.2 := by
    convert bridgeGridFullEvent_preimage (n := n) (m := m) T (p.2.2.1 0) using 2
    · funext j
      fin_cases j
      rfl
  have hρ : ρ = μ[|F ⁻¹' A] := by
    rw [hFA]
    change (if μ _ = 0 then μ else (μ _)⁻¹ • μ.restrict _) = _
    rw [ite_eq_right hPos]
    rfl
  have hPush : ρ.map F = (θ[|A]).map N := by
    rw [hρ,map_cond_preimage μ mF mA,map_bridgeFamilyReference_grid hT hD
      (Real.sqrt_pos.2 (by norm_num)) p,← map_cond_preimage θ mN mA,bridgeGridNormalize_fullEvent_preimage]
  have hFst : (θ[|A]).fst = ρ.map E := by
    have he := congrArg Measure.fst hPush
    change (ρ.map F).map Prod.fst = ((θ[|A]).map N).map Prod.fst at he
    rw [Measure.map_map measurable_fst mF,Measure.map_map measurable_fst mN] at he
    exact he.symm
  have hμ : IsProbabilityMeasure (μ.map E) :=
    (Measure.isProbabilityMeasure_map_iff mE.aemeasurable).mpr inferInstance
  have he := compProd_cond_eq_fst_compProd_condition (μ.map E)
    (airyBridgeReferenceKernel n (m+1) (Real.sqrt 2) hT) mA
  change ρ.map F = ((ρ.map E) ⊗ₘ airyFullBridgeKernel n (m+1) hT).map N
  rw [hPush,show θ[|A] = _ from he,hFst]
  rfl

private theorem bridgeGridTime_le_total {m : ℕ} (T : ℝ≥0) (j : Fin (m+1)) :
    bridgeGridTime T j ≤ (m:ℝ≥0)*T := by
  unfold bridgeGridTime
  gcongr
  exact Nat.le_of_lt_succ j.isLt

private theorem bridgeGridTime_add_le_total {m : ℕ} (T : ℝ≥0) (r : Fin m)
    {s : ℝ≥0} (hs : s ≤ T) : bridgeGridTime T r.castSucc+s ≤ (m:ℝ≥0)*T := by
  calc
    _ ≤ bridgeGridTime T r.castSucc+T := add_le_add_right hs _
    _ = bridgeGridTime T r.succ := by simp [bridgeGridTime,Nat.cast_succ,add_mul]
    _ ≤ _ := bridgeGridTime_le_total T _

private theorem map_compProd_keep_exterior {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) [SFinite μ] (K : Kernel X Y) [IsMarkovKernel K]
    (f : Y → Z) (mf : Measurable f) :
    (μ ⊗ₘ K).map (fun q ↦ (q.1,f q.2)) = μ ⊗ₘ K.map f := by
  have : IsMarkovKernel (K.map f) := Kernel.IsMarkovKernel.map _ mf
  have mP : Measurable (fun q : X × Y ↦ (q.1,f q.2)) :=
    measurable_fst.prodMk (mf.comp measurable_snd)
  ext Q mQ
  rw [Measure.map_apply mP mQ,Measure.compProd_apply (mP mQ),Measure.compProd_apply mQ]
  apply lintegral_congr fun x ↦ ?_
  rw [Kernel.map_apply _ mf,Measure.map_apply mf (measurable_prodMk_left mQ)]
  rfl

/-- Condition on every knot and the next Airy line. The observed grid
slabs of the true Airy paths then use the fully ordered bridge kernel. -/
theorem map_airyBridgeAiryLaw_eq_full {n m k : ℕ} (hk : k ≤ n+1) (a : ℝ)
    {T : ℝ≥0} (hT : 0 < T) :
    parabolicAiryRankedPathLaw.map (fun f ↦ (airyBridgeAiryExterior n (m+1) a T f,
      airyBridgeTopReadout hk T (airyBridgeSlabPaths n (m+1) a T f))) =
      (airyBridgeAiryExteriorLaw n (m+1) a T) ⊗ₘ
        (airyFullBridgeKernel n (m+1) hT).map (airyBridgeTopReadout hk T) := by
  let D : ℝ≥0 := ((m+1:ℕ):ℝ≥0)*T
  have hD : 0 < D := by dsimp only [D]; positivity
  let X := AiryTopBlockExterior n a D
  let W := AiryTopBlockWindow n D
  let : LocallyCompactSpace (Iic a ∪ Ici (a+(D:ℝ)) : Set ℝ) :=
    (isClosed_Iic.union isClosed_Ici).locallyCompactSpace
  let : LocallyCompactSpace (Iic D : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace
  let P := airyTopBlockBridgeParameters n a D
  let K := airyTopBlockBridgeKernel n a hD
  let G := airyBridgeTopReadout (m := m+1) hk T
  let L := (airyFullBridgeKernel n (m+1) hT).map G
  let E (q : X × W) := bridgeGridExterior (n := n) (m := m+1) T ((P q.1).2.2.1 0)
    (brownianBridgeWindowExtend D q.2)
  let I (w : W) := G (bridgeGridSegments T (brownianBridgeWindowExtend D w))
  let R (f : ℕ → C(ℝ,ℝ)) := (airyTopBlockExterior n a D f,airyTopBlockWindow n a D f)
  let ν := parabolicAiryRankedPathLaw.map (airyTopBlockExterior n a D)
  have mP := (continuous_airyTopBlockBridgeParameters n a D).measurable
  have mG : Measurable G := measurable_airyBridgeTopReadout hk T
  have mE : Measurable E := (measurable_bridgeGridExterior T).comp
    ((((measurable_pi_apply 0).comp (mP.snd.snd.fst)).comp measurable_fst).prodMk
      ((measurable_brownianBridgeWindowExtend D).comp measurable_snd))
  have mI : Measurable I := mG.comp ((measurable_bridgeGridSegments T).comp (measurable_brownianBridgeWindowExtend D))
  have mR : Measurable R := (continuous_airyTopBlockExterior n a D).measurable.prodMk
    (continuous_airyTopBlockWindow n a D).measurable
  have : IsMarkovKernel K := by
    unfold K airyTopBlockBridgeKernel
    exact Kernel.IsMarkovKernel.map _ (measurable_brownianBridgeWindowRestrict D)
  have : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ mG
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (continuous_airyTopBlockExterior n a D).measurable.aemeasurable).mpr inferInstance
  have hSec : ∀ᵐ z ∂ν, (K z).map (fun w ↦ (E (z,w),I w)) = ((K z).map (fun w ↦ E (z,w))) ⊗ₘ L := by
    filter_upwards [ae_airyTopBlockExterior_acceptance_ne_zero
      ae_parabolicAiryRankedPathLaw_strict_order n a hD] with z hz
    let ρ := brownianAvoidingBridgeFamilyKernel (Real.sqrt 2) hD (P z)
    let B := bridgeGridExterior (n := n) (m := m+1) T ((P z).2.2.1 0)
    let F (g : BrownianBridgeFamily (n+1)) : AiryBridgeJoint n (m+1) := (B g,bridgeGridSegments T g)
    let J (q : AiryBridgeJoint n (m+1)) := (q.1,G q.2)
    let N (q : AiryBridgeJoint n (m+1)) := (q.1,bridgeGridNormalize T q.1 q.2)
    let wR := brownianBridgeWindowRestrict (ι := Fin (n+1)) D
    have mwR : Measurable wR := measurable_brownianBridgeWindowRestrict D
    have mB : Measurable B := (measurable_bridgeGridExterior T).comp measurable_prodMk_left
    have mF : Measurable F := mB.prodMk (measurable_bridgeGridSegments T)
    have mJ : Measurable J := measurable_fst.prodMk (mG.comp measurable_snd)
    have mN : Measurable N := measurable_fst.prodMk (measurable_bridgeGridNormalize T)
    have hK : K z = ρ.map wR := by
      change (((brownianAvoidingBridgeFamilyKernel (Real.sqrt 2) hD).comap P mP).map wR) z = ρ.map wR
      rw [Kernel.map_apply _ mwR,Kernel.comap_apply]
    have hBx : (fun w ↦ E (z,w)) ∘ wR = B := by
      funext g
      refine Prod.ext ?_ ?_
      · funext j i
        exact (brownianBridgeWindowExtend_restrict_eqOn D g i (bridgeGridTime_le_total T j)).symm
      · rfl
    have hIx : I ∘ wR = G ∘ bridgeGridSegments T := by
      funext g r i
      ext s
      simp only [Function.comp_apply,I,G,airyBridgeTopReadout,ContinuousMap.restrict_apply,
        bridgeGridSegments_eval _ _ _ _ s.property]
      exact (brownianBridgeWindowExtend_restrict_eqOn D g _ (bridgeGridTime_add_le_total T r s.property)).symm
    have hJN : J ∘ N = J := by
      funext q
      refine Prod.ext ?_ ?_
      · rfl
      · funext r i
        ext s
        have hs : s.val ≤ T := s.property
        simp only [J,N,G,airyBridgeTopReadout,ContinuousMap.restrict_apply,bridgeGridNormalize,
          ContinuousMap.coe_mk,Function.comp_apply,min_eq_left hs,sub_self,zero_div,zero_mul,add_zero]
    have hEF : (fun w ↦ (E (z,w),I w)) ∘ wR = J ∘ F := by
      funext g
      exact Prod.ext (congrFun hBx g) (congrFun hIx g)
    have mEz : Measurable (fun w ↦ E (z,w)) := mE.comp measurable_prodMk_left
    have mEI : Measurable (fun w ↦ (E (z,w),I w)) := mEz.prodMk mI
    rw [hK,Measure.map_map mEI mwR,Measure.map_map mEz mwR,hEF,hBx,← Measure.map_map mJ mF]
    rw [show ρ.map F = ((ρ.map B) ⊗ₘ airyFullBridgeKernel n (m+1) hT).map N from
      map_avoidingBridgeFamily_grid hT hD (P z) hz,Measure.map_map mJ mN,hJN]
    exact map_compProd_keep_exterior _ _ G mG
  have h := map_compProd_eq_compProd_of_map_sections ν K L E I mE mI hSec
  have hGibbs : parabolicAiryRankedPathLaw.map R = ν ⊗ₘ K := parabolicAiryTopBlockBrownianGibbs n a D hD
  have mEI : Measurable (fun q : X × W ↦ (E q,I q.2)) := mE.prodMk (mI.comp measurable_snd)
  rw [← hGibbs,Measure.map_map mEI mR,Measure.map_map mE mR] at h
  have he : E ∘ R = airyBridgeAiryExterior n (m+1) a T := by
    funext f
    apply Prod.ext
    · funext j i
      change f i.val (a+((min (bridgeGridTime T j) D : ℝ≥0):ℝ)) = f i.val (a+j.val*(T:ℝ))
      rw [min_eq_left (bridgeGridTime_le_total T j)]
      simp [bridgeGridTime]
    · funext r
      ext s
      change f (n+1+0) (a+((bridgeGridTime T r.castSucc+s : ℝ≥0):ℝ)) = f (n+1) (a+r.val*(T:ℝ)+s)
      simp [bridgeGridTime,add_assoc]
  have hi (f : ℕ → C(ℝ,ℝ)) : I (R f).2 = G (airyBridgeSlabPaths n (m+1) a T f) := by
    funext r i
    ext s
    simp only [I,G,airyBridgeTopReadout,ContinuousMap.restrict_apply,
      bridgeGridSegments_eval _ _ _ _ s.property]
    change f i.val (a+((min (bridgeGridTime T r.castSucc+s.val) D : ℝ≥0):ℝ)) =
      f i.val (a+r.val*(T:ℝ)+s.val)
    rw [min_eq_left (bridgeGridTime_add_le_total T r s.property)]
    simp [bridgeGridTime,add_assoc]
  rw [he] at h
  have hRead : (fun q ↦ (E q,I q.2)) ∘ R =
      fun f ↦ (airyBridgeAiryExterior n (m+1) a T f,G (airyBridgeSlabPaths n (m+1) a T f)) :=
    funext fun f ↦ Prod.ext (congrFun he f) (hi f)
  rw [hRead] at h
  simpa only [airyBridgeAiryExteriorLaw] using h

/-- The total-variation reduction in DV Theorem 7.2 for the actual
parabolic Airy law. The three terms to estimate are bad exterior data,
upper tube failure, and lower clearance failure. -/
theorem airyBridge_etvDist_airy_le {n m k : ℕ} (hk : k ≤ n+1) (a : ℝ)
    {T : ℝ≥0} (hT : 0 < T) {δ : ℝ} (hδ : 0 < δ)
    {cut : AiryBridgeExterior n (m+1) → Fin (m+1) → Fin (n+1)} (mc : Measurable cut)
    {E : Set (AiryBridgeExterior n (m+1))} (mE : MeasurableSet E)
    (hTop : ∀ z ∉ E, ∀ r : Fin (m+1), k ≤ (cut z r).val)
    (hCut : ∀ z ∉ E, ∀ (r : Fin (m+1)) (i : Fin n), i.succ = cut z r →
      ¬ airyBridgeCloseEdge δ z.1 r i)
    (F U : Set (AiryBridgeJoint n (m+1)))
    (hTube : ∀ p ∉ F, ∀ (r : Fin (m+1)) (i : Fin (n+1)), i < cut p.1 r →
      bridgeStaysInTube T (p.1.1 r.castSucc i) (p.1.1 r.succ i) (δ/2) (p.2 r i))
    (hClear : ∀ p ∉ U, ∀ (r : Fin (m+1)) (i : Fin n), i.succ = cut p.1 r → ∀ s ≤ T,
      p.2 r i.succ s ≤ bridgePinLine T (p.1.1 r.castSucc i.castSucc) (p.1.1 r.succ i.castSucc) s-δ) :
    let ν := airyBridgeAiryExteriorLaw n (m+1) a T
    let μ := ν ⊗ₘ airyHybridBridgeKernel hT δ mc
    etvDist ((ν ⊗ₘ airyCloseBridgeKernel n (m+1) hT δ).map (airyBridgeTopReadout hk T ∘ Prod.snd))
      (parabolicAiryRankedPathLaw.map (airyBridgeTopReadout hk T ∘ airyBridgeSlabPaths n (m+1) a T))
      ≤ 2*(ν E+(μ F+μ U)) := by
  let ν := airyBridgeAiryExteriorLaw n (m+1) a T
  let g := airyBridgeTopReadout (m := m+1) hk T
  let G := g ∘ airyBridgeSlabPaths n (m+1) a T
  have mg : Measurable g := measurable_airyBridgeTopReadout hk T
  have mG : Measurable G := mg.comp (continuous_airyBridgeSlabPaths n (m+1) a T).measurable
  have mJ : Measurable (fun f ↦ (airyBridgeAiryExterior n (m+1) a T f,G f)) :=
    (continuous_airyBridgeAiryExterior n (m+1) a T).measurable.prodMk mG
  have hFull := congrArg
    (fun μ : Measure (AiryBridgeExterior n (m+1) × (Fin (m+1) → Fin k → C(Iic T,ℝ))) ↦ μ.map Prod.snd)
    (map_airyBridgeAiryLaw_eq_full (m := m) hk a hT)
  change ((parabolicAiryRankedPathLaw.map (fun f ↦ (airyBridgeAiryExterior n (m+1) a T f,G f))).map Prod.snd) =
    ((ν ⊗ₘ (airyFullBridgeKernel n (m+1) hT).map g).map Prod.snd) at hFull
  have mS : Measurable (fun q : AiryBridgeJoint n (m+1) ↦ (q.1,g q.2)) :=
    measurable_fst.prodMk (mg.comp measurable_snd)
  rw [← map_compProd_keep_exterior ν _ g mg,Measure.map_map measurable_snd mJ,
    Measure.map_map measurable_snd mS] at hFull
  change parabolicAiryRankedPathLaw.map G =
    (ν ⊗ₘ airyFullBridgeKernel n (m+1) hT).map (g ∘ Prod.snd) at hFull
  have hPos := ae_airyBridgeAiryExteriorLaw_full_ne_zero n (m+1) a hT
  dsimp only
  rw [hFull]
  calc
    _ ≤ 2*(ν E+(ν ⊗ₘ airyHybridBridgeKernel hT δ mc) (airyBridgeFullEvent n (m+1) T)ᶜ) :=
      airyBridge_tvDist_full_close_le hk hT δ mc ν hPos mE
        (Eventually.of_forall hTop) (Eventually.of_forall hCut)
    _ ≤ _ := by
      gcongr
      exact airyBridge_hybrid_rejection_le hT hδ mc ν hPos
        (ae_airyBridgeAiryExteriorLaw_antitone n (m+1) a T) F U hTube hClear

/-- DV's total-variation comparison with its upper tube error estimated
at the theorem's mesh and gap scales. The remaining terms are exceptional
exterior data and lower clearance failure. -/
theorem airyBridge_etvDist_airy_le_dv_upper {n m k : ℕ} (hk : k ≤ n+1) (a : ℝ)
    {K : ℝ} (hK : 0 < K) (γ : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (hMesh : (T:ℝ) ≤ K^(-(2/3:ℝ)-γ))
    {cut : AiryBridgeExterior n (m+1) → Fin (m+1) → Fin (n+1)} (mc : Measurable cut)
    {B : Set (AiryBridgeExterior n (m+1))} (mB : MeasurableSet B)
    (hTop : ∀ z ∉ B, ∀ r : Fin (m+1), k ≤ (cut z r).val)
    (hCut : ∀ z ∉ B, ∀ (r : Fin (m+1)) (i : Fin n), i.succ = cut z r →
      ¬ airyBridgeCloseEdge (K^(-(1/3:ℝ)-γ/4)) z.1 r i)
    (hSize : ∀ z ∉ B, ∀ r (l u : Fin (n+1)),
      airyBridgeSameComponent (K^(-(1/3:ℝ)-γ/4)) z.1 r l u → ((u.val-l.val+1:ℕ):ℝ) ≤ K^(γ/12))
    (U : Set (AiryBridgeJoint n (m+1)))
    (hClear : ∀ p ∉ U, ∀ (r : Fin (m+1)) (i : Fin n), i.succ = cut p.1 r → ∀ s ≤ T,
      p.2 r i.succ s ≤ bridgePinLine T (p.1.1 r.castSucc i.castSucc) (p.1.1 r.succ i.castSucc) s-
        K^(-(1/3:ℝ)-γ/4)) :
    let δ := K^(-(1/3:ℝ)-γ/4)
    let ν := airyBridgeAiryExteriorLaw n (m+1) a T
    let μ := ν ⊗ₘ airyHybridBridgeKernel hT δ mc
    let q := (((m+1)*(n+1):ℕ):ℝ≥0∞)*
      (ENNReal.ofReal (K^(γ/12))*(4*ENNReal.ofReal (Real.exp (-(K^(γ/3))/64))))
    etvDist ((ν ⊗ₘ airyCloseBridgeKernel n (m+1) hT δ).map (airyBridgeTopReadout hk T ∘ Prod.snd))
      (parabolicAiryRankedPathLaw.map (airyBridgeTopReadout hk T ∘ airyBridgeSlabPaths n (m+1) a T))
      ≤ 2*(ν B+(ν B+q+μ U)) := by
  let δ := K^(-(1/3:ℝ)-γ/4)
  let ν := airyBridgeAiryExteriorLaw n (m+1) a T
  let A := airyBridgeUpperTubeFailure T (δ/2) cut
  have hδ : 0 < δ := Real.rpow_pos_of_pos hK _
  have hUpper := measure_airyHybridBridgeKernel_upper_dv_tube_average_le hK γ hT hMesh mc ν
    (ae_airyBridgeAiryExteriorLaw_strictAnti n (m+1) a T)
    (ae_airyBridgeAiryExteriorLaw_full_ne_zero n (m+1) a hT)
    mB (Eventually.of_forall hCut) (Eventually.of_forall hSize)
  have h := airyBridge_etvDist_airy_le hk a hT hδ mc mB hTop hCut A U
    (fun _ hp ↦ not_not.mp hp) hClear
  exact h.trans (by gcongr)

private theorem orderedBridge_ref_ae_endpoints {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (q : BrownianBridgeBandParameters n 0 0) :
    ∀ᵐ f ∂brownianBridgeFamilyReferenceKernel σ hT q,
      ∀ i, f i 0 = q.1 i ∧ f i T = q.2.1 i := by
  let F (p : BrownianBridgeFamily n) (i : Fin n) :=
    σ • brownianBridgePath T (q.1 i/σ) (q.2.1 i/σ) (p i)
  have mF : Measurable F := Measurable.of_eval fun i ↦
    ((measurable_brownianBridgePath _ _ _).const_smul σ).comp (measurable_pi_apply i)
  rw [brownianBridgeFamilyReferenceKernel_apply]
  change ∀ᵐ f ∂(Measure.pi fun _ : Fin n ↦ brownianPathLaw).map F, _
  apply (ae_map_iff mF.aemeasurable ?_).2
  swap
  · rw [show {f : BrownianBridgeFamily n | ∀ i, f i 0 = q.1 i ∧ f i T = q.2.1 i} =
          ⋂ i, ({f : BrownianBridgeFamily n | f i 0 = q.1 i} ∩ {f | f i T = q.2.1 i}) from by
      ext f; simp]
    exact MeasurableSet.iInter fun i ↦
      (measurableSet_eq_fun
        (show Measurable (fun f : BrownianBridgeFamily n ↦ f i 0) from
          (ContinuousMap.measurable_eval 0).comp (measurable_pi_apply i)) measurable_const).inter
      (measurableSet_eq_fun
        (show Measurable (fun f : BrownianBridgeFamily n ↦ f i T) from
          (ContinuousMap.measurable_eval T).comp (measurable_pi_apply i)) measurable_const)
  apply ae_all_iff.mpr
  intro i
  have h := (measurePreserving_eval (μ := fun _ : Fin n ↦ brownianPathLaw) i).quasiMeasurePreserving.ae
    (bridge_zero_ae_eq isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal T (q.1 i/σ) (q.2.1 i/σ))
  filter_upwards [h] with p hp
  change σ * bridge T (q.1 i/σ) (q.2.1 i/σ) (fun s (v : C(ℝ≥0,ℝ)) ↦ v s) 0 (p i) = q.1 i ∧
    σ * bridge T (q.1 i/σ) (q.2.1 i/σ) (fun s (v : C(ℝ≥0,ℝ)) ↦ v s) T (p i) = q.2.1 i
  rw [show bridge T (q.1 i/σ) (q.2.1 i/σ) (fun s (v : C(ℝ≥0,ℝ)) ↦ v s) 0 (p i) =
    q.1 i/σ from hp,bridge_at_duration hT.ne']
  constructor <;> field_simp [hσ.ne']

private theorem orderedBridge_reference_order_pos {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {T : ℝ≥0} (hT : 0 < T) (q : BrownianBridgeBandParameters n 0 0)
    (hx : StrictAnti q.1) (hy : StrictAnti q.2.1) :
    0 < brownianBridgeFamilyReferenceKernel σ hT q (brownianBridgeBandEvent T q.2.2.1 q.2.2.2) := by
  let g (i : Fin n) : C(ℝ≥0,ℝ) := ⟨bridgePinLine T (q.1 i) (q.2.1 i),by
    unfold bridgePinLine
    fun_prop⟩
  apply brownianBridgeFamilyReferenceKernel_band_pos_of_template hσ hT q g
  · intro i
    simp [g,bridgePinLine]
  · intro i
    simp [g,bridgePinLine,(NNReal.coe_pos.mpr hT).ne']
  · refine ⟨fun i j hij s hs ↦ ?_,fun _ j ↦ j.elim0,fun _ j ↦ j.elim0⟩
    change bridgePinLine T (q.1 j) (q.2.1 j) s < bridgePinLine T (q.1 i) (q.2.1 i) s
    exact sub_pos.mp ((lt_min (sub_pos.mpr (hx hij)) (sub_pos.mpr (hy hij))).trans_le
      (le_sub_bridgePinLine hT hs (min_le_left _ _) (min_le_right _ _)))

private theorem mul_measure_inter_le_of_cond_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {G B : Set X} (mG : MeasurableSet G)
    {b : ℝ≥0∞} (h : μ[B | G] ≤ b) :
    μ (G ∩ B) ≤ b * μ G := by
  by_cases hG : μ G = 0
  · exact (measure_mono inter_subset_left).trans (by rw [hG,mul_zero])
  · rw [cond_apply mG] at h
    calc
      μ (G ∩ B) = μ G * ((μ G)⁻¹ * μ (G ∩ B)) := by
        rw [← mul_assoc,ENNReal.mul_inv_cancel hG (measure_ne_top μ G),one_mul]
      _ ≤ μ G * b := by gcongr
      _ = b * μ G := mul_comm _ _

private theorem measure_orderedBridge_ref_midpoint_inter_le {n : ℕ}
    {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T)
    (q : BrownianBridgeBandParameters (n+1) 0 0) (i : Fin (n+1))
    {w : ℝ} (hw : 0 < w) :
    brownianBridgeFamilyReferenceKernel σ hT q
      (brownianBridgeBandEvent T Fin.elim0 Fin.elim0 ∩
        {f | 2*((n+1:ℕ):ℝ)*w < |f i (T/2)-(q.1 i+q.2.1 i)/2|}) ≤
      (((n+1:ℕ):ℝ≥0∞)*(4*ENNReal.ofReal (Real.exp (-(w^2)/(2*σ^2*(T:ℝ)))))) *
        brownianBridgeFamilyReferenceKernel σ hT q (brownianBridgeBandEvent T Fin.elim0 Fin.elim0) := by
  let μ := brownianBridgeFamilyReferenceKernel σ hT q
  let G : Set (BrownianBridgeFamily (n+1)) := brownianBridgeBandEvent T Fin.elim0 Fin.elim0
  let B : Set (BrownianBridgeFamily (n+1)) :=
    {f | 2*((n+1:ℕ):ℝ)*w < |f i (T/2)-(q.1 i+q.2.1 i)/2|}
  change μ (G ∩ B) ≤ _ * μ G
  by_cases hz : μ G = 0
  · exact (measure_mono inter_subset_left).trans (by rw [hz,mul_zero])
  have hA : brownianBridgeBandEvent T q.2.2.1 q.2.2.2 = G := by
    have h₁ : q.2.2.1 = Fin.elim0 := Subsingleton.elim _ _
    have h₂ : q.2.2.2 = Fin.elim0 := Subsingleton.elim _ _
    rw [h₁,h₂]
  obtain ⟨f,hf,hfEnd⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hz
    (ae_restrict_of_ae (orderedBridge_ref_ae_endpoints hσ hT q))
  have hx : StrictAnti q.1 := fun j k hjk ↦ by
    simpa only [(hfEnd j).1,(hfEnd k).1] using hf.1 j k hjk 0 (show 0 ≤ T by positivity)
  have hy : StrictAnti q.2.1 := fun j k hjk ↦ by
    simpa only [(hfEnd j).2,(hfEnd k).2] using hf.1 j k hjk T le_rfl
  apply mul_measure_inter_le_of_cond_le μ (measurableSet_brownianBridgeBandEvent _ _ _)
  have hEq : brownianAvoidingBridgeFamilyKernel σ hT q = μ[|G] := by
    change (if μ _ = 0 then μ else (μ _)⁻¹ • μ.restrict _) = _
    rw [hA,ite_eq_right hz]
    rfl
  rw [← hEq]
  refine (measure_mono ?_).trans (measure_orderedBridge_leaving_tube_le n hσ hT q hx hy hw i)
  intro f hf hTube
  have hs : T/2 ≤ T := div_le_self (by positivity) (by norm_num)
  have hl : bridgePinLine T (q.1 i) (q.2.1 i) (T/2) = (q.1 i+q.2.1 i)/2 := by
    simp only [bridgePinLine,NNReal.coe_div,NNReal.coe_ofNat]
    field_simp [(NNReal.coe_pos.mpr hT).ne']
    ring
  have ht := hTube (T/2) hs
  rw [hl] at ht
  change 2*((n+1:ℕ):ℝ)*w < |f i (T/2)-(q.1 i+q.2.1 i)/2| at hf
  push_cast at hf
  linarith

private theorem orderedBridge_grid_ref_measure_le {n m : ℕ}
    {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T)
    (z : AiryBridgeExterior n m) (r : Fin m) (i : Fin (n+1))
    {w : ℝ} (hw : 0 < w) :
    let G : Set (BrownianBridgeFamily (n+1)) := brownianBridgeBandEvent T Fin.elim0 Fin.elim0
    let B : Set (BrownianBridgeFamily (n+1)) :=
      {f | 2*((n+1:ℕ):ℝ)*w < |f i (T/2)-(z.1 r.castSucc i+z.1 r.succ i)/2|}
    airyBridgeReferenceKernel n m σ hT z (univ.pi (fun _ ↦ G) ∩ (fun f ↦ f r) ⁻¹' B) ≤
      (((n+1:ℕ):ℝ≥0∞)*(4*ENNReal.ofReal (Real.exp (-(w^2)/(2*σ^2*(T:ℝ)))))) *
        airyBridgeReferenceKernel n m σ hT z (univ.pi (fun _ ↦ G)) := by
  classical
  intro G B
  let q (j : Fin m) : BrownianBridgeBandParameters (n+1) 0 0 :=
    (z.1 j.castSucc,z.1 j.succ,Fin.elim0,Fin.elim0)
  let μ (j : Fin m) := brownianBridgeFamilyReferenceKernel σ hT (q j)
  let b := ((n+1:ℕ):ℝ≥0∞)*(4*ENNReal.ofReal (Real.exp (-(w^2)/(2*σ^2*(T:ℝ)))))
  rw [airyBridgeReferenceKernel_apply_pi]
  change (Measure.pi μ) (univ.pi (fun _ ↦ G) ∩ (fun f ↦ f r) ⁻¹' B) ≤ b*(Measure.pi μ) (univ.pi (fun _ ↦ G))
  let V (j : Fin m) := if j = r then G ∩ B else G
  have hV : univ.pi (fun _ : Fin m ↦ G) ∩ (fun (f : AiryBridgeSlabs n m) ↦ f r) ⁻¹' B =
      univ.pi V := by
    ext f
    simp only [mem_inter_iff, mem_univ_pi, mem_preimage]
    constructor
    · rintro ⟨h,hr⟩ j
      by_cases hj : j = r
      · subst j
        simpa only [V,ite_eq_left rfl] using (show f r ∈ G ∩ B from ⟨h r,hr⟩)
      · simpa only [V,ite_eq_right hj] using h j
    · intro h
      have hr : f r ∈ G ∩ B := by simpa [V] using h r
      exact ⟨fun j ↦ by
        by_cases hj : j = r
        · simpa [hj] using hr.1
        · simpa [V,hj] using h j,hr.2⟩
  rw [hV,Measure.pi_pi,Measure.pi_pi,← Finset.prod_erase_mul _ _ (Finset.mem_univ r),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ r)]
  have he : (∏ j ∈ Finset.univ.erase r, μ j (V j)) = ∏ j ∈ Finset.univ.erase r, μ j G := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [show V j = G from ite_eq_right (Finset.ne_of_mem_erase hj)]
  rw [he,show V r = G ∩ B from ite_eq_left rfl,mul_left_comm b]
  gcongr
  exact measure_orderedBridge_ref_midpoint_inter_le hσ hT (q r) i hw

/-- For a bridge family conditioned to stay strictly ordered throughout the
full window, each line's midpoint defect on a grid slab satisfies the
same tail estimate as a separately conditioned bridge on that slab. -/
theorem measure_orderedBridge_grid_midpoint_defect_le (n m : ℕ)
    {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T)
    (hD : 0 < ((m+1:ℕ):ℝ≥0)*T) (p : BrownianBridgeBandParameters (n+1) 0 0)
    (hp₀ : StrictAnti p.1) (hp₁ : StrictAnti p.2.1)
    (r : Fin (m+1)) (i : Fin (n+1)) {w : ℝ} (hw : 0 < w) :
    brownianAvoidingBridgeFamilyKernel σ hD p
      {f | 2*((n+1:ℕ):ℝ)*w <
        |f i (r.val*T+T/2)-(f i (r.val*T)+f i (((r.val+1:ℕ):ℝ≥0)*T))/2|} ≤
      ((n+1:ℕ):ℝ≥0∞)*(4*ENNReal.ofReal (Real.exp (-(w^2)/(2*σ^2*(T:ℝ))))) := by
  let D := ((m+1:ℕ):ℝ≥0)*T
  let p' : BrownianBridgeBandParameters (n+1) 1 0 :=
    (p.1,p.2.1,fun _ ↦ (0 : C(ℝ≥0,ℝ)),Fin.elim0)
  let μ := brownianBridgeFamilyReferenceKernel σ hD p
  let E := bridgeGridExterior (n := n) (m := m+1) T (p'.2.2.1 0)
  let F (g : BrownianBridgeFamily (n+1)) : AiryBridgeJoint n (m+1) := (E g,bridgeGridSegments T g)
  let N (q : AiryBridgeJoint n (m+1)) := (q.1,bridgeGridNormalize T q.1 q.2)
  let K := airyBridgeReferenceKernel n (m+1) σ hT
  let θ := (μ.map E) ⊗ₘ K
  let G : Set (BrownianBridgeFamily (n+1)) := brownianBridgeBandEvent T Fin.elim0 Fin.elim0
  let A : Set (AiryBridgeJoint n (m+1)) := Prod.snd ⁻¹' univ.pi (fun _ ↦ G)
  let B : Set (AiryBridgeJoint n (m+1)) :=
    {q | 2*((n+1:ℕ):ℝ)*w <
      |q.2 r i (T/2)-(q.1.1 r.castSucc i+q.1.1 r.succ i)/2|}
  let b := ((n+1:ℕ):ℝ≥0∞)*(4*ENNReal.ofReal (Real.exp (-(w^2)/(2*σ^2*(T:ℝ)))))
  have mE : Measurable E := (measurable_bridgeGridExterior T).comp measurable_prodMk_left
  have mF : Measurable F := mE.prodMk (measurable_bridgeGridSegments T)
  have mN : Measurable N := measurable_fst.prodMk (measurable_bridgeGridNormalize T)
  have mA : MeasurableSet A := (MeasurableSet.univ_pi fun _ ↦
    measurableSet_brownianBridgeBandEvent T _ _).preimage measurable_snd
  have mB : MeasurableSet B := by
    let ev (f : BrownianBridgeFamily (n+1)) := f i (T/2)
    have me : Measurable ev := (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
    have mp (j : Fin (m+2)) : Measurable (fun q : AiryBridgeJoint n (m+1) ↦ q.1.1 j i) :=
      (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_fst.fst)
    have mDefect : Measurable (fun q : AiryBridgeJoint n (m+1) ↦
        q.2 r i (T/2)-(q.1.1 r.castSucc i+q.1.1 r.succ i)/2) :=
      (me.comp ((measurable_pi_apply r).comp measurable_snd)).sub
        (((mp r.castSucc).add (mp r.succ)).div_const 2)
    change MeasurableSet {q : AiryBridgeJoint n (m+1) |
      2*((n+1:ℕ):ℝ)*w < |q.2 r i (T/2)-(q.1.1 r.castSucc i+q.1.1 r.succ i)/2|}
    simp_rw [← Real.norm_eq_abs]
    exact measurableSet_lt measurable_const mDefect.norm
  have hMap : μ.map F = θ.map N := by
    have hμ : brownianBridgeFamilyReferenceKernel σ hD p' = μ := by
      dsimp only [μ]
      rw [brownianBridgeFamilyReferenceKernel_apply,brownianBridgeFamilyReferenceKernel_apply]
    simpa only [hμ] using map_bridgeFamilyReference_grid hT hD hσ p'
  have hFA : F ⁻¹' A = brownianBridgeBandEvent D p.2.2.1 p.2.2.2 := by
    ext g
    simp only [A,mem_preimage,mem_univ_pi,F]
    constructor
    · refine fun h ↦ ⟨fun j l hjl s hs ↦ ?_,fun _ j ↦ j.elim0,fun _ j ↦ j.elim0⟩
      obtain ⟨u,hl,hu⟩ := bridgeGridTime_covers hs
      have hv : s-bridgeGridTime T u.castSucc ≤ T := by
        calc
          _ ≤ bridgeGridTime T u.succ-bridgeGridTime T u.castSucc := tsub_le_tsub_right hu _
          _ = T := bridgeGridTime_diff T u
      have he (k : Fin (n+1)) : bridgeGridSegments T g u k (s-bridgeGridTime T u.castSucc) = g k s := by
        rw [bridgeGridSegments_eval _ _ _ _ hv,add_tsub_cancel_of_le hl]
      simpa only [he] using (h u).1 j l hjl _ hv
    · refine fun h u ↦ ⟨fun j l hjl s hs ↦ ?_,fun _ j ↦ j.elim0,fun _ j ↦ j.elim0⟩
      simp only [bridgeGridSegments_eval _ _ _ _ hs]
      exact h.1 j l hjl _ (bridgeGridTime_add_le_total T u hs)
  have hNormalize (q : AiryBridgeJoint n (m+1)) (u : Fin (m+1)) (j : Fin (n+1))
      {s : ℝ≥0} (hs : s ≤ T) : bridgeGridNormalize T q.1 q.2 u j s = q.2 u j s := by
    simp only [bridgeGridNormalize,ContinuousMap.coe_mk,min_eq_left hs,sub_self,zero_div,zero_mul,add_zero]
  have hs : T/2 ≤ T := div_le_self (by positivity) (by norm_num)
  have hNA : N ⁻¹' A = A := by
    ext q
    simp only [A,mem_preimage,mem_univ_pi,N]
    apply forall_congr'
    intro u
    change ((∀ j l : Fin (n+1), j < l → ∀ s ≤ T,
      bridgeGridNormalize T q.1 q.2 u l s < bridgeGridNormalize T q.1 q.2 u j s) ∧ _) ↔
      ((∀ j l : Fin (n+1), j < l → ∀ s ≤ T, q.2 u l s < q.2 u j s) ∧ _)
    constructor
    · exact fun h ↦ ⟨fun j l hjl s hst ↦ by simpa only [hNormalize _ _ _ hst] using h.1 j l hjl s hst,
        fun _ j ↦ j.elim0,fun _ j ↦ j.elim0⟩
    · exact fun h ↦ ⟨fun j l hjl s hst ↦ by simpa only [hNormalize _ _ _ hst] using h.1 j l hjl s hst,
        fun _ j ↦ j.elim0,fun _ j ↦ j.elim0⟩
  have hNB : N ⁻¹' B = B := by
    ext q
    change (2*((n+1:ℕ):ℝ)*w <
      |bridgeGridNormalize T q.1 q.2 r i (T/2)-(q.1.1 r.castSucc i+q.1.1 r.succ i)/2|) ↔ _
    rw [hNormalize _ _ _ hs]
    rfl
  have hFB : F ⁻¹' B = {f | 2*((n+1:ℕ):ℝ)*w <
      |f i (r.val*T+T/2)-(f i (r.val*T)+f i (((r.val+1:ℕ):ℝ≥0)*T))/2|} := by
    ext f
    change (2*((n+1:ℕ):ℝ)*w <
      |bridgeGridSegments T f r i (T/2)-(f i (bridgeGridTime T r.castSucc)+f i (bridgeGridTime T r.succ))/2|) ↔ _
    rw [bridgeGridSegments_eval _ _ _ _ hs]
    rfl
  have hMass : θ (A ∩ B) ≤ b*θ A := by
    change (Measure.compProd (μ.map E) K) (A ∩ B) ≤ b*(Measure.compProd (μ.map E) K) A
    rw [Measure.compProd_apply (mA.inter mB),Measure.compProd_apply mA,
      ← lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left mA)]
    exact lintegral_mono fun z ↦ orderedBridge_grid_ref_measure_le hσ hT z r i hw
  have hMass' : μ (F ⁻¹' A ∩ F ⁻¹' B) ≤ b*μ (F ⁻¹' A) := by
    rw [← preimage_inter,← Measure.map_apply mF (mA.inter mB),← Measure.map_apply mF mA,hMap,
      Measure.map_apply mN (mA.inter mB),Measure.map_apply mN mA,preimage_inter,hNA,hNB]
    exact hMass
  have hPos : μ (F ⁻¹' A) ≠ 0 := by
    rw [hFA]
    exact (orderedBridge_reference_order_pos hσ hD p hp₀ hp₁).ne'
  have hρ : brownianAvoidingBridgeFamilyKernel σ hD p = μ[|F ⁻¹' A] := by
    rw [hFA]
    change (if μ _ = 0 then μ else (μ _)⁻¹ • μ.restrict _) = _
    rw [ite_eq_right (hFA ▸ hPos)]
    rfl
  rw [← hFB,hρ,cond_apply (mA.preimage mF)]
  calc
    _ ≤ (μ (F ⁻¹' A))⁻¹*(b*μ (F ⁻¹' A)) := by gcongr
    _ = b := by rw [mul_left_comm,ENNReal.inv_mul_cancel hPos (measure_ne_top _ _),mul_one]

end HalfSpaceKPZ.Polymer

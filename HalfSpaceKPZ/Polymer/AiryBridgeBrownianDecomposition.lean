module

public import HalfSpaceKPZ.Polymer.AiryLastPassageBoxCounts
public import HalfSpaceKPZ.Polymer.AiryBridgeContinuousReadout
public import HalfSpaceKPZ.Polymer.BrownianGridCenteredBridges
public import HalfSpaceKPZ.Polymer.BrownianMelonDysonLaw

/-! # Brownian driving paths for the relaxed Airy bridges -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

set_option maxHeartbeats 1000000

/-- Equal mesh readout, in the nonnegative time domain. -/
@[expose] def airyBridgeGridTime (ℓ : ℕ) (T : ℝ≥0) (j : Fin (ℓ+1)) : ℝ≥0 := j.val*T

theorem strictMono_airyBridgeGridTime (ℓ : ℕ) {T : ℝ≥0} (hT : 0 < T) :
    StrictMono (airyBridgeGridTime ℓ T) :=
  fun i j hij ↦ mul_lt_mul_of_pos_right (by exact_mod_cast (show i.val < j.val from hij)) hT

@[simp] theorem airyBridgeGridTime_gap {ℓ : ℕ} (T : ℝ≥0) (r : Fin ℓ) :
    airyBridgeGridTime ℓ T r.succ-airyBridgeGridTime ℓ T r.castSucc = T := by
  have h : airyBridgeGridTime ℓ T r.succ = airyBridgeGridTime ℓ T r.castSucc+T := by
    simp only [airyBridgeGridTime,Fin.val_succ,Fin.val_castSucc,Nat.cast_succ,add_mul,one_mul]
  rw [h,add_tsub_cancel_left]

/-- Constant continuation of a segment past the right endpoint of its slab. -/
@[expose] def clampAiryBridge (T : ℝ≥0) (f : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  f.comp ⟨fun s ↦ min s T,continuous_id.min continuous_const⟩

theorem measurable_clampAiryBridge (T : ℝ≥0) : Measurable (clampAiryBridge T) :=
  (ContinuousMap.continuous_precomp _).measurable

@[simp] theorem clampAiryBridge_apply_of_le {T s : ℝ≥0} (hs : s ≤ T) (f : C(ℝ≥0,ℝ)) :
    clampAiryBridge T f s = f s := by simp [clampAiryBridge,min_eq_left hs]

/-- Constant continuation on each slab. -/
@[expose] def clampAiryBridgeSlabs {n ℓ : ℕ} (T : ℝ≥0) (f : AiryBridgeSlabs n ℓ) :
    AiryBridgeSlabs n ℓ := fun r i ↦ clampAiryBridge T (f r i)

theorem measurable_clampAiryBridgeSlabs {n ℓ : ℕ} (T : ℝ≥0) :
    Measurable (clampAiryBridgeSlabs (n := n) (ℓ := ℓ) T) :=
  Measurable.of_eval fun r ↦ Measurable.of_eval fun i ↦
    (measurable_clampAiryBridge T).comp ((measurable_pi_apply i).comp (measurable_pi_apply r))

/-- For an unconditioned segment use the centered increments of a single
Brownian path and the given endpoints. -/
@[expose] def airyBridgeFromDriver {n ℓ : ℕ} (T : ℝ≥0) (z : AiryBridgeExterior n ℓ)
    (p : ℕ → C(ℝ≥0,ℝ)) : AiryBridgeSlabs n ℓ :=
  fun r i ↦ Real.sqrt 2 • gridCenteredBrownianSegment (airyBridgeGridTime ℓ T) r (p i.val) +
    ⟨fun s ↦ bridgePinLine T (z.1 r.castSucc i) (z.1 r.succ i) (min s T),by
      unfold bridgePinLine
      exact continuous_const.add (((NNReal.continuous_coe.comp (continuous_id.min continuous_const)).div_const _).mul_const _)⟩

theorem measurable_airyBridgeFromDriver {n ℓ : ℕ} (T : ℝ≥0) :
    Measurable (fun q : AiryBridgeExterior n ℓ × (ℕ → C(ℝ≥0,ℝ)) ↦ airyBridgeFromDriver T q.1 q.2) := by
  apply Measurable.of_eval
  intro r
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  have mP : Measurable (fun q : AiryBridgeExterior n ℓ × (ℕ → C(ℝ≥0,ℝ)) ↦ q.2 i.val) :=
    (measurable_pi_apply i.val).comp measurable_snd
  have h := ((ContinuousMap.measurable_eval s).comp
    (measurable_gridCenteredBrownianSegment (airyBridgeGridTime ℓ T) r)).comp mP
  have mZ : Measurable (fun q : AiryBridgeExterior n ℓ × (ℕ → C(ℝ≥0,ℝ)) ↦ q.1.1) :=
    measurable_fst.comp measurable_fst
  have h₀ := (measurable_pi_apply i).comp ((measurable_pi_apply r.castSucc).comp mZ)
  have h₁ := (measurable_pi_apply i).comp ((measurable_pi_apply r.succ).comp mZ)
  exact (h.const_mul _).add (h₀.add ((h₁.sub h₀).const_mul _))

theorem airyBridgeFromDriver_apply {n ℓ : ℕ} {T s : ℝ≥0} (hs : s ≤ T)
    (z : AiryBridgeExterior n ℓ) (p : ℕ → C(ℝ≥0,ℝ)) (r : Fin ℓ) (i : Fin (n+1)) :
    airyBridgeFromDriver T z p r i s =
      Real.sqrt 2*(p i.val (airyBridgeGridTime ℓ T r.castSucc+s)-p i.val (airyBridgeGridTime ℓ T r.castSucc)-
        (s:ℝ)/(T:ℝ)*(p i.val (airyBridgeGridTime ℓ T r.succ)-p i.val (airyBridgeGridTime ℓ T r.castSucc)))+
      bridgePinLine T (z.1 r.castSucc i) (z.1 r.succ i) s := by
  have he : airyBridgeGridTime ℓ T r.castSucc+T = airyBridgeGridTime ℓ T r.succ := by
    simp only [airyBridgeGridTime,Fin.val_succ,Fin.val_castSucc,Nat.cast_succ,add_mul,one_mul]
  simp [airyBridgeFromDriver,gridCenteredBrownianSegment,continuousCenteredBrownianBridge,shiftedBrownianPath,
    min_eq_left hs, min_eq_left ((NNReal.coe_le_coe).2 hs),he,smul_eq_mul]

private theorem map_brownianPathLaw_gridCentered {ℓ : ℕ} {T : ℝ≥0} (hT : 0 < T) :
    brownianPathLaw.map (fun p (r : Fin ℓ) ↦ gridCenteredBrownianSegment (airyBridgeGridTime ℓ T) r p) =
      Measure.pi (fun _ : Fin ℓ ↦ brownianPathLaw.map (continuousCenteredBrownianBridge T)) := by
  let τ := airyBridgeGridTime ℓ T
  have h := (iIndepFun_gridCenteredBrownianSegment τ (strictMono_airyBridgeGridTime ℓ hT)).map_fun_eq_pi_map
    (fun j ↦ (measurable_gridCenteredBrownianSegment τ j).aemeasurable)
  rw [h]
  congr 1
  funext r
  change brownianPathLaw.map (continuousCenteredBrownianBridge _ ∘ shiftedBrownianPath _) = _
  rw [← Measure.map_map (measurable_continuousCenteredBrownianBridge _) (measurable_shiftedBrownianPath _),
    (hasLaw_shiftedBrownianPath _).map_eq]
  dsimp [τ]
  rw [airyBridgeGridTime_gap]

private theorem map_brownianMelonDriverLaw_finite (n : ℕ) :
    brownianMelonDriverLaw.map (fun p (i : Fin n) ↦ p i.val) =
      Measure.pi (fun _ : Fin n ↦ brownianPathLaw) := by
  let S := Finset.range n
  let F (p : ℕ → C(ℝ≥0,ℝ)) (i : S) := p i.val
  let e : Fin n ≃ S :=
    ⟨fun i ↦ ⟨i.val,Finset.mem_range.mpr i.isLt⟩,fun i ↦ ⟨i.val,Finset.mem_range.mp i.property⟩,
      fun i ↦ Fin.ext rfl,fun i ↦ Subtype.ext rfl⟩
  let G := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ C(ℝ≥0,ℝ)) e.symm
  have hEq : (fun p : ℕ → C(ℝ≥0,ℝ) ↦ fun i : Fin n ↦ p i.val) = G ∘ F := by
    funext p i
    have hF : F p (e i) = p i.val := rfl
    simpa only [Function.comp_apply,G,Equiv.symm_apply_apply,hF] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n ↦ C(ℝ≥0,ℝ)) e.symm (F p) (e i)).symm
  have mF : Measurable F := Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  rw [hEq,← Measure.map_map G.measurable mF]
  change ((Measure.infinitePi (fun _ : ℕ ↦ brownianPathLaw)).map F).map G = _
  rw [show (Measure.infinitePi (fun _ : ℕ ↦ brownianPathLaw)).map F =
    Measure.pi (fun _ : S ↦ brownianPathLaw) from Measure.infinitePi_map_restrict _]
  exact (measurePreserving_piCongrLeft (fun _ : Fin n ↦ brownianPathLaw) e.symm).map_eq

private theorem map_pi_uncurry {I J V : Type*} [Fintype I] [Fintype J] [MeasurableSpace V]
    (μ : I → J → Measure V) [∀ i j, SigmaFinite (μ i j)] :
    (Measure.pi (fun i ↦ Measure.pi (μ i))).map (MeasurableEquiv.curry I J V).symm =
      Measure.pi (fun q : I × J ↦ μ q.1 q.2) := by
  let e := MeasurableEquiv.curry I J V
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
  have he : e.symm ⁻¹' (univ.pi s) = univ.pi (fun i ↦ univ.pi (fun j ↦ s (i,j))) := by
    ext p
    simp only [mem_preimage,mem_univ_pi]
    exact Prod.forall
  rw [he,Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [← Finset.prod_product',Finset.univ_product_univ]

private theorem map_pi_transpose {I J V : Type*} [Fintype I] [Fintype J] [MeasurableSpace V]
    (μ : I → J → Measure V) [∀ i j, SigmaFinite (μ i j)] :
    (Measure.pi (fun i ↦ Measure.pi (μ i))).map (fun p j i ↦ p i j) =
      Measure.pi (fun j ↦ Measure.pi (fun i ↦ μ i j)) := by
  let e := MeasurableEquiv.curry I J V
  let f := MeasurableEquiv.curry J I V
  let s := MeasurableEquiv.piCongrLeft (fun _ : J × I ↦ V) (Equiv.prodComm I J)
  have he : (fun (p : I → J → V) j i ↦ p i j) = f ∘ s ∘ e.symm := by
    funext p j i
    change p i j = s (e.symm p) (j,i)
    exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : J × I ↦ V)
      (Equiv.prodComm I J) (e.symm p) (i,j)).symm
  rw [he,← Measure.map_map f.measurable (s.measurable.comp e.symm.measurable),
    ← Measure.map_map s.measurable e.symm.measurable,map_pi_uncurry]
  have h : MeasurePreserving s (Measure.pi (fun q : I × J ↦ μ q.1 q.2))
      (Measure.pi (fun q : J × I ↦ μ q.2 q.1)) :=
    measurePreserving_piCongrLeft (fun q : J × I ↦ μ q.2 q.1) (Equiv.prodComm I J)
  rw [h.map_eq]
  apply f.symm.measurableEmbedding.map_injective
  rw [Measure.map_map f.symm.measurable f.measurable,map_pi_uncurry]
  simp only [MeasurableEquiv.symm_comp_self,Measure.map_id]

private theorem map_airyBridgeReferenceKernel_clamp_eq_pi {n ℓ : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (z : AiryBridgeExterior n ℓ) :
    (airyBridgeReferenceKernel n ℓ (sqrt 2) hT z).map (clampAiryBridgeSlabs T) =
      Measure.pi (fun r : Fin ℓ ↦ Measure.pi fun i : Fin (n+1) ↦
        (scaledBrownianBridgeReferenceMeasure (sqrt 2) T (z.1 r.castSucc i) (z.1 r.succ i)).map
          (clampAiryBridge T)) := by
  rw [airyBridgeReferenceKernel_apply_pi]
  simp_rw [brownianBridgeFamilyReferenceKernel_apply_pi]
  change (Measure.pi _).map (fun (f : AiryBridgeSlabs n ℓ) r i ↦ clampAiryBridge T (f r i)) = _
  have m : Measurable (fun (f : BrownianBridgeFamily (n+1)) i ↦ clampAiryBridge T (f i)) :=
    Measurable.of_eval fun i ↦ (measurable_clampAiryBridge T).comp (measurable_pi_apply i)
  rw [Measure.pi_map_pi (fun _ ↦ m.aemeasurable)]
  simp_rw [Measure.pi_map_pi (fun _ ↦ (measurable_clampAiryBridge T).aemeasurable)]

/-- The reference slab law is obtained from the independent segments of the
global Brownian drivers. Constant continuation allows the two laws to be
compared on the entire path type. -/
theorem map_airyBridgeFromDriver_eq_reference {n ℓ : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (z : AiryBridgeExterior n ℓ) :
    brownianMelonDriverLaw.map (airyBridgeFromDriver T z) =
      (airyBridgeReferenceKernel n ℓ (Real.sqrt 2) hT z).map (clampAiryBridgeSlabs T) := by
  let V := C(ℝ≥0,ℝ)
  let σ := Real.sqrt 2
  let τ := airyBridgeGridTime ℓ T
  let W (r : Fin ℓ) (i : Fin (n+1)) (p : V) : V :=
    σ • p + ⟨fun s ↦ bridgePinLine T (z.1 r.castSucc i) (z.1 r.succ i) (min s T),by
      unfold bridgePinLine
      exact continuous_const.add (((NNReal.continuous_coe.comp (continuous_id.min continuous_const)).div_const _).mul_const _)⟩
  have mW (r : Fin ℓ) (i : Fin (n+1)) : Measurable (W r i) := by
    unfold W
    exact (measurable_id.const_smul σ).add measurable_const
  let μ (r : Fin ℓ) (i : Fin (n+1)) :=
    (scaledBrownianBridgeReferenceMeasure σ T (z.1 r.castSucc i) (z.1 r.succ i)).map (clampAiryBridge T)
  have hSingle (r : Fin ℓ) (i : Fin (n+1)) :
      (brownianPathLaw.map (continuousCenteredBrownianBridge T)).map (W r i) = μ r i := by
    rw [Measure.map_map (mW r i) (measurable_continuousCenteredBrownianBridge T)]
    have mB : Measurable (scaledBrownianBridgePath σ T (z.1 r.castSucc i) (z.1 r.succ i)) :=
      (measurable_brownianBridgePath T (z.1 r.castSucc i/σ) (z.1 r.succ i/σ)).const_smul σ
    unfold μ scaledBrownianBridgeReferenceMeasure
    rw [Measure.map_map (measurable_clampAiryBridge T) mB]
    congr 1
    funext p
    ext s
    change σ * continuousCenteredBrownianBridge T p s+
        bridgePinLine T (z.1 r.castSucc i) (z.1 r.succ i) (min s T) =
      scaledBrownianBridgePath σ T (z.1 r.castSucc i) (z.1 r.succ i) p (min s T)
    simp only [continuousCenteredBrownianBridge,ContinuousMap.coe_mk,scaledBrownianBridgePath,
      smul_apply,smul_eq_mul,brownianBridgePath,bridge,centeredBridge,bridgePinLine]
    field_simp [show σ ≠ 0 from (sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne']
  let H (p : Fin (n+1) → V) (r : Fin ℓ) (i : Fin (n+1)) := W r i (gridCenteredBrownianSegment τ r (p i))
  have mH : Measurable H := Measurable.of_eval fun r ↦ Measurable.of_eval fun i ↦
    (mW r i).comp ((measurable_gridCenteredBrownianSegment τ r).comp (measurable_pi_apply i))
  have mEval : Measurable (fun p : ℕ → C(ℝ≥0,ℝ) ↦ fun i : Fin (n+1) ↦ p i.val) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  change brownianMelonDriverLaw.map (H ∘ fun p i ↦ p i.val) = _
  rw [← Measure.map_map mH mEval,
    map_brownianMelonDriverLaw_finite,map_airyBridgeReferenceKernel_clamp_eq_pi hT z]
  let H' (p : Fin (n+1) → V) (i : Fin (n+1)) (r : Fin ℓ) := W r i (gridCenteredBrownianSegment τ r (p i))
  let Flip (g : Fin (n+1) → Fin ℓ → V) (r : Fin ℓ) (i : Fin (n+1)) := g i r
  have mH' : Measurable H' := Measurable.of_eval fun i ↦ Measurable.of_eval fun r ↦
    (mW r i).comp ((measurable_gridCenteredBrownianSegment τ r).comp (measurable_pi_apply i))
  have mFlip : Measurable Flip := Measurable.of_eval fun r ↦ Measurable.of_eval fun i ↦
    (measurable_pi_apply r).comp (measurable_pi_apply i)
  change (Measure.pi (fun _ : Fin (n+1) ↦ brownianPathLaw)).map (Flip ∘ H') =
    Measure.pi (fun r ↦ Measure.pi (μ r))
  rw [← Measure.map_map mFlip mH']
  have hπ : (Measure.pi (fun _ : Fin (n+1) ↦ brownianPathLaw)).map H' =
      Measure.pi (fun i : Fin (n+1) ↦ brownianPathLaw.map
        (fun p r ↦ W r i (gridCenteredBrownianSegment τ r p))) := by
    unfold H'
    exact Measure.pi_map_pi (fun i ↦ (Measurable.of_eval fun r ↦
      (mW r i).comp (measurable_gridCenteredBrownianSegment τ r)).aemeasurable)
  rw [hπ]
  have hRow (i : Fin (n+1)) : brownianPathLaw.map (fun p r ↦ W r i (gridCenteredBrownianSegment τ r p)) =
      Measure.pi (fun r ↦ μ r i) := by
    change brownianPathLaw.map ((fun g r ↦ W r i (g r)) ∘ fun p r ↦ gridCenteredBrownianSegment τ r p) = _
    have m : Measurable (fun (g : Fin ℓ → V) r ↦ W r i (g r)) :=
      Measurable.of_eval fun r ↦ (mW r i).comp (measurable_pi_apply r)
    rw [← Measure.map_map m
      (Measurable.of_eval fun r ↦ measurable_gridCenteredBrownianSegment τ r),
      map_brownianPathLaw_gridCentered hT,Measure.pi_map_pi (fun r ↦ (mW r i).aemeasurable)]
    simp_rw [hSingle]
  simp_rw [hRow]
  exact map_pi_transpose (fun i r ↦ μ r i)

private theorem map_cond_preimage {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (mf : Measurable f) {A : Set Y} (mA : MeasurableSet A) :
    (μ[|f ⁻¹' A]).map f = (μ.map f)[|A] := by
  change (((μ (f ⁻¹' A))⁻¹) • μ.restrict (f ⁻¹' A)).map f = ((μ.map f) A)⁻¹ • (μ.map f).restrict A
  rw [Measure.map_smul _ mf.aemeasurable,Measure.map_apply mf mA,Measure.restrict_map mf mA]

private theorem map_replace_inactive_cond_pi {I V : Type*} [Fintype I] [MeasurableSpace V]
    [Inhabited V] (μ : I → Measure V) [∀ i, IsProbabilityMeasure (μ i)]
    (P : I → Prop) [DecidablePred P] {A : Set (I → V)} (mA : MeasurableSet A)
    (hA : ∀ x y : I → V, (∀ i, P i → x i = y i) → (x ∈ A ↔ y ∈ A)) :
    (((Measure.pi μ)[|A]).prod (Measure.pi μ)).map
      (fun q i ↦ if P i then q.1 i else q.2 i) = (Measure.pi μ)[|A] := by
  classical
  let R := Measure.pi μ
  let X := {i : I // P i} → V
  let Y := {i : I // ¬ P i} → V
  let e : (I → V) ≃ᵐ X × Y := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ V) P
  let μX := Measure.pi (fun i : {i : I // P i} ↦ μ i.val)
  let μY := Measure.pi (fun i : {i : I // ¬ P i} ↦ μ i.val)
  let B : Set X := (fun x ↦ e.symm (x,fun _ ↦ default)) ⁻¹' A
  have mB : MeasurableSet B := mA.preimage (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
  have he : R.map e = μX.prod μY := (measurePreserving_piEquivPiSubtypeProd μ P).map_eq
  have hA' : A = e ⁻¹' (B ×ˢ (univ : Set Y)) := by
    ext x
    change x ∈ A ↔ e.symm ((e x).1,fun _ ↦ default) ∈ A ∧ True
    rw [and_true]
    exact hA _ _ fun i hi ↦ by
      have heq := congrFun (congrArg Prod.fst (e.apply_symm_apply ((e x).1,fun _ ↦ default))) ⟨i,hi⟩
      exact heq.symm
  have hCond : (R[|A]).map e = (μX[|B]).prod μY := by
    rw [hA',map_cond_preimage R e.measurable (mB.prod MeasurableSet.univ),he]
    change ((μX.prod μY) (B ×ˢ (univ : Set Y)))⁻¹ • (μX.prod μY).restrict (B ×ˢ univ) =
      ((μX B)⁻¹ • μX.restrict B).prod μY
    rw [Measure.prod_prod,measure_univ,mul_one,← Measure.restrict_prod_eq_prod_univ,
      Measure.prod_smul_left]
  have hFst : (R[|A]).map (Prod.fst ∘ e) = μX[|B] := by
    rw [← Measure.map_map measurable_fst e.measurable,hCond]
    exact Measure.fst_prod
  have hSnd : R.map (Prod.snd ∘ e) = μY := by
    rw [← Measure.map_map measurable_snd e.measurable,he]
    exact Measure.snd_prod
  let F (q : (I → V) × (I → V)) (i : I) := if P i then q.1 i else q.2 i
  have mF : Measurable F := Measurable.of_eval fun i ↦ by
    by_cases h : P i
    · simpa only [F,ite_eq_left h,Function.comp_def] using (measurable_pi_apply i).comp
        (measurable_fst : Measurable (Prod.fst : (I → V) × (I → V) → (I → V)))
    · simpa only [F,ite_eq_right h,Function.comp_def] using (measurable_pi_apply i).comp
        (measurable_snd : Measurable (Prod.snd : (I → V) × (I → V) → (I → V)))
  have hComp : e ∘ F = Prod.map (Prod.fst ∘ e) (Prod.snd ∘ e) := by
    funext q
    apply Prod.ext <;> funext i
    · change F q i.val = q.1 i.val
      exact ite_eq_left i.property
    · change F q i.val = q.2 i.val
      exact ite_eq_right i.property
  change ((R[|A]).prod R).map F = R[|A]
  apply e.measurableEmbedding.map_injective
  rw [Measure.map_map e.measurable mF,hComp,← Measure.map_prod_map _ _
    (measurable_fst.comp e.measurable) (measurable_snd.comp e.measurable),hFst,hSnd,hCond]

/-- Keep the conditioned samples on active lines and use Brownian driving
paths on isolated lines. Only the active samples retain the conditioning. -/
@[expose] def airyBridgeDrivenSlabs {n ℓ : ℕ} (T : ℝ≥0) (δ : ℝ)
    (z : AiryBridgeExterior n ℓ) (f : AiryBridgeSlabs n ℓ) (p : ℕ → C(ℝ≥0,ℝ)) :
    AiryBridgeSlabs n ℓ := by
  classical
  exact fun r i ↦ if airyBridgeRankActive δ z.1 r i then clampAiryBridge T (f r i)
    else airyBridgeFromDriver T z p r i

theorem measurable_airyBridgeDrivenSlabs {n ℓ : ℕ} (T : ℝ≥0) (δ : ℝ) :
    Measurable (fun q : AiryBridgeExterior n ℓ × (AiryBridgeSlabs n ℓ × (ℕ → C(ℝ≥0,ℝ))) ↦
      airyBridgeDrivenSlabs T δ q.1 q.2.1 q.2.2) := by
  classical
  apply Measurable.of_eval
  intro r
  apply Measurable.of_eval
  intro i
  change Measurable (fun q : AiryBridgeExterior n ℓ × (AiryBridgeSlabs n ℓ × (ℕ → C(ℝ≥0,ℝ))) ↦
    if airyBridgeRankActive δ q.1.1 r i then clampAiryBridge T (q.2.1 r i)
      else airyBridgeFromDriver T q.1 q.2.2 r i)
  apply Measurable.ite ((measurableSet_airyBridgeRankActive δ r i).preimage
    (measurable_fst.comp measurable_fst))
  · exact (measurable_clampAiryBridge T).comp ((measurable_pi_apply i).comp
      ((measurable_pi_apply r).comp (measurable_fst.comp measurable_snd)))
  · exact ((measurable_pi_apply i).comp (measurable_pi_apply r)).comp
      ((measurable_airyBridgeFromDriver T).comp (measurable_fst.prodMk
        (measurable_snd.comp measurable_snd)))

private theorem airyBridgeCloseOrder_clamp_iff {n ℓ : ℕ} (T : ℝ≥0) (δ : ℝ)
    (z : AiryBridgePins n ℓ) (f : AiryBridgeSlabs n ℓ) :
    airyBridgeCloseOrder T δ z (clampAiryBridgeSlabs T f) ↔ airyBridgeCloseOrder T δ z f := by
  unfold airyBridgeCloseOrder
  simp only [clampAiryBridgeSlabs]
  exact forall_congr' fun r ↦ forall_congr' fun i ↦ imp_congr_right fun _ ↦
    forall_congr' fun s ↦ imp_congr_right fun hs ↦ by simp only [clampAiryBridge_apply_of_le hs]

/-- Replacing isolated bridges by the Brownian driving segments preserves
the conditioned slab law after constant continuation. -/
theorem map_airyBridgeDrivenSlabs_eq_close {n ℓ : ℕ} {T : ℝ≥0} (hT : 0 < T) (δ : ℝ)
    (z : AiryBridgeExterior n ℓ)
    (hz : airyBridgeReferenceKernel n ℓ (Real.sqrt 2) hT z
      (Prod.mk z ⁻¹' airyBridgeCloseEvent n ℓ T δ) ≠ 0) :
    ((airyCloseBridgeKernel n ℓ hT δ z).prod brownianMelonDriverLaw).map
      (fun q ↦ airyBridgeDrivenSlabs T δ z q.1 q.2) =
    (airyCloseBridgeKernel n ℓ hT δ z).map (clampAiryBridgeSlabs T) := by
  classical
  let e := MeasurableEquiv.curry (Fin ℓ) (Fin (n+1)) C(ℝ≥0,ℝ)
  let C := airyCloseBridgeKernel n ℓ hT δ z
  let R := airyBridgeReferenceKernel n ℓ (Real.sqrt 2) hT z
  let F := clampAiryBridgeSlabs (n := n) (ℓ := ℓ) T
  let A := Prod.mk z ⁻¹' airyBridgeCloseEvent n ℓ T δ
  let I := Fin ℓ × Fin (n+1)
  let P (i : I) := airyBridgeRankActive δ z.1 i.1 i.2
  let μ (i : I) := (scaledBrownianBridgeReferenceMeasure (Real.sqrt 2) T
    (z.1 i.1.castSucc i.2) (z.1 i.1.succ i.2)).map (clampAiryBridge T)
  let RF := e.symm ∘ F
  let DF := e.symm ∘ airyBridgeFromDriver T z
  have mRF : Measurable RF := e.symm.measurable.comp (measurable_clampAiryBridgeSlabs T)
  have mDF : Measurable DF := e.symm.measurable.comp ((measurable_airyBridgeFromDriver T).comp measurable_prodMk_left)
  have mA : MeasurableSet A := measurable_prodMk_left (measurableSet_airyBridgeCloseEvent n ℓ T δ)
  have hR : R.map RF = Measure.pi μ := by
    rw [← Measure.map_map e.symm.measurable (measurable_clampAiryBridgeSlabs T)]
    unfold R
    rw [map_airyBridgeReferenceKernel_clamp_eq_pi hT z]
    exact map_pi_uncurry fun r i ↦ μ (r,i)
  have hD : brownianMelonDriverLaw.map DF = Measure.pi μ := by
    change brownianMelonDriverLaw.map (e.symm ∘ airyBridgeFromDriver T z) = _
    have m : Measurable (airyBridgeFromDriver T z) := by
      have m₀ := (measurable_airyBridgeFromDriver (n := n) (ℓ := ℓ) T).comp (measurable_prodMk_left (x := z))
      exact m₀
    rw [← hR,← Measure.map_map e.symm.measurable (measurable_clampAiryBridgeSlabs T),
      ← Measure.map_map e.symm.measurable m]
    exact congrArg (Measure.map e.symm) (map_airyBridgeFromDriver_eq_reference hT z)
  let E := e ⁻¹' A
  have mE : MeasurableSet E := e.measurable mA
  have hAE : A = RF ⁻¹' E := by
    ext f
    change airyBridgeCloseOrder T δ z.1 f ↔ airyBridgeCloseOrder T δ z.1 (e (e.symm (F f)))
    rw [MeasurableEquiv.apply_symm_apply]
    exact (airyBridgeCloseOrder_clamp_iff T δ _ _).symm
  have hC : C.map RF = (Measure.pi μ)[|E] := by
    unfold C
    rw [airyCloseBridgeKernel_apply hT δ z hz]
    change (R[|A]).map RF = _
    rw [hAE,map_cond_preimage R mRF mE,hR]
  have hE (x y : I → C(ℝ≥0,ℝ)) (h : ∀ i, P i → x i = y i) : x ∈ E ↔ y ∈ E := by
    change airyBridgeCloseOrder T δ z.1 (e x) ↔ airyBridgeCloseOrder T δ z.1 (e y)
    have hEq (r : Fin ℓ) (i : Fin n) (hi : airyBridgeCloseEdge δ z.1 r i) :
        x (r,i.castSucc) = y (r,i.castSucc) ∧ x (r,i.succ) = y (r,i.succ) :=
      ⟨h _ ⟨i,Or.inl rfl,hi⟩,h _ ⟨i,Or.inr rfl,hi⟩⟩
    constructor <;> intro hx r i hi s hs
    · have h₀ := hx r i hi s hs
      change x (r,i.succ) s < x (r,i.castSucc) s at h₀
      rw [(hEq r i hi).1,(hEq r i hi).2] at h₀
      exact h₀
    · have h₀ := hx r i hi s hs
      change y (r,i.succ) s < y (r,i.castSucc) s at h₀
      rw [← (hEq r i hi).1,← (hEq r i hi).2] at h₀
      exact h₀
  have (i : I) : IsProbabilityMeasure (μ i) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_clampAiryBridge T).aemeasurable).mpr inferInstance
  let M (q : (I → C(ℝ≥0,ℝ)) × (I → C(ℝ≥0,ℝ))) (i : I) := if P i then q.1 i else q.2 i
  have mM : Measurable M := Measurable.of_eval fun i ↦ by
    by_cases h : P i
    · simpa only [M,ite_eq_left h,Function.comp_def] using (measurable_pi_apply i).comp
        (measurable_fst : Measurable (Prod.fst : (I → C(ℝ≥0,ℝ)) × (I → C(ℝ≥0,ℝ)) → _))
    · simpa only [M,ite_eq_right h,Function.comp_def] using (measurable_pi_apply i).comp
        (measurable_snd : Measurable (Prod.snd : (I → C(ℝ≥0,ℝ)) × (I → C(ℝ≥0,ℝ)) → _))
  let G (q : AiryBridgeSlabs n ℓ × (ℕ → C(ℝ≥0,ℝ))) :=
    airyBridgeDrivenSlabs T δ z q.1 q.2
  have mG : Measurable G := (measurable_airyBridgeDrivenSlabs T δ).comp measurable_prodMk_left
  have hG : e.symm ∘ G = M ∘ Prod.map RF DF := by
    funext q i
    rfl
  apply e.symm.measurableEmbedding.map_injective
  change ((C.prod brownianMelonDriverLaw).map G).map e.symm = (C.map F).map e.symm
  rw [Measure.map_map e.symm.measurable mG,Measure.map_map e.symm.measurable (measurable_clampAiryBridgeSlabs T),
    hG,← Measure.map_map mM (mRF.prodMap mDF),← Measure.map_prod_map _ _ mRF mDF]
  change ((C.map RF).prod (brownianMelonDriverLaw.map DF)).map M = C.map RF
  rw [hC,hD]
  exact map_replace_inactive_cond_pi μ P mE hE

end HalfSpaceKPZ.Polymer

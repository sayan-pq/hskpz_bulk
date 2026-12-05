module

public import HalfSpaceKPZ.Polymer.AiryConditionedBridgeTube
public import HalfSpaceKPZ.Polymer.AiryBridgeAiryLaw

/-! # The lower clearance error for the actual hybrid bridge law -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators

namespace HalfSpaceKPZ.Polymer

/-- The ranks on and below a cut, indexed from the top of the block. -/
@[expose] def airyBridgeLowerRanks {n : ℕ} (c : Fin (n+1)) : Fin (n-c.val+1) ↪o Fin (n+1) :=
  OrderEmbedding.ofStrictMono (fun j ↦ ⟨c.val+j.val, by have := j.isLt; have := c.isLt; omega⟩)
    (fun _ _ h ↦ Nat.add_lt_add_left h _)

theorem mem_range_airyBridgeLowerRanks {n : ℕ} (c i : Fin (n+1)) :
    i ∈ range (airyBridgeLowerRanks c) ↔ c ≤ i := by
  constructor
  · rintro ⟨j,rfl⟩
    exact Nat.le_add_right _ _
  · intro hi
    let j : Fin (n-c.val+1) := ⟨i.val-c.val,by have := i.isLt; omega⟩
    refine ⟨j, Fin.ext ?_⟩
    change c.val+(i.val-c.val) = i.val
    exact Nat.add_sub_of_le hi

theorem airyBridgeLowerRanks_last {n : ℕ} (c : Fin (n+1)) :
    airyBridgeLowerRanks c (Fin.last (n-c.val)) = Fin.last n := by
  apply Fin.ext
  change c.val+(n-c.val) = n
  exact Nat.add_sub_of_le (Nat.le_of_lt_succ c.isLt)

theorem airyBridgeLowerRanks_adjacent {n : ℕ} (c : Fin (n+1)) (j : Fin (n-c.val)) :
    ∃ a : Fin n, airyBridgeLowerRanks c j.castSucc = a.castSucc ∧
      airyBridgeLowerRanks c j.succ = a.succ := by
  let a : Fin n := ⟨c.val+j.val,by have := j.isLt; omega⟩
  exact ⟨a,rfl,Fin.ext (Nat.add_succ _ _)⟩

/-- Read pins starting one rank above the wall and proceeding upward.
The sequence is extended by its endpoint values outside the block. -/
@[expose] def airyBridgePinsFromWall {n : ℕ} (z : Fin (n+1) → ℝ) (j : ℕ) : ℝ :=
  z ⟨min n (n+1-j), Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem monotone_airyBridgePinsFromWall {n : ℕ} {z : Fin (n+1) → ℝ} (hz : Antitone z) :
    Monotone (airyBridgePinsFromWall z) := by
  intro i j hij
  apply hz
  change min n (n+1-j) ≤ min n (n+1-i)
  exact min_le_min_left _ (Nat.sub_le_sub_left hij _)

theorem airyBridgePinsFromWall_lowerRanks {n : ℕ} (z : Fin (n+1) → ℝ) (c : Fin (n+1))
    (i : Fin (n-c.val+1)) :
    z (airyBridgeLowerRanks c i) = airyBridgePinsFromWall z (n-c.val+1-i.val) := by
  apply congrArg z
  apply Fin.ext
  have hi := i.isLt
  have hc := c.isLt
  change c.val+i.val = min n (n+1-(n-c.val+1-i.val))
  rw [min_eq_right (by omega)]
  omega

theorem airyBridgePinsFromWall_aboveCut {n : ℕ} (z : Fin (n+1) → ℝ) (i : Fin n) :
    airyBridgePinsFromWall z (n-i.succ.val+2) = z i.castSucc := by
  apply congrArg z
  apply Fin.ext
  have hi := i.isLt
  change min n (n+1-(n-(i.val+1)+2)) = i.val
  rw [min_eq_right (by omega)]
  omega

theorem airyBridgePinsFromWall_atCut {n : ℕ} (z : Fin (n+1) → ℝ) (c : Fin (n+1)) :
    airyBridgePinsFromWall z (n-c.val+1) = z c := by
  have he : airyBridgeLowerRanks c 0 = c := Fin.ext (Nat.add_zero _)
  simpa only [Fin.val_zero, Nat.sub_zero, he] using
    (airyBridgePinsFromWall_lowerRanks z c (0 : Fin (n-c.val+1))).symm

/-- The endpoint, anchor, and no-close-run hypotheses for a lower lift. -/
@[expose] def airyBridgeLowerLiftReady {n m : ℕ} (T : ℝ≥0) (δ w : ℝ) (limit : ℕ)
    (z : AiryBridgeExterior n m) (r : Fin m) (i : Fin n) : Prop :=
  let d := n-i.succ.val
  let pins₀ := airyBridgePinsFromWall (z.1 r.castSucc)
  let pins₁ := airyBridgePinsFromWall (z.1 r.succ)
  z.2 r 0 < z.1 r.castSucc (Fin.last n) ∧ z.2 r T < z.1 r.succ (Fin.last n) ∧
    ∃ floor₀ floor₁ : ℝ, ∃ anchor : ℕ, 0 < anchor ∧ anchor ≤ d+1 ∧
      (∀ s ≤ T, z.2 r s ≤ bridgePinLine T floor₀ floor₁ s) ∧
      floor₀+(anchor:ℝ)*(2*w) ≤ pins₀ anchor ∧ floor₁+(anchor:ℝ)*(2*w) ≤ pins₁ anchor ∧
      (∀ j, 0 < j → j+limit ≤ d+1 → ∃ u, j ≤ u ∧ u < j+limit ∧
        δ < pins₀ (u+1)-pins₀ u) ∧
      (∀ j, 0 < j → j+limit ≤ d+1 → ∃ u, j ≤ u ∧ u < j+limit ∧
        δ < pins₁ (u+1)-pins₁ u) ∧
      4*δ ≤ pins₀ (d+2)-pins₀ (d+1) ∧ 4*δ ≤ pins₁ (d+2)-pins₁ (d+1)

/-- Failure of the clearance between the top of the lower block and the
pin segment just above it. -/
@[expose] def airyBridgeLowerClearanceFailure {n m : ℕ} (T : ℝ≥0) (δ : ℝ)
    (cut : AiryBridgeExterior n m → Fin m → Fin (n+1)) : Set (AiryBridgeJoint n m) :=
  {p | ∃ (r : Fin m) (i : Fin n), i.succ = cut p.1 r ∧ ∃ s ≤ T,
    bridgePinLine T (p.1.1 r.castSucc i.castSucc) (p.1.1 r.succ i.castSucc) s-δ < p.2 r i.succ s}

theorem measurableSet_airyBridgeLowerClearanceFailure {n m : ℕ} (T : ℝ≥0) (δ : ℝ)
    {cut : AiryBridgeExterior n m → Fin m → Fin (n+1)} (mc : Measurable cut) :
    MeasurableSet (airyBridgeLowerClearanceFailure T δ cut) := by
  let E (r : Fin m) (i : Fin n) : Set (AiryBridgeJoint n m) :=
    {p | ∃ s ≤ T, bridgePinLine T (p.1.1 r.castSucc i.castSucc) (p.1.1 r.succ i.castSucc) s-δ <
      p.2 r i.succ s}
  rw [show airyBridgeLowerClearanceFailure T δ cut = ⋃ r, ⋃ i,
    {p | i.succ = cut p.1 r} ∩ E r i by ext p; simp [airyBridgeLowerClearanceFailure,E]]
  refine MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun i ↦
    (measurableSet_eq_fun measurable_const (((measurable_pi_apply r).comp mc).comp measurable_fst)).inter ?_
  let slope : C(ℝ≥0,ℝ) := ⟨fun s ↦ (s:ℝ)/(T:ℝ),NNReal.continuous_coe.div_const _⟩
  let x (p : AiryBridgeJoint n m) := p.1.1 r.castSucc i.castSucc
  let y (p : AiryBridgeJoint n m) := p.1.1 r.succ i.castSucc
  let Z (p : AiryBridgeJoint n m) :=
    p.2 r i.succ-(ContinuousMap.const _ (x p-δ)+(y p-x p) • slope)
  have cx : Continuous x := (continuous_apply i.castSucc).comp ((continuous_apply r.castSucc).comp continuous_fst.fst)
  have cy : Continuous y := (continuous_apply i.castSucc).comp ((continuous_apply r.succ).comp continuous_fst.fst)
  have cf : Continuous (fun p : AiryBridgeJoint n m ↦ p.2 r i.succ) :=
    (continuous_apply i.succ).comp ((continuous_apply r).comp continuous_snd)
  have cZ : Continuous Z := cf.sub ((ContinuousMap.continuous_const'.comp (cx.sub continuous_const)).add
    ((cy.sub cx).smul continuous_const))
  have hZ : (E r i)ᶜ = Z ⁻¹' {f : C(ℝ≥0,ℝ) | MapsTo f (Iic T) (Iic 0)} := by
    ext p
    have hLine (s : ℝ≥0) : Z p s = p.2 r i.succ s-(bridgePinLine T (x p) (y p) s-δ) := by
      simp only [Z,bridgePinLine,sub_apply,add_apply,ContinuousMap.const_apply,smul_apply,smul_eq_mul,
        slope,ContinuousMap.coe_mk]
      ring
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_lt, Set.mem_preimage,
      MapsTo, mem_Iic, hLine, sub_nonpos]
    rfl
  apply MeasurableSet.of_compl
  rw [hZ]
  exact ((ContinuousMap.isClosed_setOfPred_mapsTo isClosed_Iic (Iic T)).preimage cZ).measurableSet

private theorem measure_airyHybridBridgeKernel_clearance_one_le {n m : ℕ} {T : ℝ≥0}
    (hT : 0 < T) (δ : ℝ) {w : ℝ} (hw : 0 < w) {limit : ℕ} (hLimit : 0 < limit)
    (hScale : (limit:ℝ)*(2*w) ≤ δ)
    {cut : AiryBridgeExterior n m → Fin m → Fin (n+1)} (mc : Measurable cut)
    (z : AiryBridgeExterior n m) (r : Fin m) (i : Fin n) (hc : i.succ = cut z r)
    (hPins : ∀ t, StrictAnti (z.1 t))
    (hHybrid : airyBridgeReferenceKernel n m (Real.sqrt 2) hT z
      (Prod.mk z ⁻¹' airyBridgeHybridEvent T δ cut) ≠ 0)
    (hLift : airyBridgeLowerLiftReady T δ w limit z r i) :
    airyHybridBridgeKernel hT δ mc z
      {p | ∃ s ≤ T, bridgePinLine T (z.1 r.castSucc i.castSucc) (z.1 r.succ i.castSucc) s-δ < p r i.succ s} ≤
        ((n+1:ℕ):ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (-(w^2)/(4*(T:ℝ))))) := by
  let d := n-i.succ.val
  let e := airyBridgeLowerRanks i.succ
  let pins₀ := airyBridgePinsFromWall (z.1 r.castSucc)
  let pins₁ := airyBridgePinsFromWall (z.1 r.succ)
  let p : BrownianBridgeBandParameters (d+1) 1 0 :=
    (z.1 r.castSucc ∘ e,z.1 r.succ ∘ e,fun _ ↦ z.2 r,Fin.elim0)
  obtain ⟨hw₀,hw₁,floor₀,floor₁,anchor,hAnchor₀,hAnchor₁,hWall,hFloor₀,hFloor₁,hRun₀,hRun₁,hCut₀,hCut₁⟩ := hLift
  have hMap := map_airyHybridBridgeKernel_lower_eq_avoiding hT δ mc z r e
    (fun j ↦ hc ▸ mem_range_airyBridgeLowerRanks i.succ j)
    (airyBridgeLowerRanks_adjacent i.succ) (airyBridgeLowerRanks_last i.succ) hHybrid
  let g (f : AiryBridgeSlabs n m) (j : Fin (d+1)) := f r (e j)
  have mg : Measurable g := Measurable.of_eval fun j ↦
    (measurable_pi_apply (e j)).comp (measurable_pi_apply r)
  let S : Set (BrownianBridgeFamily (d+1)) := {f | ¬ ∀ s ≤ T,
    f 0 s ≤ bridgePinLine T (pins₀ (d+2)) (pins₁ (d+2)) s-δ}
  have mS : MeasurableSet S := by
    let line : C(ℝ≥0,ℝ) := ⟨fun s ↦ bridgePinLine T (pins₀ (d+2)) (pins₁ (d+2)) s-δ, by
      unfold bridgePinLine
      fun_prop⟩
    have he : Sᶜ = (fun f : BrownianBridgeFamily (d+1) ↦ f 0-line) ⁻¹'
        {q : C(ℝ≥0,ℝ) | MapsTo q (Iic T) (Iic 0)} := by
      ext q
      simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, Set.mem_preimage,
        MapsTo, mem_Iic, sub_apply, sub_nonpos, line, ContinuousMap.coe_mk]
    apply MeasurableSet.of_compl
    rw [he]
    exact ((ContinuousMap.isClosed_setOfPred_mapsTo (isClosed_Iic (a := (0:ℝ))) (Iic T)).preimage
      ((continuous_apply (0 : Fin (d+1))).sub continuous_const)).measurableSet
  have hPre : g ⁻¹' S = {p | ∃ s ≤ T,
      bridgePinLine T (z.1 r.castSucc i.castSucc) (z.1 r.succ i.castSucc) s-δ < p r i.succ s} := by
    ext f
    have h₀ : pins₀ (d+2) = z.1 r.castSucc i.castSucc := airyBridgePinsFromWall_aboveCut _ i
    have h₁ : pins₁ (d+2) = z.1 r.succ i.castSucc := airyBridgePinsFromWall_aboveCut _ i
    have he : e 0 = i.succ := Fin.ext (Nat.add_zero _)
    simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, h₀,h₁, g, he, not_forall, not_le, exists_prop]
  rw [← hPre, ← Measure.map_apply mg mS]
  change ((airyHybridBridgeKernel hT δ mc z).map (fun f j ↦ f r (e j))) S ≤ _
  rw [hMap]
  have hh := measure_avoidingBridge_clearance_failure_le_of_lift d
    (Real.sqrt_pos_of_pos (by norm_num : (0:ℝ) < 2)) hT p
    ((hPins r.castSucc).comp_strictMono e.strictMono) ((hPins r.succ).comp_strictMono e.strictMono)
    (by simpa only [p, Function.comp_def, e, d, airyBridgeLowerRanks_last] using hw₀)
    (by simpa only [p, Function.comp_def, e, d, airyBridgeLowerRanks_last] using hw₁)
    pins₀ pins₁ (monotone_airyBridgePinsFromWall (hPins r.castSucc).antitone)
    (monotone_airyBridgePinsFromWall (hPins r.succ).antitone)
    (airyBridgePinsFromWall_lowerRanks _ _) (airyBridgePinsFromWall_lowerRanks _ _)
    floor₀ floor₁ (z.2 r) (fun _ _ ↦ le_rfl) hWall hw hLimit hAnchor₀ hAnchor₁
    hScale hFloor₀ hFloor₁ hRun₀ hRun₁ hCut₀ hCut₁
  refine hh.trans ?_
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), show (2:ℝ)*2=4 by norm_num]
  gcongr
  exact Nat.sub_le _ _

/-- Average the lower-wall clearance bound over the exterior. -/
theorem measure_airyHybridBridgeKernel_clearance_average_le {n m : ℕ} {T : ℝ≥0}
    (hT : 0 < T) (δ : ℝ) {w : ℝ} (hw : 0 < w) {limit : ℕ} (hLimit : 0 < limit)
    (hScale : (limit:ℝ)*(2*w) ≤ δ)
    {cut : AiryBridgeExterior n m → Fin m → Fin (n+1)} (mc : Measurable cut)
    (ν : Measure (AiryBridgeExterior n m)) [IsProbabilityMeasure ν]
    (hPins : ∀ᵐ z ∂ν, ∀ t, StrictAnti (z.1 t))
    (hPos : ∀ᵐ z ∂ν, airyBridgeReferenceKernel n m (Real.sqrt 2) hT z
      (Prod.mk z ⁻¹' airyBridgeFullEvent n m T) ≠ 0)
    {B : Set (AiryBridgeExterior n m)} (mB : MeasurableSet B)
    (hLift : ∀ᵐ z ∂ν, z ∉ B → ∀ (r : Fin m) (i : Fin n), i.succ = cut z r →
      airyBridgeLowerLiftReady T δ w limit z r i) :
    (ν ⊗ₘ airyHybridBridgeKernel hT δ mc) (airyBridgeLowerClearanceFailure T δ cut) ≤
      ν B+((m*(n+1):ℕ):ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (-(w^2)/(4*(T:ℝ))))) := by
  let K := airyHybridBridgeKernel hT δ mc
  let E := airyBridgeLowerClearanceFailure T δ cut
  let q := ((n+1:ℕ):ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (-(w^2)/(4*(T:ℝ)))))
  have hPoint : ∀ᵐ z ∂ν, K z (Prod.mk z ⁻¹' E) ≤ B.indicator 1 z + (m:ℝ≥0∞)*q := by
    filter_upwards [hPins,hPos,hLift] with z hPins hPos hLift
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz, Pi.one_apply]
      exact (prob_le_one : K z (Prod.mk z ⁻¹' E) ≤ 1).trans le_self_add
    rw [indicator_of_notMem hz, zero_add]
    have hHybrid : airyBridgeReferenceKernel n m (Real.sqrt 2) hT z
        (Prod.mk z ⁻¹' airyBridgeHybridEvent T δ cut) ≠ 0 :=
      ne_zero_of_lt (hPos.bot_lt.trans_le (measure_mono
        (preimage_mono (airyBridgeFullEvent_subset_hybrid T δ cut))))
    let U (r : Fin m) : Set (AiryBridgeSlabs n m) := {p | ∃ (i : Fin n),
      i.succ = cut z r ∧ ∃ s ≤ T, bridgePinLine T
        (z.1 r.castSucc i.castSucc) (z.1 r.succ i.castSucc) s-δ < p r i.succ s}
    have hu (r : Fin m) : K z (U r) ≤ q := by
      by_cases h : ∃ i : Fin n, i.succ = cut z r
      · obtain ⟨i,hi⟩ := h
        have he : U r = {p | ∃ s ≤ T,
            bridgePinLine T (z.1 r.castSucc i.castSucc) (z.1 r.succ i.castSucc) s-δ < p r i.succ s} := by
          ext p
          change (∃ j : Fin n, j.succ = cut z r ∧ _) ↔ _
          rw [← hi]
          simp
        rw [he]
        exact measure_airyHybridBridgeKernel_clearance_one_le hT δ hw hLimit hScale mc z r i hi
          hPins hHybrid (hLift hz r i hi)
      · rw [show U r = ∅ by ext p; exact iff_false_intro (fun ⟨i,hi,_⟩ ↦ h ⟨i,hi⟩), measure_empty]
        exact zero_le
    have he : Prod.mk z ⁻¹' E = ⋃ r, U r := by
      ext p
      simp [E, airyBridgeLowerClearanceFailure, U]
    rw [he]
    exact (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun r _ ↦ hu r).trans_eq (by simp))
  rw [Measure.compProd_apply (measurableSet_airyBridgeLowerClearanceFailure T δ mc)]
  refine (lintegral_mono_ae hPoint).trans_eq ?_
  rw [lintegral_add_right _ measurable_const]
  simp [lintegral_indicator_one mB, q, Nat.cast_mul, mul_assoc]

end HalfSpaceKPZ.Polymer

module

public import HalfSpaceKPZ.Polymer.BrownianQueueReversal
public import HalfSpaceKPZ.Polymer.BrownianPitmanPathUpdate
import Mathlib.MeasureTheory.Measure.Prod

/-! # Brownian output on a finite chronological grid -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The workload and reflected net increment driven by a variance-one
Brownian path with additive drift, and an arbitrary incoming workload. -/
@[expose] def brownianQueueStep (b : ℝ) (T : ℝ≥0) (x : ℝ × C(ℝ≥0,ℝ)) : ℝ × ℝ :=
  let p := addBrownianLinearDrift b x.2
  let L := max 0 (brownianRunningMaximum T p-x.1)
  (x.1-p T+L,2*L-p T)

theorem measurable_brownianQueueStep (b : ℝ) (T : ℝ≥0) : Measurable (brownianQueueStep b T) := by
  have mP := (measurable_addBrownianLinearDrift b).comp (measurable_snd : Measurable (Prod.snd : ℝ × C(ℝ≥0,ℝ) → _))
  have mY := (ContinuousMap.measurable_eval T).comp mP
  have mM := (measurable_brownianRunningMaximum T).comp mP
  have mL : Measurable (fun x : ℝ × C(ℝ≥0,ℝ) ↦
      max 0 (brownianRunningMaximum T (addBrownianLinearDrift b x.2)-x.1)) :=
    measurable_const.max (mM.sub measurable_fst)
  exact ((measurable_fst.sub mY).add mL).prodMk ((mL.const_mul _).sub mY)

private theorem shiftedBrownianPath_addBrownianLinearDrift (b : ℝ) (s : ℝ≥0) (p : C(ℝ≥0,ℝ)) :
    shiftedBrownianPath s (addBrownianLinearDrift b p) = addBrownianLinearDrift b (shiftedBrownianPath s p) := by
  ext u
  simp only [shiftedBrownianPath,addBrownianLinearDrift,ContinuousMap.coe_mk,NNReal.coe_add]
  ring

private theorem brownianQueueStep_snoc (b : ℝ) (s T : ℝ≥0) (q : ℝ) (p : C(ℝ≥0,ℝ)) :
    let x := brownianQueueStep b s (q,p)
    let y := brownianQueueStep b T (x.1,shiftedBrownianPath s p)
    brownianQueueStep b (s+T) (q,p) = (y.1,x.2+y.2) := by
  let P := addBrownianLinearDrift b p
  let Y := shiftedBrownianPath s P
  let L := max 0 (brownianRunningMaximum s P-q)
  let R := max 0 (brownianRunningMaximum T Y-(q-P s+L))
  have hL : L+R = max 0 (brownianRunningMaximum (s+T) P-q) := by
    rw [brownianRunningMaximum_add]
    unfold R L Y
    rw [show brownianRunningMaximum T (shiftedBrownianPath s P) -
      (q-P s+max 0 (brownianRunningMaximum s P-q)) =
      P s+brownianRunningMaximum T (shiftedBrownianPath s P)-q-max 0 (brownianRunningMaximum s P-q) by ring,
      add_comm (max 0 _),← max_add_add_right]
    simp only [zero_add,sub_add_cancel,← max_sub_sub_right,max_assoc]
  dsimp only
  unfold brownianQueueStep
  rw [← shiftedBrownianPath_addBrownianLinearDrift]
  change (q-P (s+T)+max 0 (brownianRunningMaximum (s+T) P-q),
    2*max 0 (brownianRunningMaximum (s+T) P-q)-P (s+T)) =
      (q-P s+L-Y T+R,2*L-P s+(2*R-Y T))
  rw [← hL]
  change (q-P (s+T)+(L+R),2*(L+R)-P (s+T)) =
      (q-P s+L-(P (s+T)-P s)+R,2*L-P s+(2*R-(P (s+T)-P s)))
  apply Prod.ext <;> dsimp only <;> ring

private theorem brownianQueueStep_stopped (b : ℝ) {T u : ℝ≥0} (h : T ≤ u) (x : ℝ × C(ℝ≥0,ℝ)) :
    brownianQueueStep b T (x.1,stoppedBrownianPath u x.2) = brownianQueueStep b T x := by
  have he (s : ℝ≥0) (hs : s ≤ T) :
      addBrownianLinearDrift b (stoppedBrownianPath u x.2) s = addBrownianLinearDrift b x.2 s := by
    change x.2 (min u s)+_ = x.2 s+_
    rw [min_eq_right (hs.trans h)]
  have hm : brownianRunningMaximum T (addBrownianLinearDrift b (stoppedBrownianPath u x.2)) =
      brownianRunningMaximum T (addBrownianLinearDrift b x.2) := by
    apply eq_of_forall_ge_iff
    intro a
    rw [brownianRunningMaximum_le_iff,brownianRunningMaximum_le_iff]
    exact forall_congr' fun s ↦ imp_congr_right fun hs ↦ by rw [he s hs]
  simp only [brownianQueueStep]
  rw [hm,he T le_rfl]

private theorem map_prod_pastState_shifted {X : Type*} [MeasurableSpace X] (ν : Measure ℝ)
    [SFinite ν] (u : ℝ≥0) (G : ℝ × C(ℝ≥0,ℝ) → X) (mG : Measurable G)
    (hG : ∀ x, G (x.1,stoppedBrownianPath u x.2) = G x) :
    (ν.prod brownianPathLaw).map (fun x ↦ (G x,shiftedBrownianPath u x.2)) =
      ((ν.prod brownianPathLaw).map G).prod brownianPathLaw := by
  let P (p : C(ℝ≥0,ℝ)) := (stoppedBrownianPath u p,shiftedBrownianPath u p)
  let A := (MeasurableEquiv.prodAssoc (α := ℝ) (β := C(ℝ≥0,ℝ)) (γ := C(ℝ≥0,ℝ))).symm
  have mP : Measurable P := (measurable_stoppedBrownianPath u).prodMk (measurable_shiftedBrownianPath u)
  have hm : (fun x : ℝ × C(ℝ≥0,ℝ) ↦ (G x,shiftedBrownianPath u x.2)) =
      ((Prod.map G id ∘ A) ∘ Prod.map (id : ℝ → ℝ) P) := by
    funext x
    exact Prod.ext (hG x).symm rfl
  rw [hm,← Measure.map_map ((mG.prodMap measurable_id).comp A.measurable) (measurable_id.prodMap mP),
    ← Measure.map_prod_map _ _ measurable_id mP,Measure.map_id,map_brownianPath_stopped_shifted_prod u,
    ← Measure.map_map (mG.prodMap measurable_id) A.measurable]
  have hA := (measurePreserving_prodAssoc ν (brownianPathLaw.map (stoppedBrownianPath u)) brownianPathLaw).symm A.symm
  have hA' : MeasurePreserving A (ν.prod ((brownianPathLaw.map (stoppedBrownianPath u)).prod brownianPathLaw))
      ((ν.prod (brownianPathLaw.map (stoppedBrownianPath u))).prod brownianPathLaw) := by
    simpa only [MeasurableEquiv.symm_symm] using hA
  rw [hA'.map_eq,← Measure.map_prod_map _ _ mG measurable_id,Measure.map_id]
  have hP := Measure.map_prod_map ν brownianPathLaw measurable_id (measurable_stoppedBrownianPath u)
  rw [Measure.map_id] at hP
  rw [hP,Measure.map_map mG (measurable_id.prodMap (measurable_stoppedBrownianPath u)),
    show G ∘ Prod.map id (stoppedBrownianPath u) = G from funext hG]

private theorem map_brownianQueueStep_history {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {b : ℝ} (hb : 0 < b) {T : ℝ≥0} (hT : 0 < T) :
    ((μ.prod (expMeasure (2*b))).prod brownianPathLaw).map
      (fun x : (X × ℝ) × C(ℝ≥0,ℝ) ↦
        (x.1.1,Prod.swap (brownianQueueStep b T (x.1.2,x.2)))) =
      μ.prod ((gaussianReal (b*(T:ℝ)) T).prod (expMeasure (2*b))) := by
  have : IsProbabilityMeasure (expMeasure (2*b)) := isProbabilityMeasure_expMeasure (by positivity)
  let A := MeasurableEquiv.prodAssoc (α := X) (β := ℝ) (γ := C(ℝ≥0,ℝ))
  have mS := measurable_brownianQueueStep b T
  change (((μ.prod (expMeasure (2*b))).prod brownianPathLaw).map
      (Prod.map id (Prod.swap ∘ brownianQueueStep b T) ∘ A)) = _
  rw [← Measure.map_map (measurable_id.prodMap (measurable_swap.comp mS)) A.measurable,
    (measurePreserving_prodAssoc μ (expMeasure (2*b)) brownianPathLaw).map_eq,
    ← Measure.map_prod_map _ _ measurable_id (measurable_swap.comp mS),Measure.map_id,
    ← Measure.map_map measurable_swap mS]
  rw [show ((expMeasure (2*b)).prod brownianPathLaw).map (brownianQueueStep b T) = _ from
    map_brownianQueueStep_eq_prod hb hT,Measure.prod_swap]

private def queueAppend (n : ℕ) (w : (Fin (n+1) → ℝ) × ℝ) : Fin (n+2) → ℝ :=
  Fin.snoc (α := fun _ ↦ ℝ) w.1 (w.1 (Fin.last n)+w.2)

private theorem measurable_queueAppend (n : ℕ) : Measurable (queueAppend n) := by
  refine Measurable.of_eval fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [queueAppend,Fin.snoc_last]
    exact ((measurable_pi_apply (Fin.last n)).comp measurable_fst).add (measurable_snd : Measurable (Prod.snd : _ → ℝ))
  · simp only [queueAppend,Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

private theorem map_driftGrid_append (b : ℝ) {n : ℕ} (t : Fin (n+1) → ℝ≥0) {s : ℝ≥0}
    (hs : t (Fin.last n) = s) (ht : ∀ i, t i ≤ s) (T : ℝ≥0) :
    ((brownianPathLaw.map fun p i ↦ addBrownianLinearDrift b p (t i)).prod
      (gaussianReal (b*(T:ℝ)) T)).map (queueAppend n) =
    brownianPathLaw.map (fun p i ↦ addBrownianLinearDrift b p (Fin.snoc (α := fun _ ↦ ℝ≥0) t (s+T) i)) := by
  let P (p : C(ℝ≥0,ℝ)) := (stoppedBrownianPath s p,shiftedBrownianPath s p)
  let G (p : C(ℝ≥0,ℝ)) (i : Fin (n+1)) := addBrownianLinearDrift b p (t i)
  let E (p : C(ℝ≥0,ℝ)) := addBrownianLinearDrift b p T
  have mP : Measurable P := (measurable_stoppedBrownianPath s).prodMk (measurable_shiftedBrownianPath s)
  have mG : Measurable G := Measurable.of_eval fun i ↦ (ContinuousMap.measurable_eval (t i)).comp (measurable_addBrownianLinearDrift b)
  have mE : Measurable E := (ContinuousMap.measurable_eval T).comp (measurable_addBrownianLinearDrift b)
  have hG : G ∘ stoppedBrownianPath s = G := by
    funext p i
    change p (min s (t i))+_ = p (t i)+_
    rw [min_eq_right (ht i)]
  have hE : brownianPathLaw.map E = gaussianReal (b*(T:ℝ)) T := by
    have he : E = (fun y : ℝ ↦ y+b*(T:ℝ)) ∘ (fun p : C(ℝ≥0,ℝ) ↦ p T) := rfl
    have mA : Measurable (fun y : ℝ ↦ y+b*(T:ℝ)) := measurable_id.add_const _
    rw [he,← Measure.map_map mA (ContinuousMap.measurable_eval T),
      (isBrownianReal_eval_brownianPathLaw.hasLaw_eval T).map_eq,gaussianReal_map_add_const,zero_add]
  have hOut : (queueAppend n ∘ Prod.map G E) ∘ P =
      fun p i ↦ addBrownianLinearDrift b p (Fin.snoc (α := fun _ ↦ ℝ≥0) t (s+T) i) := by
    funext p i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Function.comp_apply,queueAppend,Prod.map_apply,Fin.snoc_last,P]
      change (G ∘ stoppedBrownianPath s) p (Fin.last n)+E (shiftedBrownianPath s p) = _
      rw [hG]
      unfold G E
      rw [hs,← shiftedBrownianPath_addBrownianLinearDrift]
      change addBrownianLinearDrift b p s+(addBrownianLinearDrift b p (s+T)-addBrownianLinearDrift b p s) = _
      ring
    · simp only [Function.comp_apply,queueAppend,Prod.map_apply,Fin.snoc_castSucc,P]
      change (G ∘ stoppedBrownianPath s) p j = G p j
      rw [hG]
  rw [← hOut,← Measure.map_map ((measurable_queueAppend n).comp (mG.prodMap mE)) mP,
    map_brownianPath_stopped_shifted_prod s,← Measure.map_map (measurable_queueAppend n) (mG.prodMap mE),
    ← Measure.map_prod_map _ _ mG mE,Measure.map_map mG (measurable_stoppedBrownianPath s),hG,hE]

/-- The queue output on any strictly increasing positive grid is Brownian
motion with drift `b`, independently of its final workload. -/
theorem map_brownianQueueGrid_eq_prod {b : ℝ} (hb : 0 < b) {n : ℕ} (t : Fin (n+1) → ℝ≥0)
    (ht : StrictMono t) (h0 : 0 < t 0) :
    ((expMeasure (2*b)).prod brownianPathLaw).map (fun x : ℝ × C(ℝ≥0,ℝ) ↦
      ((fun i ↦ (brownianQueueStep b (t i) x).2),(brownianQueueStep b (t (Fin.last n)) x).1)) =
    (brownianPathLaw.map fun p i ↦ addBrownianLinearDrift b p (t i)).prod (expMeasure (2*b)) := by
  have hExp : IsProbabilityMeasure (expMeasure (2*b)) := isProbabilityMeasure_expMeasure (by positivity)
  induction n with
  | zero =>
    let D (y : ℝ) (_ : Fin 1) := y
    have mD : Measurable D := Measurable.of_eval fun _ ↦ measurable_id
    have mS := measurable_brownianQueueStep b (t 0)
    have hFin (i : Fin (0+1)) : i = 0 := by apply Fin.ext; omega
    have hT : t (Fin.last 0) = t 0 := congrArg t (hFin _)
    simp only [hT]
    have he : (fun x : ℝ × C(ℝ≥0,ℝ) ↦ ((fun i ↦ (brownianQueueStep b (t i) x).2),(brownianQueueStep b (t 0) x).1)) =
        (Prod.map D (id : ℝ → ℝ) ∘ Prod.swap) ∘ brownianQueueStep b (t 0) := by
      funext x
      apply Prod.ext
      · funext i
        rw [hFin i]
        rfl
      · rfl
    rw [he,← Measure.map_map ((mD.prodMap measurable_id).comp measurable_swap) mS,
      show ((expMeasure (2*b)).prod brownianPathLaw).map (brownianQueueStep b (t 0)) = _ from
        map_brownianQueueStep_eq_prod hb h0,
      ← Measure.map_map (mD.prodMap measurable_id) measurable_swap,Measure.prod_swap,
      ← Measure.map_prod_map _ _ mD measurable_id,Measure.map_id]
    have hE : (gaussianReal (b*(t 0:ℝ)) (t 0)).map D =
        brownianPathLaw.map (fun p i ↦ addBrownianLinearDrift b p (t i)) := by
      rw [← zero_add (b*(t 0:ℝ)),← gaussianReal_map_add_const,
        ← (isBrownianReal_eval_brownianPathLaw.hasLaw_eval (t 0)).map_eq]
      have mA : Measurable (fun y : ℝ ↦ y+b*(t 0:ℝ)) := measurable_id.add_const _
      rw [Measure.map_map mA (ContinuousMap.measurable_eval (t 0)),
        Measure.map_map mD (mA.comp (ContinuousMap.measurable_eval (t 0)))]
      congr 1
      funext p i
      rw [hFin i]
      rfl
    rw [hE]
  | succ n ih =>
    let Q := (expMeasure (2*b)).prod brownianPathLaw
    let t₀ (i : Fin (n+1)) := t i.castSucc
    let s := t₀ (Fin.last n)
    let T := t (Fin.last (n+1))-s
    let G (x : ℝ × C(ℝ≥0,ℝ)) :=
      ((fun i ↦ (brownianQueueStep b (t₀ i) x).2),(brownianQueueStep b s x).1)
    let H (x : ℝ × C(ℝ≥0,ℝ)) := (G x,shiftedBrownianPath s x.2)
    let B (x : (Fin (n+1) → ℝ) × ℝ × ℝ) := (queueAppend n (x.1,x.2.1),x.2.2)
    let K (x : ((Fin (n+1) → ℝ) × ℝ) × C(ℝ≥0,ℝ)) :=
      (x.1.1,Prod.swap (brownianQueueStep b T (x.1.2,x.2)))
    let ν := brownianPathLaw.map (fun p i ↦ addBrownianLinearDrift b p (t₀ i))
    have ht₀ : StrictMono t₀ := ht.comp Fin.strictMono_castSucc
    have h00 : 0 < t₀ 0 := h0
    have hs : s < t (Fin.last (n+1)) := ht (Fin.castSucc_lt_last _)
    have hT : 0 < T := tsub_pos_of_lt hs
    have hsum : s+T = t (Fin.last (n+1)) := add_tsub_cancel_of_le hs.le
    have hTimes (i : Fin (n+1)) : t₀ i ≤ s := ht₀.monotone (Fin.le_last i)
    have mG : Measurable G := (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_brownianQueueStep b (t₀ i))).prodMk
      (measurable_fst.comp (measurable_brownianQueueStep b s))
    have mH : Measurable H := mG.prodMk ((measurable_shiftedBrownianPath s).comp measurable_snd)
    have mK : Measurable K := (measurable_fst.comp measurable_fst).prodMk (measurable_swap.comp
      ((measurable_brownianQueueStep b T).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have mB : Measurable B := ((measurable_queueAppend n).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd)
    have hG : Q.map G = ν.prod (expMeasure (2*b)) := ih t₀ ht₀ h00
    have hH : Q.map H = (Q.map G).prod brownianPathLaw := by
      apply map_prod_pastState_shifted _ _ _ mG
      intro x
      apply Prod.ext
      · funext i
        exact congrArg Prod.snd (brownianQueueStep_stopped b (hTimes i) x)
      · exact congrArg Prod.fst (brownianQueueStep_stopped b le_rfl x)
    have hActual : (B ∘ K) ∘ H = fun x : ℝ × C(ℝ≥0,ℝ) ↦
        ((fun i ↦ (brownianQueueStep b (t i) x).2),(brownianQueueStep b (t (Fin.last (n+1))) x).1) := by
      funext x
      have h := brownianQueueStep_snoc b s T x.1 x.2
      dsimp only at h
      rw [hsum] at h
      apply Prod.ext
      · funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa only [Function.comp_apply,B,K,H,G,queueAppend,Fin.snoc_last,Prod.swap] using (congrArg Prod.snd h).symm
        · simp only [Function.comp_apply,B,K,H,G,queueAppend,Fin.snoc_castSucc,t₀]
      · exact (congrArg Prod.fst h).symm
    rw [← hActual,← Measure.map_map (mB.comp mK) mH]
    change ((Q.map H).map (B ∘ K)) = _
    rw [hH,hG,← Measure.map_map mB mK]
    have hK := map_brownianQueueStep_history ν hb hT
    change (((ν.prod (expMeasure (2*b))).prod brownianPathLaw).map K) = _ at hK
    rw [hK]
    let A := MeasurableEquiv.prodAssoc (α := Fin (n+1) → ℝ) (β := ℝ) (γ := ℝ)
    have hB : B = Prod.map (queueAppend n) id ∘ A.symm := rfl
    rw [hB,← Measure.map_map ((measurable_queueAppend n).prodMap measurable_id) A.symm.measurable,
      ((measurePreserving_prodAssoc ν (gaussianReal (b*(T:ℝ)) T) (expMeasure (2*b))).symm A).map_eq,
      ← Measure.map_prod_map _ _ (measurable_queueAppend n) measurable_id,Measure.map_id]
    unfold ν
    rw [map_driftGrid_append b t₀ rfl hTimes T,hsum]
    have htEq : Fin.snoc (α := fun _ ↦ ℝ≥0) t₀ (t (Fin.last (n+1))) = t := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]
    rw [htEq]

end HalfSpaceKPZ.Polymer

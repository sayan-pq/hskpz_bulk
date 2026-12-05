module

public import HalfSpaceKPZ.Polymer.OConnellYorTodaPathDetermination
public import HalfSpaceKPZ.Polymer.BrownianTodaHTransform
import HalfSpaceKPZ.Probability.PathProductLaws
import HalfSpaceKPZ.Probability.PrefixProductLaws
import HalfSpaceKPZ.Polymer.FiniteRankWindowOrderedQueries
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # From finite-dimensional OY Toda dynamics to pinned paths -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Evaluate every OY rank at each positive observation time. -/
@[expose] def oyRankedGridEval {n k : ℕ} (t : Fin (k+1) → Ioi (0:ℝ))
    (w : Fin (n+1) → C(Ioi (0:ℝ),ℝ)) (j : Fin (k+1)) (i : Fin (n+1)) : ℝ :=
  w i (t j)

theorem measurable_oyRankedGridEval {n k : ℕ} (t : Fin (k+1) → Ioi (0:ℝ)) :
    Measurable (oyRankedGridEval (n := n) t) :=
  Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval (t j)).comp (measurable_pi_apply i)

/-- At a fixed width, the actual ranked paths have the Toda Doob
transition density and initial observation density `α`. -/
@[expose] def ActualOYRankedTodaHTransformLawAt (n : ℕ) : Prop :=
  ∃ (h : (Fin (n+1) → ℝ) → ℝ) (α : ℝ → (Fin (n+1) → ℝ) → ℝ),
    Measurable h ∧ (∀ x, 0 < h x) ∧ (∀ v, Measurable (α v)) ∧ (∀ v x, 0 ≤ α v x) ∧
    ∀ (k : ℕ) (t : Fin (k+1) → Ioi (0:ℝ)), StrictMono t →
      (oyRankedPathLaw n 1).map (oyRankedGridEval t) =
        volume.withDensity (fun x ↦ ENNReal.ofReal
          (brownianTodaHGridDensity oyTodaHamiltonian h (α (t 0).val) (fun j ↦ (t j).val) x))

/-- The finite-dimensional Toda transition formula at every width. -/
@[expose] def ActualOYRankedTodaHTransformLaw : Prop :=
  ∀ n : ℕ, ActualOYRankedTodaHTransformLawAt n

private def oyOutsideGrid {n : ℕ} {a : ℝ} {T : ℝ≥0} {J : Type*}
    (s : J → OYRankedOutsideTime a T) (p : OYRankedOutside n a T) (j : J) (i : Fin (n+1)) : ℝ :=
  p i (s j)

private theorem measurable_oyOutsideGrid {n : ℕ} {a : ℝ} {T : ℝ≥0} {J : Type*}
    (s : J → OYRankedOutsideTime a T) : Measurable (oyOutsideGrid (n := n) s) :=
  Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval (s j)).comp (measurable_pi_apply i)

private def oyInsideGrid {n : ℕ} {T : ℝ≥0} {J : Type*}
    (τ : J → Iic T) (p : Fin (n+1) → C(Iic T,ℝ)) (j : J) (i : Fin (n+1)) : ℝ :=
  p i (τ j)

private theorem measurable_oyInsideGrid {n : ℕ} {T : ℝ≥0} {J : Type*}
    (τ : J → Iic T) : Measurable (oyInsideGrid (n := n) τ) :=
  Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval (τ j)).comp (measurable_pi_apply i)

private def oyTodaWindowKernel (n : ℕ) {a : ℝ} (ha : 0 < a) {T : ℝ≥0} (hT : 0 < T) :
    Kernel (OYRankedOutside n a T) (Fin (n+1) → C(Iic T,ℝ)) :=
  ((brownianSoftBridgeWindowKernel n 1 hT oyTodaHamiltonian).comap
    (oyRankedWindowEndpoints n ha T) (measurable_oyRankedWindowEndpoints n ha T)).map
      (brownianBridgeWindowRestrict T)

private instance (n : ℕ) {a : ℝ} (ha : 0 < a) {T : ℝ≥0} (hT : 0 < T) :
    IsMarkovKernel (oyTodaWindowKernel n ha hT) := by
  unfold oyTodaWindowKernel
  let _ := isMarkovKernel_brownianSoftBridgeWindowKernel n 1 hT oyTodaHamiltonian
    (fun x ↦ (Real.exp_pos x).le)
  exact Kernel.IsMarkovKernel.map _ (measurable_brownianBridgeWindowRestrict T)

private theorem map_oyTodaWindow_compProd_grid {n : ℕ} {a : ℝ} (ha : 0 < a) {T : ℝ≥0} (hT : 0 < T)
    {I J : Type*} (s : I → OYRankedOutsideTime a T) (τ : J → Iic T) (l r : I)
    (hl : s l = oyRankedLeftEndpoint a ha T) (hr : s r = oyRankedRightEndpoint a ha T)
    (ν : Measure (OYRankedOutside n a T)) [IsFiniteMeasure ν] :
    let K := ((brownianSoftBridgeWindowKernel n 1 hT oyTodaHamiltonian).comap (fun z : I → Fin (n+1) → ℝ ↦
      (z l,z r)) ((measurable_pi_apply l).prodMk (measurable_pi_apply r))).map
        (fun (p : BrownianBridgeFamily (n+1)) j i ↦ p i (τ j).val)
    (ν.compProd (oyTodaWindowKernel n ha hT)).map
      (fun p ↦ (oyOutsideGrid s p.1,oyInsideGrid τ p.2)) =
      (ν.map (oyOutsideGrid s)).compProd K := by
  let A := oyOutsideGrid (n := n) s
  let B := oyInsideGrid (n := n) τ
  let F := oyTodaWindowKernel n ha hT
  let G (p : BrownianBridgeFamily (n+1)) (j : J) (i : Fin (n+1)) := p i (τ j).val
  let K := ((brownianSoftBridgeWindowKernel n 1 hT oyTodaHamiltonian).comap (fun z : I → Fin (n+1) → ℝ ↦
    (z l,z r)) ((measurable_pi_apply l).prodMk (measurable_pi_apply r))).map G
  have mA := measurable_oyOutsideGrid (n := n) s
  have mB := measurable_oyInsideGrid (n := n) τ
  have mG : Measurable G := mB.comp (measurable_brownianBridgeWindowRestrict T)
  let _ := isMarkovKernel_brownianSoftBridgeWindowKernel n 1 hT oyTodaHamiltonian
    (fun x ↦ (Real.exp_pos x).le)
  let _ : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ mG
  let _ : IsMarkovKernel (F.map B) := Kernel.IsMarkovKernel.map _ mB
  have hF (p : OYRankedOutside n a T) : (F.map B) p = K (A p) := by
    unfold F K oyTodaWindowKernel
    rw [← Kernel.map_comp_right _ (measurable_brownianBridgeWindowRestrict T) mB,
      Kernel.map_apply _ (mB.comp (measurable_brownianBridgeWindowRestrict T)),
      Kernel.map_apply _ mG,Kernel.comap_apply,Kernel.comap_apply]
    have hEndpoints : oyRankedWindowEndpoints n ha T p = (A p l,A p r) := by
      apply Prod.ext <;> funext i
      · change p i (oyRankedLeftEndpoint a ha T) = p i (s l)
        rw [hl]
      · change p i (oyRankedRightEndpoint a ha T) = p i (s r)
        rw [hr]
    rw [hEndpoints]
    rfl
  have h := map_compProd_keep_interior_of_factor ν mA (F.map B) K hF
  have mFst : Measurable (fun p : OYRankedOutside n a T × (J → Fin (n+1) → ℝ) ↦ (A p.1,p.2)) :=
    (mA.comp measurable_fst).prodMk measurable_snd
  rw [Measure.compProd_map mB,Measure.map_map mFst (measurable_id.prodMap mB)] at h
  exact h


private theorem oyToda_hTransform_augmented_grid_resampling
    (n : ℕ) (hDynamics : ActualOYRankedTodaHTransformLawAt n) (A B k : ℕ)
    {a : ℝ} (ha : 0 < a) {T : ℝ≥0} (hT : 0 < T)
    (s : Fin (A+1) → OYRankedOutsideTime a T) (t : Fin (B+1) → OYRankedOutsideTime a T)
    (τ : Fin k → Iic T)
    (hl : s (Fin.last A) = oyRankedLeftEndpoint a ha T) (hr : t 0 = oyRankedRightEndpoint a ha T)
    (hτ : StrictMono (fun j ↦ (τ j).val)) (hBetween : ∀ j, (τ j).val ∈ Ioo 0 T)
    (hExt : StrictMono (Fin.append (m := A+1) (n := B+1) (fun j ↦ (s j).val.val) (fun j ↦ (t j).val.val)))
    (hFull : StrictMono (Fin.append (m := A+1) (n := k+(B+1)) (fun j ↦ (s j).val.val)
      (Fin.append (fun j ↦ a+(((τ j).val:ℝ≥0):ℝ)) (fun j ↦ (t j).val.val)))) :
    let μ := oyRankedPathLaw n 1
    let O := oyRankedOutside n a T
    let W := oyRankedWindow n ha T
    let Q := fun p ↦ (oyOutsideGrid (Fin.append (m := A+1) (n := B+1) s t) p.1,oyInsideGrid τ p.2)
    (μ.map (fun f ↦ (O f,W f))).map Q =
      ((μ.map O).compProd (oyTodaWindowKernel n ha hT)).map Q := by
  obtain ⟨h,α,mh,hh,mα,hα,hFD⟩ := hDynamics
  let X := Fin (n+1) → C(Ioi (0:ℝ),ℝ)
  let μ := oyRankedPathLaw n 1
  let O := oyRankedOutside n a T
  let W := oyRankedWindow n ha T
  let s₀ (j : Fin (A+1)) := (s j).val.val
  let t₀ (j : Fin (B+1)) := (t j).val.val
  let τ₀ (j : Fin k) := (τ j).val
  let v (j : Fin k) : Ioi (0:ℝ) := ⟨a+((τ₀ j:ℝ≥0):ℝ),add_pos_of_pos_of_nonneg ha (τ₀ j).property⟩
  let tOutside := Fin.append (m := A+1) (n := B+1) (fun j ↦ (s j).val) (fun j ↦ (t j).val)
  let tf := Fin.append (m := A+1) (n := k+(B+1)) (fun j ↦ (s j).val)
    (Fin.append v (fun j ↦ (t j).val))
  let es := Fin.append (m := A+1) (n := B+1) s t
  let E := consecutiveGridSplitEquiv (X := Fin (n+1) → ℝ) (A+1) k (B+1)
  let L := Fin.castAdd (B+1) (Fin.last A)
  let R := Fin.natAdd (A+1) (0 : Fin (B+1))
  let Q := fun p : OYRankedOutside n a T × (Fin (n+1) → C(Iic T,ℝ)) ↦
    (oyOutsideGrid es p.1,oyInsideGrid τ p.2)
  have hto (i : Fin ((A+1)+(B+1))) : (tOutside i).val =
      Fin.append (m := A+1) (n := B+1) s₀ t₀ i := by
    refine Fin.addCases (m := A+1) (n := B+1) (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [tOutside,Fin.append_left,s₀]
    · simp only [tOutside,Fin.append_right,t₀]
  have htf (i : Fin ((A+1)+(k+(B+1)))) : (tf i).val =
      Fin.append (m := A+1) (n := k+(B+1)) s₀
        (Fin.append (fun j ↦ a+(τ₀ j:ℝ)) t₀) i := by
    refine Fin.addCases (m := A+1) (n := k+(B+1)) (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [tf,Fin.append_left,s₀]
    · refine Fin.addCases (m := k) (n := B+1) (fun j ↦ ?_) (fun j ↦ ?_) j
      · simp only [tf,Fin.append_right,Fin.append_left,v]
      · simp only [tf,Fin.append_right,t₀]
  have hTo : StrictMono tOutside := fun i j hij ↦ by
    change (tOutside i).val < (tOutside j).val
    simpa only [hto] using hExt hij
  have hTf : StrictMono tf := fun i j hij ↦ by
    change (tf i).val < (tf j).val
    simpa only [htf] using hFull hij
  have hInit : (tf 0).val = (tOutside 0).val := by
    have hf : (0 : Fin ((A+1)+(k+(B+1)))) = Fin.castAdd (k+(B+1)) (0 : Fin (A+1)) := rfl
    have ho : (0 : Fin ((A+1)+(B+1))) = Fin.castAdd (B+1) (0 : Fin (A+1)) := rfl
    rw [hf,ho,htf,hto,Fin.append_left,Fin.append_left]
  have hel : s₀ (Fin.last A) = a := congrArg (fun p : OYRankedOutsideTime a T ↦ p.val.val) hl
  have her : t₀ 0 = a+(T:ℝ) := congrArg (fun p : OYRankedOutsideTime a T ↦ p.val.val) hr
  have he : t₀ 0 = s₀ (Fin.last A)+(T:ℝ) := her.trans (congrArg (fun x : ℝ ↦ x+(T:ℝ)) hel.symm)
  have hExtRead : oyOutsideGrid es ∘ O = oyRankedGridEval tOutside := by
    funext f j i
    change f i (es j).val = f i (tOutside j)
    refine Fin.addCases (m := A+1) (n := B+1) (fun j ↦ ?_) (fun j ↦ ?_) j
    · simp only [es,tOutside,Fin.append_left]
    · simp only [es,tOutside,Fin.append_right]
  have hFullRead : Q ∘ (fun f : X ↦ (O f,W f)) = E ∘ oyRankedGridEval tf := by
    funext f
    change Q (O f,W f) = E (oyRankedGridEval tf f)
    rw [show E (oyRankedGridEval tf f) = _ from consecutiveGridSplitEquiv_apply _ _ _ _]
    apply Prod.ext
    · funext j i
      change (oyOutsideGrid es (O f)) j i =
        oyRankedGridEval tf f (consecutiveGridSplitIndex (A+1) k (B+1) (.inl j)) i
      refine Fin.addCases (m := A+1) (n := B+1) (fun j ↦ ?_) (fun j ↦ ?_) j
      · simp only [oyOutsideGrid,es,oyRankedGridEval,tf,consecutiveGridSplitIndex_left,Fin.append_left]
        rfl
      · simp only [oyOutsideGrid,es,oyRankedGridEval,tf,consecutiveGridSplitIndex_right,Fin.append_right]
        rfl
    · funext j i
      change (oyInsideGrid τ (W f)) j i =
        oyRankedGridEval tf f (consecutiveGridSplitIndex (A+1) k (B+1) (.inr j)) i
      simp only [oyInsideGrid,oyRankedGridEval,tf,consecutiveGridSplitIndex_middle,Fin.append_right,Fin.append_left]
      rfl
  have hFDf := hFD ((A+1)+(k+B)) tf hTf
  have hFDo := hFD ((A+1)+B) tOutside hTo
  rw [hInit] at hFDf
  simp only [htf,← hel] at hFDf
  simp only [hto] at hFDo
  have hSplit := map_brownianTodaHGridDensity_split oyTodaHamiltonian (fun x ↦ (exp_pos x).le)
    h (α (tOutside 0).val) hh mh (hα _) (mα _) s₀ t₀ hT he τ₀ hτ hBetween hExt (by
      simpa only [hel] using hFull)
  have mOW : Measurable (fun f ↦ (O f,W f)) :=
    (measurable_oyRankedOutside n a T).prodMk (measurable_oyRankedWindow n ha T)
  have mQ : Measurable Q := ((measurable_oyOutsideGrid es).comp measurable_fst).prodMk
    ((measurable_oyInsideGrid τ).comp measurable_snd)
  have mO := measurable_oyRankedOutside n a T
  let ν := μ.map O
  let _ : IsFiniteMeasure ν := μ.isFiniteMeasure_map _
  have hProj := map_oyTodaWindow_compProd_grid ha hT es τ L R
    (by simpa only [es,L,Fin.append_left] using hl) (by simpa only [es,R,Fin.append_right] using hr) ν
  change (ν.compProd (oyTodaWindowKernel n ha hT)).map Q =
    (ν.map (oyOutsideGrid es)).compProd (brownianTodaBridgeGridKernel hT oyTodaHamiltonian τ₀ L R) at hProj
  change (μ.map (fun f ↦ (O f,W f))).map Q = (ν.compProd (oyTodaWindowKernel n ha hT)).map Q
  rw [Measure.map_map mQ mOW,hFullRead,← Measure.map_map E.measurable (measurable_oyRankedGridEval tf),
    hFDf,hSplit,hProj]
  unfold ν
  rw [Measure.map_map (measurable_oyOutsideGrid es) mO,hExtRead,hFDo]
  rw [← hto 0]


private theorem oyToda_readout_pinned (n : ℕ) {a : ℝ} (ha : 0 < a) (T : ℝ≥0)
    (f : Fin (n+1) → C(Ioi (0:ℝ),ℝ)) :
    OyRankedWindowPinned ha (oyRankedOutside n a T f,oyRankedWindow n ha T f) := by
  constructor
  · intro i
    have ht : (⟨a+((0:ℝ≥0):ℝ),add_pos_of_pos_of_nonneg ha (by positivity)⟩ : Ioi (0:ℝ)) = ⟨a,ha⟩ :=
      Subtype.ext (by simp)
    change f i ⟨a+((0:ℝ≥0):ℝ),_⟩ = f i ⟨a,ha⟩
    rw [ht]
  · intro i
    rfl

private theorem oyToda_kernel_pinned_ae (n : ℕ) {a : ℝ} (ha : 0 < a) {T : ℝ≥0} (hT : 0 < T)
    (z : OYRankedOutside n a T) :
    ∀ᵐ w ∂oyTodaWindowKernel n ha hT z, OyRankedWindowPinned ha (z,w) := by
  let m := measurable_brownianBridgeWindowRestrict (ι := Fin (n+1)) T
  have mS : MeasurableSet {w : Fin (n+1) → C(Iic T,ℝ) | OyRankedWindowPinned ha (z,w)} :=
    measurable_prodMk_left (measurableSet_oyRankedWindowPinned ha)
  rw [oyTodaWindowKernel,Kernel.map_apply _ m,Kernel.comap_apply,brownianSoftBridgeWindowKernel_apply]
  apply (ae_map_iff m.aemeasurable mS).2
  filter_upwards [brownianSoftBridgeWindowLaw_unit_pinned_ae hT oyTodaHamiltonian
    (oyRankedWindowEndpoints n ha T z).1 (oyRankedWindowEndpoints n ha T z).2] with w hw
  exact hw

/-- The compact pinned Toda window identity at a fixed number of lines. -/
@[expose] def ActualOYRankedTodaBridgeLawAt (n : ℕ) : Prop :=
  ∀ (a : ℝ) (ha : 0 < a) (T : ℝ≥0) (hT : 0 < T),
    let μ := oyRankedPathLaw n 1
    let O := oyRankedOutside n a T
    let K := ((brownianSoftBridgeWindowKernel n 1 hT oyTodaHamiltonian).comap
      (oyRankedWindowEndpoints n ha T) (measurable_oyRankedWindowEndpoints n ha T)).map
        (brownianBridgeWindowRestrict T)
    μ.map (fun f ↦ (O f,oyRankedWindow n ha T f)) = (μ.map O).compProd K

set_option maxHeartbeats 1200000 in
/-- The exact finite-dimensional Toda Doob transform determines every
pinned compact window at the given width. -/
theorem actualOYRankedTodaBridgeLaw_at_of_hTransform (n : ℕ)
    (hDynamics : ActualOYRankedTodaHTransformLawAt n) : ActualOYRankedTodaBridgeLawAt n := by
  intro a ha T hT
  classical
  let μ := oyRankedPathLaw n 1
  let O := oyRankedOutside n a T
  let W := oyRankedWindow n ha T
  let ν := μ.map O
  let K := oyTodaWindowKernel n ha hT
  let μ' := μ.map (fun f ↦ (O f,W f))
  let ν' := ν.compProd K
  let _ : IsFiniteMeasure μ' := μ.isFiniteMeasure_map _
  have mOW : Measurable (fun f ↦ (O f,W f)) :=
    (measurable_oyRankedOutside n a T).prodMk (measurable_oyRankedWindow n ha T)
  have hμ : ∀ᵐ p ∂μ', OyRankedWindowPinned ha p :=
    (ae_map_iff mOW.aemeasurable (measurableSet_oyRankedWindowPinned ha)).2
      (ae_of_all _ (oyToda_readout_pinned n ha T))
  have hν : ∀ᵐ p ∂ν', OyRankedWindowPinned ha p :=
    Measure.ae_compProd_of_ae_ae (measurableSet_oyRankedWindowPinned ha)
      (ae_of_all _ (oyToda_kernel_pinned_ae n ha hT))
  change μ' = ν'
  apply measure_eq_of_map_oyRankedWindowInteriorGrid_eq ha hμ hν
  intro S U hL hR hU
  let e : OYRankedOutsideTime a T ↪ FiniteRankOutsideTime a T :=
    ⟨fun p ↦ ⟨p.val.val,p.property⟩,fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun q : FiniteRankOutsideTime a T ↦ q.val) h))⟩
  let Se := S.map e
  have hLe : finiteRankOutsideLeft a T ∈ Se :=
    Finset.mem_map.mpr ⟨oyRankedLeftEndpoint a ha T,hL,rfl⟩
  have hRe : finiteRankOutsideRight a T ∈ Se :=
    Finset.mem_map.mpr ⟨oyRankedRightEndpoint a ha T,hR,rfl⟩
  let G := finiteRankWindowOrderedQueries Se U hLe hRe hU
  have hp (j : Fin ((G.leftSteps+1)+(G.rightSteps+1))) : 0 < G.outsideTimes j := by
    obtain ⟨q,hq⟩ := G.outside_represented j
    obtain ⟨p,_,hp⟩ := Finset.mem_map.mp q.property
    change G.outsideTimes j = q.val.val at hq
    rw [hq,← hp]
    exact p.val.property
  let s (i : Fin (G.leftSteps+1)) : OYRankedOutsideTime a T :=
    ⟨⟨G.left i,by
      change 0 < G.left i
      simpa only [FiniteRankWindowOrderedQueries.outsideTimes,Fin.append_left] using
        hp (Fin.castAdd (G.rightSteps+1) i)⟩,Or.inl (G.left_le i)⟩
  let t (i : Fin (G.rightSteps+1)) : OYRankedOutsideTime a T :=
    ⟨⟨G.right i,by
      change 0 < G.right i
      simpa only [FiniteRankWindowOrderedQueries.outsideTimes,Fin.append_right] using
        hp (Fin.natAdd (G.leftSteps+1) i)⟩,Or.inr (G.right_ge i)⟩
  let τ := G.middleSubtype
  have hs : s (Fin.last G.leftSteps) = oyRankedLeftEndpoint a ha T :=
    Subtype.ext (Subtype.ext G.left_last)
  have ht : t 0 = oyRankedRightEndpoint a ha T :=
    Subtype.ext (Subtype.ext G.right_zero)
  have hGrid := oyToda_hTransform_augmented_grid_resampling n hDynamics G.leftSteps G.rightSteps U.card
    ha hT s t τ hs ht G.middle_strictMono G.middle_between (G.strictMono_outsideTimes hT)
    (G.strictMono_fullTimes hT)
  let es := Fin.append (m := G.leftSteps+1) (n := G.rightSteps+1) s t
  let Sread (q : S) : Fin ((G.leftSteps+1)+(G.rightSteps+1)) :=
    G.outsideIndex ⟨e q.val,Finset.mem_map.mpr ⟨q.val,q.property,rfl⟩⟩
  have hEs (i : Fin ((G.leftSteps+1)+(G.rightSteps+1))) : (es i).val.val = G.outsideTimes i := by
    refine Fin.addCases (m := G.leftSteps+1) (n := G.rightSteps+1) (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [es,FiniteRankWindowOrderedQueries.outsideTimes,Fin.append_left,s]
    · simp only [es,FiniteRankWindowOrderedQueries.outsideTimes,Fin.append_right,t]
  have hSread (q : S) : es (Sread q) = q.val :=
    Subtype.ext (Subtype.ext ((hEs _).trans (G.outsideTimes_lookup _)))
  have hUread (q : U) : τ (G.interiorIndex q) = q.val := G.middleSubtype_lookup q
  let Q (p : OYRankedWindowPair n a T) := (oyOutsideGrid es p.1,oyInsideGrid τ p.2)
  let P (v : (Fin ((G.leftSteps+1)+(G.rightSteps+1)) → Fin (n+1) → ℝ) ×
      (Fin U.card → Fin (n+1) → ℝ)) := (fun q : S ↦ v.1 (Sread q),fun u : U ↦ v.2 (G.interiorIndex u))
  have mP : Measurable P :=
    (Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
      (Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_snd)
  have mQ : Measurable Q := ((measurable_oyOutsideGrid es).comp measurable_fst).prodMk
    ((measurable_oyInsideGrid τ).comp measurable_snd)
  have hRead : oyRankedWindowGrid (n := n) S U = P ∘ Q := by
    funext p
    apply Prod.ext
    · funext q i
      change p.1 i q.val = p.1 i (es (Sread q))
      rw [hSread]
    · funext q i
      change p.2 i q.val = p.2 i (τ (G.interiorIndex q))
      rw [hUread]
  change μ'.map Q = ν'.map Q at hGrid
  rw [hRead,← Measure.map_map mP mQ,← Measure.map_map mP mQ,hGrid]

end HalfSpaceKPZ.Polymer

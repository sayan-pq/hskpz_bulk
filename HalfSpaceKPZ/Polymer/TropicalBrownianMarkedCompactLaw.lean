module

public import HalfSpaceKPZ.Polymer.TropicalBrownianMarkedGridLaw
public import HalfSpaceKPZ.Probability.MarkedPathLaws
public import HalfSpaceKPZ.Probability.KernelHistoryProjection

/-! # Complete observed Brownian melon path with its terminal interlacing fiber -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set HalfSpaceKPZ
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) :=
  isClosed_Iic.locallyCompactSpace

/-- Restrict the entire native Brownian melon to its observed compact time
interval. -/
@[expose] def tropicalBrownianCompactVisible (d : ℕ) (T : ℝ≥0)
    (f : C(Fin (d+1) × ℝ,ℝ)) : C(Fin (d+1) × Iic T,ℝ) :=
  (tropicalNativeMelonPath d f).comp
    ⟨fun p ↦ (p.1,(p.2.val:ℝ)),continuous_fst.prodMk
      (NNReal.continuous_coe.comp (continuous_subtypeVal.comp continuous_snd))⟩

theorem continuous_tropicalBrownianCompactVisible (d : ℕ) (T : ℝ≥0) :
    Continuous (tropicalBrownianCompactVisible d T) :=
  (ContinuousMap.continuous_precomp _).comp (continuous_tropicalNativeMelonPath d)

/-- The visible continuous path and the entire terminal hidden triangle. -/
@[expose] def tropicalBrownianCompactMarked (d : ℕ) (T : ℝ≥0)
    (f : C(Fin (d+1) × ℝ,ℝ)) :
    C(Fin (d+1) × Iic T,ℝ) × (TropicalHiddenIndex (d+1) → ℝ) :=
  (tropicalBrownianCompactVisible d T f,tropicalNativeHiddenRows 0 (T:ℝ) (d+1)
    (tropicalDriverLineSequence f))

theorem continuous_tropicalBrownianCompactMarked (d : ℕ) (T : ℝ≥0) :
    Continuous (tropicalBrownianCompactMarked d T) := by
  have hLine : Continuous (tropicalDriverLineSequence (d := d)) := by
    apply continuous_pi
    intro j
    unfold tropicalDriverLineSequence
    split
    · exact ContinuousMap.continuous_precomp _
    · exact continuous_const
  exact (continuous_tropicalBrownianCompactVisible d T).prodMk
    ((continuous_tropicalNativeHiddenRows 0 (d+1)).comp (hLine.prodMk continuous_const))

private theorem ae_brownianRankedDriverLaw_start_zero (d : ℕ) :
    ∀ᵐ f ∂(brownianRankedDriverLaw d).toMeasure, ∀ i : Fin (d+1), f (i,0) = 0 := by
  have hS : MeasurableSet {f : C(Fin (d+1) × ℝ,ℝ) | ∀ i : Fin (d+1), f (i,0) = 0} := by
    rw [show {f : C(Fin (d+1) × ℝ,ℝ) | ∀ i : Fin (d+1), f (i,0) = 0} =
        ⋂ i : Fin (d+1), {f : C(Fin (d+1) × ℝ,ℝ) | f (i,0) = 0} by ext f; simp]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_eq_fun (ContinuousMap.measurable_eval (i,0)) measurable_const
  let P (_ : Fin (d+1)) : ProbabilityMeasure C(ℝ≥0,ℝ) := ⟨brownianPathLaw,inferInstance⟩
  change ∀ᵐ f ∂((ProbabilityMeasure.pi P).map (brownianRankedDriver (d := d))).toMeasure,
    ∀ i : Fin (d+1), f (i,0) = 0
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_pi,
    ae_map_iff measurable_brownianRankedDriver.aemeasurable hS]
  apply ae_all_iff.mpr
  intro i
  have he := (measurePreserving_eval (fun _ : Fin (d+1) ↦ brownianPathLaw) i).map_eq
  have h0 := isBrownianReal_eval_brownianPathLaw.eval_zero_ae_eq_zero
  rw [← he] at h0
  have mEval : Measurable (fun p : Fin (d+1) → C(ℝ≥0,ℝ) ↦ p i) := measurable_pi_apply i
  have mZero : MeasurableSet {p : C(ℝ≥0,ℝ) | p 0 = 0} :=
    measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const
  have ha := (ae_map_iff mEval.aemeasurable mZero).mp h0
  exact ha.mono fun p hp ↦ by
    simpa only [brownianRankedDriver,ContinuousMap.coe_mk,Real.toNNReal_zero] using hp

private theorem tropicalBrownianCompactVisible_start_zero (d : ℕ) (T : ℝ≥0)
    (f : C(Fin (d+1) × ℝ,ℝ)) (hf : ∀ i : Fin (d+1), f (i,0) = 0)
    (i : Fin (d+1)) :
    tropicalBrownianCompactVisible d T f (i,⟨0,(show (0:ℝ≥0) ≤ T from zero_le)⟩) = 0 := by
  change lineEnsembleTropicalMelon (tropicalDriverLineSequence f) 0 d 0 i.val 0 = 0
  rw [← tropicalPackedMelon_eq_lineEnsembleTropicalMelon]
  apply tropicalPackedMelon_start_zero
  intro j
  unfold tropicalDriverLineSequence
  by_cases hj : j < d+1
  · exact (dite_eq_left hj).symm ▸ hf ⟨j,hj⟩
  · rw [dite_eq_right hj]
    rfl

/-- Given the entire compact visible path, the actual terminal triangle is
uniform Lebesgue on the interlacing fiber of the terminal visible row. -/
theorem brownianCompactMarked_eq_compProd (d : ℕ) {T : ℝ≥0} (hT : 0 < T) :
    ((brownianRankedDriverLaw d).map (tropicalBrownianCompactMarked d T)).toMeasure =
      ((brownianRankedDriverLaw d).map (tropicalBrownianCompactVisible d T)).toMeasure.compProd
        ((tropicalBrownianTerminalFiberKernel (d+1)).comap
          (fun (f : C(Fin (d+1) × Iic T,ℝ)) i ↦ f (i.rev,⟨T,le_rfl⟩))
          (Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (i.rev,(⟨T,le_rfl⟩ : Iic T)))) := by
  classical
  let D := Fin (d+1) × Iic T
  let E := C(D,ℝ)
  let Z := TropicalHiddenIndex (d+1) → ℝ
  let B := tropicalBrownianCompactMarked d T
  let P := tropicalBrownianCompactVisible d T
  let y (f : E) (i : Fin (d+1)) := f (i.rev,⟨T,le_rfl⟩)
  have mY : Measurable y := Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval _
  let K := (tropicalBrownianTerminalFiberKernel (d+1)).comap y mY
  let μ := ((brownianRankedDriverLaw d).map B).toMeasure
  let ρ := ((brownianRankedDriverLaw d).map P).toMeasure
  let ν := ρ.compProd K
  let z₀ : Iic T := ⟨0,hT.le⟩
  have hZ : MeasurableSet {f : E | ∀ i : Fin (d+1), f (i,z₀) = 0} := by
    rw [show {f : E | ∀ i : Fin (d+1), f (i,z₀) = 0} =
        ⋂ i : Fin (d+1), {f : E | f (i,z₀) = 0} by ext f; simp]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_eq_fun (ContinuousMap.measurable_eval (i,z₀)) measurable_const
  have hρ0 : ∀ᵐ f ∂ρ, ∀ i : Fin (d+1), f (i,z₀) = 0 := by
    unfold ρ
    rw [ProbabilityMeasure.toMeasure_map,
      ae_map_iff (continuous_tropicalBrownianCompactVisible d T).measurable.aemeasurable hZ]
    exact (ae_brownianRankedDriverLaw_start_zero d).mono fun f hf i ↦
      tropicalBrownianCompactVisible_start_zero d T f hf i
  have hμ0 : ∀ᵐ z ∂μ, ∀ i : Fin (d+1), z.1 (i,z₀) = 0 := by
    unfold μ
    rw [ProbabilityMeasure.toMeasure_map]
    have mB : Measurable B := (continuous_tropicalBrownianCompactMarked d T).measurable
    apply (ae_map_iff mB.aemeasurable (measurable_fst hZ)).mpr
    exact (ae_brownianRankedDriverLaw_start_zero d).mono fun f hf ↦ show
      (B f).1 ∈ {g : E | ∀ i : Fin (d+1), g (i,z₀) = 0} from fun i ↦
        tropicalBrownianCompactVisible_start_zero d T f hf i
  have hν0 : ∀ᵐ z ∂ν, ∀ i : Fin (d+1), z.1 (i,z₀) = 0 :=
    Measure.ae_compProd_of_ae_fst K hZ hρ0
  change μ = ν
  apply measure_eq_of_map_finset_eval_mark_eq
  intro s
  let L := insert T ((s.image (fun p : D ↦ p.2.val)).erase 0)
  have hLT : T ∈ L := Finset.mem_insert_self _ _
  have hLpos (u : L) : 0 < u.val := by
    rcases Finset.mem_insert.mp u.property with hu|hu
    · exact hu.symm ▸ hT
    · exact pos_iff_ne_zero.mpr (Finset.mem_erase.mp hu).1
  have hLle (u : L) : u.val ≤ T := by
    rcases Finset.mem_insert.mp u.property with hu|hu
    · exact hu.symm ▸ le_rfl
    · obtain ⟨x,_,hx⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hu).2
      exact hx ▸ x.2.property
  let r := L.card-1
  have hp : 0 < L.card := Finset.card_pos.mpr ⟨T,hLT⟩
  have hr : L.card = r+1 := by dsimp [r]; omega
  let e := L.orderIsoOfFin hr
  let t (i : Fin (r+1)) := (e i).val
  let u (i : Fin (r+1)) : Iic T := ⟨t i,hLle (e i)⟩
  have ht : StrictMono t := e.strictMono
  have htPos (i : Fin (r+1)) : 0 < t i := hLpos (e i)
  have htT : t (Fin.last r) = T := by
    apply le_antisymm (hLle _)
    have h := ht.monotone (Fin.le_last (e.symm (⟨T,hLT⟩ : L)))
    change (e (e.symm (⟨T,hLT⟩ : L))).val ≤ _ at h
    simpa only [e.apply_symm_apply] using h
  have huT : u (Fin.last r) = ⟨T,le_rfl⟩ := Subtype.ext htT
  let Q (f : E) (j : Fin (r+1)) (i : Fin (d+1)) := f (i.rev,u j)
  have mQ : Measurable Q := Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
    ContinuousMap.measurable_eval _
  let C (z : E × Z) := (Q z.1,z.2)
  have mC : Measurable C := mQ.prodMap measurable_id
  let Kt := (tropicalBrownianTerminalFiberKernel (d+1)).comap
    (fun y : Fin (r+1) → Fin (d+1) → ℝ ↦ y (Fin.last r)) (measurable_pi_apply _)
  have hComp : K = Kt.comap Q mQ := by
    ext f a ha
    simp only [K,Kt,Kernel.comap_apply,y,Q,huT]
  have hGridEq : μ.map C = ν.map C := by
    have hC : C ∘ B = tropicalBrownianMarkedReadout t (t (Fin.last r)) := by
      funext f
      refine Prod.ext rfl ?_
      change tropicalNativeHiddenRows 0 (T:ℝ) (d+1) _ =
        tropicalNativeHiddenRows 0 ((t (Fin.last r):ℝ≥0):ℝ) (d+1) _
      rw [htT]
    have hQ : Q ∘ P = (fun f ↦ (tropicalBrownianMarkedReadout t (t (Fin.last r)) f).1) := rfl
    have hρ : ρ.map Q = brownianDysonPositiveGridMeasure (fun j ↦ (t j:ℝ)) := by
      unfold ρ
      rw [ProbabilityMeasure.toMeasure_map,Measure.map_map mQ
        (continuous_tropicalBrownianCompactVisible d T).measurable,hQ,
        map_brownianMarkedReadout_fst_eq_dysonGrid d r t ht htPos]
    unfold μ ν
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_map mC
      (continuous_tropicalBrownianCompactMarked d T).measurable,hC,hComp]
    change _ = Measure.map (Prod.map Q (id : Z → Z)) (ρ.compProd (Kt.comap Q mQ))
    rw [map_compProd_comap_history ρ Kt Q mQ,hρ]
    exact brownianMarkedReadout_eq_dysonGrid_compProd d r t ht htPos
  have hRead (i : s) (hi : i.val.2.val ≠ 0) : i.val.2.val ∈ L :=
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨hi,Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩⟩)
  let H (q : (Fin (r+1) → Fin (d+1) → ℝ) × Z) : (s → ℝ) × Z :=
    (fun i ↦ if hi : i.val.2.val = 0 then 0 else
      q.1 (e.symm ⟨i.val.2.val,hRead i hi⟩) i.val.1.rev,q.2)
  have mH : Measurable H := by
    apply Measurable.prodMk _ measurable_snd
    apply Measurable.of_eval
    intro i
    by_cases hi : i.val.2.val = 0
    · simpa only [H,dite_eq_left hi] using (measurable_const :
        Measurable (fun _ : (Fin (r+1) → Fin (d+1) → ℝ) × Z ↦ (0:ℝ)))
    · have mI : Measurable (fun q : (Fin (r+1) → Fin (d+1) → ℝ) × Z ↦
          q.1 (e.symm ⟨i.val.2.val,hRead i hi⟩) i.val.1.rev) :=
        (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
      simpa only [H,dite_eq_right hi] using mI
  let A (z : E × Z) := (s.restrict (⇑z.1),z.2)
  have he (z : E × Z) (hz : ∀ i : Fin (d+1), z.1 (i,z₀) = 0) : A z = (H ∘ C) z := by
    refine Prod.ext ?_ rfl
    funext i
    change z.1 i.val = if hi : i.val.2.val = 0 then 0 else
      z.1 (i.val.1.rev.rev,u (e.symm ⟨i.val.2.val,hRead i hi⟩))
    by_cases hi : i.val.2.val = 0
    · rw [dite_eq_left hi]
      change z.1 (i.val.1,i.val.2) = 0
      rw [show i.val.2 = z₀ from Subtype.ext hi]
      exact hz i.val.1
    · rw [dite_eq_right hi,Fin.rev_rev]
      have hEq : i.val.2 = u (e.symm ⟨i.val.2.val,hRead i hi⟩) := by
        apply Subtype.ext
        show i.val.2.val = (e (e.symm ⟨i.val.2.val,hRead i hi⟩)).val
        rw [e.apply_symm_apply]
      rw [← hEq]
  change μ.map A = ν.map A
  rw [Measure.map_congr (hμ0.mono he),Measure.map_congr (hν0.mono he),
    ← Measure.map_map mH mC,← Measure.map_map mH mC,hGridEq]

end HalfSpaceKPZ.Polymer

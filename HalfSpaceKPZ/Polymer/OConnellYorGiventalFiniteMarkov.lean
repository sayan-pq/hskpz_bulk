module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalLowerPathRestart
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalFiniteRestart
import HalfSpaceKPZ.Probability.PrefixProductLaws
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Exact deterministic-time Markov restart of each finite-start Toda law -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

private instance : LocallyCompactSpace (Ioi (0:ℝ)) := isOpen_Ioi.locallyCompactSpace

/-- Read the strictly positive part of a path started at a finite row. -/
@[expose] def oyFiniteStartPositivePaths {n : ℕ} (p : Fin (n+1) → C(ℝ,ℝ))
    (i : Fin (n+1)) : C(Ioi (0:ℝ),ℝ) := (p i).comp ⟨Subtype.val,continuous_subtypeVal⟩

theorem measurable_oyFiniteStartPositivePaths (n : ℕ) : Measurable (oyFiniteStartPositivePaths (n := n)) :=
  Measurable.of_eval fun i ↦ (ContinuousMap.continuous_precomp _).measurable.comp (measurable_pi_apply i)

private theorem measurable_todaDensity_fixedStart (n : ℕ) {T : ℝ≥0} (hT : 0 < T) (x : Fin (n+1) → ℝ) :
    Measurable (fun y : Fin (n+1) → ℝ ↦ brownianTodaTransitionDensity T oyTodaHamiltonian x y) := by
  let D (p : BrownianBridgeEndpointPair (n+1)) := brownianTodaTransitionDensity T oyTodaHamiltonian p.1 p.2
  have mD : Measurable D := measurable_brownianTodaTransitionDensity (n := n) hT oyTodaHamiltonian
  have mZ : Measurable (fun y : Fin (n+1) → ℝ ↦ (x,y)) := measurable_prodMk_left
  change Measurable (D ∘ fun y ↦ (x,y))
  exact mD.comp mZ

set_option maxHeartbeats 500000 in
/-- A finite-start Toda law has the same positive-time Whittaker grid
structure as the narrow-wedge process. -/
theorem OYFiniteStartTodaLaw.positiveGridLaw {n : ℕ}
    {P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))}
    (hP : OYFiniteStartTodaLaw n P) (x : Fin (n+1) → ℝ) :
    OYWhittakerTodaGridLaw n ((P x).map oyFiniteStartPositivePaths) := by
  let α (a : ℝ) (y : Fin (n+1) → ℝ) := if 0 < a then
    brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState a.toNNReal x y else 0
  have hNonneg (a : ℝ) (y : Fin (n+1) → ℝ) : 0 ≤ α a y := by
    by_cases ha : 0 < a
    · simp only [α,ite_eq_left ha,brownianTodaHTransition]
      exact mul_nonneg (div_nonneg (oyTodaWhittakerGroundState_pos _).le (oyTodaWhittakerGroundState_pos _).le)
        (brownianTodaTransitionDensity_pos (Real.toNNReal_pos.mpr ha) _ (fun q ↦ (exp_pos q).le) _ _).le
    · simp [α,ha]
  have mα (a : ℝ) : Measurable (α a) := by
    by_cases ha : 0 < a
    · have hPos : 0 < a.toNNReal := Real.toNNReal_pos.mpr ha
      simp only [α,ite_eq_left ha,brownianTodaHTransition]
      exact (measurable_oyTodaWhittakerGroundState.div measurable_const).mul
        (measurable_todaDensity_fixedStart n hPos x)
    · simp [α,ha]
  refine ⟨α,mα,hNonneg,?_⟩
  intro k t ht
  let τ (j : Fin (k+1)) := (t j).val.toNNReal
  have hτ₀ : 0 < τ 0 := Real.toNNReal_pos.mpr (t 0).property
  have hτ : StrictMono τ := fun i _ hij ↦
    (Real.toNNReal_lt_toNNReal_iff_of_nonneg (t i).property.le).mpr (ht hij)
  have hTime (i : Fin (k+1)) : (τ i:ℝ) = (t i).val := Real.coe_toNNReal _ (t i).property.le
  have hRead : oyRankedGridEval t ∘ oyFiniteStartPositivePaths = oyFiniteStartGridEval (n := n) τ := by
    funext p j i
    exact congrArg (fun a : ℝ ↦ p i a) (hTime j).symm
  rw [Measure.map_map (measurable_oyRankedGridEval t) (measurable_oyFiniteStartPositivePaths n),hRead]
  have h := (hP x).2 k τ hτ₀ hτ
  change (P x).map (oyFiniteStartGridEval τ) = _ at h
  rw [h]
  congr 1
  funext p
  have hEntrance : α (t 0).val = brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState (τ 0) x := by
    funext y
    exact ite_eq_left (show (0:ℝ) < (t 0).val from (t 0).property)
  simp only [hTime,hEntrance]

/-- The law after a positive deterministic cut is given by the same
finite-start kernel, started at the row at the cut. -/
theorem OYFiniteStartTodaLaw.positivePathRestart {n : ℕ}
    {P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))} [IsMarkovKernel P]
    (hP : OYFiniteStartTodaLaw n P) (x : Fin (n+1) → ℝ) :
    OYLowerPathRestart n ((P x).map oyFiniteStartPositivePaths) (P.map oyGiventalClampFuture) := by
  let _ : IsFiniteMeasure ((P x).map (oyFiniteStartPositivePaths (n := n))) := (P x).isFiniteMeasure_map _
  intro a ha
  exact (hP.positiveGridLaw x).to_lowerPathRestart P hP (a := a) ha

/-- The stopped finite-start trajectory includes its value at zero. -/
@[expose] def oyGiventalFinitePast {n : ℕ} (a : ℝ≥0) (p : Fin (n+1) → C(ℝ,ℝ))
    (i : Fin (n+1)) : C(ℝ≥0,ℝ) :=
  (p i).comp ⟨fun s ↦ (min a s:ℝ≥0),NNReal.continuous_coe.comp (continuous_const.min continuous_id)⟩

theorem measurable_oyGiventalFinitePast (n : ℕ) (a : ℝ≥0) :
    Measurable (oyGiventalFinitePast (n := n) a) :=
  Measurable.of_eval fun i ↦ (ContinuousMap.continuous_precomp _).measurable.comp (measurable_pi_apply i)

private def positiveReadout {n : ℕ} (p : Fin (n+1) → C(ℝ≥0,ℝ))
    (i : Fin (n+1)) : C(Ioi (0:ℝ),ℝ) :=
  (p i).comp ⟨fun s ↦ s.val.toNNReal,continuous_real_toNNReal.comp continuous_subtypeVal⟩

private theorem measurableEmbedding_positiveReadout (n : ℕ) : MeasurableEmbedding (positiveReadout (n := n)) := by
  have m : Measurable (positiveReadout (n := n)) :=
    Measurable.of_eval fun i ↦ (ContinuousMap.continuous_precomp _).measurable.comp (measurable_pi_apply i)
  apply m.measurableEmbedding
  intro p q h
  funext i
  apply ContinuousMap.ext
  have he : Set.EqOn (p i) (q i) (Ioi (0:ℝ≥0)) := by
    intro s hs
    have hz : (0:ℝ) < (s:ℝ) := hs
    have hd := congrArg (fun f : Fin (n+1) → C(Ioi (0:ℝ),ℝ) ↦ f i ⟨s,hz⟩) h
    change p i ((s:ℝ).toNNReal) = q i ((s:ℝ).toNNReal) at hd
    rwa [Real.toNNReal_coe] at hd
  intro s
  have hs : s ∈ closure (Ioi (0:ℝ≥0)) := by
    rw [closure_Ioi]
    exact show (0:ℝ≥0) ≤ s from bot_le
  exact he.closure (p i).continuous (q i).continuous hs

/-- The complete stopped lower trajectory, including its starting row,
can be retained in the finite-start Markov split. -/
theorem OYFiniteStartTodaLaw.pathRestart {n : ℕ}
    {P : Kernel (Fin (n+1) → ℝ) (Fin (n+1) → C(ℝ,ℝ))} [IsMarkovKernel P]
    (hP : OYFiniteStartTodaLaw n P) (x : Fin (n+1) → ℝ) {a : ℝ≥0} (ha : 0 < a) :
    (P x).map (fun p ↦ (oyGiventalFinitePast a p,fun i ↦ oyGiventalShiftDriver a (p i))) =
      ((P x).map (oyGiventalFinitePast a)).compProd
        ((P.map oyGiventalClampFuture).comap (fun p i ↦ p i a)
          (Measurable.of_eval fun i ↦ (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i))) := by
  let D := Fin (n+1) → C(ℝ≥0,ℝ)
  let D' := Fin (n+1) → C(Ioi (0:ℝ),ℝ)
  let Z := Fin (n+1) → C(ℝ,ℝ)
  let L := oyGiventalFinitePast (n := n) a
  let R (p : Z) (i : Fin (n+1)) := oyGiventalShiftDriver a (p i)
  let F := oyFiniteStartPositivePaths (n := n)
  let G := positiveReadout (n := n)
  let e (p : D) (i : Fin (n+1)) := p i a
  let e' (p : D') (i : Fin (n+1)) := p i ⟨a,ha⟩
  let L' := oyGiventalLowerPast (n := n) (show (0:ℝ)<(a:ℝ) from ha)
  let R' := oyGiventalLowerFuture (n := n) (show (0:ℝ)<(a:ℝ) from ha)
  have me : Measurable e := Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval a).comp (measurable_pi_apply i)
  have me' : Measurable e' := Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval (⟨(a:ℝ),show (0:ℝ)<(a:ℝ) from ha⟩ : Ioi (0:ℝ))).comp (measurable_pi_apply i)
  let P' := P.map (oyGiventalClampFuture (n := n))
  let K := P'.comap e me
  let K' := P'.comap e' me'
  let _ : IsMarkovKernel P' := Kernel.IsMarkovKernel.map P (measurable_oyGiventalClampFuture n)
  let _ : IsMarkovKernel K := inferInstanceAs (IsMarkovKernel (P'.comap e me))
  let _ : IsMarkovKernel K' := inferInstanceAs (IsMarkovKernel (P'.comap e' me'))
  let Emb : D × Z → D' × Z := Prod.map G id
  have hEmb : MeasurableEmbedding Emb := (measurableEmbedding_positiveReadout n).prodMap
    (MeasurableEmbedding.id : MeasurableEmbedding (id : Z → Z))
  have mL := measurable_oyGiventalFinitePast n a
  have mF := measurable_oyFiniteStartPositivePaths n
  have mG := (measurableEmbedding_positiveReadout n).measurable
  have mR : Measurable R := Measurable.of_eval fun i ↦
    (ContinuousMap.continuous_precomp _).measurable.comp (measurable_pi_apply i)
  have mR' := measurable_oyGiventalLowerFuture n (show (0:ℝ)<(a:ℝ) from ha)
  have mL' := measurable_oyGiventalLowerPast n (show (0:ℝ)<(a:ℝ) from ha)
  have hL : G ∘ L = L' ∘ F := by
    funext p i
    apply ContinuousMap.ext
    intro s
    change p i (((min a s.val.toNNReal):ℝ≥0):ℝ) = p i (min (a:ℝ) s.val)
    rw [NNReal.coe_min,Real.coe_toNNReal _ s.property.le]
  have hR : R = R' ∘ F := rfl
  have hK (p : D) : K p = K' (G p) := by
    rw [show K p = P' (e p) from Kernel.comap_apply _ _ _,
      show K' (G p) = P' (e' (G p)) from Kernel.comap_apply _ _ _]
    have hE : e p = e' (G p) := by
      funext i
      exact congrArg (fun s : ℝ≥0 ↦ p i s) (show (a:ℝ).toNNReal = a from Real.toNNReal_coe).symm
    rw [hE]
  apply hEmb.map_injective
  change ((P x).map (fun p ↦ (L p,R p))).map Emb = (((P x).map L).compProd K).map Emb
  have hMap := map_compProd_keep_interior_of_factor ((P x).map L) mG K K' hK
  change (((P x).map L).compProd K).map Emb = (((P x).map L).map G).compProd K' at hMap
  rw [Measure.map_map hEmb.measurable (mL.prodMk mR),hMap,Measure.map_map mG mL,hL,
    ← Measure.map_map mL' mF]
  have hRead : Emb ∘ (fun p ↦ (L p,R p)) = (fun p ↦ (L' p,R' p)) ∘ F := by
    funext p
    exact Prod.ext (congrFun hL p) (congrFun hR p)
  rw [hRead,← Measure.map_map (mL'.prodMk mR') mF]
  exact hP.positivePathRestart x (a := (a:ℝ)) ha

end HalfSpaceKPZ.Polymer

module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankThreeRestartMeasures
public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoCausalRestart
import HalfSpaceKPZ.Probability.KernelHistoryProjection
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # The coupled restarted rank-three endpoint laws -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal ProbabilityTheory

namespace HalfSpaceKPZ.Polymer


/-- Actual joint law of the upper and middle rows. -/
@[expose] def oyRankThreeActualRowsLaw (u : ℝ) : Measure (OYGiventalRows 1) :=
  oyBrownianLaw.map (oyRankThreeActualInitialRows u)

instance (u : ℝ) : IsProbabilityMeasure (oyRankThreeActualRowsLaw u) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_oyRankThreeActualInitialRows u).aemeasurable).mpr inferInstance

def oyRankThreeRestartKernel : Kernel (OYGiventalRows 1) OYRankThreeRestartSample :=
  oyRankThreeInitialKernel.prod (Kernel.const _ oyRankThreeRestartDriverLaw)

private instance : IsMarkovKernel oyRankThreeRestartKernel := by
  unfold oyRankThreeRestartKernel
  infer_instance

private theorem oyRankThreeRestartKernel_apply (p : OYGiventalRows 1) : oyRankThreeRestartKernel p =
    (oyRankThreeInitialKernel p).prod oyRankThreeRestartDriverLaw := by
  rw [oyRankThreeRestartKernel,Kernel.prod_apply,Kernel.const_apply]

/-- Coupling of the actual and independently branched restarted rows. -/
def oyRankThreeRestartCoupling (s : ℝ) (T : ℝ≥0) : Measure (OYGiventalRows 1 × OYGiventalRows 1) :=
  ((oyRankThreeActualRowsLaw s).compProd oyRankThreeRestartKernel).map
    (fun p ↦ oyRankThreeRestartRows T p.1 p.2)

instance (s : ℝ) (T : ℝ≥0) : IsProbabilityMeasure (oyRankThreeRestartCoupling s T) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_oyRankThreeRestartRows T).aemeasurable).mpr inferInstance

private theorem map_oyRankThreeRestartCoupling (s : ℝ) (T : ℝ≥0)
    {e : OYGiventalRows 1 × OYGiventalRows 1 → OYGiventalRows 1} (me : Measurable e) (L : Kernel (OYGiventalRows 1) (OYGiventalRows 1))
    (hL : ∀ p : OYGiventalRows 1, (oyRankThreeRestartKernel p).map (fun z ↦ e (oyRankThreeRestartRows T p z)) = L p) :
    (oyRankThreeRestartCoupling s T).map e = L ∘ₘ oyRankThreeActualRowsLaw s := by
  let f := fun p : OYGiventalRows 1 × OYRankThreeRestartSample ↦ oyRankThreeRestartRows T p.1 p.2
  have mf : Measurable f := measurable_oyRankThreeRestartRows T
  unfold oyRankThreeRestartCoupling
  rw [Measure.map_map me mf]
  ext S mS
  rw [Measure.map_apply (me.comp mf) mS,Measure.compProd_apply ((me.comp mf) mS),
    Measure.bind_apply mS L.aemeasurable]
  apply lintegral_congr fun p ↦ ?_
  have mG : Measurable (fun z ↦ e (oyRankThreeRestartRows T p z)) :=
    (me.comp mf).comp measurable_prodMk_left
  rw [← hL p,Measure.map_apply mG mS]
  rfl

private theorem oyRankThreeActualRowsLaw_restart {s u : ℝ} (hs : 0 < s) (hsu : s < u) :
    oyGiventalEndpointStep 1 oyRankTwoFinitePathKernel (u-s).toNNReal ∘ₘ oyRankThreeActualRowsLaw s =
      oyRankThreeActualRowsLaw u := by
  let _ := isMarkovKernel_oyRankTwoFinitePathKernel
  let K := oyGiventalEndpointStep 1 oyRankTwoFinitePathKernel (u-s).toNNReal
  let _ : IsMarkovKernel K := isMarkovKernel_oyGiventalEndpointStep ..
  let t : Fin 1 → Ioi (0:ℝ) := fun _ ↦ ⟨s,hs⟩
  let τ : Ioi (0:ℝ) := ⟨u,hs.trans hsu⟩
  have mt : StrictMono t := fun i j hij ↦ (hij.ne (Subsingleton.elim i j)).elim
  have htu : t (Fin.last 0) < τ := hsu
  have hR := actualOYGiventalGridRestartAtRank_of_lowerPathRestart actualOYLowerPathRestart_rankTwo
    0 t mt τ htu
  let H (ω : OYBrownianSample) := (oyGiventalObservedTable 1 t ω,oyGiventalObservedLower 1 s ω)
  let e (p : (Fin 1 → Fin 3 → ℝ) × (Fin 2 → ℝ)) : OYGiventalRows 1 := (p.1 (Fin.last 0),p.2)
  have mH : Measurable H := (measurable_oyGiventalObservedTable 1 t).prodMk
    (measurable_oyGiventalObservedLower 1 hs)
  have me : Measurable e := ((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd
  have hE : e ∘ H = oyRankThreeActualInitialRows s := by
    funext ω
    rw [oyRankThreeActualInitialRows_of_pos hs]
    rfl
  have hS : (fun ω ↦ (oyGiventalObservedUpper 1 u ω,oyGiventalObservedLower 1 u ω)) =
      oyRankThreeActualInitialRows u := by
    funext ω
    exact (oyRankThreeActualInitialRows_of_pos (hs.trans hsu) ω).symm
  have hR' : oyBrownianLaw.map (fun ω ↦ (H ω,oyRankThreeActualInitialRows u ω)) =
      (oyBrownianLaw.map H).compProd (K.comap e me) := by
    rw [← hS]
    exact hR
  have hA := congrArg Measure.snd hR'
  rw [Measure.snd_compProd,Measure.snd,Measure.map_map measurable_snd
    (mH.prodMk (measurable_oyRankThreeActualInitialRows u))] at hA
  have hB : (K.comap e me) ∘ₘ oyBrownianLaw.map H = K ∘ₘ oyRankThreeActualRowsLaw s := by
    rw [oyRankThreeActualRowsLaw,← hE,← Measure.map_map me mH]
    change Measure.bind (oyBrownianLaw.map H) (fun p ↦ K (e p)) = _
    exact (Measure.bind_map me.aemeasurable K.aemeasurable).symm
  rw [hB] at hA
  exact hA.symm

/-- The first marginal is the actual endpoint law, by the already
proved causal restart of the two-line lower dynamics. -/
theorem oyRankThreeRestartCoupling_fst {s u : ℝ} (hs : 0 < s) (hsu : s < u) :
    (oyRankThreeRestartCoupling s (u-s).toNNReal).fst = oyRankThreeActualRowsLaw u := by
  rw [Measure.fst,map_oyRankThreeRestartCoupling s _ measurable_fst
    (oyGiventalEndpointStep 1 oyRankTwoFinitePathKernel (u-s).toNNReal)
    (fun p ↦ by rw [oyRankThreeRestartKernel_apply]; exact oyRankThreeRestartRows_fst _ p),
    oyRankThreeActualRowsLaw_restart hs hsu]

/-- The second marginal has the exact branching identity whenever the
selected finite-start mixed transition satisfies adjacent-rank intertwining. -/
theorem oyRankThreeRestartCoupling_snd_branch
    (hM : OYGiventalMixedStepLaw 1 oyRankTwoFinitePathKernel) (s : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    let μ := (oyRankThreeRestartCoupling s T).snd
    μ = μ.fst.compProd (oyGiventalRankHiddenKernel 1) := by
  let _ := isMarkovKernel_oyRankTwoFinitePathKernel
  let B := oyGiventalRankHiddenKernel 1
  let K := oyGiventalUpperTransition 1 T
  let _ : IsMarkovKernel B := isMarkovKernel_oyGiventalRankHiddenKernel 1
  let _ : IsMarkovKernel K := isMarkovKernel_oyGiventalUpperTransition_of_mixedStep hM hT
  have hK : (oyRankThreeRestartCoupling s T).snd =
      (Kernel.id.prod B) ∘ₘ (K ∘ₘ (oyRankThreeActualRowsLaw s).fst) := by
    rw [Measure.snd,map_oyRankThreeRestartCoupling s _ measurable_snd
      ((oyGiventalMixedStep 1 oyRankTwoFinitePathKernel T).comap Prod.fst measurable_fst)
      (fun p ↦ by rw [oyRankThreeRestartKernel_apply,Kernel.comap_apply]; exact oyRankThreeRestartRows_snd _ p),
      Measure.comp_assoc]
    let q : OYGiventalRows 1 → Fin 3 → ℝ := Prod.fst
    have mq : Measurable q := measurable_fst
    have hC : ((oyGiventalMixedStep 1 oyRankTwoFinitePathKernel T).comap q mq) =
        (((Kernel.id.prod B) ∘ₖ K).comap q mq) := by
      ext p A mA
      rw [Kernel.comap_apply,Kernel.comap_apply,Kernel.comp_apply]
      change oyGiventalMixedStep 1 oyRankTwoFinitePathKernel T p.1 A = ((Kernel.id.prod B) ∘ₘ K p.1) A
      rw [hM T hT,Measure.compProd_eq_comp_prod]
    change ((oyGiventalMixedStep 1 oyRankTwoFinitePathKernel T).comap q mq) ∘ₘ _ = _
    rw [hC,Measure.fst]
    exact (Measure.bind_map measurable_fst.aemeasurable ((Kernel.id.prod B) ∘ₖ K).aemeasurable).symm
  intro μ
  change (oyRankThreeRestartCoupling s T).snd = (oyRankThreeRestartCoupling s T).snd.fst.compProd B
  rw [hK,← Measure.compProd_eq_comp_prod,Measure.fst_compProd]

private def discrepancy (p : OYGiventalRows 1 × OYRankThreeInitialSamples) : ℝ :=
  ‖p.1.2-p.2.2.1‖+|p.2.1 0-p.2.2.2 0|

private theorem measurable_discrepancy : Measurable discrepancy :=
  (measurable_fst.snd.sub measurable_snd.snd.fst).norm.add
    ((continuous_abs : Continuous (fun x : ℝ ↦ |x|)).measurable.comp
      (((measurable_pi_apply 0).comp measurable_snd.fst).sub
        ((measurable_pi_apply 0).comp measurable_snd.snd.snd)))

/-- The two endpoints of a restart couple at any fixed positive
observation time, as the common starting time decreases to zero. -/
theorem tendsto_oyRankThreeRestartCoupling_close (u : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun s ↦ oyRankThreeRestartCoupling s (u-s).toNNReal
      {p | ε ≤ dist p.1 p.2}) (𝓝[>] 0) (𝓝 0) := by
  let d := ε/256
  have hd : 0 < d := by dsimp [d]; positivity
  let A : Set (OYGiventalRows 1 × OYRankThreeInitialSamples) := {p | d ≤ discrepancy p}
  let S : Set (OYGiventalRows 1 × OYGiventalRows 1) := {p | ε ≤ dist p.1 p.2}
  have mA : MeasurableSet A := measurableSet_le measurable_const measurable_discrepancy
  have mS : MeasurableSet S := measurableSet_le measurable_const continuous_dist.measurable
  have hBound (s : ℝ) : oyRankThreeRestartCoupling s (u-s).toNNReal S ≤
      oyRankThreeActualInitialCoupling s {p | d ≤ oyRankThreeInitialDiscrepancy s p} := by
    let T := (u-s).toNNReal
    let F := fun p : OYGiventalRows 1 × OYRankThreeRestartSample ↦ oyRankThreeRestartRows T p.1 p.2
    let G := fun p : OYGiventalRows 1 × OYRankThreeRestartSample ↦ (p.1,p.2.1)
    have mF : Measurable F := measurable_oyRankThreeRestartRows T
    have mG : Measurable G := measurable_fst.prodMk measurable_snd.fst
    have hSub : F ⁻¹' S ⊆ G ⁻¹' A := by
      intro p hp
      have h := oyRankThreeRestartFromTriangle_stability T p.1.1 p.1.2 p.2.1.2.1 p.2.1.1
        p.2.1.2.2 p.2.2.1.1 p.2.2.1.2 p.2.2.2
      change ε ≤ dist (F p).1 (F p).2 at hp
      change dist (F p).1 (F p).2 ≤ 256*discrepancy (G p) at h
      change d ≤ discrepancy (G p)
      dsimp only [d]
      linarith
    have hMap : ((oyRankThreeActualRowsLaw s).compProd oyRankThreeRestartKernel).map G =
        (oyRankThreeActualRowsLaw s).compProd oyRankThreeInitialKernel := by
      ext U mU
      rw [Measure.map_apply mG mU,Measure.compProd_apply (mG mU),Measure.compProd_apply mU]
      apply lintegral_congr fun p ↦ ?_
      rw [oyRankThreeRestartKernel_apply]
      have hG : Prod.mk p ⁻¹' G ⁻¹' U = (Prod.mk p ⁻¹' U) ×ˢ univ := by
        ext z
        exact ⟨fun h ↦ ⟨h,mem_univ _⟩,fun h ↦ h.1⟩
      rw [hG,Measure.prod_prod,measure_univ,mul_one]
    have hLift := map_compProd_comap_history oyBrownianLaw oyRankThreeInitialKernel
      (oyRankThreeActualInitialRows s) (measurable_oyRankThreeActualInitialRows s)
    change oyRankThreeRestartCoupling s T S ≤ _
    unfold oyRankThreeRestartCoupling
    rw [Measure.map_apply mF mS]
    refine (measure_mono hSub).trans_eq ?_
    rw [← Measure.map_apply mG mA,hMap,oyRankThreeActualRowsLaw,← hLift,
      Measure.map_apply ((measurable_oyRankThreeActualInitialRows s).prodMap measurable_id) mA]
    rfl
  have hSmall := tendsto_oyRankThreeActualInitialCoupling_discrepancy d hd
  have hENN : Tendsto (fun s ↦ oyRankThreeActualInitialCoupling s
      {p | d ≤ oyRankThreeInitialDiscrepancy s p}) (𝓝[>] 0) (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hSmall
    have hMeasure (s : ℝ) : IsProbabilityMeasure (oyRankThreeActualInitialCoupling s) := by
      unfold oyRankThreeActualInitialCoupling
      infer_instance
    have hEq (s : ℝ) : ENNReal.ofReal ((oyRankThreeActualInitialCoupling s).real
        {p | d ≤ oyRankThreeInitialDiscrepancy s p}) = oyRankThreeActualInitialCoupling s
          {p | d ≤ oyRankThreeInitialDiscrepancy s p} := by
      let _ := hMeasure s
      exact ENNReal.ofReal_toReal (measure_ne_top _ _)
    have he : ENNReal.ofReal ∘ (fun s ↦ (oyRankThreeActualInitialCoupling s).real
        {p | d ≤ oyRankThreeInitialDiscrepancy s p}) =
        (fun s ↦ oyRankThreeActualInitialCoupling s {p | d ≤ oyRankThreeInitialDiscrepancy s p}) := funext hEq
    rw [he,ENNReal.ofReal_zero] at h
    exact h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hENN
    (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall hBound)

end HalfSpaceKPZ.Polymer

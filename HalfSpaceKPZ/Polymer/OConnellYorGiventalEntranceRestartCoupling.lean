module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalActualEntranceSample
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalTriangleRecursiveKernel
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalTriangleRestartKernel
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalCausalRestart
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Common-noise coupling of actual and branched restarted rows -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

abbrev OYEntranceDrivers (n : ℕ) := Fin (n+2) → C(ℝ≥0,ℝ)
abbrev OYEntranceRestartSample (n : ℕ) := OYEntrancePair n × OYEntranceDrivers n

private def noiseLaw (n : ℕ) : Measure (OYEntranceDrivers n) := Measure.pi fun _ ↦ brownianPathLaw

private instance (n : ℕ) : IsProbabilityMeasure (noiseLaw n) := by unfold noiseLaw; infer_instance

private def restartKernel (n : ℕ) : Kernel (OYGiventalRows n) (OYEntranceRestartSample n) :=
  (oyEntranceTrianglePairKernel n).prod (Kernel.const _ (noiseLaw n))

private instance (n : ℕ) : IsMarkovKernel (restartKernel n) := by unfold restartKernel; infer_instance

private theorem restartKernel_apply (n : ℕ) (p : OYGiventalRows n) : restartKernel n p =
    ((oyGiventalTriangleKernel n p.2).prod (oyGiventalTriangleKernel (n+1) p.1)).prod (noiseLaw n) := by
  rw [restartKernel,Kernel.prod_apply,Kernel.const_apply,oyEntranceTrianglePairKernel_apply]

private def restartRows (n : ℕ) (T : ℝ≥0) (p : OYGiventalRows n × OYEntranceRestartSample n) :
    OYGiventalRows n × OYGiventalRows n :=
  (oyGiventalRestartTriangleRows T n p.1.1 ((oyEntranceTriangleSplit n).symm (p.1.2,p.2.1.1)) p.2.2,
    oyGiventalRestartTriangleRows T n p.1.1 p.2.1.2 p.2.2)

private theorem measurable_restartRows (n : ℕ) (T : ℝ≥0) : Measurable (restartRows n T) := by
  have m := measurable_oyGiventalRestartTriangleRows T n
  exact (m.comp (measurable_fst.fst.prodMk (((oyEntranceTriangleSplit n).symm.measurable.comp
    (measurable_fst.snd.prodMk measurable_snd.fst.fst)).prodMk measurable_snd.snd))).prodMk
      (m.comp (measurable_fst.fst.prodMk (measurable_snd.fst.snd.prodMk measurable_snd.snd)))

/-- The two coupled terminal rows use the same independent Brownian
noise above and below the chosen restart time. -/
def oyEntranceRestartCoupling (n : ℕ) (s : ℝ) (T : ℝ≥0) : Measure (OYGiventalRows n × OYGiventalRows n) :=
  ((oyActualEntranceRowsLaw n s).compProd (restartKernel n)).map (restartRows n T)

instance isProbabilityMeasure_oyEntranceRestartCoupling (n : ℕ) (s : ℝ) (T : ℝ≥0) :
    IsProbabilityMeasure (oyEntranceRestartCoupling n s T) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_restartRows n T).aemeasurable).mpr inferInstance

private theorem map_restartRows_fst (n : ℕ) (T : ℝ≥0) (p : OYGiventalRows n) :
    (restartKernel n p).map (fun a ↦ (restartRows n T (p,a)).1) =
      oyGiventalEndpointStep n (oyGiventalTriangleRestartKernel n) T p := by
  let g : OYEntranceRestartSample n → OYEntranceTriangle n × OYEntranceDrivers n := Prod.map Prod.fst id
  let F (a : OYEntranceTriangle n × OYEntranceDrivers n) :=
    oyGiventalRestartTriangleRows T n p.1 ((oyEntranceTriangleSplit n).symm (p.2,a.1)) a.2
  have mg : Measurable g := measurable_fst.prodMap measurable_id
  have mF : Measurable F := (measurable_oyGiventalRestartTriangleRows T n).comp (measurable_const.prodMk
    (((oyEntranceTriangleSplit n).symm.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))
  change (restartKernel n p).map (F ∘ g) = _
  rw [← Measure.map_map mF mg,restartKernel_apply]
  let K₁ := oyGiventalTriangleKernel n p.2
  let K₂ := oyGiventalTriangleKernel (n+1) p.1
  have hMap : ((K₁.prod K₂).prod (noiseLaw n)).map g = (K₁.prod (noiseLaw n)) := by
    have h := Measure.map_prod_map (K₁.prod K₂) (noiseLaw n) measurable_fst measurable_id
    rw [Measure.map_id] at h
    change ((K₁.prod K₂).fst).prod (noiseLaw n) = _ at h
    rw [Measure.fst_prod] at h
    exact h.symm
  rw [hMap]
  exact map_oyGiventalTriangleKernel_restartRows_fixedLower T n p.1 p.2

private theorem map_restartRows_snd (n : ℕ) (T : ℝ≥0) (p : OYGiventalRows n) :
    (restartKernel n p).map (fun a ↦ (restartRows n T (p,a)).2) =
      oyGiventalMixedStep n (oyGiventalTriangleRestartKernel n) T p.1 := by
  let g : OYEntranceRestartSample n → OYEntranceTriangle (n+1) × OYEntranceDrivers n := Prod.map Prod.snd id
  let F (a : OYEntranceTriangle (n+1) × OYEntranceDrivers n) := oyGiventalRestartTriangleRows T n p.1 a.1 a.2
  have mg : Measurable g := measurable_snd.prodMap measurable_id
  have mF : Measurable F := (measurable_oyGiventalRestartTriangleRows T n).comp measurable_prodMk_left
  change (restartKernel n p).map (F ∘ g) = _
  rw [← Measure.map_map mF mg,restartKernel_apply]
  let K₁ := oyGiventalTriangleKernel n p.2
  let K₂ := oyGiventalTriangleKernel (n+1) p.1
  have hMap : ((K₁.prod K₂).prod (noiseLaw n)).map g = (K₂.prod (noiseLaw n)) := by
    have h := Measure.map_prod_map (K₁.prod K₂) (noiseLaw n) measurable_snd measurable_id
    rw [Measure.map_id] at h
    change ((K₁.prod K₂).snd).prod (noiseLaw n) = _ at h
    rw [Measure.snd_prod] at h
    exact h.symm
  rw [hMap]
  exact map_oyGiventalTriangleKernel_restartRows T n p.1

private theorem map_oyEntranceRestartCoupling (n : ℕ) (s : ℝ) (T : ℝ≥0)
    {e : OYGiventalRows n × OYGiventalRows n → OYGiventalRows n} (me : Measurable e)
    (L : Kernel (OYGiventalRows n) (OYGiventalRows n))
    (hL : ∀ p : OYGiventalRows n, (restartKernel n p).map (fun z ↦ e (restartRows n T (p,z))) = L p) :
    (oyEntranceRestartCoupling n s T).map e = L ∘ₘ oyActualEntranceRowsLaw n s := by
  have mf := measurable_restartRows n T
  unfold oyEntranceRestartCoupling
  rw [Measure.map_map me mf]
  ext S mS
  rw [Measure.map_apply (me.comp mf) mS,Measure.compProd_apply ((me.comp mf) mS),
    Measure.bind_apply mS L.aemeasurable]
  apply lintegral_congr fun p ↦ ?_
  have mG : Measurable (fun z ↦ e (restartRows n T (p,z))) := (me.comp mf).comp measurable_prodMk_left
  rw [← hL p,Measure.map_apply mG mS]
  rfl

private theorem oyActualEntranceRowsLaw_restart {n : ℕ}
    (hR : ActualOYGiventalGridRestartAtRank n (oyGiventalTriangleRestartKernel n))
    {s u : ℝ} (hs : 0 < s) (hsu : s < u) :
    oyGiventalEndpointStep n (oyGiventalTriangleRestartKernel n) (u-s).toNNReal ∘ₘ oyActualEntranceRowsLaw n s =
      oyActualEntranceRowsLaw n u := by
  let K := oyGiventalEndpointStep n (oyGiventalTriangleRestartKernel n) (u-s).toNNReal
  let _ : IsMarkovKernel K := isMarkovKernel_oyGiventalEndpointStep ..
  let t : Fin 1 → Ioi (0:ℝ) := fun _ ↦ ⟨s,hs⟩
  let τ : Ioi (0:ℝ) := ⟨u,hs.trans hsu⟩
  have mt : StrictMono t := fun i j hij ↦ (hij.ne (Subsingleton.elim i j)).elim
  have htu : t (Fin.last 0) < τ := hsu
  let H (ω : OYBrownianSample) := (oyGiventalObservedTable n t ω,oyGiventalObservedLower n s ω)
  let e (p : (Fin 1 → Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)) : OYGiventalRows n := (p.1 (Fin.last 0),p.2)
  have mH : Measurable H := (measurable_oyGiventalObservedTable n t).prodMk
    (measurable_oyGiventalObservedLower n hs)
  have me : Measurable e := ((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd
  have hE : e ∘ H = oyActualEntranceRows n s := by
    funext ω
    rw [oyActualEntranceRows_of_pos n hs]
    rfl
  have hS : (fun ω ↦ (oyGiventalObservedUpper n u ω,oyGiventalObservedLower n u ω)) = oyActualEntranceRows n u :=
    funext fun ω ↦ (oyActualEntranceRows_of_pos n (hs.trans hsu) ω).symm
  have hR' : oyBrownianLaw.map (fun ω ↦ (H ω,oyActualEntranceRows n u ω)) =
      (oyBrownianLaw.map H).compProd (K.comap e me) := by
    rw [← hS]
    exact hR 0 t mt τ htu
  have hA := congrArg Measure.snd hR'
  rw [Measure.snd_compProd,Measure.snd,Measure.map_map measurable_snd
    (mH.prodMk (measurable_oyActualEntranceRows n u))] at hA
  have hB : (K.comap e me) ∘ₘ oyBrownianLaw.map H = K ∘ₘ oyActualEntranceRowsLaw n s := by
    rw [oyActualEntranceRowsLaw,← hE,← Measure.map_map me mH]
    change Measure.bind (oyBrownianLaw.map H) (fun p ↦ K (e p)) = _
    exact (Measure.bind_map me.aemeasurable K.aemeasurable).symm
  rw [hB] at hA
  exact hA.symm

/-- The first terminal marginal is the actual next adjacent row, as
soon as the lower path already has its exact causal restart law. -/
theorem oyEntranceRestartCoupling_fst {n : ℕ}
    (hR : ActualOYGiventalGridRestartAtRank n (oyGiventalTriangleRestartKernel n))
    {s u : ℝ} (hs : 0 < s) (hsu : s < u) :
    (oyEntranceRestartCoupling n s (u-s).toNNReal).fst = oyActualEntranceRowsLaw n u := by
  rw [Measure.fst,map_oyEntranceRestartCoupling n s _ measurable_fst
    (oyGiventalEndpointStep n (oyGiventalTriangleRestartKernel n) (u-s).toNNReal)
    (map_restartRows_fst n _),oyActualEntranceRowsLaw_restart hR hs hsu]

/-- The second terminal marginal has the exact branching law by the
finite-time adjacent-rank intertwining. -/
theorem oyEntranceRestartCoupling_snd_branch (n : ℕ) (s : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    let μ := (oyEntranceRestartCoupling n s T).snd
    μ = μ.fst.compProd (oyGiventalRankHiddenKernel n) := by
  let B := oyGiventalRankHiddenKernel n
  let K := oyGiventalUpperTransition n T
  let hM := oyGiventalTriangleRestartKernel_mixedStepLaw n
  let _ : IsMarkovKernel B := isMarkovKernel_oyGiventalRankHiddenKernel n
  let _ : IsMarkovKernel K := isMarkovKernel_oyGiventalUpperTransition_of_mixedStep hM hT
  have hK : (oyEntranceRestartCoupling n s T).snd =
      (Kernel.id.prod B) ∘ₘ (K ∘ₘ (oyActualEntranceRowsLaw n s).fst) := by
    rw [Measure.snd,map_oyEntranceRestartCoupling n s _ measurable_snd
      ((oyGiventalMixedStep n (oyGiventalTriangleRestartKernel n) T).comap Prod.fst measurable_fst)
      (fun p ↦ by rw [Kernel.comap_apply]; exact map_restartRows_snd n _ p),Measure.comp_assoc]
    let q : OYGiventalRows n → Fin (n+2) → ℝ := Prod.fst
    have mq : Measurable q := measurable_fst
    have hC : ((oyGiventalMixedStep n (oyGiventalTriangleRestartKernel n) T).comap q mq) =
        (((Kernel.id.prod B) ∘ₖ K).comap q mq) := by
      ext p A mA
      rw [Kernel.comap_apply,Kernel.comap_apply,Kernel.comp_apply]
      change oyGiventalMixedStep n (oyGiventalTriangleRestartKernel n) T p.1 A = ((Kernel.id.prod B) ∘ₘ K p.1) A
      rw [hM T hT,Measure.compProd_eq_comp_prod]
    change ((oyGiventalMixedStep n (oyGiventalTriangleRestartKernel n) T).comap q mq) ∘ₘ _ = _
    rw [hC,Measure.fst]
    exact (Measure.bind_map measurable_fst.aemeasurable ((Kernel.id.prod B) ∘ₖ K).aemeasurable).symm
  intro μ
  change (oyEntranceRestartCoupling n s T).snd = (oyEntranceRestartCoupling n s T).snd.fst.compProd B
  rw [hK,← Measure.compProd_eq_comp_prod,Measure.fst_compProd]

/-- Same-noise terminal discrepancies vanish as the common starting
time tends to the entrance. -/
theorem tendsto_oyEntranceRestartCoupling_close (n : ℕ) (u : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun s ↦ oyEntranceRestartCoupling n s (u-s).toNNReal
      {p | ε ≤ dist p.1 p.2}) (𝓝[>] 0) (𝓝 0) := by
  let c := oyGiventalRestartStabilityConstant (n+1)+1
  have hc₀ := oyGiventalRestartStabilityConstant_nonneg (n+1)
  have hc : 0 < c := by dsimp [c]; linarith
  let d := ε/c
  have hd : 0 < d := div_pos hε hc
  let A : Set (OYGiventalRows n × OYEntrancePair n) := {p | d ≤ oyEntranceTrianglePairError n p}
  let S : Set (OYGiventalRows n × OYGiventalRows n) := {p | ε ≤ dist p.1 p.2}
  have mA : MeasurableSet A := measurableSet_le measurable_const (measurable_oyEntranceTrianglePairError n)
  have mS : MeasurableSet S := measurableSet_le measurable_const continuous_dist.measurable
  have hBound (s : ℝ) : oyEntranceRestartCoupling n s (u-s).toNNReal S ≤
      ((oyActualEntranceRowsLaw n s).compProd (oyEntranceTrianglePairKernel n)) A := by
    let T := (u-s).toNNReal
    let F := restartRows n T
    let G (p : OYGiventalRows n × OYEntranceRestartSample n) := (p.1,p.2.1)
    have mF : Measurable F := measurable_restartRows n T
    have mG : Measurable G := measurable_fst.prodMk measurable_snd.fst
    have hSub : F ⁻¹' S ⊆ G ⁻¹' A := by
      intro p hp
      have h := oyGiventalRestartTriangleRows_stability T n p.1.1
        ((oyEntranceTriangleSplit n).symm (p.1.2,p.2.1.1)) p.2.1.2 p.2.2
      change ε ≤ dist (F p).1 (F p).2 at hp
      change dist (F p).1 (F p).2 ≤ oyGiventalRestartStabilityConstant (n+1)*oyEntranceTrianglePairError n (G p) at h
      change d ≤ oyEntranceTrianglePairError n (G p)
      apply (div_le_iff₀ hc).mpr
      have hNorm : 0 ≤ oyEntranceTrianglePairError n (G p) := norm_nonneg _
      dsimp only [c]
      nlinarith only [hp,h,hNorm]
    have hMap : ((oyActualEntranceRowsLaw n s).compProd (restartKernel n)).map G =
        (oyActualEntranceRowsLaw n s).compProd (oyEntranceTrianglePairKernel n) := by
      ext U mU
      rw [Measure.map_apply mG mU,Measure.compProd_apply (mG mU),Measure.compProd_apply mU]
      apply lintegral_congr fun p ↦ ?_
      rw [restartKernel,Kernel.prod_apply,Kernel.const_apply]
      have hG : Prod.mk p ⁻¹' G ⁻¹' U = (Prod.mk p ⁻¹' U) ×ˢ univ := by
        ext z
        exact ⟨fun h ↦ ⟨h,mem_univ _⟩,fun h ↦ h.1⟩
      rw [hG,Measure.prod_prod,measure_univ,mul_one]
    unfold oyEntranceRestartCoupling
    rw [Measure.map_apply mF mS]
    exact (measure_mono hSub).trans_eq (by rw [← Measure.map_apply mG mA,hMap])
  have hSmall := tendsto_oyActualEntranceTrianglePairError n hd
  change Tendsto (fun s ↦ ((oyActualEntranceRowsLaw n s).compProd (oyEntranceTrianglePairKernel n)).real A)
    (𝓝[>] 0) (𝓝 0) at hSmall
  have hENN : Tendsto (fun s ↦ ((oyActualEntranceRowsLaw n s).compProd (oyEntranceTrianglePairKernel n)) A)
      (𝓝[>] 0) (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hSmall
    have he : ENNReal.ofReal ∘ (fun s ↦ ((oyActualEntranceRowsLaw n s).compProd (oyEntranceTrianglePairKernel n)).real A) =
        (fun s ↦ ((oyActualEntranceRowsLaw n s).compProd (oyEntranceTrianglePairKernel n)) A) :=
      funext fun s ↦ ENNReal.ofReal_toReal (measure_ne_top _ _)
    rw [he,ENNReal.ofReal_zero] at h
    exact h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hENN
    (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall hBound)

end HalfSpaceKPZ.Polymer

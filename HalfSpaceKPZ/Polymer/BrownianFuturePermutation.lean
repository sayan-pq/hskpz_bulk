module

public import HalfSpaceKPZ.Probability.BrownianInteriorRecentering
public import HalfSpaceKPZ.Probability.GridReflection

/-! # Permuting independent Brownian future increments at a fixed cut -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- Keep each Brownian path up to `u`, then assign it another line's
increments after `u`. The value at the cut is unchanged. -/
@[expose] def permuteBrownianFuture {ι : Type*} (u : ℝ≥0) (σ : Equiv.Perm ι)
    (p : ι → C(ℝ≥0,ℝ)) (i : ι) : C(ℝ≥0,ℝ) where
  toFun t := p i (min t u) + (p (σ i) (max t u)-p (σ i) u)
  continuous_toFun := (p i).continuous.comp (continuous_id.min continuous_const) |>.add
    (((p (σ i)).continuous.comp (continuous_id.max continuous_const)).sub continuous_const)

theorem measurable_permuteBrownianFuture {ι : Type*} (u : ℝ≥0) (σ : Equiv.Perm ι) :
    Measurable (permuteBrownianFuture u σ) := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun p : ι → C(ℝ≥0,ℝ) ↦
    p i (min t u) + (p (σ i) (max t u)-p (σ i) u))
  exact ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)).add
    (((ContinuousMap.measurable_eval _).comp (measurable_pi_apply (σ i))).sub
      ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply (σ i))))

/-- The future relabelling does not change any coordinate before the cut. -/
theorem permuteBrownianFuture_apply_of_le {ι : Type*} {u t : ℝ≥0} (ht : t ≤ u)
    (σ : Equiv.Perm ι) (p : ι → C(ℝ≥0,ℝ)) (i : ι) :
    permuteBrownianFuture u σ p i t = p i t := by
  simp [permuteBrownianFuture,min_eq_left ht,max_eq_right ht]

private theorem continuous_nnreal_const_tsub (u : ℝ≥0) : Continuous (fun t : ℝ≥0 ↦ u-t) := by
  simp only [NNReal.sub_def]
  exact continuous_real_toNNReal.comp (continuous_const.sub continuous_subtypeVal)

private theorem continuous_nnreal_tsub_const (u : ℝ≥0) : Continuous (fun t : ℝ≥0 ↦ t-u) := by
  simp only [NNReal.sub_def]
  exact continuous_real_toNNReal.comp (continuous_subtypeVal.sub continuous_const)

private def joinBrownianCut {ι : Type*} (u : ℝ≥0)
    (q : (ι → C(ℝ≥0,ℝ)) × (ι → C(ℝ≥0,ℝ))) (i : ι) : C(ℝ≥0,ℝ) where
  toFun t := q.2 i (u-t)-q.2 i u+(q.1 i (t-u)-q.1 i 0)
  continuous_toFun := (((q.2 i).continuous.comp (continuous_nnreal_const_tsub u)).sub continuous_const).add
    (((q.1 i).continuous.comp (continuous_nnreal_tsub_const u)).sub continuous_const)

private theorem measurable_joinBrownianCut {ι : Type*} (u : ℝ≥0) :
    Measurable (joinBrownianCut (ι := ι) u) := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  let Y := ι → C(ℝ≥0,ℝ)
  have F : Measurable (fun q : Y × Y ↦ q.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have B : Measurable (fun q : Y × Y ↦ q.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact (((ContinuousMap.measurable_eval _).comp B).sub
    ((ContinuousMap.measurable_eval _).comp B)).add
      (((ContinuousMap.measurable_eval _).comp F).sub ((ContinuousMap.measurable_eval _).comp F))

private def splitBrownianCut {ι : Type*} (u : ℝ≥0) (p : ι → C(ℝ≥0,ℝ)) :
    (ι → C(ℝ≥0,ℝ)) × (ι → C(ℝ≥0,ℝ)) :=
  (fun i ↦ shiftedBrownianPath u (p i),fun i ↦ backwardRecenteringPath u (p i))

private theorem measurable_splitBrownianCut {ι : Type*} (u : ℝ≥0) :
    Measurable (splitBrownianCut (ι := ι) u) :=
  (Measurable.of_eval fun i ↦ (measurable_shiftedBrownianPath u).comp (measurable_pi_apply i)).prodMk
    (Measurable.of_eval fun i ↦ (measurable_backwardRecenteringPath u).comp (measurable_pi_apply i))

private theorem map_splitBrownianCut {ι : Type*} [Fintype ι] (u : ℝ≥0) :
    (Measure.pi fun _ : ι ↦ brownianPathLaw).map (splitBrownianCut u) =
      (Measure.pi fun _ : ι ↦ brownianPathLaw).prod
        (Measure.pi fun _ : ι ↦ brownianPathLaw.map (stoppedBrownianPath u)) := by
  let X := C(ℝ≥0,ℝ)
  let Φ := MeasurableEquiv.arrowProdEquivProdArrow X X ι
  let F (p : X) := (shiftedBrownianPath u p,backwardRecenteringPath u p)
  have mF : Measurable F :=
    (measurable_shiftedBrownianPath u).prodMk (measurable_backwardRecenteringPath u)
  have hF : brownianPathLaw.map F = brownianPathLaw.prod (brownianPathLaw.map (stoppedBrownianPath u)) := by
    rw [map_BrownianPath_interior_branches u,brownianPathPairLaw,
      ← Measure.map_prod_map _ _ measurable_id (measurable_stoppedBrownianPath u),Measure.map_id]
  have : IsFiniteMeasure (brownianPathLaw.map F) := brownianPathLaw.isFiniteMeasure_map F
  have (_i : ι) : SigmaFinite (brownianPathLaw.map F) := inferInstance
  have mG : Measurable (fun (p : ι → X) i ↦ F (p i)) :=
    Measurable.of_eval fun i ↦ mF.comp (measurable_pi_apply i)
  have hS : splitBrownianCut (ι := ι) u = Φ ∘ (fun p i ↦ F (p i)) := rfl
  rw [hS,← Measure.map_map Φ.measurable mG,Measure.pi_map_pi (fun _ ↦ mF.aemeasurable)]
  simp_rw [hF]
  exact (measurePreserving_arrowProdEquivProdArrow X X ι
    (fun _ ↦ brownianPathLaw) (fun _ ↦ brownianPathLaw.map (stoppedBrownianPath u))).map_eq

private def relabelBrownianForward {ι : Type*} (σ : Equiv.Perm ι)
    (q : (ι → C(ℝ≥0,ℝ)) × (ι → C(ℝ≥0,ℝ))) : (ι → C(ℝ≥0,ℝ)) × (ι → C(ℝ≥0,ℝ)) :=
  (q.1 ∘ σ,q.2)

private theorem measurePreserving_relabelBrownianForward {ι : Type*} [Fintype ι]
    (u : ℝ≥0) (σ : Equiv.Perm ι) :
    let μ := (Measure.pi fun _ : ι ↦ brownianPathLaw).prod
      (Measure.pi fun _ : ι ↦ brownianPathLaw.map (stoppedBrownianPath u))
    MeasurePreserving (relabelBrownianForward σ) μ μ := by
  intro μ
  let X := C(ℝ≥0,ℝ)
  let E := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ X) σ.symm
  have he (x : ι → X) (i : ι) : E x i = x (σ i) := by
    have h := MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β := fun _ : ι ↦ X) x (σ i)
    simpa only [E,Equiv.symm_apply_apply] using h
  have hE : MeasurePreserving E (Measure.pi fun _ : ι ↦ brownianPathLaw) (Measure.pi fun _ : ι ↦ brownianPathLaw) :=
    measurePreserving_piCongrLeft (fun _ : ι ↦ brownianPathLaw) σ.symm
  have hEq : relabelBrownianForward σ = Prod.map E id := by
    funext q
    exact Prod.ext (funext (he q.1)).symm rfl
  rw [hEq]
  exact hE.prod (MeasurePreserving.id _)

private theorem joinBrownianCut_relabel_eq {ι : Type*} (u : ℝ≥0) (σ : Equiv.Perm ι)
    (p : ι → C(ℝ≥0,ℝ)) (h₀ : ∀ i, p i 0 = 0) :
    joinBrownianCut u (relabelBrownianForward σ (splitBrownianCut u p)) =
      permuteBrownianFuture u σ p := by
  funext i
  ext t
  change p i (u-min u (u-t))-p i u-(p i (u-min u u)-p i u) +
    ((p (σ i) (u+(t-u))-p (σ i) u)-(p (σ i) (u+0)-p (σ i) u)) =
    p i (min t u)+(p (σ i) (max t u)-p (σ i) u)
  rw [min_self,tsub_self,h₀ i,add_zero,sub_self,sub_zero]
  by_cases ht : t ≤ u
  · rw [min_eq_left ht,max_eq_right ht,tsub_eq_zero_of_le ht,add_zero,sub_self,add_zero,
      min_eq_right tsub_le_self,tsub_tsub_cancel_of_le ht]
    ring
  · have ht' : u ≤ t := (le_of_not_ge ht)
    rw [min_eq_right ht',max_eq_left ht',tsub_eq_zero_of_le ht',min_zero,tsub_zero,
      add_tsub_cancel_of_le ht']
    ring

/-- Permuting the future increments at a deterministic cut preserves the
product law of the independent Brownian paths. -/
theorem measurePreserving_permuteBrownianFuture {ι : Type*} [Fintype ι]
    (u : ℝ≥0) (σ : Equiv.Perm ι) :
    MeasurePreserving (permuteBrownianFuture u σ)
      (Measure.pi fun _ : ι ↦ brownianPathLaw) (Measure.pi fun _ : ι ↦ brownianPathLaw) := by
  classical
  let μ := Measure.pi fun _ : ι ↦ brownianPathLaw
  have hzero : ∀ᵐ p ∂μ, ∀ i, p i 0 = 0 := by
    apply ae_all_iff.mpr
    intro i
    have h := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.eval_zero_ae_eq_zero
    have hm : μ.map (fun p ↦ p i) = brownianPathLaw := by
      rw [Measure.pi_map_eval]
      simp
    rw [← hm] at h
    exact (Measure.tendsto_ae_map (measurable_pi_apply i).aemeasurable).eventually h
  let S := splitBrownianCut (ι := ι) u
  let R := joinBrownianCut (ι := ι) u
  have mS := measurable_splitBrownianCut (ι := ι) u
  have mR := measurable_joinBrownianCut (ι := ι) u
  have hσ := measurePreserving_relabelBrownianForward u σ
  have hRS : μ.map (R ∘ S) = μ := by
    calc
      _ = μ.map id := by
        apply Measure.map_congr
        filter_upwards [hzero] with p hp
        have h := joinBrownianCut_relabel_eq u (Equiv.refl ι) p hp
        change joinBrownianCut u (splitBrownianCut u p) = _ at h
        change joinBrownianCut u (splitBrownianCut u p) = p
        rw [h]
        funext i
        ext t
        change p i (min t u)+(p i (max t u)-p i u) = p i t
        by_cases ht : t ≤ u
        · simp only [min_eq_left ht,max_eq_right ht,sub_self,add_zero]
        · simp only [min_eq_right (le_of_not_ge ht),max_eq_left (le_of_not_ge ht),add_sub_cancel]
      _ = μ := Measure.map_id
  refine ⟨measurable_permuteBrownianFuture u σ,?_⟩
  calc
    μ.map (permuteBrownianFuture u σ) = μ.map (R ∘ relabelBrownianForward σ ∘ S) := by
      apply Measure.map_congr
      exact hzero.mono fun p hp ↦ (joinBrownianCut_relabel_eq u σ p hp).symm
    _ = μ.map (R ∘ S) := by
      rw [← Measure.map_map mR (hσ.measurable.comp mS),
        ← Measure.map_map hσ.measurable mS,map_splitBrownianCut,hσ.map_eq,
        ← Measure.map_map mR mS,map_splitBrownianCut]
    _ = μ := hRS

/-- At a terminal time after the cut, the permuted endpoint differs from
the permuted original endpoint exactly by the difference at the cut. -/
theorem permuteBrownianFuture_endpoint {ι : Type*} (x : ι → ℝ) {u T : ℝ≥0} (h : u ≤ T)
    (σ : Equiv.Perm ι) (p : ι → C(ℝ≥0,ℝ)) (i : ι) :
    x i+permuteBrownianFuture u σ p i T =
      (x (σ i)+p (σ i) T) + ((x i+p i u)-(x (σ i)+p (σ i) u)) := by
  simp only [permuteBrownianFuture,ContinuousMap.coe_mk,min_eq_right h,max_eq_left h]
  ring

@[expose] def firstGridTrigger {Ω : Type*} (E : ℕ → Ω → Prop) (N : ℕ) (p : Ω) : ℕ := by
  classical
  exact Nat.find (show ∃ k, k = N ∨ k < N ∧ E k p from ⟨N,Or.inl rfl⟩)

theorem firstGridTrigger_eq_iff {Ω : Type*} (E : ℕ → Ω → Prop) (N : ℕ) (p : Ω) (k : ℕ) :
    firstGridTrigger E N p = k ↔ (k = N ∨ k < N ∧ E k p) ∧ ∀ j < k, ¬ E j p := by
  classical
  rw [firstGridTrigger,Nat.find_eq_iff]
  refine and_congr_right ?_
  intro hk
  have hkN : k ≤ N := hk.elim le_of_eq fun h ↦ h.1.le
  constructor
  · intro h j hj hj'
    exact h j hj (Or.inr ⟨hj.trans_le hkN,hj'⟩)
  · intro h j hj hj'
    rcases hj' with rfl | ⟨_,hE⟩
    · exact (not_lt_of_ge hkN) hj
    · exact h j hj hE

theorem measurableSet_firstGridTrigger_eq {Ω : Type*} [MeasurableSpace Ω]
    (E : ℕ → Ω → Prop) (mE : ∀ j, MeasurableSet {p | E j p}) (N k : ℕ) :
    MeasurableSet {p | firstGridTrigger E N p = k} := by
  have he : {p | firstGridTrigger E N p = k} =
      ({p | k = N} ∪ ({p | k < N} ∩ {p | E k p})) ∩
        ⋂ j : {j : ℕ // j < k}, {p | ¬ E j.val p} := by
    ext p
    simp only [mem_ofPred_eq,mem_union,mem_inter_iff,mem_iInter,Subtype.forall]
    exact firstGridTrigger_eq_iff E N p k
  rw [he]
  exact ((MeasurableSet.const _).union ((MeasurableSet.const _).inter (mE _))).inter
    (MeasurableSet.iInter fun j ↦ (mE j.val).compl)

/-- In a nondecreasing sequence of grid tests, return the first test
whose prescribed pair has gap below the cutoff, or the terminal default. -/
@[expose] def firstBrownianGridContact {ι : Type*} (x : ι → ℝ) (δ : ℝ)
    (g : ℕ → ℝ≥0) (left right : ℕ → ι) (N : ℕ) (p : ι → C(ℝ≥0,ℝ)) : ℕ :=
  firstGridTrigger (fun j q ↦ (x (right j)+q (right j) (g j))-
    (x (left j)+q (left j) (g j)) < δ) N p

/-- On a deterministic schedule of possible contacts, swapping the
increments of the first triggered pair preserves the independent Brownian
law. The schedule may test several prescribed pairs at the same time. -/
theorem measurePreserving_permuteBrownianFuture_firstGridContact {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → ℝ) (δ : ℝ) {g : ℕ → ℝ≥0} (hg : Monotone g)
    (left right : ℕ → ι) (N : ℕ) :
    MeasurePreserving (fun p ↦
      let k := firstBrownianGridContact x δ g left right N p
      if k = N then id p else permuteBrownianFuture (g k) (Equiv.swap (left k) (right k)) p)
      (Measure.pi fun _ : ι ↦ brownianPathLaw) (Measure.pi fun _ : ι ↦ brownianPathLaw) := by
  let X := ι → C(ℝ≥0,ℝ)
  let E (j : ℕ) (p : X) := (x (right j)+p (right j) (g j))-(x (left j)+p (left j) (g j)) < δ
  let k₀ (p : X) := firstBrownianGridContact x δ g left right N p
  let A (k : ℕ) := {p : X | k₀ p = k}
  let F (k : ℕ) (p : X) := if k = N then id p else permuteBrownianFuture (g k) (Equiv.swap (left k) (right k)) p
  have mE (j : ℕ) : MeasurableSet {p | E j p} := by
    exact measurableSet_lt
      ((((ContinuousMap.measurable_eval (g j)).comp (measurable_pi_apply (right j))).const_add _).sub
        (((ContinuousMap.measurable_eval _).comp (measurable_pi_apply (left j))).const_add _))
      measurable_const
  apply measurePreserving_of_countable_partition A F
  · exact fun k ↦ measurableSet_firstGridTrigger_eq E mE N k
  · intro i j hij
    exact Set.disjoint_left.mpr fun p hi hj ↦ hij (hi.symm.trans hj)
  · exact eq_univ_of_forall fun p ↦ mem_iUnion.mpr ⟨k₀ p,rfl⟩
  · intro j
    by_cases h : j = N
    · simpa only [F,ite_eq_left h] using (MeasurePreserving.id (Measure.pi fun _ : ι ↦ brownianPathLaw))
    · simpa only [F,ite_eq_right h] using
        measurePreserving_permuteBrownianFuture (g j) (Equiv.swap (left j) (right j))
  · intro k
    ext p
    change firstGridTrigger E N (F k p) = k ↔ firstGridTrigger E N p = k
    rw [firstGridTrigger_eq_iff,firstGridTrigger_eq_iff]
    have he (j : ℕ) (hj : j ≤ k) : E j (F k p) ↔ E j p := by
      have hfix (i : ι) : F k p i (g j) = p i (g j) := by
        by_cases h : k = N
        · simp only [F,ite_eq_left h,id_eq]
        · simp only [F,ite_eq_right h,permuteBrownianFuture_apply_of_le (hg hj)]
      change (x (right j)+F k p (right j) (g j))-(x (left j)+F k p (left j) (g j)) < δ ↔ _
      rw [hfix,hfix]
    simp only [he k le_rfl]
    exact and_congr_right fun _ ↦ forall_congr' fun j ↦
      imp_congr_right fun hj ↦ not_congr (he j hj.le)
  · intro k p hp
    have hp' : k₀ p = k := hp
    change F (k₀ p) p = F k p
    rw [hp']

end HalfSpaceKPZ.Polymer

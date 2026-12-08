import AHPortCompat
import AggarwalHuang.MidpointGapDisplacement

/-!
# Increasing a prefix of Gaussian midpoint means

This is the elementary comparison of Lemma 5.13. Increasing an endpoint
prefix increases the corresponding midpoint means by half that amount.
Condition on the last rank of the prefix and use the two one-wall
comparisons on its neighboring blocks.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

private abbrev RankPart (p q : ℕ) := (Fin p → ℝ) × (Fin q → ℝ)

private def rankSectionKernel {p q : ℕ} (m : Fin (p+1+q) → ℝ)
    (v : NNReal) (l u : ℝ) : Kernel ℝ (RankPart p q) :=
  sectionConditionKernel
    ((independentMidpointLaw (m ∘ midpointAboveIndex p q) v).prod
      (independentMidpointLaw (m ∘ midpointBelowIndex p q) v))
    (midpointRankRegion p q l u) (measurableSet_midpointRankRegion p q l u) (0,0)

private instance rankSectionKernel_isMarkov {p q : ℕ} (m : Fin (p+1+q) → ℝ)
    (v : NNReal) (l u : ℝ) : IsMarkovKernel (rankSectionKernel m v l u) := by
  unfold rankSectionKernel
  infer_instance

private def rankPairRebuild (p q : ℕ)
    (z : (ℝ×ℝ) × (RankPart p q × RankPart p q)) :
    (Fin (p+1+q) → ℝ) × (Fin (p+1+q) → ℝ) :=
  (midpointRankSplit p q |>.symm (z.1.1,z.2.1),
    midpointRankSplit p q |>.symm (z.1.2,z.2.2))

private theorem measurable_rankPairRebuild (p q : ℕ) : Measurable (rankPairRebuild p q) :=
  ((midpointRankSplit p q).symm.measurable.comp (measurable_fst.prodMap measurable_fst)).prodMk
    ((midpointRankSplit p q).symm.measurable.comp (measurable_snd.prodMap measurable_snd))

private def swapRankCouplingParts (p q : ℕ)
    (z : ((Fin p → ℝ) × (Fin p → ℝ)) × ((Fin q → ℝ) × (Fin q → ℝ))) :
    RankPart p q × RankPart p q := ((z.1.1,z.2.1),(z.1.2,z.2.2))

private theorem measurable_swapRankCouplingParts (p q : ℕ) :
    Measurable (swapRankCouplingParts p q) :=
  (measurable_fst.prodMap measurable_fst).prodMk (measurable_snd.prodMap measurable_snd)

private theorem existing_midpoint_coupling_from_rank {p q : ℕ}
    (m m' : Fin (p+1+q) → ℝ) (v : NNReal) (l u l' u' : ℝ)
    {π : Measure (ℝ×ℝ)} [IsFiniteMeasure π]
    (hL : π.fst = ((orderedMidpointLaw m v l u).map (midpointRankSplit p q)).fst)
    (hR : π.snd = ((orderedMidpointLaw m' v l' u').map (midpointRankSplit p q)).fst)
    {κ : Kernel (ℝ×ℝ) (RankPart p q × RankPart p q)} [IsMarkovKernel κ]
    (hκL : ∀ᵐ z ∂π, (κ z).fst = rankSectionKernel m v l u z.1)
    (hκR : ∀ᵐ z ∂π, (κ z).snd = rankSectionKernel m' v l' u' z.2)
    (hAnchor : ∀ᵐ z ∂π, l'-l ≤ z.2-z.1 ∧ z.2-z.1 ≤ u'-u)
    (hParts : ∀ᵐ z ∂π, ∀ᵐ w ∂κ z,
      midpointDisplacementOrder z.1 u z.2 u' w.1.1 w.2.1 ∧
      midpointDisplacementOrder l z.1 l' z.2 w.1.2 w.2.2) :
    ∃ ξ : Measure ((Fin (p+1+q) → ℝ) × (Fin (p+1+q) → ℝ)),
      ξ.fst = orderedMidpointLaw m v l u ∧
      ξ.snd = orderedMidpointLaw m' v l' u' ∧
      (∀ᵐ z ∂ξ, midpointDisplacementOrder l u l' u' z.1 z.2) := by
  let split := midpointRankSplit p q
  let F := rankPairRebuild p q
  let ξ := (π ⊗ₘ κ).map F
  have hF : Measurable F := measurable_rankPairRebuild p q
  have he : split.symm ∘ split = id := funext split.symm_apply_apply
  refine ⟨ξ, ?_, ?_, ?_⟩
  · change (ξ.map Prod.fst) = _
    rw [show ξ = (π ⊗ₘ κ).map F from rfl, Measure.map_map measurable_fst hF]
    change (π ⊗ₘ κ).map (split.symm ∘ Prod.map Prod.fst Prod.fst) = _
    rw [← Measure.map_map split.symm.measurable (measurable_fst.prodMap measurable_fst),
      map_compProd_of_kernel_marginal measurable_fst measurable_fst hκL]
    change (π.fst ⊗ₘ rankSectionKernel m v l u).map split.symm = _
    rw [hL, rankSectionKernel, ← orderedMidpointLaw_rank_disintegrate m v l u,
      Measure.map_map split.symm.measurable split.measurable, he, Measure.map_id]
  · change (ξ.map Prod.snd) = _
    rw [show ξ = (π ⊗ₘ κ).map F from rfl, Measure.map_map measurable_snd hF]
    change (π ⊗ₘ κ).map (split.symm ∘ Prod.map Prod.snd Prod.snd) = _
    rw [← Measure.map_map split.symm.measurable (measurable_snd.prodMap measurable_snd),
      map_compProd_of_kernel_marginal measurable_snd measurable_snd hκR]
    change (π.snd ⊗ₘ rankSectionKernel m' v l' u').map split.symm = _
    rw [hR, rankSectionKernel, ← orderedMidpointLaw_rank_disintegrate m' v l' u',
      Measure.map_map split.symm.measurable split.measurable, he, Measure.map_id]
  · have hM := measurableSet_midpointDisplacementOrder (n := p+1+q) l u l' u'
    apply (ae_map_iff hF.aemeasurable hM).mpr
    apply (Measure.ae_compProd_iff (hF hM)).mpr
    filter_upwards [hAnchor,hParts] with z hz h
    filter_upwards [h] with w hw
    let x := split.symm (z.1,w.1)
    let y := split.symm (z.2,w.2)
    have hx : split x = (z.1,w.1) := split.apply_symm_apply _
    have hy : split y = (z.2,w.2) := split.apply_symm_apply _
    have hxA : x (midpointAnchorIndex p q) = z.1 :=
      (midpointRankSplit_anchor x).symm.trans (congrArg Prod.fst hx)
    have hyA : y (midpointAnchorIndex p q) = z.2 :=
      (midpointRankSplit_anchor y).symm.trans (congrArg Prod.fst hy)
    have hxP : x ∘ midpointAboveIndex p q = w.1.1 := by
      funext i
      exact (midpointRankSplit_above x i).symm.trans (congrFun (congrArg (Prod.fst ∘ Prod.snd) hx) i)
    have hyP : y ∘ midpointAboveIndex p q = w.2.1 := by
      funext i
      exact (midpointRankSplit_above y i).symm.trans (congrFun (congrArg (Prod.fst ∘ Prod.snd) hy) i)
    have hxQ : x ∘ midpointBelowIndex p q = w.1.2 := by
      funext i
      exact (midpointRankSplit_below x i).symm.trans (congrFun (congrArg (Prod.snd ∘ Prod.snd) hx) i)
    have hyQ : y ∘ midpointBelowIndex p q = w.2.2 := by
      funext i
      exact (midpointRankSplit_below y i).symm.trans (congrFun (congrArg (Prod.snd ∘ Prod.snd) hy) i)
    change midpointDisplacementOrder l u l' u' x y
    apply midpointDisplacementOrder_of_rank (p := p) (q := q)
    · simpa only [hxA,hyA] using hz
    · simpa only [hxA,hyA,hxP,hyP] using hw.1
    · simpa only [hxA,hyA,hxQ,hyQ] using hw.2

/-- A prefix increase of the endpoint data with fixed lower wall widens
all adjacent gaps at the midpoint and increases its bottom height.
The auxiliary finite upper wall on the right is raised by the same
amount as the prefix means. -/
theorem exists_midpointPrefix_displacementCoupling {p q : ℕ}
    (m m' : Fin (p+1+q) → ℝ) (hm : StrictAnti m) {v : NNReal} (hv : v ≠ 0)
    {l u d : ℝ} (hd : 0 ≤ d) (hW : l < u)
    (hM : ∀ i, m i ≤ m' i ∧ m' i ≤ m i+d)
    (hAbove : ∀ i, m' (midpointAboveIndex p q i) = m (midpointAboveIndex p q i)+d)
    (hBelow : ∀ i, m' (midpointBelowIndex p q i) = m (midpointBelowIndex p q i)) :
    ∃ ξ : Measure ((Fin (p+1+q) → ℝ) × (Fin (p+1+q) → ℝ)),
      ξ.fst = orderedMidpointLaw m v l u ∧
      ξ.snd = orderedMidpointLaw m' v l (u+d) ∧
      ∀ᵐ z ∂ξ, midpointDisplacementOrder l u l (u+d) z.1 z.2 := by
  let U := u+d
  let split := midpointRankSplit p q
  let mP := m ∘ midpointAboveIndex p q
  let mQ := m ∘ midpointBelowIndex p q
  have hW' : l < U := hW.trans_le (le_add_of_nonneg_right hd)
  obtain ⟨π,hπL,hπR,hBand⟩ := exists_orderedMidpointRank_heightBand
    (midpointAnchorIndex p q) hv (fun i => (hM i).1) (fun i => (hM i).2)
      le_rfl (le_add_of_nonneg_right hd) (le_add_of_nonneg_right hd) le_rfl hW hW'
  rw [← fst_map_midpointRankSplit (p := p) (q := q)] at hπL hπR
  letI := orderedMidpointLaw_isProbability m hv hW
  letI : IsFiniteMeasure ((orderedMidpointLaw m v l u).map split) :=
    Measure.isFiniteMeasure_map _ _
  letI : IsFiniteMeasure π := by
    constructor
    rw [← show π.fst univ = π univ by rw [Measure.fst_apply MeasurableSet.univ, preimage_univ],hπL]
    change ((orderedMidpointLaw m v l u).map split).fst univ < ∞
    exact measure_lt_top _ _
  have hMP : StrictAnti mP := by
    intro i j hij
    exact hm (show midpointAboveIndex p q i < midpointAboveIndex p q j from hij)
  have hMQ : StrictAnti mQ := by
    intro i j hij
    apply hm
    change p+1+i.val < p+1+j.val
    exact Nat.add_lt_add_left hij _
  obtain ⟨η,hη,hηC⟩ := exists_midpointVariableLowerWallDisplacementKernel mP hMP hv u
  obtain ⟨ζ,hζ,hζC⟩ := exists_midpointVariableUpperWallDisplacementKernel mQ hMQ hv l
  letI : IsMarkovKernel η := hη
  letI : IsMarkovKernel ζ := hζ
  let xShift (z : ℝ×ℝ) := (z.1,z.2-d)
  have hxs : Measurable xShift := measurable_fst.prodMk (measurable_snd.sub_const d)
  let F (x : Fin p → ℝ) (i : Fin p) := x i + d
  have hF : Measurable F := Measurable.of_eval fun i =>
    (show Measurable (fun x : Fin p → ℝ => x i) from measurable_pi_apply i).add_const d
  let H := Prod.map (id : (Fin p → ℝ) → (Fin p → ℝ)) F
  have hH : Measurable H := measurable_id.prodMap hF
  let η' := (Kernel.comap η xShift hxs).map H
  have hηa (z : ℝ×ℝ) : η' z = (η (xShift z)).map H := by
    rw [Kernel.map_apply _ hH, Kernel.comap_apply]
  letI : IsMarkovKernel η' := ⟨fun z => by
    rw [hηa]
    exact Measure.isProbabilityMeasure_map hH.aemeasurable⟩
  let swap := swapRankCouplingParts p q
  have hswap : Measurable swap := measurable_swapRankCouplingParts p q
  let κ := (η' ×ₖ ζ).map swap
  have hκ (z : ℝ×ℝ) : κ z = ((η' z).prod (ζ z)).map swap := by
    rw [Kernel.map_apply _ hswap, Kernel.prod_apply]
  letI : IsMarkovKernel κ := ⟨fun z => by
    rw [hκ]
    exact Measure.isProbabilityMeasure_map hswap.aemeasurable⟩
  have hA : ∀ᵐ z ∂π, z.1 ∈ Ioo l u :=
    ae_of_ae_map measurable_fst.aemeasurable (by
      change ∀ᵐ x ∂π.fst, x ∈ Ioo l u
      rw [hπL]
      exact ae_fst_map_midpointRankSplit_mem m v l u)
  have hB : ∀ᵐ z ∂π, z.2 ∈ Ioo l U :=
    ae_of_ae_map measurable_snd.aemeasurable (by
      change ∀ᵐ x ∂π.snd, x ∈ Ioo l U
      rw [hπR]
      exact ae_fst_map_midpointRankSplit_mem m' v l U)
  have hK : ∀ᵐ z ∂π,
    (κ z).fst = rankSectionKernel m v l u z.1 ∧
    (κ z).snd = rankSectionKernel m' v l U z.2 ∧
    ∀ᵐ w ∂κ z, midpointDisplacementOrder z.1 u z.2 U w.1.1 w.2.1 ∧
      midpointDisplacementOrder l z.1 l z.2 w.1.2 w.2.2 := by
    filter_upwards [hBand,hA,hB] with z hZa hZ₁ hZ₂
    obtain ⟨hηL,hηR,hηOrd⟩ := hηC (show z.2-d ≤ z.1 by linarith only [hZa.2]) hZ₁.2
    obtain ⟨hζL,hζR,hζOrd⟩ := hζC hZa.1 hZ₁.1
    have hM' : m' ∘ midpointAboveIndex p q = fun i => mP i+d := funext hAbove
    have hQ' : m' ∘ midpointBelowIndex p q = mQ := funext hBelow
    have hηL' : (η' z).fst = orderedMidpointLaw mP v z.1 u := by
      unfold Measure.fst
      rw [hηa,Measure.map_map measurable_fst hH]
      exact hηL
    have hηR' : (η' z).snd = orderedMidpointLaw (m' ∘ midpointAboveIndex p q) v z.2 U := by
      unfold Measure.snd
      rw [hηa, Measure.map_map measurable_snd hH]
      change (η (z.1,z.2-d)).map (F ∘ Prod.snd) = _
      rw [← Measure.map_map hF measurable_snd, ← Measure.snd,hηR,
        orderedMidpointLaw_map_add_const, hM', sub_add_cancel]
    have hηOrd' : ∀ᵐ w ∂η' z, midpointDisplacementOrder z.1 u z.2 U w.1 w.2 := by
      rw [hηa]
      apply (ae_map_iff hH.aemeasurable (measurableSet_midpointDisplacementOrder z.1 u z.2 U)).mpr
      filter_upwards [hηOrd] with w hw
      simpa only [H, F, U, Prod.map_fst, Prod.map_snd, id_eq, sub_add_cancel] using!
        midpointDisplacementOrder_add_to_right (d := d) hw
    refine ⟨?_,?_,?_⟩
    · unfold rankSectionKernel Measure.fst
      rw [hκ z, Measure.map_map measurable_fst hswap]
      change ((η' z).prod (ζ z)).map (Prod.map Prod.fst Prod.fst) = _
      rw [← Measure.map_prod_map _ _ measurable_fst measurable_fst, ← Measure.fst, ← Measure.fst,
        hηL', hζL, midpointRank_sectionConditionKernel_apply m hv hZ₁]
    · unfold rankSectionKernel Measure.snd
      rw [hκ z, Measure.map_map measurable_snd hswap]
      change ((η' z).prod (ζ z)).map (Prod.map Prod.snd Prod.snd) = _
      rw [← Measure.map_prod_map _ _ measurable_snd measurable_snd, ← Measure.snd, ← Measure.snd,
        hηR', hζR, midpointRank_sectionConditionKernel_apply m' hv hZ₂, hQ']
    · have hRel : MeasurableSet {w : RankPart p q × RankPart p q |
          midpointDisplacementOrder z.1 u z.2 U w.1.1 w.2.1 ∧
            midpointDisplacementOrder l z.1 l z.2 w.1.2 w.2.2} :=
        ((measurable_fst.prodMap measurable_fst)
          (measurableSet_midpointDisplacementOrder z.1 u z.2 U)).inter
          ((measurable_snd.prodMap measurable_snd)
            (measurableSet_midpointDisplacementOrder l z.1 l z.2))
      rw [hκ z]
      apply (ae_map_iff hswap.aemeasurable hRel).mpr
      apply (Measure.ae_prod_iff_ae_ae (hswap hRel)).mpr
      filter_upwards [hηOrd'] with w hw
      exact hζOrd.mono fun y hy => ⟨hw,hy⟩
  apply existing_midpoint_coupling_from_rank m m' v l u l U hπL hπR
    (hK.mono fun _ h => h.1) (hK.mono fun _ h => h.2.1) ?_
    (hK.mono fun _ h => h.2.2)
  filter_upwards [hBand] with z hz
  exact ⟨by linarith only [hz.1], by dsimp [U]; linarith only [hz.2]⟩

end
end AggarwalHuang

import AHPortCompat
import AggarwalHuang.MidpointTwoWallCoupling
import AggarwalHuang.MidpointRankDisintegration

/-!
# Tracking midpoint gap comparisons by height displacements
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- For a pair of configurations, the increments from one to the other
are decreasing in the rank and lie between the increments of the walls. -/
def midpointDisplacementOrder {n : ℕ} (l u l' u' : ℝ) (x y : Fin n → ℝ) : Prop :=
  Antitone (fun i => y i - x i) ∧ ∀ i, l'-l ≤ y i - x i ∧ y i - x i ≤ u'-u

theorem midpointDisplacementOrder_iff {n : ℕ} (l u l' u' : ℝ) (x y : Fin (n+1) → ℝ) :
    midpointDisplacementOrder l u l' u' x y ↔ MidpointGapOrder l u l' u' x y := by
  constructor
  · rintro ⟨hA,hB⟩
    refine ⟨?_,?_,fun j => ?_⟩
    · linarith only [(hB (Fin.last n)).1]
    · linarith only [(hB 0).2]
    · unfold endpointGap
      linarith only [hA (Fin.castSucc_lt_succ (i := j)).le]
  · rintro ⟨hL,hU,hGap⟩
    have ha : Antitone (fun i => y i - x i) := by
      apply Fin.antitone_iff_succ_le.mpr
      intro j
      unfold endpointGap at hGap
      linarith only [hGap j]
    exact ⟨ha,fun i => ⟨(show l'-l ≤ y (Fin.last n)-x (Fin.last n) by linarith only [hL]).trans
      (ha (Fin.le_last i)), (ha (Fin.zero_le i)).trans
      (show y 0-x 0 ≤ u'-u by linarith only [hU])⟩⟩

theorem isClosed_midpointDisplacementOrder {n : ℕ} (l u l' u' : ℝ) :
    IsClosed {z : (Fin n → ℝ) × (Fin n → ℝ) |
      midpointDisplacementOrder l u l' u' z.1 z.2} := by
  simp only [midpointDisplacementOrder, Antitone, setOf_and, setOf_forall]
  refine (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun hij =>
    isClosed_le (by fun_prop) (by fun_prop)).inter ?_
  exact isClosed_iInter fun _ => (isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_le (by fun_prop) continuous_const)

theorem measurableSet_midpointDisplacementOrder {n : ℕ} (l u l' u' : ℝ) :
    MeasurableSet {z : (Fin n → ℝ) × (Fin n → ℝ) |
      midpointDisplacementOrder l u l' u' z.1 z.2} :=
  (isClosed_midpointDisplacementOrder l u l' u').measurableSet

/-- The displacement relation can be checked separately above and below
an anchor, using the anchor increment as a shared bound. -/
theorem midpointDisplacementOrder_of_rank {p q : ℕ} {l u l' u' : ℝ}
    {x y : Fin (p+1+q) → ℝ}
    (ha : l'-l ≤ y (midpointAnchorIndex p q) - x (midpointAnchorIndex p q) ∧
      y (midpointAnchorIndex p q) - x (midpointAnchorIndex p q) ≤ u'-u)
    (hAbove : midpointDisplacementOrder (x (midpointAnchorIndex p q)) u
      (y (midpointAnchorIndex p q)) u' (x ∘ midpointAboveIndex p q) (y ∘ midpointAboveIndex p q))
    (hBelow : midpointDisplacementOrder l (x (midpointAnchorIndex p q)) l'
      (y (midpointAnchorIndex p q)) (x ∘ midpointBelowIndex p q) (y ∘ midpointBelowIndex p q)) :
    midpointDisplacementOrder l u l' u' x y := by
  refine ⟨?_,?_⟩
  · intro i j hij
    rcases midpointIndex_cases i with ⟨i,rfl⟩ | rfl | ⟨i,rfl⟩ <;>
      rcases midpointIndex_cases j with ⟨j,rfl⟩ | rfl | ⟨j,rfl⟩
    · exact hAbove.1 (show i ≤ j from hij)
    · exact (hAbove.2 i).1
    · exact ((hBelow.2 j).2).trans (hAbove.2 i).1
    · exfalso
      change p ≤ j.val at hij
      exact (not_le_of_gt j.isLt) hij
    · exact le_rfl
    · exact (hBelow.2 j).2
    · exfalso
      change p+1+i.val ≤ j.val at hij
      have hj := j.isLt
      omega
    · exfalso
      change p+1+i.val ≤ p at hij
      omega
    · apply hBelow.1
      change p+1+i.val ≤ p+1+j.val at hij
      exact Nat.le_of_add_le_add_left hij
  · intro j
    rcases midpointIndex_cases j with ⟨j,rfl⟩ | rfl | ⟨j,rfl⟩
    · exact ⟨ha.1.trans (hAbove.2 j).1,(hAbove.2 j).2⟩
    · exact ha
    · exact ⟨(hBelow.2 j).1,(hBelow.2 j).2.trans ha.2⟩

theorem midpointDisplacementOrder_add_to_right {n : ℕ}
    {l u l' u' d : ℝ} {x y : Fin n → ℝ} (h : midpointDisplacementOrder l u l' u' x y) :
    midpointDisplacementOrder l u (l'+d) (u'+d) x (fun i => y i + d) := by
  constructor
  · intro i j hij
    linarith only [h.1 hij]
  · intro i
    exact ⟨by linarith only [(h.2 i).1], by linarith only [(h.2 i).2]⟩

private theorem orderedMidpointLaw_zero_eq_dirac (m : Fin 0 → ℝ) {v : NNReal} (hv : v ≠ 0)
    {l u : ℝ} (hW : l < u) :
    orderedMidpointLaw m v l u = Measure.dirac 0 := by
  letI := orderedMidpointLaw_isProbability m hv hW
  apply Measure.ext
  intro s hs
  by_cases h : (0 : Fin 0 → ℝ) ∈ s
  · have he : s = univ := by
      apply eq_univ_of_forall
      intro x
      rwa [Subsingleton.elim x 0]
    rw [he, measure_univ, measure_univ]
  · have he : s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x
      rwa [Subsingleton.elim x 0]
    rw [he, measure_empty, measure_empty]

/-- A measurable coupling of ordered midpoints with the same means and
upper wall, while allowing the lower walls to vary. -/
theorem exists_midpointVariableLowerWallDisplacementKernel {n : ℕ} (m : Fin n → ℝ)
    (hm : StrictAnti m) {v : NNReal} (hv : v ≠ 0) (u : ℝ) :
    ∃ κ : Kernel (ℝ × ℝ) ((Fin n → ℝ) × (Fin n → ℝ)),
      IsMarkovKernel κ ∧ ∀ {l l' : ℝ}, l' ≤ l → l < u →
      (κ (l,l')).fst = orderedMidpointLaw m v l u ∧
      (κ (l,l')).snd = orderedMidpointLaw m v l' u ∧
      ∀ᵐ z ∂κ (l,l'), midpointDisplacementOrder l u l' u z.1 z.2 := by
  cases n with
  | zero =>
    let κ := Kernel.const (ℝ×ℝ) (Measure.dirac ((0 : Fin 0 → ℝ), (0 : Fin 0 → ℝ)))
    refine ⟨κ,inferInstance,?_⟩
    intro l l' hl hW
    rw [orderedMidpointLaw_zero_eq_dirac m hv hW,
      orderedMidpointLaw_zero_eq_dirac m hv (hl.trans_lt hW)]
    refine ⟨?_,?_,ae_of_all _ ?_⟩
    · change (Measure.dirac _).map Prod.fst = _
      rw [Measure.map_dirac _]
    · change (Measure.dirac _).map Prod.snd = _
      rw [Measure.map_dirac _]
    · simp [midpointDisplacementOrder, Antitone]
  | succ n =>
    obtain ⟨κ,hκ,hComp⟩ :=
      exists_midpointLowerWallCouplingKernel hasBottomMidpointHeightBands m hm hv u
    refine ⟨κ,hκ,?_⟩
    intro l l' hl hW
    obtain ⟨hL,hR,hG⟩ := hComp hl hW
    exact ⟨hL,hR,hG.mono fun z hz => (midpointDisplacementOrder_iff _ _ _ _ _ _).mpr hz⟩

/-- A measurable coupling of ordered midpoints with the same means and
lower wall, while allowing the upper walls to vary. -/
theorem exists_midpointVariableUpperWallDisplacementKernel {n : ℕ} (m : Fin n → ℝ)
    (hm : StrictAnti m) {v : NNReal} (hv : v ≠ 0) (l : ℝ) :
    ∃ κ : Kernel (ℝ × ℝ) ((Fin n → ℝ) × (Fin n → ℝ)),
      IsMarkovKernel κ ∧ ∀ {u u' : ℝ}, u ≤ u' → l < u →
      (κ (u,u')).fst = orderedMidpointLaw m v l u ∧
      (κ (u,u')).snd = orderedMidpointLaw m v l u' ∧
      ∀ᵐ z ∂κ (u,u'), midpointDisplacementOrder l u l u' z.1 z.2 := by
  obtain ⟨η,hη,hComp⟩ := exists_midpointVariableLowerWallDisplacementKernel
    (reflectMidpoints m) (strictAnti_reflectMidpoints hm) hv (-l)
  letI : IsMarkovKernel η := hη
  let Neg (w : ℝ × ℝ) := (-w.1,-w.2)
  have hNeg : Measurable Neg := measurable_fst.neg.prodMk measurable_snd.neg
  let r := reflectMidpoints (n := n)
  have hr : Measurable r := measurable_reflectMidpoints n
  have hRR : Measurable (Prod.map r r) := hr.prodMap hr
  let κ := (Kernel.comap η Neg hNeg).map (Prod.map r r)
  have hκ (w : ℝ × ℝ) : κ w = (η (Neg w)).map (Prod.map r r) := by
    rw [Kernel.map_apply _ hRR, Kernel.comap_apply]
  letI : IsMarkovKernel κ := ⟨fun w => by
    rw [hκ]
    exact Measure.isProbabilityMeasure_map hRR.aemeasurable⟩
  refine ⟨κ,inferInstance,?_⟩
  intro u u' hu hW
  obtain ⟨hL,hR,hGap⟩ := hComp (neg_le_neg hu) (neg_lt_neg hW)
  refine ⟨?_,?_,?_⟩
  · unfold Measure.fst
    rw [hκ, Measure.map_map measurable_fst hRR]
    change (η (-u,-u')).map (r ∘ Prod.fst) = _
    rw [← Measure.map_map hr measurable_fst, ← Measure.fst, hL,
      orderedMidpointLaw_map_reflect, reflectMidpoints_reflectMidpoints, neg_neg, neg_neg]
  · unfold Measure.snd
    rw [hκ, Measure.map_map measurable_snd hRR]
    change (η (-u,-u')).map (r ∘ Prod.snd) = _
    rw [← Measure.map_map hr measurable_snd, ← Measure.snd, hR,
      orderedMidpointLaw_map_reflect, reflectMidpoints_reflectMidpoints, neg_neg, neg_neg]
  · rw [hκ]
    apply (ae_map_iff hRR.aemeasurable (measurableSet_midpointDisplacementOrder l u l u')).mpr
    filter_upwards [hGap] with z hz
    change midpointDisplacementOrder l u l u' (reflectMidpoints z.1) (reflectMidpoints z.2)
    constructor
    · intro i j hij
      simp only [reflectMidpoints]
      linarith only [hz.1 (Fin.rev_le_rev.mpr hij)]
    · intro i
      simp only [reflectMidpoints]
      exact ⟨by linarith only [(hz.2 i.rev).2], by linarith only [(hz.2 i.rev).1]⟩

end
end AggarwalHuang

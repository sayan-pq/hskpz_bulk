module

public import HalfSpaceKPZ.Polymer.OConnellYorMovingGibbsPrefix

/-! # Finite exterior entrance cuts for scalar second-rank resampling -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

abbrev KPZSecondRankExterior (a : ℝ) (T : ℝ≥0) :=
  OYSpatialTopBlockPrefixExterior 1 0 a T × C(Iic T,ℝ)

/-- The exterior of a second-curve redraw includes the observed top window. -/
@[expose] def kpzSecondRankExterior (a : ℝ) (T : ℝ≥0) (f : ℕ → C(ℝ,ℝ)) :
    KPZSecondRankExterior a T :=
  (oySpatialTopBlockPrefixExterior 1 0 a T f,oySpatialTopBlockWindow 1 a T f 0)

theorem measurable_kpzSecondRankExterior (a : ℝ) (T : ℝ≥0) :
    Measurable (kpzSecondRankExterior a T) := (continuous_oySpatialTopBlockPrefixExterior _ _ _ _).measurable.prodMk
      ((measurable_pi_apply (0:Fin 2)).comp (continuous_oySpatialTopBlockWindow _ _ _).measurable)

/-- Only lower bounds on the two second-curve endpoints and the upper
wall enter the scalar dip comparison. -/
@[expose] def kpzSecondRankExteriorAbove (a : ℝ) (T : ℝ≥0) (b U : ℝ) :
    Set (KPZSecondRankExterior a T) :=
  {p | b ≤ (oySpatialWindowEndpoints 1 a T p.1.2).1 1 ∧
    b ≤ (oySpatialWindowEndpoints 1 a T p.1.2).2 1 ∧ ∀ s : Iic T, U ≤ p.2 s}

theorem measurableSet_kpzSecondRankExteriorAbove (a : ℝ) (T : ℝ≥0) (b U : ℝ) :
    MeasurableSet (kpzSecondRankExteriorAbove a T b U) := by
  let E := fun p : KPZSecondRankExterior a T ↦ oySpatialWindowEndpoints 1 a T p.1.2
  have cE : Continuous E := (continuous_oySpatialWindowEndpoints _ _ _).comp (continuous_snd.comp continuous_fst)
  have cA : Continuous fun p ↦ (E p).1 1 := (continuous_apply 1).comp cE.fst
  have cB : Continuous fun p ↦ (E p).2 1 := (continuous_apply 1).comp cE.snd
  have hW : IsClosed {p : KPZSecondRankExterior a T | ∀ s : Iic T, U ≤ p.2 s} := by
    rw [show {p : KPZSecondRankExterior a T | ∀ s : Iic T, U ≤ p.2 s} =
      ⋂ s : Iic T, {p : KPZSecondRankExterior a T | U ≤ p.2 s} by ext; simp]
    exact isClosed_iInter fun s ↦ isClosed_le continuous_const ((continuous_eval_const s).comp continuous_snd)
  exact ((isClosed_le continuous_const cA).inter ((isClosed_le continuous_const cB).inter hW)).measurableSet

private abbrev Paths := ℕ → C(ℝ,ℝ)

private def firstHit (L : Finset ℝ) (q x : ℝ) : Set Paths :=
  {f | q < f 1 x ∧ ∀ z ∈ L, z < x → f 1 z ≤ q}

private def lastHit (R : Finset ℝ) (q y : ℝ) : Set Paths :=
  {f | q < f 1 y ∧ ∀ z ∈ R, y < z → f 1 z ≤ q}

private def localEntrance (L R : Finset ℝ) (q U x y : ℝ) : Set Paths :=
  firstHit L q x ∩ lastHit R q y ∩ {f | ∀ z ∈ Icc x y, U ≤ f 0 z}

private theorem localEntrance_disjoint {L R : Finset ℝ} {q U : ℝ} {i j : (↑L : Set ℝ) × (↑R : Set ℝ)}
    (hij : i ≠ j) : Disjoint (localEntrance L R q U i.1 i.2) (localEntrance L R q U j.1 j.2) := by
  apply Set.disjoint_left.mpr
  intro f hi hj
  have eL : (i.1:ℝ) = j.1 := by
    apply le_antisymm
    · exact le_of_not_gt fun h ↦ (hj.1.1.1.not_ge (hi.1.1.2 _ j.1.property h))
    · exact le_of_not_gt fun h ↦ (hi.1.1.1.not_ge (hj.1.1.2 _ i.1.property h))
  have eR : (i.2:ℝ) = j.2 := by
    apply le_antisymm
    · exact le_of_not_gt fun h ↦ (hi.1.2.1.not_ge (hj.1.2.2 _ i.2.property h))
    · exact le_of_not_gt fun h ↦ (hj.1.2.1.not_ge (hi.1.2.2 _ j.2.property h))
  exact hij (Prod.ext (Subtype.ext eL) (Subtype.ext eR))

private theorem localEntrance_eq_exterior_preimage {L R : Finset ℝ} {q U x y : ℝ} (hxy : x < y) :
    ∃ A : Set (KPZSecondRankExterior x (y-x).toNNReal), MeasurableSet A ∧
      A ⊆ kpzSecondRankExteriorAbove x (y-x).toNNReal q U ∧
      localEntrance L R q U x y = (kpzSecondRankExterior x (y-x).toNNReal) ⁻¹' A := by
  let T := (y-x).toNNReal
  have hT : x+(T:ℝ) = y := by rw [Real.coe_toNNReal _ (sub_nonneg.mpr hxy.le),add_sub_cancel]
  let E := kpzSecondRankExterior x T
  let F (z : OYSpatialOutsideTime x T) (p : KPZSecondRankExterior x T) := p.1.2 1 z
  let x₀ : OYSpatialOutsideTime x T := ⟨x,Or.inl le_rfl⟩
  let y₀ : OYSpatialOutsideTime x T := ⟨y,Or.inr hT.le⟩
  let V := {z : ℝ // z ∈ L ∧ z < x}
  let W := {z : ℝ // z ∈ R ∧ y < z}
  have hV : ({z : ℝ | z ∈ L ∧ z < x}).Finite := (L.finite_toSet).subset fun _ h ↦ h.1
  have hW : ({z : ℝ | z ∈ R ∧ y < z}).Finite := (R.finite_toSet).subset fun _ h ↦ h.1
  let _ : Countable V := hV.countable.to_subtype
  let _ : Countable W := hW.countable.to_subtype
  let v (z : V) : OYSpatialOutsideTime x T := ⟨z.val,Or.inl z.property.2.le⟩
  let w (z : W) : OYSpatialOutsideTime x T := ⟨z.val,Or.inr (hT.le.trans z.property.2.le)⟩
  let A := (kpzSecondRankExteriorAbove x T q U) ∩ ({p | q < F x₀ p} ∩ {p | q < F y₀ p}) ∩
    ((⋂ z : V, {p | F (v z) p ≤ q}) ∩ (⋂ z : W, {p | F (w z) p ≤ q}))
  have mF (z : OYSpatialOutsideTime x T) : Measurable (F z) := (ContinuousMap.measurable_eval _).comp
    ((measurable_pi_apply (1:Fin 2)).comp (measurable_snd.comp measurable_fst))
  refine ⟨A,?_,fun _ h ↦ h.1.1,?_⟩
  · exact ((measurableSet_kpzSecondRankExteriorAbove _ _ _ _).inter
        ((measurableSet_lt measurable_const (mF x₀)).inter (measurableSet_lt measurable_const (mF y₀)))).inter
      ((MeasurableSet.iInter fun z ↦ measurableSet_le (mF (v z)) measurable_const).inter
        (MeasurableSet.iInter fun z ↦ measurableSet_le (mF (w z)) measurable_const))
  ext f
  have hRest (z : OYSpatialOutsideTime x T) : F z (E f) = f 1 z.val := rfl
  have hX : (oySpatialWindowEndpoints 1 x T (E f).1.2).1 1 = f 1 x := rfl
  have hY : (oySpatialWindowEndpoints 1 x T (E f).1.2).2 1 = f 1 y := by
    change f 1 (x+(T:ℝ)) = _
    rw [hT]
  have hLoc : (∀ s : Iic T, U ≤ (E f).2 s) ↔ ∀ z ∈ Icc x y, U ≤ f 0 z := by
    constructor
    · intro h z hz
      have hzx : 0 ≤ z-x := sub_nonneg.mpr hz.1
      have htz : (z-x).toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe).2 (by linarith only [hz.2,hT])
      have h' := h ⟨(z-x).toNNReal,htz⟩
      change U ≤ f 0 (x+((z-x).toNNReal:ℝ)) at h'
      simpa only [Real.coe_toNNReal _ hzx,add_sub_cancel] using h'
    · intro h s
      change U ≤ f 0 (x+(s.val:ℝ))
      exact h _ ⟨by simp,by rw [← hT]; exact add_le_add_right s.property x⟩
  change f ∈ localEntrance L R q U x y ↔ E f ∈ A
  constructor
  · intro hf
    refine ⟨⟨⟨by rw [hX]; exact hf.1.1.1.le,by rw [hY]; exact hf.1.2.1.le,hLoc.mpr hf.2⟩,
      ?_,?_⟩,?_,?_⟩
    · change q < F x₀ (E f)
      rw [hRest]
      exact hf.1.1.1
    · change q < F y₀ (E f)
      rw [hRest]
      exact hf.1.2.1
    · exact mem_iInter.mpr fun z ↦ by
        change F (v z) (E f) ≤ q
        rw [hRest]
        exact hf.1.1.2 _ z.property.1 z.property.2
    · exact mem_iInter.mpr fun z ↦ by
        change F (w z) (E f) ≤ q
        rw [hRest]
        exact hf.1.2.2 _ z.property.1 z.property.2
  · intro hf
    refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,hLoc.mp hf.1.1.2.2⟩
    · have h : q < F x₀ (E f) := hf.1.2.1
      rwa [hRest] at h
    · intro z hz hzx
      have h : F (v ⟨z,hz,hzx⟩) (E f) ≤ q := mem_iInter.mp hf.2.1 _
      rwa [hRest] at h
    · have h : q < F y₀ (E f) := hf.1.2.2
      rwa [hRest] at h
    · intro z hz hyz
      have h : F (w ⟨z,hz,hyz⟩) (E f) ≤ q := mem_iInter.mp hf.2.2 _
      rwa [hRest] at h

/-- A common fixed-window dip estimate on exterior tests survives
selection of an exterior first hit to the left and last hit to the right.
The first-hit and last-hit events use only the exterior of the selected
window, so there is no loss depending on the number of grid points. -/
theorem measure_kpzSecondRank_event_le_of_fixedWindowExterior
    (μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))) {a a' b' b q U : ℝ}
    (ha : a ≤ a') (horder : a' < b') (hb : b' ≤ b) (ε : ℝ≥0∞)
    {D : Set (ℕ → C(ℝ,ℝ))} (mD : MeasurableSet D)
    (hD : ∀ x ∈ Icc a a', ∀ y ∈ Icc b' b,
      let T := (y-x).toNNReal
      ∀ A : Set (KPZSecondRankExterior x T), MeasurableSet A →
        A ⊆ kpzSecondRankExteriorAbove x T q U →
        μ.toMeasure ((kpzSecondRankExterior x T ⁻¹' A) ∩ D) ≤
          ε * μ.toMeasure (kpzSecondRankExterior x T ⁻¹' A)) :
    μ.toMeasure D ≤
      μ.toMeasure {f | ∀ x ∈ Icc a a', f 1 x ≤ q} +
      μ.toMeasure {f | ∀ y ∈ Icc b' b, f 1 y ≤ q} +
      μ.toMeasure {f | ∃ z ∈ Icc a b, f 0 z < U} + ε := by
  classical
  let G : Set Paths := {f | ∀ z ∈ Icc a b, U ≤ f 0 z}
  let V : Set Paths := {f | ∃ x ∈ Icc a a', q < f 1 x}
  let W : Set Paths := {f | ∃ y ∈ Icc b' b, q < f 1 y}
  let _ : Nonempty ↥(Icc a a') := ⟨⟨a,le_rfl,ha⟩⟩
  let _ : Nonempty ↥(Icc b' b) := ⟨⟨b',le_rfl,hb⟩⟩
  let v := TopologicalSpace.denseSeq ↥(Icc a a')
  let w := TopologicalSpace.denseSeq ↥(Icc b' b)
  let L (n : ℕ) := (Finset.range n).image fun i ↦ (v i).val
  let R (n : ℕ) := (Finset.range n).image fun i ↦ (w i).val
  let Z (n : ℕ) : Set Paths := {f | (∃ x ∈ L n, q < f 1 x) ∧ (∃ y ∈ R n, q < f 1 y) ∧ f ∈ G} ∩ D
  have vmem (n : ℕ) (x : ℝ) (hx : x ∈ L n) : x ∈ Icc a a' := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (v i).property
  have wmem (n : ℕ) (y : ℝ) (hy : y ∈ R n) : y ∈ Icc b' b := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact (w i).property
  have hCut (n : ℕ) : μ.toMeasure (Z n) ≤ ε := by
    let J := (↑(L n) : Set ℝ) × (↑(R n) : Set ℝ)
    let A (i : J) := localEntrance (L n) (R n) q U i.1.val i.2.val
    have hxy (i : J) : i.1.val < i.2.val :=
      ((vmem n _ i.1.property).2.trans_lt horder).trans_le (wmem n _ i.2.property).1
    have hData (i : J) := localEntrance_eq_exterior_preimage (L := L n) (R := R n) (q := q) (U := U) (hxy i)
    have mA (i : J) : MeasurableSet (A i) := by
      obtain ⟨E,mE,_,hE⟩ := hData i
      change MeasurableSet (localEntrance _ _ _ _ _ _)
      rw [hE]
      exact (measurable_kpzSecondRankExterior _ _) mE
    have hProb (i : J) : μ.toMeasure (A i ∩ D) ≤ ε * μ.toMeasure (A i) := by
      obtain ⟨E,mE,hGood,hE⟩ := hData i
      have h := hD i.1.val (vmem n _ i.1.property) i.2.val (wmem n _ i.2.property) E mE hGood
      change μ.toMeasure (localEntrance _ _ _ _ _ _ ∩ D) ≤ ε * μ.toMeasure (localEntrance _ _ _ _ _ _)
      simpa only [hE] using h
    have hSub : Z n ⊆ ⋃ i : J, A i ∩ D := by
      intro f hf
      let L₀ := (L n).filter (fun x ↦ q < f 1 x)
      let R₀ := (R n).filter (fun x ↦ q < f 1 x)
      have hL : L₀.Nonempty := by
        obtain ⟨x,hx,hq⟩ := hf.1.1
        exact ⟨x,Finset.mem_filter.mpr ⟨hx,hq⟩⟩
      have hR : R₀.Nonempty := by
        obtain ⟨y,hy,hq⟩ := hf.1.2.1
        exact ⟨y,Finset.mem_filter.mpr ⟨hy,hq⟩⟩
      have hLL := Finset.mem_filter.mp (Finset.min'_mem L₀ hL)
      have hRR := Finset.mem_filter.mp (Finset.max'_mem R₀ hR)
      refine mem_iUnion.mpr ⟨(⟨_,hLL.1⟩,⟨_,hRR.1⟩),⟨⟨⟨⟨hLL.2,?_⟩,⟨hRR.2,?_⟩⟩,?_⟩,hf.2⟩⟩
      · intro z hz hzl
        exact le_of_not_gt fun hq ↦ hzl.not_ge (Finset.min'_le L₀ z (Finset.mem_filter.mpr ⟨hz,hq⟩))
      · intro z hz hrz
        exact le_of_not_gt fun hq ↦ hrz.not_ge (Finset.le_max' R₀ z (Finset.mem_filter.mpr ⟨hz,hq⟩))
      · exact fun z hz ↦ hf.1.2.2 z
          ⟨(vmem n _ hLL.1).1.trans hz.1,hz.2.trans (wmem n _ hRR.1).2⟩
    have hDisj : Pairwise (fun i j ↦ Disjoint (A i) (A j)) := fun _ _ h ↦ localEntrance_disjoint h
    have hDisj' : Pairwise (fun i j ↦ Disjoint (A i ∩ D) (A j ∩ D)) :=
      fun i j h ↦ (hDisj h).mono inter_subset_left inter_subset_left
    refine (measure_mono hSub).trans ?_
    rw [measure_iUnion hDisj' (fun i ↦ (mA i).inter mD)]
    calc
      _ ≤ ∑' i, ε * μ.toMeasure (A i) := tsum_le_tsum hProb
      _ = ε * μ.toMeasure (⋃ i, A i) := by rw [ENNReal.tsum_mul_left,measure_iUnion hDisj mA]
      _ ≤ ε := mul_le_of_le_one_right' prob_le_one
  have hZmon : Monotone Z := by
    intro n m hnm f hf
    obtain ⟨⟨⟨x,hx,hqx⟩,⟨y,hy,hqy⟩,hg⟩,hd⟩ := hf
    refine ⟨⟨⟨x,?_,hqx⟩,⟨y,?_,hqy⟩,hg⟩,hd⟩
    · exact Finset.image_subset_image (Finset.range_mono hnm) hx
    · exact Finset.image_subset_image (Finset.range_mono hnm) hy
  have hCover : V ∩ W ∩ G ∩ D ⊆ ⋃ n, Z n := by
    intro f hf
    obtain ⟨x,hx,hqx⟩ := hf.1.1.1
    obtain ⟨y,hy,hqy⟩ := hf.1.1.2
    have hV : IsOpen {s : Icc a a' | q < f 1 s.val} :=
      isOpen_lt continuous_const ((f 1).continuous.comp continuous_subtypeVal)
    have hW : IsOpen {s : Icc b' b | q < f 1 s.val} :=
      isOpen_lt continuous_const ((f 1).continuous.comp continuous_subtypeVal)
    obtain ⟨_,hvm,⟨i,rfl⟩⟩ := (show Dense (range v) from TopologicalSpace.denseRange_denseSeq _).inter_open_nonempty _ hV ⟨⟨x,hx⟩,hqx⟩
    obtain ⟨_,hwm,⟨j,rfl⟩⟩ := (show Dense (range w) from TopologicalSpace.denseRange_denseSeq _).inter_open_nonempty _ hW ⟨⟨y,hy⟩,hqy⟩
    let n := max i j + 1
    refine mem_iUnion.mpr ⟨n,⟨⟨⟨(v i).val,?_,hvm⟩,⟨(w j).val,?_,hwm⟩,hf.1.2⟩,hf.2⟩⟩
    · exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left _ _)),rfl⟩
    · exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _)),rfl⟩
  have hInside : μ.toMeasure (V ∩ W ∩ G ∩ D) ≤ ε := by
    refine (measure_mono hCover).trans ?_
    rw [hZmon.measure_iUnion]
    exact iSup_le hCut
  have hSub : D ⊆ (Vᶜ ∪ Wᶜ ∪ Gᶜ) ∪ (V ∩ W ∩ G ∩ D) := by
    intro f hf
    by_cases hV : f ∈ V
    · by_cases hW : f ∈ W
      · by_cases hG : f ∈ G
        · exact Or.inr ⟨⟨⟨hV,hW⟩,hG⟩,hf⟩
        · exact Or.inl (Or.inr hG)
      · exact Or.inl (Or.inl (Or.inr hW))
    · exact Or.inl (Or.inl (Or.inl hV))
  have eV : Vᶜ = {f | ∀ x ∈ Icc a a', f 1 x ≤ q} := by ext f; simp [V,not_lt]
  have eW : Wᶜ = {f | ∀ y ∈ Icc b' b, f 1 y ≤ q} := by ext f; simp [W,not_lt]
  have eG : Gᶜ = {f | ∃ z ∈ Icc a b, f 0 z < U} := by ext f; simp [G,not_le,and_assoc]
  have h := (measure_mono hSub).trans ((measure_union_le ..).trans
    (add_le_add ((measure_union_le ..).trans (add_le_add (measure_union_le ..) le_rfl)) hInside))
  rwa [eV,eW,eG] at h

end HalfSpaceKPZ.Polymer

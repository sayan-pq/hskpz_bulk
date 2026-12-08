import AggarwalHuang.BoundaryRecentering
import SixVertexJams.BrownianCompactInterval
import Mathlib.MeasureTheory.Measure.MeasureSpace

/-!
# The comparison interval from two high endpoints

Section 6.4 selects a pair of exterior endpoints on opposite sides of a
central interval. Finite grids allow this selection to be made using
exterior events for deterministic resampling intervals. The probability
bound is uniform in the size of the grids.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory TopologicalSpace
open SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

/-- Height of the parabola lowered by a constant. -/
def parabolicFloor (d t : ℝ) : ℝ := -(t ^ 2 / Real.sqrt 2) - d

theorem continuous_parabolicFloor (d : ℝ) : Continuous (parabolicFloor d) := by
  unfold parabolicFloor
  fun_prop

private theorem reference_chord_eq {a b t d : ℝ} (hab : a < b) :
    (b - t) / (b - a) * parabolicFloor d a + (t - a) / (b - a) * parabolicFloor d b =
      parabolicFloor d t - (b-t)*(t-a) / Real.sqrt 2 := by
  unfold parabolicFloor
  have h₁ : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have h₂ : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : 0 < (2:ℝ))).ne'
  field_simp [h₁,h₂]
  ring

private theorem parabolic_chord_loss_le {a b t r : ℝ}
    (ha : a ≤ t) (hb : t ≤ b) (hLen : b-a ≤ 48*r) :
    (b-t)*(t-a) / Real.sqrt 2 ≤ 408*r^2 := by
  have hSqrt : (24 / 17 : ℝ) ≤ Real.sqrt 2 := by
    rw [← sq_le_sq₀ (by norm_num : 0 ≤ (24/17 : ℝ)) (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
    norm_num
  have hLenSq : (b-a)^2 ≤ (48*r)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr (ha.trans hb)) hLen 2
  have hProd : (b-t)*(t-a) ≤ 576*r^2 := by
    nlinarith only [hLenSq, sq_nonneg ((b-t)-(t-a))]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : 0 < (2:ℝ)))).mpr
  exact hProd.trans (by
    have h := mul_le_mul_of_nonneg_left hSqrt (show 0 ≤ 408*r^2 by positivity)
    nlinarith only [h])

private theorem reference_bridge_deviation_le {a b r : ℝ} (hab : a ≤ b) (hr : 0 ≤ r)
    (hLen : b-a ≤ 48*r) :
    Real.sqrt (b-a) * ((31 / 10 : ℝ) * Real.sqrt (r^3)) ≤ 22*r^2 := by
  rw [← sq_le_sq₀ (by positivity : 0 ≤ Real.sqrt (b-a) * ((31 / 10 : ℝ) * Real.sqrt (r^3)))
    (by positivity : 0 ≤ 22*r^2)]
  rw [mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab), Real.sq_sqrt (pow_nonneg hr _)]
  have hProd := mul_le_mul_of_nonneg_right hLen (pow_nonneg hr 3)
  have hScaled := mul_le_mul_of_nonneg_left hProd (show 0 ≤ (31/10:ℝ)^2 by norm_num)
  nlinarith only [hScaled, pow_nonneg hr 4]

/-- The (450r^2) floor in Lemma 6.5 lies below the interpolated
(20r^2) endpoint floor minus the allowed bridge deviation. Here
(r = k^{1/3}) and the interval has length at most (48r). -/
theorem lowPointInterval_reference_floor {a b t r : ℝ} (hab : a < b) (hr : 0 ≤ r)
    (ha : a ≤ t) (hb : t ≤ b) (hLen : b-a ≤ 48*r) :
    parabolicFloor (450*r^2) t ≤
      (b-t)/(b-a) * parabolicFloor (20*r^2) a +
      (t-a)/(b-a) * parabolicFloor (20*r^2) b -
      Real.sqrt (b-a) * ((31/10 : ℝ) * Real.sqrt (r^3)) := by
  rw [reference_chord_eq hab]
  have hChord := parabolic_chord_loss_le ha hb hLen
  have hDeviation := reference_bridge_deviation_le hab.le hr hLen
  unfold parabolicFloor
  linarith only [hChord,hDeviation]

/-- A strict endpoint hit above the comparison floor. -/
def bottomAboveFloor (m : ℕ) (d t : ℝ) : Set Ensemble :=
  {L | parabolicFloor d t < L m t}

/-- A strict excursion below a floor somewhere in the comparison window. -/
def bottomBelowFloorOn (m : ℕ) (d : ℝ) (D : Set ℝ) : Set Ensemble :=
  {L | ∃ t ∈ D, L m t < parabolicFloor d t}

/-- The same central excursion stated for a resampled unit-time block. -/
def blockBottomBelowFloorOn (m : ℕ) (a b d : ℝ) (D : Set ℝ) : Set (Block m) :=
  {Z | ∃ u : UnitTime, physicalTime a b u ∈ D ∧ Z (Fin.last m) u <
    parabolicFloor d (physicalTime a b u)}

theorem measurableSet_blockBottomBelowFloorOn (m : ℕ) (a b d : ℝ) (D : Set ℝ) :
    MeasurableSet (blockBottomBelowFloorOn m a b d D) := by
  have hEq : (blockBottomBelowFloorOn m a b d D)ᶜ =
      ⋂ u ∈ physicalTime a b ⁻¹' D,
        {Z : Block m | parabolicFloor d (physicalTime a b u) ≤ Z (Fin.last m) u} := by
    ext Z
    simp only [blockBottomBelowFloorOn, mem_compl_iff, mem_setOf_eq, not_exists,
      not_and, not_lt, mem_iInter, mem_preimage]
  apply MeasurableSet.of_compl
  rw [hEq]
  apply IsClosed.measurableSet
  refine isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_le continuous_const ?_
  exact (continuous_eval_const u).comp (continuous_apply (Fin.last m))

theorem bottomBelowFloorOn_eq_extractBlock_preimage {m : ℕ} {a b d : ℝ} {D : Set ℝ}
    (hab : a < b) (hD : D ⊆ Icc a b) :
    bottomBelowFloorOn m d D = extractBlock a b 0 m ⁻¹' blockBottomBelowFloorOn m a b d D := by
  ext L
  constructor
  · rintro ⟨t, ht, hlt⟩
    let u := unitTimeOfInterval a b hab ⟨t, hD ht⟩
    have hTime : physicalTime a b u = t := by
      rw [physicalTime_apply, unitTimeOfInterval_val]
      field_simp [ne_of_gt (sub_pos.mpr hab)]
      ring
    refine ⟨u, hTime.symm ▸ ht, ?_⟩
    simpa [extractBlock, hTime] using hlt
  · rintro ⟨u, hu, hlt⟩
    exact ⟨physicalTime a b u, hu, by simpa [extractBlock] using hlt⟩

/-- Choose the first grid hit from the left and the last grid hit
from the right. Their selection tests only exterior evaluations. -/
def endpointHitCell (m : ℕ) (dLeft dRight : ℝ) (left right : Finset ℝ) (a b : ℝ) : Set Ensemble :=
  bottomAboveFloor m dLeft a ∩ (bottomAboveFloor m dRight b ∩
    ((⋂ t ∈ left, if t < a then (bottomAboveFloor m dLeft t)ᶜ else univ) ∩
      ⋂ t ∈ right, if b < t then (bottomAboveFloor m dRight t)ᶜ else univ))

theorem measurableSet_endpointHitCell (m : ℕ) (dLeft dRight : ℝ) (left right : Finset ℝ)
    (a b : ℝ) :
    MeasurableSet[exteriorSigma 0 m a b] (endpointHitCell m dLeft dRight left right a b) := by
  classical
  letI : MeasurableSpace Ensemble := exteriorSigma 0 m a b
  have hM (d t : ℝ) (ht : t ≤ a ∨ b ≤ t) : MeasurableSet (bottomAboveFloor m d t) := by
    apply measurableSet_lt (measurable_const (a := parabolicFloor d t))
    apply measurable_eval_exterior 0 m m a b t
    rintro ⟨_, hl, hu⟩
    rcases ht with hLeft | hRight
    · exact (not_lt_of_ge hLeft) hl
    · exact (not_lt_of_ge hRight) hu
  unfold endpointHitCell
  refine (hM dLeft a (Or.inl le_rfl)).inter ((hM dRight b (Or.inr le_rfl)).inter (MeasurableSet.inter ?_ ?_))
  · apply MeasurableSet.biInter (Finset.countable_toSet _)
    intro t _
    split
    · rename_i h
      exact (hM dLeft t (Or.inl h.le)).compl
    · exact MeasurableSet.univ
  · apply MeasurableSet.biInter (Finset.countable_toSet _)
    intro t _
    split
    · rename_i h
      exact (hM dRight t (Or.inr h.le)).compl
    · exact MeasurableSet.univ

private theorem endpointHitCell_left_excluded {m : ℕ} {dLeft dRight : ℝ} {left right : Finset ℝ}
    {a b t : ℝ} {L : Ensemble} (h : L ∈ endpointHitCell m dLeft dRight left right a b)
    (ht : t ∈ left) (hLt : t < a) : L ∉ bottomAboveFloor m dLeft t := by
  have := mem_iInter.mp (mem_iInter.mp h.2.2.1 t) ht
  simpa only [if_pos hLt, mem_compl_iff] using this

private theorem endpointHitCell_right_excluded {m : ℕ} {dLeft dRight : ℝ} {left right : Finset ℝ}
    {a b t : ℝ} {L : Ensemble} (h : L ∈ endpointHitCell m dLeft dRight left right a b)
    (ht : t ∈ right) (hLt : b < t) : L ∉ bottomAboveFloor m dRight t := by
  have := mem_iInter.mp (mem_iInter.mp h.2.2.2 t) ht
  simpa only [if_pos hLt, mem_compl_iff] using this

private theorem disjoint_endpointHitCell {m : ℕ} {dLeft dRight : ℝ} {left right : Finset ℝ} :
    Pairwise (fun s t : ↥(left.product right) =>
      Disjoint (endpointHitCell m dLeft dRight left right s.val.1 s.val.2)
        (endpointHitCell m dLeft dRight left right t.val.1 t.val.2)) := by
  intro s t hne
  apply disjoint_left.mpr
  intro L hS hT
  apply hne
  apply Subtype.ext
  apply Prod.ext
  · have hSL := (Finset.mem_product.mp s.property).1
    have hTL := (Finset.mem_product.mp t.property).1
    exact le_antisymm
      (le_of_not_gt fun hLt => endpointHitCell_left_excluded hS hTL hLt hT.1)
      (le_of_not_gt fun hLt => endpointHitCell_left_excluded hT hSL hLt hS.1)
  · have hSR := (Finset.mem_product.mp s.property).2
    have hTR := (Finset.mem_product.mp t.property).2
    exact le_antisymm
      (le_of_not_gt fun hLt => endpointHitCell_right_excluded hT hSR hLt hS.2.1)
      (le_of_not_gt fun hLt => endpointHitCell_right_excluded hS hTR hLt hT.2.1)

private theorem exists_endpointHitCell {m : ℕ} {dLeft dRight : ℝ} {left right : Finset ℝ} {L : Ensemble}
    (hL : ∃ t ∈ left, L ∈ bottomAboveFloor m dLeft t)
    (hR : ∃ t ∈ right, L ∈ bottomAboveFloor m dRight t) :
    ∃ s : ↥(left.product right), L ∈ endpointHitCell m dLeft dRight left right s.val.1 s.val.2 := by
  classical
  let hitsL := left.filter fun t => L ∈ bottomAboveFloor m dLeft t
  let hitsR := right.filter fun t => L ∈ bottomAboveFloor m dRight t
  obtain ⟨a₀, ha₀, hA₀⟩ := hL
  obtain ⟨b₀, hb₀, hB₀⟩ := hR
  let a := hitsL.min' ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, hA₀⟩⟩
  let b := hitsR.max' ⟨b₀, Finset.mem_filter.mpr ⟨hb₀, hB₀⟩⟩
  have hAM : a ∈ hitsL := Finset.min'_mem _ _
  have hBM : b ∈ hitsR := Finset.max'_mem _ _
  obtain ⟨ha, hA⟩ := Finset.mem_filter.mp hAM
  obtain ⟨hb, hB⟩ := Finset.mem_filter.mp hBM
  refine ⟨⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩⟩, hA, hB, ?_, ?_⟩
  · apply mem_iInter.mpr
    intro t
    apply mem_iInter.mpr
    intro ht
    split
    · rename_i hLt
      exact fun hHit => (not_le_of_gt hLt) (Finset.min'_le hitsL t (Finset.mem_filter.mpr ⟨ht,hHit⟩))
    · exact mem_univ _
  · apply mem_iInter.mpr
    intro t
    apply mem_iInter.mpr
    intro ht
    split
    · rename_i hLt
      exact fun hHit => (not_le_of_gt hLt) (Finset.le_max' hitsR t (Finset.mem_filter.mpr ⟨ht,hHit⟩))
    · exact mem_univ _

/-- A uniform deterministic-interval Gibbs bound also bounds the event
selected by the first and last hits on arbitrary finite grids. -/
theorem measure_with_gridHits_le {μ : Measure Ensemble}
    [IsProbabilityMeasure μ] (hGibbs : HasBrownianGibbs 1 μ)
    {m : ℕ} {dLeft dRight : ℝ} {B : Set Ensemble} {q : ℝ≥0∞}
    {F : ℝ → ℝ → Set (Block m)}
    (left right : Finset ℝ)
    (hSep : ∀ a ∈ left, ∀ b ∈ right, a < b)
    (hF : ∀ a ∈ left, ∀ b ∈ right, MeasurableSet (F a b))
    (hPreimage : ∀ a ∈ left, ∀ b ∈ right, B ⊆ extractBlock a b 0 m ⁻¹' F a b)
    (hKernel : ∀ a ∈ left, ∀ b ∈ right, ∀ᵐ L ∂μ,
      L ∈ bottomAboveFloor m dLeft a → L ∈ bottomAboveFloor m dRight b →
      avoidanceBlockMeasure 1 a b 0 m L (F a b) ≤ q) :
    μ {L | L ∈ B ∧ (∃ a ∈ left, L ∈ bottomAboveFloor m dLeft a) ∧
      (∃ b ∈ right, L ∈ bottomAboveFloor m dRight b)} ≤ q := by
  classical
  let I := ↥(left.product right)
  let M (s : I) := endpointHitCell m dLeft dRight left right s.val.1 s.val.2
  have hM' (s : I) : MeasurableSet (M s) :=
    exteriorSigma_le _ _ _ _ _ (measurableSet_endpointHitCell _ _ _ _ _ _ _)
  have hSub : {L | L ∈ B ∧ (∃ a ∈ left, L ∈ bottomAboveFloor m dLeft a) ∧
      (∃ b ∈ right, L ∈ bottomAboveFloor m dRight b)} ⊆ ⋃ s : I, M s ∩ B := by
    rintro L ⟨hB,hLeft,hRight⟩
    obtain ⟨s, hs⟩ := exists_endpointHitCell hLeft hRight
    exact mem_iUnion.mpr ⟨s,hs,hB⟩
  have hEach (s : I) : μ (M s ∩ B) ≤ q * μ (M s) := by
    let a := s.val.1
    let b := s.val.2
    have ha : a ∈ left := (Finset.mem_product.mp s.property).1
    have hb : b ∈ right := (Finset.mem_product.mp s.property).2
    have hab := hSep a ha b hb
    have hM : MeasurableSet[exteriorSigma 0 m a b] (M s) :=
      measurableSet_endpointHitCell _ _ _ _ _ _ _
    have hLe : μ (M s ∩ B) ≤ μ (M s ∩ (extractBlock a b 0 m ⁻¹' F a b)) :=
      measure_mono (inter_subset_inter_right _ (hPreimage a ha b hb))
    refine hLe.trans ?_
    rw [((hGibbs.2.2 a b 0 m hab).2 (F a b) (hF a ha b hb)).2 (M s) hM]
    have hAE : ∀ᵐ L ∂μ.restrict (M s), avoidanceBlockMeasure 1 a b 0 m L (F a b) ≤ q := by
      filter_upwards [ae_restrict_of_ae (hKernel a ha b hb), ae_restrict_mem (hM' s)] with L hK hL
      exact hK hL.1 hL.2.1
    exact (lintegral_mono_ae hAE).trans_eq (setLIntegral_const _ _)
  have hDis : Pairwise (fun s t : I => Disjoint (M s) (M t)) := disjoint_endpointHitCell
  calc
    _ ≤ μ (⋃ s : I, M s ∩ B) := measure_mono hSub
    _ ≤ ∑ s : I, μ (M s ∩ B) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ s : I, q * μ (M s) := Finset.sum_le_sum fun s _ => hEach s
    _ = q * μ (⋃ s : I, M s) := by
      rw [← Finset.mul_sum, measure_iUnion hDis hM', tsum_fintype]
    _ ≤ q := by simpa only [mul_one] using mul_le_mul_right (prob_le_one (s := ⋃ s : I, M s)) q

private theorem exists_dense_endpoint_sequence (D : Set ℝ) (hD : D.Nonempty) :
    ∃ t : ℕ → ℝ, (∀ n, t n ∈ D) ∧ D ⊆ closure (range t) := by
  obtain ⟨K, hKD, hKCnt, hDcl⟩ :=
    (IsSeparable.of_separableSpace D).exists_countable_dense_subset
  have hK : K.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, closure_empty] at hDcl
    obtain ⟨x,hx⟩ := hD
    exact hDcl hx
  letI : Nonempty ↥K := hK.to_subtype
  letI : Countable ↥K := hKCnt.to_subtype
  obtain ⟨g, hg⟩ := exists_surjective_nat ↥K
  let t (n : ℕ) := (g n).val
  have hRange : range t = K := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact (g n).property
    · intro hx
      obtain ⟨n,hn⟩ := hg ⟨x,hx⟩
      exact ⟨n, congrArg Subtype.val hn⟩
  exact ⟨t, fun n => hKD (g n).property, by rwa [hRange]⟩

private theorem exists_hit_of_dense_sequence {m : ℕ} {d : ℝ} {D : Set ℝ} {t : ℕ → ℝ}
    (hdense : D ⊆ closure (range t)) {L : Ensemble}
    (hHit : ∃ x ∈ D, L ∈ bottomAboveFloor m d x) :
    ∃ n, L ∈ bottomAboveFloor m d (t n) := by
  obtain ⟨x,hx,h⟩ := hHit
  have hOpen : IsOpen {y : ℝ | L ∈ bottomAboveFloor m d y} :=
    isOpen_lt (continuous_parabolicFloor d) (L m).continuous
  obtain ⟨y,hy,⟨n,rfl⟩⟩ := mem_closure_iff.mp (hdense hx) _ hOpen h
  exact ⟨n,hy⟩

/-- Strict side hits can be detected on dense numerical grids. The
resampling tests are allowed to depend on the selected endpoints. -/
theorem measure_with_sideHits_le {μ : Measure Ensemble}
    [IsProbabilityMeasure μ] (hGibbs : HasBrownianGibbs 1 μ)
    {m : ℕ} {dLeft dRight : ℝ} {DLeft DRight : Set ℝ} {B : Set Ensemble} {q : ℝ≥0∞}
    {F : ℝ → ℝ → Set (Block m)}
    (hLeft : DLeft.Nonempty) (hRight : DRight.Nonempty)
    (hSep : ∀ a ∈ DLeft, ∀ b ∈ DRight, a < b)
    (hF : ∀ a ∈ DLeft, ∀ b ∈ DRight, MeasurableSet (F a b))
    (hPreimage : ∀ a ∈ DLeft, ∀ b ∈ DRight, B ⊆ extractBlock a b 0 m ⁻¹' F a b)
    (hKernel : ∀ a ∈ DLeft, ∀ b ∈ DRight, ∀ᵐ L ∂μ,
      L ∈ bottomAboveFloor m dLeft a → L ∈ bottomAboveFloor m dRight b →
      avoidanceBlockMeasure 1 a b 0 m L (F a b) ≤ q) :
    μ {L | L ∈ B ∧ (∃ a ∈ DLeft, L ∈ bottomAboveFloor m dLeft a) ∧
      (∃ b ∈ DRight, L ∈ bottomAboveFloor m dRight b)} ≤ q := by
  classical
  obtain ⟨a, hA, hADense⟩ := exists_dense_endpoint_sequence DLeft hLeft
  obtain ⟨b, hB, hBDense⟩ := exists_dense_endpoint_sequence DRight hRight
  let A (n : ℕ) := (Finset.range n).image a
  let R (n : ℕ) := (Finset.range n).image b
  let E (n : ℕ) : Set Ensemble := {L | L ∈ B ∧
    (∃ t ∈ A n, L ∈ bottomAboveFloor m dLeft t) ∧
    (∃ t ∈ R n, L ∈ bottomAboveFloor m dRight t)}
  have hMono : Monotone E := by
    intro i j hij L hE
    obtain ⟨hLow,⟨x,hx,hA⟩,⟨y,hy,hB⟩⟩ := hE
    have hL : A i ⊆ A j := Finset.image_subset_image (Finset.range_mono hij)
    have hR : R i ⊆ R j := Finset.image_subset_image (Finset.range_mono hij)
    exact ⟨hLow,⟨x,hL hx,hA⟩,⟨y,hR hy,hB⟩⟩
  have hSub : {L | L ∈ B ∧
      (∃ a ∈ DLeft, L ∈ bottomAboveFloor m dLeft a) ∧
      (∃ b ∈ DRight, L ∈ bottomAboveFloor m dRight b)} ⊆ ⋃ n, E n := by
    rintro L ⟨hLow,hLA,hLB⟩
    obtain ⟨i,hi⟩ := exists_hit_of_dense_sequence hADense hLA
    obtain ⟨j,hj⟩ := exists_hit_of_dense_sequence hBDense hLB
    let n := max i j + 1
    have hi' : i ∈ Finset.range n := Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left _ _))
    have hj' : j ∈ Finset.range n := Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _))
    exact mem_iUnion.mpr ⟨n,hLow,⟨a i,Finset.mem_image_of_mem _ hi',hi⟩,
      ⟨b j,Finset.mem_image_of_mem _ hj',hj⟩⟩
  have hBound (n : ℕ) : μ (E n) ≤ q := by
    have hAL {x : ℝ} (hx : x ∈ A n) : x ∈ DLeft := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact hA i
    have hBR {y : ℝ} (hy : y ∈ R n) : y ∈ DRight := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact hB i
    exact measure_with_gridHits_le hGibbs (A n) (R n)
      (fun x hx y hy => hSep x (hAL hx) y (hBR hy))
      (fun x hx y hy => hF x (hAL hx) y (hBR hy))
      (fun x hx y hy => hPreimage x (hAL hx) y (hBR hy))
      (fun x hx y hy => hKernel x (hAL hx) y (hBR hy))
  exact (measure_mono hSub).trans
    (le_of_tendsto (tendsto_measure_iUnion_atTop hMono) (Eventually.of_forall hBound))


/-- Apply the deterministic-interval Gibbs bound when each endpoint is
only known to exist somewhere in its side window. Continuity permits
strict hits to be detected along dense numerical grids. -/
theorem measure_bottomBelowFloorOn_with_sideHits_le {μ : Measure Ensemble}
    [IsProbabilityMeasure μ] (hGibbs : HasBrownianGibbs 1 μ)
    {m : ℕ} {dSide dCentral : ℝ} {DLeft D DRight : Set ℝ} {q : ℝ≥0∞}
    (hLeft : DLeft.Nonempty) (hRight : DRight.Nonempty)
    (hSep : ∀ a ∈ DLeft, ∀ b ∈ DRight, a < b ∧ D ⊆ Icc a b)
    (hKernel : ∀ a ∈ DLeft, ∀ b ∈ DRight, ∀ᵐ L ∂μ,
      L ∈ bottomAboveFloor m dSide a → L ∈ bottomAboveFloor m dSide b →
      avoidanceBlockMeasure 1 a b 0 m L (blockBottomBelowFloorOn m a b dCentral D) ≤ q) :
    μ {L | L ∈ bottomBelowFloorOn m dCentral D ∧
      (∃ a ∈ DLeft, L ∈ bottomAboveFloor m dSide a) ∧
      (∃ b ∈ DRight, L ∈ bottomAboveFloor m dSide b)} ≤ q := by
  apply measure_with_sideHits_le hGibbs hLeft hRight
    (fun a ha b hb => (hSep a ha b hb).1)
    (fun a _ b _ => measurableSet_blockBottomBelowFloorOn m a b dCentral D)
  · intro a ha b hb
    obtain ⟨hab,hD⟩ := hSep a ha b hb
    exact (bottomBelowFloorOn_eq_extractBlock_preimage hab hD).subset
  · exact hKernel

end

end AggarwalHuang

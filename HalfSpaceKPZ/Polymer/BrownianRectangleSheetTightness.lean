module

public import HalfSpaceKPZ.Polymer.BrownianRectangleSheetLaw
public import HalfSpaceKPZ.Polymer.CompactOpenChartTightness
public import HalfSpaceKPZ.Polymer.FinitePrefixTail
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Compact-open tightness of Brownian rectangles from boundary paths -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private def intervalOscillationEvent (R δ r : ℝ) : Set C(ℝ,ℝ) :=
  {f | ∃ x ∈ Icc (-R) R, ∃ y ∈ Icc (-R) R, dist x y ≤ δ ∧ r ≤ |f x-f y|}

private theorem isClosed_intervalOscillationEvent (R δ r : ℝ) :
    IsClosed (intervalOscillationEvent R δ r) := by
  let I := Icc (-R) R
  let _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let Q := I × I
  let A : Set (Q × C(ℝ,ℝ)) := {p | dist p.1.1.val p.1.2.val ≤ δ ∧
    r ≤ |p.2 p.1.1.val-p.2 p.1.2.val|}
  have hA : Prod.snd '' A = intervalOscillationEvent R δ r := by
    ext f
    constructor
    · rintro ⟨⟨⟨x,y⟩,g⟩,hg,rfl⟩
      exact ⟨x,x.property,y,y.property,hg⟩
    · rintro ⟨x,hx,y,hy,h⟩
      let p : Q × C(ℝ,ℝ) := ((⟨x,hx⟩,⟨y,hy⟩),f)
      exact ⟨p,show dist x y ≤ δ ∧ r ≤ |f x-f y| from h,rfl⟩
  rw [← hA]
  apply isClosedMap_snd_of_compactSpace
  have cy : Continuous (fun p : (I × I) × C(ℝ,ℝ) ↦ p.1.1.val) := by fun_prop
  have cz : Continuous (fun p : (I × I) × C(ℝ,ℝ) ↦ p.1.2.val) := by fun_prop
  exact (isClosed_le (cy.dist cz) continuous_const).inter
    (isClosed_le continuous_const
      (((continuous_eval.comp (continuous_snd.prodMk cy)).sub
        (continuous_eval.comp (continuous_snd.prodMk cz))).abs))

private def shrinkingRectangleModulus (j : ℕ) : ℝ := (1/2:ℝ)^j

private theorem shrinkingRectangleModulus_pos (j : ℕ) : 0 < shrinkingRectangleModulus j := by
  unfold shrinkingRectangleModulus
  positivity

private theorem shrinkingRectangleModulus_anti : Antitone shrinkingRectangleModulus :=
  fun _ _ h ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) h

private theorem tendsto_shrinkingRectangleModulus : Tendsto shrinkingRectangleModulus atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem exists_eventually_intervalOscillationBound
    {νs : ℕ → ProbabilityMeasure C(ℝ,ℝ)} {ν : ProbabilityMeasure C(ℝ,ℝ)}
    (hν : Tendsto νs atTop (𝓝 ν)) (R : ℝ) {r : ℝ} (hr : 0 < r)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ j, ∀ᶠ n in atTop, (νs n).toMeasure (intervalOscillationEvent R (shrinkingRectangleModulus j) r) ≤ ε := by
  let E (j : ℕ) := intervalOscillationEvent R (shrinkingRectangleModulus j) r
  have cE (j : ℕ) : IsClosed (E j) := isClosed_intervalOscillationEvent ..
  have ha : Antitone E := by
    intro j k hjk f hf
    obtain ⟨x,hx,y,hy,hd,h⟩ := hf
    exact ⟨x,hx,y,hy,hd.trans (shrinkingRectangleModulus_anti hjk),h⟩
  have h0 : (⋂ j, E j) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro f hf
    have hc := isCompact_Icc.uniformContinuousOn_of_continuous (f.continuous.continuousOn (s := Icc (-R) R))
    obtain ⟨δ,hδ,hU⟩ := Metric.uniformContinuousOn_iff.mp hc r hr
    obtain ⟨j,hj⟩ := (tendsto_shrinkingRectangleModulus.eventually_lt_const hδ).exists
    obtain ⟨x,hx,y,hy,hd,h⟩ := mem_iInter.mp hf j
    have hh := hU x hx y hy (hd.trans_lt hj)
    rw [Real.dist_eq] at hh
    exact (not_lt_of_ge h) hh
  have hT := tendsto_measure_iInter_atTop (μ := ν.toMeasure)
    (fun j ↦ (cE j).measurableSet.nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩
  rw [h0,measure_empty] at hT
  obtain ⟨j,hj⟩ := (hT.eventually_lt_const hε).exists
  refine ⟨j,?_⟩
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hν (cE j)
  exact (eventually_lt_of_limsup_lt (h.trans_lt hj)).mono fun _ hn ↦ hn.le

private theorem rectangleVertical_abs_sub_le (F : ℝ × ℝ → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (h : ∀ x₁ ∈ Icc (-R) R, ∀ x₂ ∈ Icc (-R) R, ∀ y₁ ∈ Icc (-R) R, ∀ y₂ ∈ Icc (-R) R,
      x₁ ≤ x₂ → y₁ ≤ y₂ → F (x₁,y₂)+F (x₂,y₁) ≤ F (x₁,y₁)+F (x₂,y₂))
    {x y z : ℝ} (hx : x ∈ Icc (-R) R) (hy : y ∈ Icc (-R) R) (hz : z ∈ Icc (-R) R) :
    |F (x,y)-F (x,z)| ≤ max |F (-R,y)-F (-R,z)| |F (R,y)-F (R,z)| := by
  have hw {a b : ℝ} (ha : a ∈ Icc (-R) R) (hb : b ∈ Icc (-R) R) (hab : a ≤ b) :
      |F (x,b)-F (x,a)| ≤ max |F (-R,b)-F (-R,a)| |F (R,b)-F (R,a)| := by
    have h₀ := h (-R) ⟨le_rfl,by linarith only [hR]⟩ x hx a ha b hb hx.1 hab
    have h₁ := h x hx R ⟨by linarith only [hR],le_rfl⟩ a ha b hb hx.2 hab
    have hl := le_max_left (|F (-R,b)-F (-R,a)|) (|F (R,b)-F (R,a)|)
    have hr := le_max_right (|F (-R,b)-F (-R,a)|) (|F (R,b)-F (R,a)|)
    exact abs_le.mpr ⟨by linarith only [h₀, neg_abs_le (F (-R,b)-F (-R,a)), hl],
      by linarith only [h₁, le_abs_self (F (R,b)-F (R,a)), hr]⟩
  rcases le_total y z with h'|h'
  · simpa only [abs_sub_comm (F (x,z)),abs_sub_comm (F (-R,z)),abs_sub_comm (F (R,z))] using hw hy hz h'
  · exact hw hz hy h'

private theorem rectangleHorizontal_abs_sub_le (F : ℝ × ℝ → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (h : ∀ x₁ ∈ Icc (-R) R, ∀ x₂ ∈ Icc (-R) R, ∀ y₁ ∈ Icc (-R) R, ∀ y₂ ∈ Icc (-R) R,
      x₁ ≤ x₂ → y₁ ≤ y₂ → F (x₁,y₂)+F (x₂,y₁) ≤ F (x₁,y₁)+F (x₂,y₂))
    {y x z : ℝ} (hy : y ∈ Icc (-R) R) (hx : x ∈ Icc (-R) R) (hz : z ∈ Icc (-R) R) :
    |F (x,y)-F (z,y)| ≤ max |F (x,-R)-F (z,-R)| |F (x,R)-F (z,R)| := by
  apply rectangleVertical_abs_sub_le (F ∘ Prod.swap) R hR _ hy hx hz
  intro y₁ hy₁ y₂ hy₂ x₁ hx₁ x₂ hx₂ hy hx
  simpa only [Prod.swap_prod_mk,Function.comp_apply, add_comm (F (x₂,y₁))] using
    h x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hx hy

private abbrev UnitSquare := Icc (0:ℝ) 1 × Icc (0:ℝ) 1

private def rectangleChart (m : ℕ) : C(UnitSquare,ℝ×ℝ) :=
  let R : ℝ := (m:ℝ)+1
  ⟨fun p ↦ (2*R*p.1.val-R,2*R*p.2.val-R), by
    exact (((continuous_subtypeVal.comp continuous_fst).const_mul _).sub continuous_const).prodMk
      (((continuous_subtypeVal.comp continuous_snd).const_mul _).sub continuous_const)⟩

private theorem rectangleChart_injective (m : ℕ) : Function.Injective (rectangleChart m) := by
  intro p q h
  let R : ℝ := (m:ℝ)+1
  have hR : 0 < R := by unfold R; positivity
  change (2*R*p.1.val-R,2*R*p.2.val-R) = (2*R*q.1.val-R,2*R*q.2.val-R) at h
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · have he := (Prod.mk.inj h).1
    have hp : (2*R)*p.1.val = (2*R)*q.1.val := by linarith only [he]
    exact (mul_right_inj' (by positivity : 2*R ≠ 0)).mp hp
  · have he := (Prod.mk.inj h).2
    have hp : (2*R)*p.2.val = (2*R)*q.2.val := by linarith only [he]
    exact (mul_right_inj' (by positivity : 2*R ≠ 0)).mp hp

private theorem rectangleChart_mem (m : ℕ) (u : UnitSquare) :
    (rectangleChart m u).1 ∈ Icc (-((m:ℝ)+1)) ((m:ℝ)+1) ∧
    (rectangleChart m u).2 ∈ Icc (-((m:ℝ)+1)) ((m:ℝ)+1) := by
  let R : ℝ := (m:ℝ)+1
  have hR : 0 ≤ 2*R := by unfold R; positivity
  have h (z : Icc (0:ℝ) 1) : 2*R*z.val-R ∈ Icc (-R) R := by
    refine ⟨?_,?_⟩
    · linarith only [mul_nonneg hR z.property.1]
    · linarith only [mul_le_mul_of_nonneg_left z.property.2 hR]
  exact ⟨h u.1,h u.2⟩

private theorem rectangleChart_dist (m : ℕ) (u v : UnitSquare) :
    dist (rectangleChart m u).1 (rectangleChart m v).1 ≤ 2*((m:ℝ)+1)*dist u v ∧
    dist (rectangleChart m u).2 (rectangleChart m v).2 ≤ 2*((m:ℝ)+1)*dist u v := by
  let R : ℝ := (m:ℝ)+1
  have hR : 0 ≤ 2*R := by unfold R; positivity
  have h (p q : Icc (0:ℝ) 1) :
      dist (2*R*p.val-R) (2*R*q.val-R) = 2*R*dist p q := by
    rw [Real.dist_eq,show 2*R*p.val-R-(2*R*q.val-R) = 2*R*(p.val-q.val) by ring,
      abs_mul,abs_of_nonneg hR]
    rfl
  exact ⟨(h u.1 v.1).trans_le (mul_le_mul_of_nonneg_left (le_max_left _ _) hR),
    (h u.2 v.2).trans_le (mul_le_mul_of_nonneg_left (le_max_right _ _) hR)⟩

private theorem rectangleChart_cover (w : ℝ × ℝ) : ∃ m, range (rectangleChart m) ∈ 𝓝 w := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max |w.1| |w.2|)
  let R : ℝ := (m:ℝ)+1
  have hR : 0 < 2*R := by unfold R; positivity
  have hw₁ : |w.1| < R := (le_max_left _ _).trans_lt (hm.trans (lt_add_one _))
  have hw₂ : |w.2| < R := (le_max_right _ _).trans_lt (hm.trans (lt_add_one _))
  refine ⟨m,?_⟩
  apply Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨abs_lt.mp hw₁,abs_lt.mp hw₂⟩)
  intro p hp
  have h (z : ℝ) (hz : z ∈ Ioo (-R) R) : (z+R)/(2*R) ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (by linarith [hz.1]) hR.le, (div_le_one hR).mpr ?_⟩
    linarith [hz.2]
  let u : UnitSquare := (⟨_,h p.1 hp.1⟩,⟨_,h p.2 hp.2⟩)
  refine ⟨u,Prod.ext ?_ ?_⟩
  · change 2*R*((p.1+R)/(2*R))-R = p.1
    rw [mul_div_cancel₀ _ hR.ne',add_sub_cancel_right]
  · change 2*R*((p.2+R)/(2*R))-R = p.2
    rw [mul_div_cancel₀ _ hR.ne',add_sub_cancel_right]

/-- Each rectangle point converges in law to its translated parabolic Airy marginal. -/
theorem tendsto_standardBrownianRectangleSheetLaw_point (x y : ℝ) :
    Tendsto (fun n ↦ (standardBrownianRectangleSheetLaw n).map (fun f ↦ f (x,y))) atTop
      (𝓝 (parabolicAiryRankedPathLaw.toProbabilityMeasure.map (fun f ↦ f 0 (y-x)))) := by
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _
    _ (tendsto_standardBrownianRectangleSheetLaw_row x) (continuous_eval_const y)
  have hEval (ν : ProbabilityMeasure C(ℝ×ℝ,ℝ)) :
      (ν.map (brownianRectangleRow x)).map (fun f ↦ f y) = ν.map (fun f ↦ f (x,y)) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map,
      Measure.map_map (continuous_eval_const y).measurable
        (continuous_brownianRectangleRow x).measurable]
    rfl
  simp_rw [hEval] at h
  convert h using 1
  apply congrArg nhds
  apply ProbabilityMeasure.toMeasure_injective
  have cL : Continuous (fun f : ℕ → C(ℝ,ℝ) ↦ f 0 (y-x)) :=
    (continuous_eval_const _).comp (continuous_apply _)
  rw [ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map,
    Measure.map_map (continuous_eval_const y).measurable (continuous_shiftedTopPath x).measurable]
  rfl

/-- Weak convergence on the real line gives eventual uniform absolute tails. -/
theorem exists_eventually_measure_abs_ge_le_of_weakLimit {νs : ℕ → ProbabilityMeasure ℝ}
    {ν : ProbabilityMeasure ℝ} (hν : Tendsto νs atTop (𝓝 ν))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ j : ℕ, ∀ᶠ n in atTop, (νs n).toMeasure {x : ℝ | (j:ℝ) ≤ |x|} ≤ ε := by
  let E (j : ℕ) := {x : ℝ | (j:ℝ) ≤ |x|}
  have cE (j : ℕ) : IsClosed (E j) := isClosed_le continuous_const continuous_abs
  have ha : Antitone E := by
    intro j k hjk x hx
    exact (Nat.cast_le.mpr hjk : (j:ℝ) ≤ k).trans (show (k:ℝ) ≤ |x| from hx)
  have h0 : (⋂ j, E j) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨j,hj⟩ := exists_nat_gt |x|
    exact hj.not_ge (mem_iInter.mp hx j)
  have hT := tendsto_measure_iInter_atTop (μ := ν.toMeasure)
    (fun j ↦ (cE j).measurableSet.nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩
  rw [h0,measure_empty] at hT
  obtain ⟨j,hj⟩ := (hT.eventually_lt_const hε).exists
  refine ⟨j,?_⟩
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hν (cE j)
  exact (eventually_lt_of_limsup_lt (h.trans_lt hj)).mono fun _ hn ↦ hn.le

private theorem exists_uniform_rectanglePointTail (w : ℝ×ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ n, (standardBrownianRectangleSheetLaw n).toMeasure {f | B < |f w|} ≤ ε := by
  let μ (n : ℕ) := (standardBrownianRectangleSheetLaw n).toMeasure
  let E (n j : ℕ) : Set C(ℝ×ℝ,ℝ) := {f | (j:ℝ) < |f w|}
  have c : Continuous (fun f : C(ℝ×ℝ,ℝ) ↦ f w) := continuous_eval_const w
  have mE (n j : ℕ) : NullMeasurableSet (E n j) (μ n) :=
    (isOpen_lt continuous_const (continuous_abs.comp c)).measurableSet.nullMeasurableSet
  have ha (n : ℕ) : Antitone (E n) := by
    intro j k hjk x hx
    exact (Nat.cast_le.mpr hjk : (j:ℝ) ≤ k).trans_lt (show (k:ℝ) < |x w| from hx)
  have h0 (n : ℕ) : (⋂ j, E n j) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨j,hj⟩ := exists_nat_gt |x w|
    exact hj.not_ge (mem_iInter.mp hx j).le
  have h : ∃ j, ∀ᶠ n in atTop, μ n (E n j) ≤ ε := by
    obtain ⟨j,hj⟩ := exists_eventually_measure_abs_ge_le_of_weakLimit
      (tendsto_standardBrownianRectangleSheetLaw_point w.1 w.2) hε
    refine ⟨j,hj.mono fun n hn ↦ ?_⟩
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply c.measurable (isClosed_le continuous_const continuous_abs).measurableSet] at hn
    exact (measure_mono (fun f hx ↦ (show (j:ℝ) < |f w| from hx).le)).trans hn
  obtain ⟨j,hj⟩ := exists_uniform_measure_le_of_eventually_of_decreasing μ E mE ha h0 hε h
  exact ⟨j,hj⟩

private def rectangleChartOscillationEvent (m : ℕ) (δ r : ℝ) : Set C(ℝ×ℝ,ℝ) :=
  {f | ∃ u v : UnitSquare, dist u v < δ ∧ r < |f (rectangleChart m u)-f (rectangleChart m v)|}

private theorem isOpen_rectangleChartOscillationEvent (m : ℕ) (δ r : ℝ) :
    IsOpen (rectangleChartOscillationEvent m δ r) := by
  let I := {q : UnitSquare × UnitSquare // dist q.1 q.2 < δ}
  have h : rectangleChartOscillationEvent m δ r = ⋃ q : I,
      {f : C(ℝ×ℝ,ℝ) | r < |f (rectangleChart m q.val.1)-f (rectangleChart m q.val.2)|} := by
    ext f
    constructor
    · rintro ⟨u,v,hd,hb⟩
      exact mem_iUnion.mpr ⟨⟨(u,v),hd⟩,hb⟩
    · intro h
      obtain ⟨q,hq⟩ := mem_iUnion.mp h
      exact ⟨q.val.1,q.val.2,q.property,hq⟩
  rw [h]
  exact isOpen_iUnion fun _ ↦ isOpen_lt continuous_const
    (continuous_abs.comp ((continuous_eval_const _).sub (continuous_eval_const _)))

private theorem rectangleChartOscillationEvent_subset (m : ℕ) {δ r : ℝ} :
    let R := (m:ℝ)+1
    rectangleChartOscillationEvent m (δ/(2*R)) r ∩
      {f | ∀ x₁ ∈ Icc (-R) R, ∀ x₂ ∈ Icc (-R) R, ∀ y₁ ∈ Icc (-R) R, ∀ y₂ ∈ Icc (-R) R,
        x₁ ≤ x₂ → y₁ ≤ y₂ → f (x₁,y₂)+f (x₂,y₁) ≤ f (x₁,y₁)+f (x₂,y₂)} ⊆
    (brownianRectangleRow (-R) ⁻¹' intervalOscillationEvent R δ (r/2) ∪
      brownianRectangleRow R ⁻¹' intervalOscillationEvent R δ (r/2)) ∪
    (brownianRectangleColumn (-R) ⁻¹' intervalOscillationEvent R δ (r/2) ∪
      brownianRectangleColumn R ⁻¹' intervalOscillationEvent R δ (r/2)) := by
  dsimp only
  let R := (m:ℝ)+1
  have hR : 0 < 2*R := by unfold R; positivity
  have hR' : 0 ≤ R := by unfold R; positivity
  intro f hf
  obtain ⟨⟨u,v,hd,hb⟩,hSuper⟩ := hf
  change dist u v < δ/(2*R) at hd
  let p := rectangleChart m u
  let q := rectangleChart m v
  change r < |f p-f q| at hb
  have hp : p.1 ∈ Icc (-R) R ∧ p.2 ∈ Icc (-R) R := rectangleChart_mem m u
  have hq : q.1 ∈ Icc (-R) R ∧ q.2 ∈ Icc (-R) R := rectangleChart_mem m v
  have hd' : 2*R*dist u v < δ := by
    rw [mul_comm]
    exact (lt_div_iff₀ hR).mp hd
  have hDX : dist p.1 q.1 ≤ δ := (rectangleChart_dist m u v).1.trans hd'.le
  have hDY : dist p.2 q.2 ≤ δ := (rectangleChart_dist m u v).2.trans hd'.le
  by_contra h
  simp only [mem_union,not_or,mem_preimage] at h
  have hRow (a : ℝ) (ha : brownianRectangleRow a f ∉ intervalOscillationEvent R δ (r/2)) :
      |f (a,p.2)-f (a,q.2)| ≤ r/2 := by
    by_contra! hbad
    exact ha ⟨p.2,hp.2,q.2,hq.2,hDY,hbad.le⟩
  have hCol (a : ℝ) (ha : brownianRectangleColumn a f ∉ intervalOscillationEvent R δ (r/2)) :
      |f (p.1,a)-f (q.1,a)| ≤ r/2 := by
    by_contra! hbad
    exact ha ⟨p.1,hp.1,q.1,hq.1,hDX,hbad.le⟩
  have hv := (rectangleVertical_abs_sub_le f R hR' hSuper hp.1 hp.2 hq.2).trans
    (max_le (hRow (-R) h.1.1) (hRow R h.1.2))
  have hh := (rectangleHorizontal_abs_sub_le f R hR' hSuper hq.2 hp.1 hq.1).trans
    (max_le (hCol (-R) h.2.1) (hCol R h.2.2))
  have hAdd := abs_sub_le (f p) (f (p.1,q.2)) (f q)
  linarith only [hAdd,hv,hh,hb]

private theorem exists_uniform_rectangleChartModulus (m : ℕ) (r : ℝ) (hr : 0 < r)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n,
      (standardBrownianRectangleSheetLaw n).toMeasure (rectangleChartOscillationEvent m δ r) ≤ ε := by
  let R := (m:ℝ)+1
  have hR : 0 < 2*R := by unfold R; positivity
  have hR' : 0 ≤ R := by unfold R; positivity
  let ρ (j : ℕ) := shrinkingRectangleModulus j / (2*R)
  let μ (n : ℕ) := (standardBrownianRectangleSheetLaw n).toMeasure
  let E (_ j : ℕ) := rectangleChartOscillationEvent m (ρ j) r
  have mE (n j : ℕ) : NullMeasurableSet (E n j) (μ n) :=
    (isOpen_rectangleChartOscillationEvent m (ρ j) r).measurableSet.nullMeasurableSet
  have ha (n : ℕ) : Antitone (E n) := by
    rintro j k hjk f ⟨u,v,h,h'⟩
    exact ⟨u,v,h.trans_le (div_le_div_of_nonneg_right (shrinkingRectangleModulus_anti hjk) hR.le),h'⟩
  have h0 (n : ℕ) : (⋂ j, E n j) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro f hf
    have hC := CompactSpace.uniformContinuous_of_continuous (f.continuous.comp (rectangleChart m).continuous)
    obtain ⟨d,hd,hMod⟩ := Metric.uniformContinuous_iff.mp hC r hr
    have hρ : Tendsto ρ atTop (𝓝 0) := by simpa [ρ] using tendsto_shrinkingRectangleModulus.div_const (2*R)
    obtain ⟨j,hj⟩ := (hρ.eventually_lt_const hd).exists
    obtain ⟨u,v,huv,hbad⟩ := mem_iInter.mp hf j
    have h := hMod (a := u) (b := v) (huv.trans hj)
    rw [Real.dist_eq] at h
    exact hbad.not_ge h.le
  let η := ε / 2 / 2
  have hη : 0 < η := by
    dsimp [η]
    exact ENNReal.div_pos (ENNReal.div_pos hε.ne' (by norm_num)).ne' (by norm_num)
  obtain ⟨j₁,h₁⟩ := exists_eventually_intervalOscillationBound
    (tendsto_standardBrownianRectangleSheetLaw_row (-R)) R (half_pos hr) hη
  obtain ⟨j₂,h₂⟩ := exists_eventually_intervalOscillationBound
    (tendsto_standardBrownianRectangleSheetLaw_row R) R (half_pos hr) hη
  obtain ⟨j₃,h₃⟩ := exists_eventually_intervalOscillationBound
    (tendsto_standardBrownianRectangleSheetLaw_column (-R)) R (half_pos hr) hη
  obtain ⟨j₄,h₄⟩ := exists_eventually_intervalOscillationBound
    (tendsto_standardBrownianRectangleSheetLaw_column R) R (half_pos hr) hη
  let j := max (max j₁ j₂) (max j₃ j₄)
  have hEvt : ∃ j, ∀ᶠ n in atTop, μ n (E n j) ≤ ε := by
    refine ⟨j,?_⟩
    filter_upwards [h₁,h₂,h₃,h₄,eventually_standardBrownianRectangle_fourPoint R hR'] with n h₁ h₂ h₃ h₄ hSuper
    let I (k : ℕ) := intervalOscillationEvent R (shrinkingRectangleModulus k) (r/2)
    have mI (k : ℕ) : MeasurableSet (I k) := (isClosed_intervalOscillationEvent ..).measurableSet
    have hI : Antitone I := by
      rintro i k hik f ⟨x,hx,y,hy,h,h'⟩
      exact ⟨x,hx,y,hy,h.trans (shrinkingRectangleModulus_anti hik),h'⟩
    have hBound (P : C(ℝ×ℝ,ℝ) → C(ℝ,ℝ)) (cP : Continuous P) (k : ℕ) (hk : k ≤ j)
        (h : ((standardBrownianRectangleSheetLaw n).map P).toMeasure (I k) ≤ η) :
        μ n (P ⁻¹' I j) ≤ η := by
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply cP.measurable (mI k)] at h
      exact (measure_mono (preimage_mono (hI hk))).trans h
    have hB₁ := hBound _ (continuous_brownianRectangleRow (-R)) j₁ (le_max_left j₁ j₂ |>.trans (le_max_left _ _)) h₁
    have hB₂ := hBound _ (continuous_brownianRectangleRow R) j₂ (le_max_right j₁ j₂ |>.trans (le_max_left _ _)) h₂
    have hB₃ := hBound _ (continuous_brownianRectangleColumn (-R)) j₃ (le_max_left j₃ j₄ |>.trans (le_max_right _ _)) h₃
    have hB₄ := hBound _ (continuous_brownianRectangleColumn R) j₄ (le_max_right j₃ j₄ |>.trans (le_max_right _ _)) h₄
    let A := brownianRectangleRow (-R) ⁻¹' I j
    let B := brownianRectangleRow R ⁻¹' I j
    let C := brownianRectangleColumn (-R) ⁻¹' I j
    let D := brownianRectangleColumn R ⁻¹' I j
    have hmU : MeasurableSet ((A∪B)∪(C∪D)) :=
      (((continuous_brownianRectangleRow (-R)).measurable (mI j)).union
        ((continuous_brownianRectangleRow R).measurable (mI j))).union
      (((continuous_brownianRectangleColumn (-R)).measurable (mI j)).union
        ((continuous_brownianRectangleColumn R).measurable (mI j)))
    have hmE : MeasurableSet (E n j) := (isOpen_rectangleChartOscillationEvent m (ρ j) r).measurableSet
    have hSub : standardBrownianRectangleSheet n ⁻¹' E n j ⊆
        standardBrownianRectangleSheet n ⁻¹' ((A∪B)∪(C∪D)) := by
      intro p hp
      exact rectangleChartOscillationEvent_subset m ⟨hp,hSuper p⟩
    have hMeasure : μ n (E n j) ≤ μ n ((A∪B)∪(C∪D)) := by
      change (brownianMelonDriverLaw.map (standardBrownianRectangleSheet n)) (E n j) ≤
        (brownianMelonDriverLaw.map (standardBrownianRectangleSheet n)) ((A∪B)∪(C∪D))
      rw [Measure.map_apply (measurable_standardBrownianRectangleSheet n) hmE,
        Measure.map_apply (measurable_standardBrownianRectangleSheet n) hmU]
      exact measure_mono hSub
    calc
      μ n (E n j) ≤ μ n ((A∪B)∪(C∪D)) := hMeasure
      _ ≤ (μ n A + μ n B) + (μ n C + μ n D) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (measure_union_le _ _))
      _ ≤ (η+η)+(η+η) := add_le_add (add_le_add hB₁ hB₂) (add_le_add hB₃ hB₄)
      _ = ε := by simp only [η,ENNReal.add_halves]
  obtain ⟨j,hj⟩ := exists_uniform_measure_le_of_eventually_of_decreasing μ E mE ha h0 hε hEvt
  exact ⟨ρ j,div_pos (shrinkingRectangleModulus_pos j) hR,hj⟩

/-- Actual two-variable Brownian rectangle fields are tight in the compact-open topology. -/
theorem isTightMeasureSet_standardBrownianRectangleSheetLaw :
    IsTightMeasureSet (range fun n ↦ (standardBrownianRectangleSheetLaw n).toMeasure) := by
  have h := isTightMeasureSet_range_map_continuousMap_of_chart_moduli rectangleChart
    rectangleChart_injective rectangleChart_cover
    (fun n ↦ (standardBrownianRectangleSheetLaw n).toMeasure) (fun _ ↦ id)
    (fun _ ↦ measurable_id) (fun w _ hε ↦ exists_uniform_rectanglePointTail w hε)
    (fun m r hr ε hε ↦ exists_uniform_rectangleChartModulus m r hr ε hε)
  simpa only [Measure.map_id] using h

end HalfSpaceKPZ.Polymer

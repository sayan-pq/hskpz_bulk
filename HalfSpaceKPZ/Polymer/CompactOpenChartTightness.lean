module

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli

/-! # Compact-open tightness from pointwise bounds and local moduli -/

noncomputable section

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- A countable collection of compact charts with controlled moduli and
pointwise tails yields a tight family of compact-open random fields. -/
theorem isTightMeasureSet_range_map_continuousMap_of_chart_moduli
    {X U Ω I : Type*} [TopologicalSpace X] [T2Space X] [Nonempty X]
    [SecondCountableTopology X] [LocallyCompactSpace X]
    [PseudoMetricSpace U] [CompactSpace U] [Countable I] [MeasurableSpace Ω]
    (P : I → C(U,X)) (hInj : ∀ i, Function.Injective (P i))
    (hCover : ∀ x, ∃ i, range (P i) ∈ 𝓝 x)
    (μ : ℕ → Measure Ω) (Y : ℕ → Ω → C(X,ℝ)) (mY : ∀ n, Measurable (Y n))
    (hPoint : ∀ (x : X) (ε : ℝ≥0∞), 0 < ε → ∃ B : ℝ, ∀ n,
      μ n {ω | B < |Y n ω x|} ≤ ε)
    (hMod : ∀ (i : I) (r : ℝ) (_ : 0 < r) (ε : ℝ≥0∞), 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ n,
      μ n {ω | ∃ u v, dist u v < δ ∧ r < |Y n ω (P i u)-Y n ω (P i v)|} ≤ ε) :
    IsTightMeasureSet (range fun n => (μ n).map (Y n)) := by
  classical
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨d,hd⟩ := exists_dense_seq X
  let J := ℕ ⊕ (I × ℕ)
  obtain ⟨p,hp,hSum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' J
  let r (k : ℕ) := 1/((k:ℝ)+1)
  have hr (k : ℕ) : 0 < r k := by unfold r; positivity
  choose B hB using fun n => hPoint (d n) (p (.inl n)) (hp _)
  choose δ hδ hM using fun i k => hMod i (r k) (hr k) (p (.inr (i,k))) (hp _)
  let S := {f : C(X,ℝ) | (∀ n, |f (d n)| ≤ B n) ∧
    ∀ i k u v, dist u v < δ i k → |f (P i u)-f (P i v)| ≤ r k}
  have hr₀ : Tendsto r atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [r,Function.comp_def,Nat.cast_add,Nat.cast_one,add_comm] using h
  have hEq : Equicontinuous (fun f : S => (f.val : X → ℝ)) := by
    intro x
    obtain ⟨i,hi⟩ := hCover x
    obtain ⟨u,hu⟩ := mem_of_mem_nhds hi
    have hEmb := (P i).continuous.isClosedEmbedding (hInj i)
    apply Metric.equicontinuousAt_iff_pair.mpr
    intro η hη
    obtain ⟨k,hk⟩ := (hr₀.eventually_lt_const hη).exists
    let A := Metric.ball u (δ i k/2)
    let V := (P i '' Aᶜ)ᶜ ∩ range (P i)
    have hA : u ∈ A := Metric.mem_ball_self (half_pos (hδ i k))
    have hx : x ∈ (P i '' Aᶜ)ᶜ := by
      rintro ⟨v,hv,he⟩
      exact hv ((hInj i (he.trans hu.symm)).symm ▸ hA)
    have hV : V ∈ 𝓝 x := inter_mem ((hEmb.isClosedMap _ Metric.isOpen_ball.isClosed_compl).isOpen_compl.mem_nhds hx) hi
    refine ⟨V,hV,?_⟩
    rintro v ⟨hvn,⟨v',rfl⟩⟩ w ⟨hwn,⟨w',rfl⟩⟩ f
    have hv : v' ∈ A := by by_contra h; exact hvn ⟨v',h,rfl⟩
    have hw : w' ∈ A := by by_contra h; exact hwn ⟨w',h,rfl⟩
    have hclose : dist v' w' < δ i k := by
      have hh := dist_triangle_right v' w' u
      change dist v' u < δ i k/2 at hv
      change dist w' u < δ i k/2 at hw
      linarith
    rw [Real.dist_eq]
    exact (f.property.2 i k v' w' hclose).trans_lt hk
  have hBound (x : X) : ∃ Q : Set ℝ, IsCompact Q ∧ ∀ f ∈ S, f x ∈ Q := by
    obtain ⟨V,hV,h⟩ := Metric.equicontinuousAt_iff_pair.mp (hEq x) 1 zero_lt_one
    obtain ⟨v,hv,⟨k,rfl⟩⟩ := mem_closure_iff_nhds.mp (hd x) V hV
    refine ⟨Icc (-(B k+1)) (B k+1),isCompact_Icc,?_⟩
    intro f hf
    have hh := h x (mem_of_mem_nhds hV) (d k) hv ⟨f,hf⟩
    change dist (f x) (f (d k)) < 1 at hh
    rw [Real.dist_eq] at hh
    have hb : |f (d k)| ≤ B k := hf.1 k
    have ht := abs_sub_le (f x) (f (d k)) 0
    rw [sub_zero,sub_zero] at ht
    exact abs_le.mp (ht.trans (add_le_add hh.le hb) |>.trans_eq (by ring))
  have hEmb : IsClosedEmbedding (UniformOnFun.ofFun {K : Set X | IsCompact K} ∘
      (fun f : C(X,ℝ) => (f : X → ℝ))) := by
    let _ : T2Space (UniformOnFun X ℝ {K : Set X | IsCompact K}) := UniformOnFun.t2Space_of_covering <| by
      apply eq_univ_of_forall
      intro x
      exact mem_sUnion.mpr ⟨{x},isCompact_singleton,mem_singleton x⟩
    exact ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  have hK : IsCompact (closure S) :=
    ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (fun _ h => h) hEmb
      (fun K _ => hEq.equicontinuousOn K) (fun _ _ x _ => hBound x)
  refine ⟨closure S,hK,?_⟩
  rintro _ ⟨n,rfl⟩
  rw [Measure.map_apply (mY n) isClosed_closure.measurableSet.compl]
  let E (j : J) : Set Ω := match j with
    | .inl k => {ω | B k < |Y n ω (d k)|}
    | .inr (i,k) => {ω | ∃ u v, dist u v < δ i k ∧ r k < |Y n ω (P i u)-Y n ω (P i v)|}
  have hE (j : J) : μ n (E j) ≤ p j := by
    cases j with
    | inl k => exact hB k n
    | inr ik => exact hM ik.1 ik.2 n
  have hi : (Y n) ⁻¹' (closure S)ᶜ ⊆ ⋃ j, E j := by
    intro ω hω
    by_contra hn
    apply hω
    apply subset_closure
    refine ⟨?_,?_⟩
    · intro k
      exact le_of_not_gt fun h => hn (mem_iUnion.mpr ⟨.inl k,h⟩)
    · intro i k u v huv
      exact le_of_not_gt fun h => hn (mem_iUnion.mpr ⟨.inr (i,k),u,v,huv,h⟩)
  exact ((measure_mono hi).trans (measure_iUnion_le E)).trans ((tsum_le_tsum hE).trans hSum.le)

end HalfSpaceKPZ.Polymer

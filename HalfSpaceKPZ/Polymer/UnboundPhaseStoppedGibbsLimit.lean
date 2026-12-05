module

public import HalfSpaceKPZ.Polymer.UnboundPhaseStoppedApproximation
import Mathlib.MeasureTheory.Function.Floor

/-! # Passing deterministic soft bridge resampling to a last-threshold window -/

public section

open Filter MeasureTheory Real Set
open scoped BoundedContinuousFunction NNReal Topology

namespace HalfSpaceKPZ.Polymer

abbrev UnboundWindowPair := C(ℝ,ℝ) × C(ℝ≥0,ℝ)
abbrev UnboundLeftInterval (r : ℝ≥0) := ↥(Icc (0:ℝ≥0) r)

@[expose] def unboundTopLeftTrace (r : ℝ≥0) (f : C(ℝ,ℝ)) : C(UnboundLeftInterval r,ℝ) :=
  f.comp ⟨fun x ↦ (x.val:ℝ),NNReal.continuous_coe.comp continuous_subtypeVal⟩

@[expose] def unboundBridgeTest (r : ℝ≥0) (g : C(UnboundLeftInterval r,ℝ) →ᵇ ℝ) : C(ℝ≥0,ℝ) →ᵇ ℝ :=
  g.compContinuous ⟨fun f ↦ f.restrict (Icc (0:ℝ≥0) r),ContinuousMap.continuous_restrict _⟩

/-- Deterministic-window Gibbs resampling tested on the left window and
against events observable from the exterior top curve. -/
@[expose] def UnboundFixedWindowSoftResampling (ν : Measure UnboundWindowPair)
    (H : C(ℝ,ℝ)) (r : ℝ≥0) : Prop :=
  ∀ {q : ℝ}, 1 ≤ q → ∀ {A : Set C(ℝ,ℝ)}, @MeasurableSet _ (unboundWindowExterior q) A →
    ∀ g : C(UnboundLeftInterval r,ℝ) →ᵇ ℝ,
      (∫ p in Prod.fst ⁻¹' A, ∫ f, unboundBridgeTest r g f ∂
          brownianBridgeSoftLaw q.toNNReal (p.1 0) (p.1 q) H p.2 ∂ν) =
      ∫ p in Prod.fst ⁻¹' A, g (unboundTopLeftTrace r p.1) ∂ν

private theorem measurableSet_windowStartAbove (q K : ℝ) :
    @MeasurableSet C(ℝ,ℝ) (unboundWindowExterior q) {f | 2*K ≤ f 0} := by
  let trace (f : C(ℝ,ℝ)) (y : ↥((Ioo 0 q)ᶜ)) := f y
  let z : ↥((Ioo 0 q)ᶜ) := ⟨0,fun h ↦ (lt_irrefl _ h.1)⟩
  let : MeasurableSpace C(ℝ,ℝ) := unboundWindowExterior q
  have mEval : Measurable (fun f : C(ℝ,ℝ) ↦ f 0) := (measurable_pi_apply z).comp (comap_measurable trace)
  exact measurableSet_le measurable_const mEval

private theorem measurableSet_unboundStoppingBinExterior {r K : ℝ} (hr : 0 ≤ r) (n j : ℕ) :
    @MeasurableSet C(ℝ,ℝ) (unboundWindowExterior (unboundStoppingGrid n j))
      ((unboundRightWindowHit r K ∩ {f | 2*K ≤ f 0}) ∩ {f | unboundStoppingGridIndex r K n f = j}) := by
  have mB := measurableSet_windowStartAbove (unboundStoppingGrid n j) K
  have mJ := measurableSet_unboundStoppingGridIndex (K := K) hr n j
  by_cases hj : j = 0
  · subst j
    have h0 : unboundStoppingGrid n 0 ≤ 1 := by simp [unboundStoppingGrid]
    exact ((measurableSet_unboundRightWindowHit_exterior h0).inter mB).inter mJ
  · have hq : 1 < unboundStoppingGrid n j := by
      unfold unboundStoppingGrid
      exact lt_add_of_pos_right _ (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)) (by positivity))
    have hSet : (unboundRightWindowHit r K ∩ {f | 2*K ≤ f 0}) ∩ {f | unboundStoppingGridIndex r K n f = j} =
        {f | 2*K ≤ f 0} ∩ {f | unboundStoppingGridIndex r K n f = j} := by
      ext f
      constructor
      · exact fun h ↦ ⟨h.1.2,h.2⟩
      · intro h
        have hℓ := ((unboundStoppingGridIndex_eq_iff hr n j f).mp h.2).1
        obtain ⟨y,hy,hyK⟩ := (le_unboundWindowStoppingPoint_iff hq f).mp hℓ
        exact ⟨⟨⟨y,⟨hq.le.trans hy.1,hy.2⟩,hyK⟩,h.1⟩,h.2⟩
    rw [hSet]
    exact mB.inter mJ

/-- Integrate the deterministic exterior identity over the finite grid
bins, then let the rounded endpoint tend to the last-threshold point. -/
theorem integral_unboundStoppedSoftLaw_eq_of_fixedWindow {ν : Measure UnboundWindowPair} [IsFiniteMeasure ν]
    {H : C(ℝ,ℝ)} (hH : ∀ x, 0 ≤ H x) {r : ℝ≥0} (hr : r ≤ 1) {K : ℝ}
    (hFixed : UnboundFixedWindowSoftResampling ν H r) (g : C(UnboundLeftInterval r,ℝ) →ᵇ ℝ) :
    let A := unboundRightWindowHit r K ∩ {f | 2*K ≤ f 0}
    (∫ p in Prod.fst ⁻¹' A,
      let ℓ := unboundWindowStoppingPoint r K p.1
      ∫ f, unboundBridgeTest r g f ∂brownianBridgeSoftLaw ℓ.toNNReal (p.1 0) (p.1 ℓ) H p.2 ∂ν) =
      ∫ p in Prod.fst ⁻¹' A, g (unboundTopLeftTrace r p.1) ∂ν := by
  intro A
  let E : Set UnboundWindowPair := Prod.fst ⁻¹' A
  let Q (p : UnboundWindowPair) := unboundWindowStoppingPoint r K p.1
  let I (n : ℕ) (p : UnboundWindowPair) := unboundStoppingGridIndex r K n p.1
  let Qn (n : ℕ) (p : UnboundWindowPair) := unboundStoppingGrid n (I n p)
  let G (p : UnboundWindowPair) := g (unboundTopLeftTrace r p.1)
  let D := {T : ℝ≥0 // 0 < T} × ℝ × ℝ × C(ℝ≥0,ℝ)
  let F (p : D) := ∫ f, unboundBridgeTest r g f ∂brownianBridgeSoftLaw p.1.val p.2.1 p.2.2.1 H p.2.2.2
  have cF : Continuous F := continuous_integral_brownianBridgeSoftLaw H hH _
  have hQ (p : UnboundWindowPair) : 1 ≤ Q p := (unboundWindowStoppingPoint_mem r.property p.1).1.1
  have hQn (n : ℕ) (p : UnboundWindowPair) : 1 ≤ Qn n p := one_le_unboundStoppingGrid _ _
  let P (q : UnboundWindowPair → ℝ) (hq : ∀ p, 1 ≤ q p) (p : UnboundWindowPair) : D :=
    (⟨(q p).toNNReal,Real.toNNReal_pos.mpr (zero_lt_one.trans_le (hq p))⟩,p.1 0,p.1 (q p),p.2)
  have mP (q : UnboundWindowPair → ℝ) (hq : ∀ p, 1 ≤ q p) (mq : Measurable q) : Measurable (P q hq) :=
    ((continuous_real_toNNReal.measurable.comp mq).subtype_mk).prodMk
      (((ContinuousMap.measurable_eval 0).comp measurable_fst).prodMk
        ((continuous_eval.measurable.comp (measurable_fst.prodMk mq)).prodMk measurable_snd))
  have mQ : Measurable Q := (measurable_unboundWindowStoppingPoint r.property).comp measurable_fst
  have mQn (n : ℕ) : Measurable (Qn n) := by
    exact (measurable_of_countable (unboundStoppingGrid n)).comp
      (Nat.measurable_floor.comp ((mQ.sub_const 1).mul_const ((n:ℝ)+1)))
  have cG : Continuous G := g.continuous.comp ((ContinuousMap.continuous_precomp _).comp continuous_fst)
  have hBound (p : D) : ‖F p‖ ≤ ‖unboundBridgeTest r g‖ := by
    let μ := brownianBridgeSoftProbability p.1.val p.2.1 p.2.2.1 H hH p.2.2.2
    change ‖∫ f, unboundBridgeTest r g f ∂brownianBridgeSoftLaw p.1.val p.2.1 p.2.2.1 H p.2.2.2‖ ≤ _
    rw [← coe_brownianBridgeSoftProbability _ _ _ _ hH]
    simpa only [probReal_univ,one_mul,mul_one] using
      (norm_integral_le_of_norm_le_const (μ := (μ : Measure _))
        (Eventually.of_forall (unboundBridgeTest r g).norm_coe_le_norm))
  have iF (n : ℕ) : Integrable (fun p ↦ F (P (Qn n) (hQn n) p)) ν :=
    Integrable.of_bound (cF.measurable.comp (mP (Qn n) (hQn n) (mQn n))).aestronglyMeasurable _
      (Eventually.of_forall fun p ↦ hBound _)
  have iG : Integrable G ν := Integrable.of_bound cG.aestronglyMeasurable _ (Eventually.of_forall fun p ↦ g.norm_coe_le_norm _)
  have hRounded (n : ℕ) : (∫ p in E, F (P (Qn n) (hQn n) p) ∂ν) = ∫ p in E, G p ∂ν := by
    let Ebin (j : ℕ) : Set UnboundWindowPair := Prod.fst ⁻¹' (A ∩ {f | unboundStoppingGridIndex r K n f = j})
    let J := Finset.range (n+2)
    have mJ (j : ℕ) : MeasurableSet (Ebin j) := measurable_fst
      ((unboundWindowExterior_le (unboundStoppingGrid n j)) _ (measurableSet_unboundStoppingBinExterior r.property n j))
    have hJ : Set.Pairwise (↑J) (fun j k ↦ Disjoint (Ebin j) (Ebin k)) := by
      intro j hj k hk hjk
      exact disjoint_left.mpr fun p hp hp' ↦ hjk (hp.2.symm.trans hp'.2)
    have hUnion : E = ⋃ j ∈ J, Ebin j := by
      ext p
      simp only [mem_iUnion]
      constructor
      · intro hp
        refine ⟨I n p,Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),hp,rfl⟩
        exact unboundStoppingGridIndex_le r.property (by exact_mod_cast hr) n p.1
      · rintro ⟨j,hj,hp,_⟩
        exact hp
    rw [hUnion,integral_biUnion_finset J (fun j _ ↦ mJ j) hJ (fun _ _ ↦ (iF n).integrableOn),
      integral_biUnion_finset J (fun j _ ↦ mJ j) hJ (fun _ _ ↦ iG.integrableOn)]
    apply Finset.sum_congr rfl
    intro j _
    refine Eq.trans (setIntegral_congr_fun (mJ j) (fun p hp ↦ ?_))
      (hFixed (one_le_unboundStoppingGrid n j) (measurableSet_unboundStoppingBinExterior r.property n j) g)
    have hBin : I n p = j := hp.2
    change F (P (Qn n) (hQn n) p) = F (P (fun _ ↦ unboundStoppingGrid n j) (fun _ ↦ one_le_unboundStoppingGrid n j) p)
    have hEq : Qn n p = unboundStoppingGrid n j := congrArg (unboundStoppingGrid n) hBin
    exact congrArg F (Prod.ext (Subtype.ext (congrArg Real.toNNReal hEq))
      (Prod.ext rfl (Prod.ext (congrArg (fun y ↦ p.1 y) hEq) rfl)))
  have hLim : Tendsto (fun n ↦ ∫ p in E, F (P (Qn n) (hQn n) p) ∂ν) atTop (𝓝 (∫ p in E, F (P Q hQ p) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖unboundBridgeTest r g‖)
      (fun n ↦ (iF n).integrableOn.aestronglyMeasurable) (integrable_const _)
      (fun n ↦ Eventually.of_forall fun p ↦ hBound _) (Eventually.of_forall fun p ↦ ?_)
    have hCut : Tendsto (fun n ↦ Qn n p) atTop (𝓝 (Q p)) := tendsto_unboundStoppingGrid r.property p.1
    have hArg : Tendsto (fun n ↦ P (Qn n) (hQn n) p) atTop (𝓝 (P Q hQ p)) :=
      (tendsto_subtype_rng.mpr (continuous_real_toNNReal.continuousAt.tendsto.comp hCut)).prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds ((p.1.continuous.continuousAt.tendsto.comp hCut).prodMk_nhds tendsto_const_nhds))
    exact cF.continuousAt.tendsto.comp hArg
  exact tendsto_nhds_unique hLim (by simpa only [hRounded] using tendsto_const_nhds)

end HalfSpaceKPZ.Polymer

module

public import HalfSpaceKPZ.Polymer.UnboundPhaseWindow
public import HalfSpaceKPZ.Probability.BridgeBarrier
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # The stopping endpoint and free bridge in the unbound upper bound -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- A measurable continuous realization of the rescaled height, with all
spatial points agreeing on one event of probability one. -/
theorem exists_unboundWindowProfile_path {b t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel)) (x : ℝ) :
    ∃ W : (NoiseTests → ℝ) → C(ℝ,ℝ), Measurable W ∧
      ∀ᵐ ω ∂whiteNoiseLaw, ∀ y, W ω y = unboundWindowProfile ht R x y ω := by
  classical
  obtain ⟨N,hN,hmN,hμN⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (ae_continuous_unboundWindowProfile ht R x))
  have hC (ω : NoiseTests → ℝ) (hω : ω ∈ Nᶜ) : Continuous (fun y ↦ unboundWindowProfile ht R x y ω) :=
    not_not.mp fun h ↦ hω (hN h)
  let W (ω : NoiseTests → ℝ) : C(ℝ,ℝ) :=
    if hω : ω ∈ Nᶜ then ⟨_,hC ω hω⟩ else 0
  have hW (ω : NoiseTests → ℝ) (y : ℝ) : W ω y = Nᶜ.indicator (unboundWindowProfile ht R x y) ω := by
    dsimp only [W]
    by_cases hω : ω ∈ Nᶜ
    · rw [dite_eq_left hω,indicator_of_mem hω]
      rfl
    · rw [dite_eq_right hω,indicator_of_notMem hω]
      rfl
  refine ⟨W,ContinuousMap.measurable_iff_eval.mpr (fun y ↦ ?_),?_⟩
  · simp_rw [hW]
    have hMeas : Measurable (unboundWindowProfile ht R x y) := by
      unfold unboundWindowProfile upperWindowProfile stationaryRobinSHEKernel
      have hk (e : SHEEndpointDomain (Ici 0)) : Measurable (R.kernel e) :=
        mR.comp (measurable_const.prodMk measurable_id)
      fun_prop
    exact hMeas.indicator hmN.compl
  · have hAE : ∀ᵐ ω ∂whiteNoiseLaw, ω ∈ Nᶜ := by
      change Nᶜ ∈ ae whiteNoiseLaw
      exact mem_ae_iff.mpr (by rwa [compl_compl])
    filter_upwards [hAE] with ω hω y
    rw [hW,indicator_of_mem hω]

/-- The last point above the right-window threshold, taking `1` if the
threshold is never attained. -/
@[expose] def unboundWindowStoppingPoint (r K : ℝ) (f : C(ℝ,ℝ)) : ℝ :=
  sSup (insert 1 (Icc 1 (1+r) ∩ f ⁻¹' Ici (-K)))

private theorem isCompact_unboundWindow_stoppingSet (r K : ℝ) (f : C(ℝ,ℝ)) :
    IsCompact (insert 1 (Icc 1 (1+r) ∩ f ⁻¹' Ici (-K))) :=
  (isCompact_Icc.inter_right (isClosed_Ici.preimage f.continuous)).insert 1

/-- The stopping point stays in the right window, and attains the threshold
whenever the right window contains a point above it. -/
theorem unboundWindowStoppingPoint_mem {r K : ℝ} (hr : 0 ≤ r) (f : C(ℝ,ℝ)) :
    unboundWindowStoppingPoint r K f ∈ Icc 1 (1+r) ∧
    ((Icc 1 (1+r) ∩ f ⁻¹' Ici (-K)).Nonempty → -K ≤ f (unboundWindowStoppingPoint r K f)) := by
  let A := Icc (1:ℝ) (1+r) ∩ f ⁻¹' Ici (-K)
  have hc := isCompact_unboundWindow_stoppingSet r K f
  have hm : unboundWindowStoppingPoint r K f ∈ insert 1 A := hc.sSup_mem (insert_nonempty _ _)
  refine ⟨?_,?_⟩
  · rcases hm with e | hx
    · change unboundWindowStoppingPoint r K f = 1 at e
      rw [e]
      exact ⟨le_rfl,le_add_of_nonneg_right hr⟩
    · exact hx.1
  · rintro ⟨y,hy⟩
    rcases hm with e | hx
    · change unboundWindowStoppingPoint r K f = 1 at e
      have hy₁ : y ≤ unboundWindowStoppingPoint r K f := le_csSup hc.bddAbove (mem_insert_of_mem _ hy)
      have he : y = 1 := le_antisymm (hy₁.trans_eq e) hy.1.1
      rw [e,← he]
      exact hy.2
    · exact hx.2

/-- For right cutoffs above `1`, the stopping event is determined by the
profile at and to the right of the cutoff. -/
theorem le_unboundWindowStoppingPoint_iff {r K a : ℝ} (ha : 1 < a) (f : C(ℝ,ℝ)) :
    a ≤ unboundWindowStoppingPoint r K f ↔ ∃ y ∈ Icc a (1+r), -K ≤ f y := by
  have hc := isCompact_unboundWindow_stoppingSet r K f
  constructor
  · intro h
    have hm := hc.sSup_mem (insert_nonempty _ _)
    rcases hm with e | hx
    · exact (ha.not_ge (h.trans_eq e)).elim
    · exact ⟨_,⟨h,hx.1.2⟩,hx.2⟩
  · rintro ⟨y,hy,hf⟩
    exact hy.1.trans (le_csSup hc.bddAbove (mem_insert_of_mem _ ⟨⟨ha.le.trans hy.1,hy.2⟩,hf⟩))

private theorem isClosed_window_hit {D : Type*} [TopologicalSpace D] [CompactSpace D]
    [LocallyCompactSpace D] (K : ℝ) : IsClosed {f : C(D,ℝ) | ∃ y, -K ≤ f y} := by
  have hc : IsClosed {p : C(D,ℝ) × D | -K ≤ p.1 p.2} :=
    isClosed_le continuous_const continuous_eval
  have he : Prod.fst '' {p : C(D,ℝ) × D | -K ≤ p.1 p.2} = {f | ∃ y, -K ≤ f y} := by
    ext f
    constructor
    · rintro ⟨⟨g,y⟩,hy,rfl⟩
      exact ⟨y,hy⟩
    · rintro ⟨y,hy⟩
      exact ⟨(f,y),hy,rfl⟩
  rw [← he]
  exact isClosedMap_fst_of_compactSpace _ hc

/-- The event that the stopping point lies at or to the right of a
deterministic cutoff is measurable from the exterior of that cutoff. -/
theorem measurableSet_unboundWindowStoppingPoint_ge {r K a : ℝ} (hr : 0 ≤ r) :
    @MeasurableSet C(ℝ,ℝ)
      (MeasurableSpace.comap (fun f : C(ℝ,ℝ) ↦ fun y : ↥((Ioo 0 a)ᶜ) ↦ f y) inferInstance)
      {f | a ≤ unboundWindowStoppingPoint r K f} := by
  by_cases ha : 1 < a
  · let D := Icc a (1+r)
    let trace (f : C(ℝ,ℝ)) (y : ↥((Ioo 0 a)ᶜ)) := f y
    let restrict (f : C(ℝ,ℝ)) := f.restrict D
    let : CompactSpace D := isCompact_iff_compactSpace.mp isCompact_Icc
    let : LocallyCompactSpace D := inferInstance
    have mTrace : Measurable[(MeasurableSpace.comap trace inferInstance)] trace := comap_measurable _
    have mRestrict : Measurable[(MeasurableSpace.comap trace inferInstance)] restrict := by
      let : MeasurableSpace C(ℝ,ℝ) := MeasurableSpace.comap trace inferInstance
      apply ContinuousMap.measurable_iff_eval.mpr
      intro y
      let y' : ↥((Ioo 0 a)ᶜ) := ⟨y.val,fun hy ↦ not_lt_of_ge y.property.1 hy.2⟩
      exact (measurable_pi_apply y').comp mTrace
    have hE : {f : C(ℝ,ℝ) | a ≤ unboundWindowStoppingPoint r K f} =
        restrict ⁻¹' {g : C(D,ℝ) | ∃ y, -K ≤ g y} := by
      ext f
      simp only [mem_preimage,mem_ofPred_eq,le_unboundWindowStoppingPoint_iff ha]
      exact ⟨fun ⟨y,hy,hf⟩ ↦ ⟨⟨y,hy⟩,hf⟩,fun ⟨y,hf⟩ ↦ ⟨y,y.property,hf⟩⟩
    rw [hE]
    exact mRestrict (isClosed_window_hit K).measurableSet
  · have hE : {f : C(ℝ,ℝ) | a ≤ unboundWindowStoppingPoint r K f} = univ :=
      eq_univ_of_forall fun f ↦ (le_of_not_gt ha).trans (unboundWindowStoppingPoint_mem hr f).1.1
    rw [hE]
    exact MeasurableSet.univ

theorem measurable_unboundWindowStoppingPoint {r K : ℝ} (hr : 0 ≤ r) :
    Measurable (unboundWindowStoppingPoint r K) := by
  apply measurable_of_Ici
  intro a
  have mTrace : Measurable (fun f : C(ℝ,ℝ) ↦ fun y : ↥((Ioo 0 a)ᶜ) ↦ f y) :=
    Measurable.of_eval fun y ↦ ContinuousMap.measurable_eval (y : ℝ)
  exact (MeasurableSpace.le_def.mp mTrace.comap_le)
    _ (measurableSet_unboundWindowStoppingPoint_ge hr)

/-- The free bridge comparison in (3.8) gives a uniform success
probability when the left window is short. -/
theorem half_le_measure_brownianBridgePath_window {r T : ℝ≥0}
    (hr : r ≤ 1/6) (hT₀ : 1 ≤ T) (hT₁ : T ≤ 1+r) {K : ℝ} (hK : 2 ≤ K) :
    (1/2:ℝ≥0∞) ≤ brownianPathLaw {p | ∀ y ≤ r, K ≤ brownianBridgePath T (2*K) (-K) p y} := by
  have hT : 0 < T := zero_lt_one.trans_le hT₀
  have hTr : 1 ≤ (T:ℝ) := by exact_mod_cast hT₀
  have hr' : (r:ℝ) ≤ 1/6 := by exact_mod_cast hr
  have hT₂ : (T:ℝ) ≤ 2 := by
    have h : (T:ℝ) ≤ 1+(r:ℝ) := by exact_mod_cast hT₁
    linarith
  let E := {p | ∀ y ≤ T, 0 ≤ brownianBridgePath T (K/2) (K/2) p y}
  have hE : E ⊆ {p | ∀ y ≤ r, K ≤ brownianBridgePath T (2*K) (-K) p y} := by
    intro p hp y hy
    have hr₁ : r ≤ 1 := by
      exact_mod_cast (show (r:ℝ) ≤ 1 by linarith)
    have hyT : y ≤ T := hy.trans (hr₁.trans hT₀)
    have hratio : (y:ℝ)/(T:ℝ) ≤ 1/6 := (div_le_iff₀ (by positivity)).mpr (by
      have hy' : (y:ℝ) ≤ r := by exact_mod_cast hy
      linarith)
    have hp' : 0 ≤ brownianBridgePath T (K/2) (K/2) p y := hp y hyT
    simp only [brownianBridgePath,ContinuousMap.coe_mk,bridge] at hp' ⊢
    rw [sub_self,mul_zero,add_zero] at hp'
    have h := mul_le_mul_of_nonneg_right hratio (show 0 ≤ K by linarith)
    nlinarith
  refine le_trans ?_ (measure_mono hE)
  have hK₀ : 0 < K/2 := by linarith
  rw [show brownianPathLaw E = _ from measure_brownianBridgePath_nonneg hK₀ hK₀ hT]
  have hExp : exp (-2*(K/2)*(K/2)/(T:ℝ)) ≤ 1/2 := by
    refine (exp_le_exp.mpr (show -2*(K/2)*(K/2)/(T:ℝ) ≤ -1 from
      (div_le_iff₀ (by positivity)).mpr (by nlinarith))).trans ?_
    rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num : (0:ℝ) < 1/2)]
    norm_num
    linarith [add_one_le_exp (1:ℝ)]
  have hExp' : ENNReal.ofReal (exp (-2*(K/2)*(K/2)/(T:ℝ))) ≤ 1/2 := by
    exact (ENNReal.ofReal_le_ofReal hExp).trans_eq (by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)]; norm_num)
  exact (show (1/2:ℝ≥0∞) = 1-1/2 by norm_num).le.trans (tsub_le_tsub_left hExp' 1)

/-- The right-window event in (3.6). -/
@[expose] def unboundRightWindowHit (r K : ℝ) : Set C(ℝ,ℝ) :=
  {f | ∃ y ∈ Icc 1 (1+r), -K ≤ f y}

theorem isClosed_unboundRightWindowHit (r K : ℝ) : IsClosed (unboundRightWindowHit r K) := by
  let D := Icc (1:ℝ) (1+r)
  let : CompactSpace D := isCompact_iff_compactSpace.mp isCompact_Icc
  let : LocallyCompactSpace D := inferInstance
  let G (f : C(ℝ,ℝ)) := f.restrict D
  have hG : Continuous G := by
    change Continuous (fun f : C(ℝ,ℝ) ↦ f.comp ⟨Subtype.val,continuous_subtypeVal⟩)
    fun_prop
  have he : unboundRightWindowHit r K = G ⁻¹' {g : C(D,ℝ) | ∃ y, -K ≤ g y} := by
    ext f
    exact ⟨fun ⟨y,hy,hf⟩ ↦ ⟨⟨y,hy⟩,hf⟩,fun ⟨y,hf⟩ ↦ ⟨y,y.property,hf⟩⟩
  rw [he]
  exact (isClosed_window_hit K).preimage hG

theorem measurableSet_unboundRightWindowHit_exterior {q r K : ℝ} (hq : q ≤ 1) :
    @MeasurableSet C(ℝ,ℝ)
      (MeasurableSpace.comap (fun f : C(ℝ,ℝ) ↦ fun y : ↥((Ioo 0 q)ᶜ) ↦ f y) inferInstance)
      (unboundRightWindowHit r K) := by
  let D := Icc (1:ℝ) (1+r)
  let : CompactSpace D := isCompact_iff_compactSpace.mp isCompact_Icc
  let : LocallyCompactSpace D := inferInstance
  let trace (f : C(ℝ,ℝ)) (y : ↥((Ioo 0 q)ᶜ)) := f y
  let G (f : C(ℝ,ℝ)) := f.restrict D
  have mG : Measurable[(MeasurableSpace.comap trace inferInstance)] G := by
    let : MeasurableSpace C(ℝ,ℝ) := MeasurableSpace.comap trace inferInstance
    apply ContinuousMap.measurable_iff_eval.mpr
    intro y
    let z : ↥((Ioo 0 q)ᶜ) := ⟨y.val,fun hy ↦ not_lt_of_ge (hq.trans y.property.1) hy.2⟩
    exact (measurable_pi_apply z).comp (comap_measurable trace)
  have he : unboundRightWindowHit r K = G ⁻¹' {g : C(D,ℝ) | ∃ y, -K ≤ g y} := by
    ext f
    exact ⟨fun ⟨y,hy,hf⟩ ↦ ⟨⟨y,hy⟩,hf⟩,fun ⟨y,hf⟩ ↦ ⟨y,y.property,hf⟩⟩
  rw [he]
  exact mG (isClosed_window_hit K).measurableSet

/-- The left-window event in (3.6). -/
@[expose] def unboundLeftWindowAbove (r K : ℝ) : Set C(ℝ,ℝ) :=
  {f | ∀ y ∈ Icc 0 r, K ≤ f y}

theorem isClosed_unboundLeftWindowAbove (r K : ℝ) : IsClosed (unboundLeftWindowAbove r K) := by
  rw [show unboundLeftWindowAbove r K = ⋂ y : Icc (0:ℝ) r, {f : C(ℝ,ℝ) | K ≤ f y} by
    ext f
    simp [unboundLeftWindowAbove]]
  exact isClosed_iInter fun y ↦ isClosed_le continuous_const (continuous_eval_const (y : ℝ))

/-- Integrating the stopped bridge domination over the two exterior events
gives (3.7) and the upper tail used in Proposition 3.2. -/
theorem measure_unboundHeight_ge_of_stoppedBridge {r : ℝ≥0} (hr : r ≤ 1/6)
    {K : ℝ} (hK : 2 ≤ K) (μ : Measure C(ℝ,ℝ)) (δ : ℝ≥0∞)
    (hRight : μ (unboundRightWindowHit r K)ᶜ ≤ δ)
    (hLeft : μ (unboundLeftWindowAbove r K) ≤ δ)
    (hGibbs :
      (∫⁻ f in unboundRightWindowHit r K ∩ {f | 2*K ≤ f 0},
        (brownianPathLaw {p | ∀ y ≤ r, K ≤
          brownianBridgePath (unboundWindowStoppingPoint r K f).toNNReal (2*K) (-K) p y}) ∂μ) ≤
        μ (unboundRightWindowHit r K ∩ {f | 2*K ≤ f 0} ∩ unboundLeftWindowAbove r K)) :
    μ {f | 2*K ≤ f 0} ≤ δ+2*δ := by
  classical
  let A := unboundRightWindowHit r K
  let B := {f : C(ℝ,ℝ) | 2*K ≤ f 0}
  let C := unboundLeftWindowAbove r K
  let q (f : C(ℝ,ℝ)) := brownianPathLaw {p | ∀ y ≤ r, K ≤
    brownianBridgePath (unboundWindowStoppingPoint r K f).toNNReal (2*K) (-K) p y}
  have hq (f : C(ℝ,ℝ)) : 1/2 ≤ q f := by
    obtain ⟨hT,_⟩ := unboundWindowStoppingPoint_mem (show 0 ≤ (r:ℝ) from r.property) f
    have h₀ : 1 ≤ unboundWindowStoppingPoint r K f := hT.1
    have hCo := Real.coe_toNNReal _ ((by norm_num : (0:ℝ) ≤ 1).trans h₀)
    apply half_le_measure_brownianBridgePath_window hr _ _ hK
    · exact_mod_cast hCo.symm ▸ h₀
    · have h₁ : ((unboundWindowStoppingPoint r K f).toNNReal : ℝ) ≤ 1+(r:ℝ) := hCo.trans_le hT.2
      exact_mod_cast h₁
  have hMass : (1/2:ℝ≥0∞)*μ (A∩B) ≤ μ C := calc
    _ = ∫⁻ _ in A∩B, (1/2:ℝ≥0∞) ∂μ := by rw [lintegral_const,Measure.restrict_apply_univ]
    _ ≤ ∫⁻ f in A∩B, q f ∂μ := lintegral_mono hq
    _ ≤ μ (A∩B∩C) := hGibbs
    _ ≤ μ C := measure_mono inter_subset_right
  have hAB : μ (A∩B) ≤ 2*δ := by
    have h : (2:ℝ≥0∞)*((1/2)*μ (A∩B)) ≤ 2*δ := by gcongr; exact hMass.trans hLeft
    rwa [← mul_assoc,one_div,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul] at h
  exact (measure_mono (show B ⊆ Aᶜ ∪ (A∩B) from fun f hf ↦
    if ha : f ∈ A then Or.inr ⟨ha,hf⟩ else Or.inl ha)).trans
    ((measure_union_le _ _).trans (add_le_add hRight hAB))

end HalfSpaceKPZ.Polymer

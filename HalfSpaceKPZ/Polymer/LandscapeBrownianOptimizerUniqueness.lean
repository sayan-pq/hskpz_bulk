module

public import HalfSpaceKPZ.Polymer.LandscapeBrownianOptimizerTightness
public import HalfSpaceKPZ.Probability.BrownianWindowPerturbedMaximizer
public import HalfSpaceKPZ.Probability.LinearTiltMaximizers
import Mathlib.Topology.Maps.Proper.Basic

/-! # A Brownian-start reward has an almost-sure unique maximizing source -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- At any fixed target and drift, an independent Brownian start has a
unique maximizing source on each given compact window. The sheet law can
be any finite measure on continuous sheets. -/
theorem ae_existsUnique_landscapeBrownianCompactOptimizer
    (μ : Measure C(ℝ × ℝ,ℝ)) [IsFiniteMeasure μ] (a d y : ℝ)
    {T : ℝ≥0} (hT : 0 < T) :
    ∀ᵐ p ∂(brownianPathPairLaw.prod μ), ∃! x : Iic T, ∀ z : Iic T,
      landscapeBrownianStart d p.1 (a+z.val)+p.2 (a+z.val,y) ≤
        landscapeBrownianStart d p.1 (a+x.val)+p.2 (a+x.val,y) := by
  let G (f : C(ℝ × ℝ,ℝ)) : C(Iic T,ℝ) :=
    ⟨fun t ↦ d*(a+t.val)+f (a+t.val,y),by fun_prop⟩
  let : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace
  have mG : Measurable G := ContinuousMap.measurable_iff_eval.mpr fun t ↦
    (ContinuousMap.measurable_eval (a+t.val,y)).const_add _
  have hσ : (√2:ℝ) ≠ 0 := by positivity
  filter_upwards [ae_existsUnique_twoSidedBrownianWindow_independent_perturbed_maximizer μ hT a hσ G mG]
    with p hp
  have hEval (t : Iic T) : √2*twoSidedBrownianPath p.1 (a+t.val)+G p.2 t =
      landscapeBrownianStart d p.1 (a+t.val)+p.2 (a+t.val,y) := by
    exact (add_assoc _ _ _).symm
  simpa only [hEval] using hp

/-- A continuous real path has two distinct global maximizers. -/
@[expose] def rewardMultipleMaximizers : Set C(ℝ, ℝ) :=
  {f | ∃ x y : ℝ, x < y ∧ (∀ z, f z ≤ f x) ∧ (∀ z, f z ≤ f y)}

theorem measurableSet_rewardMultipleMaximizers : MeasurableSet rewardMultipleMaximizers := by
  let K (n : ℕ) := Icc (-(n:ℝ)) (n:ℝ)
  let S (n : ℕ) : Set (C(ℝ,ℝ) × (K n × K n)) := {p |
    1/((n:ℝ)+1) ≤ (p.2.2:ℝ)-(p.2.1:ℝ) ∧ (∀ z, p.1 z ≤ p.1 p.2.1) ∧ (∀ z, p.1 z ≤ p.1 p.2.2)}
  have hS (n : ℕ) : IsClosed (S n) := by
    let X := C(ℝ,ℝ) × (K n × K n)
    let x (p : X) : ℝ := p.2.1
    let y (p : X) : ℝ := p.2.2
    have cx : Continuous x := continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)
    have cy : Continuous y := continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)
    let cF (p : X) : C(ℝ,ℝ) := p.1
    have cFC : Continuous cF := continuous_fst
    have cxF : Continuous (fun p ↦ cF p (x p)) := continuous_eval.comp' (cFC.prodMk cx)
    have cyF : Continuous (fun p ↦ cF p (y p)) := continuous_eval.comp' (cFC.prodMk cy)
    have he : S n = {p : X | 1/((n:ℝ)+1) ≤ y p-x p} ∩
        ((⋂ z : ℝ, {p : X | cF p z ≤ cF p (x p)}) ∩ ⋂ z : ℝ, {p : X | cF p z ≤ cF p (y p)}) := by
      ext p
      simp only [S, x, y, cF, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      rfl
    rw [he]
    exact (isClosed_le continuous_const (cy.sub cx)).inter
      ((isClosed_iInter fun z ↦ isClosed_le ((continuous_eval_const z).comp' cFC) cxF).inter
        (isClosed_iInter fun z ↦ isClosed_le ((continuous_eval_const z).comp' cFC) cyF))
  have hProj (n : ℕ) : IsClosed (Prod.fst '' S n) := by
    let : CompactSpace (K n) := isCompact_iff_compactSpace.mp isCompact_Icc
    exact isClosedMap_fst_of_compactSpace _ (hS n)
  have he : rewardMultipleMaximizers = ⋃ n, Prod.fst '' S n := by
    ext f
    constructor
    · rintro ⟨x,y,hxy,hx,hy⟩
      obtain ⟨m,hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hxy)
      obtain ⟨n,hn⟩ := exists_nat_ge (max |x| |y|)
      let N := max n m
      have hN (z : ℝ) (hz : |z| ≤ max |x| |y|) : z ∈ K N :=
        abs_le.mp (hz.trans (hn.trans (Nat.cast_le.mpr (le_max_left _ _))))
      have hSep : 1/((N:ℝ)+1) ≤ y-x :=
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ (le_max_right n m))).trans hm.le
      apply mem_iUnion.mpr
      exact ⟨N,(f,⟨x,hN x (le_max_left _ _)⟩,⟨y,hN y (le_max_right _ _)⟩),⟨hSep,hx,hy⟩,rfl⟩
    · intro h
      obtain ⟨n,⟨p,hp,rfl⟩⟩ := mem_iUnion.mp h
      have hSep : 0 < (p.2.2:ℝ)-(p.2.1:ℝ) := (by positivity : 0 < 1/((n:ℝ)+1)).trans_le hp.1
      exact ⟨p.2.1,p.2.2,sub_pos.mp hSep,hp.2.1,hp.2.2⟩
  rw [he]
  exact MeasurableSet.iUnion fun n ↦ (hProj n).measurableSet

/-- For any deterministic reward, increasing the linear tilt orders all
maximizers. The tilts with two maximizers form a countable set. -/
theorem countable_rewardMultipleMaximizers_linear_tilt (f : ℝ → ℝ) :
    {d : ℝ | ∃ x y : ℝ, x < y ∧ (∀ z, f z+d*z ≤ f x+d*x) ∧ (∀ z, f z+d*z ≤ f y+d*y)}.Countable := by
  simpa only [mem_univ, exists_prop, true_and, forall_const] using
    countable_linearTilt_multipleMaximizers (univ : Set ℝ) f

private def landscapeBrownianRewardPath (y : ℝ) (p : ℝ × (BrownianPathPair × C(ℝ × ℝ,ℝ))) : C(ℝ,ℝ) :=
  landscapeInitialRewardSlice y (landscapeBrownianStartPath p.1 p.2.1,p.2.2)

private theorem measurable_landscapeBrownianRewardPath (y : ℝ) : Measurable (landscapeBrownianRewardPath y) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  change Measurable (fun p : ℝ × (BrownianPathPair × C(ℝ × ℝ,ℝ)) ↦
    √2*twoSidedBrownianPath p.2.1 x+p.1*x+p.2.2 (x,y))
  exact ((((ContinuousMap.measurable_eval x).comp (measurable_twoSidedBrownianPath.comp
    (measurable_fst.comp measurable_snd))).const_mul _).add (measurable_fst.mul_const _)).add
    ((ContinuousMap.measurable_eval (x,y)).comp (measurable_snd.comp measurable_snd))

private theorem recentered_mem_rewardMultipleMaximizers (a : ℝ) (f : C(ℝ,ℝ)) :
    recenteredRealPath a f ∈ rewardMultipleMaximizers ↔ f ∈ rewardMultipleMaximizers := by
  constructor
  · rintro ⟨x,y,hxy,hx,hy⟩
    refine ⟨a+x,a+y,by linarith only [hxy],fun z ↦ ?_,fun z ↦ ?_⟩
    · have h := hx (z-a)
      change f (a+(z-a))-f a ≤ f (a+x)-f a at h
      rw [show a+(z-a) = z by ring] at h
      linarith only [h]
    · have h := hy (z-a)
      change f (a+(z-a))-f a ≤ f (a+y)-f a at h
      rw [show a+(z-a) = z by ring] at h
      linarith only [h]
  · rintro ⟨x,y,hxy,hx,hy⟩
    refine ⟨x-a,y-a,sub_lt_sub_right hxy a,fun z ↦ ?_,fun z ↦ ?_⟩
    · change f (a+z)-f a ≤ f (a+(x-a))-f a
      rw [show a+(x-a) = x by ring]
      exact sub_le_sub_right (hx _) _
    · change f (a+z)-f a ≤ f (a+(y-a))-f a
      rw [show a+(y-a) = y by ring]
      exact sub_le_sub_right (hy _) _

/-- The exact recentered reward law transfers the pathwise countable
exceptional tilt set to a null event at every deterministic tilt and target. -/
theorem ae_notMem_rewardMultipleMaximizers_landscapeBrownianReward
    (μ : Measure C(ℝ × ℝ, ℝ)) [IsProbabilityMeasure μ]
    (hShift : ∀ a b, (μ.map correctedLandscapeUnitSheet).map (shiftedLandscapeUnitSheet a b) =
      μ.map correctedLandscapeUnitSheet) (d y : ℝ) :
    ∀ᵐ p ∂(brownianPathPairLaw.prod μ),
      landscapeInitialRewardSlice y (landscapeBrownianStartPath d p.1,p.2) ∉ rewardMultipleMaximizers := by
  let ρ := brownianPathPairLaw.prod μ
  let θ := volume.restrict (Icc (0:ℝ) 1)
  let S : Set (ℝ × (BrownianPathPair × C(ℝ × ℝ,ℝ))) :=
    landscapeBrownianRewardPath y ⁻¹' rewardMultipleMaximizers
  have mS : MeasurableSet S := measurable_landscapeBrownianRewardPath y measurableSet_rewardMultipleMaximizers
  have hZero : (θ.prod ρ) S = 0 := by
    rw [Measure.prod_apply_symm mS]
    apply lintegral_eq_zero_of_ae_eq_zero
    apply ae_of_all
    intro p
    let f (x : ℝ) := √2*twoSidedBrownianPath p.1 x+p.2 (x,y)
    have hE : (fun d : ℝ ↦ (d,p)) ⁻¹' S =
        {d : ℝ | ∃ x z : ℝ, x < z ∧ (∀ w, f w+d*w ≤ f x+d*x) ∧ (∀ w, f w+d*w ≤ f z+d*z)} := by
      ext q
      simp only [S, rewardMultipleMaximizers, mem_preimage, mem_ofPred_eq]
      change (∃ x z : ℝ, x < z ∧
        (∀ w, (√2*twoSidedBrownianPath p.1 w+q*w)+p.2 (w,y) ≤ (√2*twoSidedBrownianPath p.1 x+q*x)+p.2 (x,y)) ∧
        (∀ w, (√2*twoSidedBrownianPath p.1 w+q*w)+p.2 (w,y) ≤ (√2*twoSidedBrownianPath p.1 z+q*z)+p.2 (z,y))) ↔ _
      simp only [f, add_right_comm]
    change θ ((fun d : ℝ ↦ (d,p)) ⁻¹' S) = 0
    rw [hE]
    exact (countable_rewardMultipleMaximizers_linear_tilt f).measure_zero θ
  let B := (ρ.map (recenteredLandscapeBrownianReward 0 0)) rewardMultipleMaximizers
  have hSame (q : ℝ) : ρ (Prod.mk q ⁻¹' S) = B := by
    have hSet : Prod.mk q ⁻¹' S = recenteredLandscapeBrownianReward q y ⁻¹' rewardMultipleMaximizers := by
      ext p
      exact (recentered_mem_rewardMultipleMaximizers (y+q/2) (landscapeBrownianRewardPath y (q,p))).symm
    rw [hSet, ← Measure.map_apply (measurable_recenteredLandscapeBrownianReward q y)
      measurableSet_rewardMultipleMaximizers, map_recenteredLandscapeBrownianReward_eq μ q y (hShift _ _)]
  have hB : B = 0 := by
    rw [Measure.prod_apply mS] at hZero
    simp only [hSame, lintegral_const, θ, Measure.restrict_apply_univ, Real.volume_Icc,
      sub_zero, ENNReal.ofReal_one, mul_one] at hZero
    exact hZero
  have hNull := (hSame d).trans hB
  exact (measure_eq_zero_iff_ae_notMem.mp hNull).mono fun _ hp ↦ hp

/-- The independent Brownian initial profile has exactly one maximizing
source at each deterministic drift and target on every actual unit-sheet cluster. -/
theorem ae_existsUnique_landscapeBrownianOptimizer_of_actualUnitSheetCluster
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ)) (mY : ∀ n, Measurable (Y n))
    (hY : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y n ω w =
      landscapeSHEHeight F (hT n) ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω)
    (μ : ProbabilityMeasure C(ℝ × ℝ,ℝ))
    (hμ : TendstoInDistribution Y atTop id (fun _ ↦ whiteNoiseLaw) μ.toMeasure) (d y : ℝ) :
    ∀ᵐ p ∂(brownianPathPairLaw.prod μ.toMeasure), ∃! x : ℝ, ∀ z : ℝ,
      landscapeBrownianStart d p.1 z+p.2 (z,y) ≤ landscapeBrownianStart d p.1 x+p.2 (x,y) := by
  let ρ := brownianPathPairLaw.prod μ.toMeasure
  let W (p : BrownianPathPair × C(ℝ × ℝ,ℝ)) := landscapeBrownianRewardPath y (d,p)
  let c := y+d/2
  have hShift (a b : ℝ) : (μ.toMeasure.map correctedLandscapeUnitSheet).map (shiftedLandscapeUnitSheet a b) =
      μ.toMeasure.map correctedLandscapeUnitSheet := by
    rw [Measure.map_map (continuous_shiftedLandscapeUnitSheet a b).measurable
      continuous_correctedLandscapeUnitSheet.measurable]
    simpa only [Function.comp_id] using
      map_correctedLandscapeUnitSheet_shift_eq_of_tendstoInDistribution F T hT Y mY hY id hμ a b
  have hA : ∀ᵐ p ∂ρ, W p ∉ rewardMultipleMaximizers :=
    ae_notMem_rewardMultipleMaximizers_landscapeBrownianReward μ.toMeasure hShift d y
  have hE : ∀ᵐ p ∂ρ, ∃ x : ℝ, ∀ z : ℝ, W p z ≤ W p x := by
    rw [ae_iff]
    apply le_antisymm _ zero_le
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨R,hR,hP⟩ := exists_measure_recenteredLandscapeBrownianReward_outside_lt_of_actualUnitSheetCluster
      F mF hLaw T hT hScale Y mY hY μ hμ hε
    have hUpper := hP d y
    rw [Measure.map_apply (measurable_recenteredLandscapeBrownianReward d y)
      (isOpen_rewardAboveOutside R).measurableSet] at hUpper
    rw [zero_add]
    refine (measure_mono (t := recenteredLandscapeBrownianReward d y ⁻¹' rewardAboveOutside R) ?_).trans hUpper.le
    intro p hp
    by_contra h
    have h' : recenteredRealPath c (W p) ∉ rewardAboveOutside R := h
    obtain ⟨x,hx⟩ := (exists_reward_maximizer_and_mem_of_notMem_rewardAboveOutside hR _ h').1
    apply hp
    refine ⟨c+x,fun z ↦ ?_⟩
    have hz := hx (z-c)
    change W p (c+(z-c))-W p c ≤ W p (c+x)-W p c at hz
    rw [show c+(z-c) = z by ring] at hz
    linarith only [hz]
  filter_upwards [hA,hE] with p hp h
  obtain ⟨x,hx⟩ := h
  change ∃! x, ∀ z, W p z ≤ W p x
  refine ⟨x,hx,fun z hz ↦ ?_⟩
  rcases lt_trichotomy z x with h|rfl|h
  · exact (hp ⟨z,x,h,hz,hx⟩).elim
  · rfl
  · exact (hp ⟨x,z,h,hx,hz⟩).elim

end HalfSpaceKPZ.Polymer

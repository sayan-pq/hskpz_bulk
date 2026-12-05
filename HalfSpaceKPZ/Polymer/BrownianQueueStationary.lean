module

public import HalfSpaceKPZ.Probability.BrownianDrift
public import HalfSpaceKPZ.Probability.TwoSidedBrownianRecentering
public import HalfSpaceKPZ.Polymer.LineEnsembleTropicalPitman
import HalfSpaceKPZ.Probability.BrownianPathVersion

/-! # A stationary Brownian workload at a deterministic cut -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

@[expose] def queuePastHalf (f : C(ℝ,ℝ)) : C(ℝ≥0,ℝ) where
  toFun u := -(f (-(u:ℝ)))
  continuous_toFun := (f.continuous.comp NNReal.continuous_coe.neg).neg

@[expose] def queueFutureHalf (f : C(ℝ,ℝ)) : C(ℝ≥0,ℝ) where
  toFun u := f (u:ℝ)
  continuous_toFun := f.continuous.comp NNReal.continuous_coe

private theorem measurable_queuePastHalf : Measurable queuePastHalf :=
  ContinuousMap.measurable_iff_eval.mpr fun u ↦ (ContinuousMap.measurable_eval (-(u:ℝ))).neg

private theorem measurable_queueFutureHalf : Measurable queueFutureHalf :=
  ContinuousMap.measurable_iff_eval.mpr fun u ↦ ContinuousMap.measurable_eval (u:ℝ)

/-- The reversed increments before a queue cut, in the variance-one
clock. The physical variance-two clock is obtained by doubling time. -/
@[expose] def brownianQueuePast (t : ℝ) (p : BrownianPathPair) : C(ℝ≥0,ℝ) :=
  queuePastHalf (recenteredRealPath (2*t) (twoSidedBrownianPath p))

/-- The independent forward increments in the variance-one clock. -/
@[expose] def brownianQueueFuture (t : ℝ) (p : BrownianPathPair) : C(ℝ≥0,ℝ) :=
  queueFutureHalf (recenteredRealPath (2*t) (twoSidedBrownianPath p))

theorem measurable_brownianQueuePast (t : ℝ) : Measurable (brownianQueuePast t) :=
  measurable_queuePastHalf.comp ((measurable_recenteredRealPath (2*t)).comp measurable_twoSidedBrownianPath)

theorem measurable_brownianQueueFuture (t : ℝ) : Measurable (brownianQueueFuture t) :=
  measurable_queueFutureHalf.comp ((measurable_recenteredRealPath (2*t)).comp measurable_twoSidedBrownianPath)

private def centeredQueueBranch (p : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  p-ContinuousMap.const _ (p 0)

private theorem measurable_centeredQueueBranch : Measurable centeredQueueBranch :=
  ContinuousMap.measurable_iff_eval.mpr fun u ↦ (ContinuousMap.measurable_eval u).sub
    (ContinuousMap.measurable_eval 0)

private theorem map_centeredQueueBranch : brownianPathLaw.map centeredQueueBranch = brownianPathLaw := by
  have h : centeredQueueBranch =ᵐ[brownianPathLaw] id := by
    filter_upwards [isBrownianReal_eval_brownianPathLaw.eval_zero_ae_eq_zero] with p hp
    ext u
    change p u-p 0 = p u
    rw [hp,sub_zero]
  rw [Measure.map_congr h,Measure.map_id]

private theorem map_negCenteredQueueBranch :
    brownianPathLaw.map (fun p ↦ -centeredQueueBranch p) = brownianPathLaw := by
  let B (u : ℝ≥0) (p : C(ℝ≥0,ℝ)) := p u
  have h : IsPreBrownianReal B brownianPathLaw := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal
  have h' : IsPreBrownianReal (fun u p ↦ (-centeredQueueBranch p) u) brownianPathLaw := by
    apply h.neg.congr
    intro u
    filter_upwards [h.eval_zero_ae_eq_zero] with p hp
    change p 0 = 0 at hp
    change - (p u) = -(p u-p 0)
    rw [hp,sub_zero]
  exact (hasLaw_brownianPath_of_isPreBrownianReal _ measurable_centeredQueueBranch.neg h').map_eq

/-- The reversed past and the future at any deterministic cut are
independent Brownian paths, jointly on continuous path space. -/
theorem map_brownianQueuePast_future (t : ℝ) :
    brownianPathPairLaw.map (fun p ↦ (brownianQueuePast t p,brownianQueueFuture t p)) =
      brownianPathLaw.prod brownianPathLaw := by
  let F (p : C(ℝ,ℝ)) := (queuePastHalf p,queueFutureHalf p)
  have mF : Measurable F := measurable_queuePastHalf.prodMk measurable_queueFutureHalf
  have hRead : (fun p ↦ (brownianQueuePast t p,brownianQueueFuture t p)) =
      (F ∘ recenteredRealPath (2*t)) ∘ twoSidedBrownianPath := rfl
  rw [hRead,← Measure.map_map (mF.comp (measurable_recenteredRealPath (2*t)))
    measurable_twoSidedBrownianPath,← Measure.map_map mF (measurable_recenteredRealPath (2*t)),
    map_recenteredRealPath_twoSidedBrownian,Measure.map_map mF measurable_twoSidedBrownianPath]
  have he : F ∘ twoSidedBrownianPath = Prod.map (-centeredQueueBranch) centeredQueueBranch ∘ Prod.swap := by
    funext p
    apply Prod.ext
    · ext u
      change -twoSidedBrownianPath p (-(u:ℝ)) = -(p.2 u-p.2 0)
      rw [twoSidedBrownianPath_nonpos]
    · ext u
      exact twoSidedBrownianPath_nonneg p u
  have hSwap : MeasurePreserving (Prod.swap : BrownianPathPair → BrownianPathPair)
      brownianPathPairLaw brownianPathPairLaw := Measure.measurePreserving_swap
  rw [he,← Measure.map_map (measurable_centeredQueueBranch.neg.prodMap measurable_centeredQueueBranch)
    measurable_swap,hSwap.map_eq]
  unfold brownianPathPairLaw
  rw [← Measure.map_prod_map _ _ measurable_centeredQueueBranch.neg measurable_centeredQueueBranch]
  change (brownianPathLaw.map fun p ↦ -centeredQueueBranch p).prod
    (brownianPathLaw.map centeredQueueBranch) = _
  rw [map_negCenteredQueueBranch,map_centeredQueueBranch]

/-- The stationary variance-two queue content just before a cut. Its
negative drift parameter is the exponential workload rate. -/
@[expose] def brownianQueueWorkload (θ t : ℝ) (p : BrownianPathPair) : ℝ :=
  brownianDriftSup (θ/2) (brownianQueuePast t p)

theorem measurable_brownianQueueWorkload (θ t : ℝ) : Measurable (brownianQueueWorkload θ t) :=
  (measurable_brownianDriftSup (θ/2)).comp (measurable_brownianQueuePast t)

/-- At every deterministic cut the workload is exponential of rate
`θ`, independently of the entire forward Brownian increment path. -/
theorem map_brownianQueueWorkload_future {θ : ℝ} (hθ : 0 < θ) (t : ℝ) :
    brownianPathPairLaw.map (fun p ↦ (brownianQueueWorkload θ t p,brownianQueueFuture t p)) =
      (expMeasure θ).prod brownianPathLaw := by
  change brownianPathPairLaw.map (Prod.map (brownianDriftSup (θ/2)) id ∘
    fun p ↦ (brownianQueuePast t p,brownianQueueFuture t p)) = _
  rw [← Measure.map_map ((measurable_brownianDriftSup _).prodMap measurable_id)
    ((measurable_brownianQueuePast t).prodMk (measurable_brownianQueueFuture t)),
    map_brownianQueuePast_future,← Measure.map_prod_map _ _ (measurable_brownianDriftSup _) measurable_id,
    Measure.map_id,(hasLaw_brownianDriftSup_half_expMeasure hθ).map_eq]

theorem hasLaw_brownianQueuePast (t : ℝ) :
    HasLaw (brownianQueuePast t) brownianPathLaw brownianPathPairLaw := by
  refine ⟨(measurable_brownianQueuePast t).aemeasurable,?_⟩
  have h := congrArg (fun μ : Measure BrownianPathPair ↦ μ.map Prod.fst) (map_brownianQueuePast_future t)
  rw [Measure.map_map measurable_fst ((measurable_brownianQueuePast t).prodMk (measurable_brownianQueueFuture t))] at h
  exact h.trans (measurePreserving_fst (μ := brownianPathLaw) (ν := brownianPathLaw)).map_eq

/-- The net input of the stationary reflected process in its physical
clock. Its drift is `−θ` and its variance rate is two. -/
@[expose] def brownianQueueInput (θ : ℝ) (p : BrownianPathPair) : C(ℝ,ℝ) where
  toFun t := twoSidedBrownianPath p (2*t)-θ*t
  continuous_toFun := ((twoSidedBrownianPath p).continuous.comp (continuous_id.const_mul 2)).sub
    (continuous_id.const_mul θ)

/-- The queue content is the largest input increment ending at the
cut over the entire past. The range defining it is bounded above. -/
theorem ae_brownianQueueWorkload_eq_pastSup {θ : ℝ} (hθ : 0 < θ) (t : ℝ) :
    ∀ᵐ p ∂brownianPathPairLaw,
      let X := brownianQueueInput θ p
      let S := (fun s ↦ X t-X s) '' Iic t
      BddAbove S ∧ brownianQueueWorkload θ t p = sSup S := by
  have hb : 0 < θ/2 := by positivity
  have hPast : MeasurePreserving (brownianQueuePast t) brownianPathPairLaw brownianPathLaw :=
    ⟨measurable_brownianQueuePast t,(hasLaw_brownianQueuePast t).map_eq⟩
  have h := hPast.quasiMeasurePreserving.ae (ae_brownianDriftSup_eq_sSup hb)
  have hCap := hPast.quasiMeasurePreserving.ae (ae_brownianDriftPath_le_sup hb)
  filter_upwards [h,hCap] with p hp hB
  let X := brownianQueueInput θ p
  have he : range (fun u : ℝ≥0 ↦ brownianQueuePast t p u-(θ/2)*(u:ℝ)) =
      (fun s ↦ X t-X s) '' Iic t := by
    ext z
    constructor
    · rintro ⟨u,rfl⟩
      refine ⟨t-(u:ℝ)/2,sub_le_self _ (by positivity),?_⟩
      change twoSidedBrownianPath p (2*t)-θ*t-
        (twoSidedBrownianPath p (2*(t-(u:ℝ)/2))-θ*(t-(u:ℝ)/2)) =
          -(twoSidedBrownianPath p (2*t + -(u:ℝ))-twoSidedBrownianPath p (2*t))-(θ/2)*(u:ℝ)
      rw [show 2*(t-(u:ℝ)/2) = 2*t+ -(u:ℝ) by ring]
      ring
    · rintro ⟨s,hs,rfl⟩
      let u := (2*(t-s)).toNNReal
      have hu : (u:ℝ) = 2*(t-s) := Real.coe_toNNReal _ (by have : s ≤ t := hs; positivity)
      refine ⟨u,?_⟩
      change -(twoSidedBrownianPath p (2*t + -(u:ℝ))-twoSidedBrownianPath p (2*t))-(θ/2)*(u:ℝ) =
        twoSidedBrownianPath p (2*t)-θ*t-(twoSidedBrownianPath p (2*s)-θ*s)
      rw [hu,show 2*t + -(2*(t-s)) = 2*s by ring]
      ring
  change BddAbove ((fun s ↦ X t-X s) '' Iic t) ∧
    brownianQueueWorkload θ t p = sSup ((fun s ↦ X t-X s) '' Iic t)
  rw [← he]
  exact ⟨⟨brownianQueueWorkload θ t p,by rintro _ ⟨u,rfl⟩; exact hB u⟩,hp⟩

/-- Splitting the past at a finite cut gives the reflected-motion
recursion for the workload and its finite-window regulator. -/
theorem sSup_pastIncrement_eq_max_runningMaximum (X : C(ℝ,ℝ)) {s t : ℝ} (hst : s ≤ t)
    (hBdd : BddAbove ((fun u ↦ X t-X u) '' Iic t)) :
    sSup ((fun u ↦ X t-X u) '' Iic t) =
      max (sSup ((fun u ↦ X s-X u) '' Iic s)+X t-X s)
        (X t+pitmanRunningMaximum (-X) s t) := by
  let F (u : ℝ) := (-X) '' Iic u
  let G := (-X) '' Icc s t
  have hBt : BddAbove (F t) := by
    obtain ⟨c,hc⟩ := hBdd
    refine ⟨c-X t,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    have h := hc ⟨u,hu,rfl⟩
    change -X u ≤ c-X t
    linarith only [h]
  have hBs : BddAbove (F s) := hBt.mono (image_mono (Iic_subset_Iic.mpr hst))
  have hBg : BddAbove G := hBt.mono (image_mono Icc_subset_Iic_self)
  have hN (u : ℝ) : (F u).Nonempty := ⟨(-X) u,⟨u,le_rfl,rfl⟩⟩
  have hNG : G.Nonempty := ⟨(-X) s,⟨s,⟨le_rfl,hst⟩,rfl⟩⟩
  have hSplit : F t = F s ∪ G := by
    unfold F G
    rw [← image_union]
    congr 1
    ext u
    simp only [mem_Iic,mem_union,mem_Icc]
    constructor
    · intro h
      by_cases hu : u ≤ s
      · exact Or.inl hu
      · exact Or.inr ⟨le_of_not_ge hu,h⟩
    · exact fun h ↦ h.elim (fun h ↦ h.trans hst) And.right
  have hSup (u : ℝ) (hu : BddAbove (F u)) :
      sSup ((fun v ↦ X u-X v) '' Iic u) = sSup (F u)+X u := by
    let e : ℝ ≃o ℝ := OrderIso.addRight (X u)
    have hIm : (fun v ↦ X u-X v) '' Iic u = e '' F u := by
      unfold F
      rw [image_image]
      congr 1
      funext v
      change X u-X v = -X v+X u
      ring
    rw [hIm,← e.map_csSup' (hN u) hu]
    rfl
  rw [hSup t hBt,hSup s hBs,pitmanRunningMaximum_eq_sSup (-X) hst]
  change sSup (F t)+X t = max (sSup (F s)+X s+X t-X s) (X t+sSup G)
  rw [hSplit,csSup_union hBs (hN s) hBg hNG,← max_add_add_right]
  congr 1 <;> ring

/-- The stationary workload agrees almost surely with the finite
reflected update from its own starting value. -/
theorem ae_brownianQueueWorkload_reflect {θ : ℝ} (hθ : 0 < θ) {s t : ℝ} (hst : s ≤ t) :
    ∀ᵐ p ∂brownianPathPairLaw,
      let X := brownianQueueInput θ p
      brownianQueueWorkload θ t p =
        max (brownianQueueWorkload θ s p+X t-X s) (X t+pitmanRunningMaximum (-X) s t) := by
  filter_upwards [ae_brownianQueueWorkload_eq_pastSup hθ s,ae_brownianQueueWorkload_eq_pastSup hθ t] with p hp ht
  exact ht.2.trans ((sSup_pastIncrement_eq_max_runningMaximum (brownianQueueInput θ p) hst ht.1).trans
    (by rw [hp.2]))

end HalfSpaceKPZ.Polymer

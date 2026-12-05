module

public import HalfSpaceKPZ.Polymer.LandscapeCompactInitialRewards
public import HalfSpaceKPZ.Polymer.LandscapeBrownianStationaryScaling
public import HalfSpaceKPZ.Probability.BrownianWindowPerturbedMaximizer

/-! # Concentration of the compact Brownian-start polymer source -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Under an almost-sure compact-open coupling of continuous sheets,
the positive-temperature Brownian-start source distribution restricted
to a fixed compact interval concentrates at the unique optimizer. -/
theorem ae_tendsto_compactBrownianSourceMass_outside_optimizer
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {L : ℕ → Ω → C(ℝ × ℝ,ℝ)} {S : Ω → C(ℝ × ℝ,ℝ)} (mS : Measurable S)
    (hL : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ L n ω) atTop (𝓝 (S ω)))
    {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop) (a d y : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    ∀ᵐ p ∂(brownianPathPairLaw.prod μ),
      let K := Icc a (a+(T:ℝ))
      let f (x : ℝ) := landscapeBrownianStart d p.1 x+S p.2 (x,y)
      let F (n : ℕ) (x : ℝ) := landscapeBrownianStart d p.1 x+L n p.2 (x,y)
      ∃ z ∈ K, (∀ x ∈ K, x ≠ z → f x < f z) ∧ ∀ r > 0,
        Tendsto (fun n ↦ (∫ x in K \ Metric.ball z r, Real.exp (β n*F n x)) /
          (∫ x in K, Real.exp (β n*F n x))) atTop (𝓝 0) := by
  let G (ω : Ω) : C(Iic T,ℝ) := ⟨fun t ↦ d*(a+t.val)+S ω (a+t.val,y),by fun_prop⟩
  let : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace
  have mG : Measurable G := ContinuousMap.measurable_iff_eval.mpr fun t ↦
    ((ContinuousMap.measurable_eval (a+t.val,y)).comp mS).const_add _
  have hσ : (√2:ℝ) ≠ 0 := by positivity
  have hLp := (measurePreserving_snd (μ := brownianPathPairLaw) (ν := μ)).quasiMeasurePreserving.ae hL
  filter_upwards [ae_existsUnique_twoSidedBrownianWindow_independent_perturbed_maximizer μ hT a hσ G mG,hLp]
    with p hp hLp
  obtain ⟨v,hv,hvUnique⟩ := hp
  let R (M : C(ℝ × ℝ,ℝ)) := landscapeInitialRewardSlice y (landscapeBrownianStartPath d p.1,M)
  let f := R (S p.2)
  let F (n : ℕ) := R (L n p.2)
  let K := Icc a (a+(T:ℝ))
  let z : ℝ := a+v.val
  have hEval (t : Iic T) : √2*twoSidedBrownianPath p.1 (a+t.val)+G p.2 t = f (a+t.val) :=
    (add_assoc _ _ _).symm
  have hZ : z ∈ K := ⟨le_add_of_nonneg_right v.val.coe_nonneg,
    add_le_add_right (NNReal.coe_le_coe.mpr v.property) a⟩
  have hStrict : ∀ x ∈ K, x ≠ z → f x < f z := by
    intro x hx hne
    let t : Iic T := ⟨(x-a).toNNReal,Real.toNNReal_le_iff_le_coe.mpr (by linarith only [hx.2])⟩
    have ht : a+(t.val:ℝ) = x := by
      change a+((x-a).toNNReal:ℝ) = x
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr hx.1)]
      ring
    have hm := hv t
    rw [hEval,hEval,ht] at hm
    change f x ≤ f z at hm
    refine lt_of_le_of_ne hm ?_
    intro hEq
    have htV : t = v := hvUnique t fun w ↦ by
      rw [hEval,hEval,ht,hEq]
      simpa only [hEval] using hv w
    exact hne (ht.symm.trans (congrArg (fun q : Iic T ↦ a+(q.val:ℝ)) htV))
  refine ⟨z,hZ,hStrict,fun r hr ↦ ?_⟩
  have cR : Continuous R := (continuous_landscapeInitialRewardSlice y).comp (continuous_const.prodMk continuous_id)
  have hF : Tendsto F atTop (𝓝 f) := cR.continuousAt.tendsto.comp hLp
  have hU := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hF K isCompact_Icc
  exact tendsto_compactLaplaceMass_outside_ball (lt_add_of_pos_right a (NNReal.coe_pos.mpr hT)) hβ
    (Eventually.of_forall fun n ↦ (F n).continuous.continuousOn) f.continuous.continuousOn hU hZ hStrict hr

end HalfSpaceKPZ.Polymer

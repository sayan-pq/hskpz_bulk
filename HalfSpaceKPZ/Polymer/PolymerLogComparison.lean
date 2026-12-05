module

public import HalfSpaceKPZ.Polymer.PolymerBridgeComparison

/-! # Uniform comparison of full and Robin free energies -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The supremum of the absolute free-energy discrepancy over the endpoint
chamber of Proposition 4.2. -/
@[expose] noncomputable def bridgeLogDiscrepancy {α : ℝ}
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (a b : SpaceTime) (c : ℝ) (ω : NoiseTests → ℝ) : ℝ≥0∞ :=
  ⨆ e : bridgeComparisonDomain a b c, ENNReal.ofReal
    |Real.log (R.kernel e.val ω) - Real.log (F.kernel (fullSHEEndpointOfHalfLine e.val) ω)|

private theorem nonempty_bridgeComparisonDomain {a b : SpaceTime} (hab : a.2 < b.2)
    {c : ℝ} (hc : 0 ≤ c) : Nonempty (bridgeComparisonDomain a b c) := by
  let s := (2*a.2+b.2)/3
  let t := (a.2+2*b.2)/3
  have h₁ : a.2 < s := by dsimp [s]; linarith
  have h₂ : s < t := by dsimp [s,t]; linarith
  have h₃ : t < b.2 := by dsimp [t]; linarith
  exact ⟨⟨⟨((c,s),(c,t)),hc,hc,h₂⟩,le_rfl,le_rfl,h₁,h₃⟩⟩

/-- The chamber supremum has a measurable version obtained by evaluating
the discrepancy along a fixed countable dense sequence. -/
theorem aemeasurable_bridgeLogDiscrepancy {α : ℝ}
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mF : Measurable (Function.uncurry F.kernel)) (mR : Measurable (Function.uncurry R.kernel))
    (a b : SpaceTime) (hab : a.2 < b.2) (c : ℝ) (hc : 0 ≤ c) :
    AEMeasurable (bridgeLogDiscrepancy F R a b c) whiteNoiseLaw := by
  let X := bridgeComparisonDomain a b c
  let _ : Nonempty X := nonempty_bridgeComparisonDomain hab hc
  let q := TopologicalSpace.denseSeq X
  let G (e : X) (ω : NoiseTests → ℝ) := ENNReal.ofReal
    |Real.log (R.kernel e.val ω) - Real.log (F.kernel (fullSHEEndpointOfHalfLine e.val) ω)|
  have hm (e : X) : Measurable (G e) := by
    have hmR : Measurable (R.kernel e.val) := mR.comp (measurable_const.prodMk measurable_id)
    have hmF : Measurable (F.kernel (fullSHEEndpointOfHalfLine e.val)) :=
      mF.comp (measurable_const.prodMk measurable_id)
    have hLog : Measurable (fun ω ↦ Real.log (R.kernel e.val ω)-
        Real.log (F.kernel (fullSHEEndpointOfHalfLine e.val) ω)) := hmR.log.sub hmF.log
    simpa only [G,Real.norm_eq_abs] using hLog.norm.ennreal_ofReal
  have hG : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun e ↦ G e ω) := by
    filter_upwards [R.ae_continuous_and_holder,F.ae_continuous_and_holder,
      ContinuousSHEVersion.ae_pos_robin α R,F.ae_pos_full] with ω hR hF hPr hPf
    have cv : Continuous (fun e : X ↦ fullSHEEndpointOfHalfLine e.val) :=
      (continuous_subtypeVal.subtype_mk _).comp continuous_subtypeVal
    have cr : Continuous (fun e : X ↦ R.kernel e.val ω) := hR.1.comp continuous_subtypeVal
    have cf : Continuous (fun e : X ↦ F.kernel (fullSHEEndpointOfHalfLine e.val) ω) := hF.1.comp cv
    exact ENNReal.continuous_ofReal.comp
      (((cr.log fun z ↦ (hPr z.val).ne').sub (cf.log fun z ↦ (hPf (fullSHEEndpointOfHalfLine z.val)).ne')).abs)
  refine (Measurable.iSup fun n ↦ hm (q n)).aemeasurable.congr ?_
  filter_upwards [hG] with ω hw
  change (⨆ n, G (q n) ω) = ⨆ e, G e ω
  refine le_antisymm (iSup_le fun n ↦ le_iSup (fun e ↦ G e ω) (q n)) (iSup_le fun e ↦ ?_)
  have hclosed : IsClosed {x : X | G x ω ≤ ⨆ n, G (q n) ω} := isClosed_le hw continuous_const
  have hsub : range q ⊆ {x : X | G x ω ≤ ⨆ n, G (q n) ω} :=
    range_subset_iff.mpr fun n ↦ le_iSup (fun n ↦ G (q n) ω) n
  exact closure_minimal hsub hclosed (TopologicalSpace.denseRange_denseSeq X e)

/-- The simultaneous logarithmic comparison of Corollary 4.4, with the
absolute discrepancy, on the event of positive quenched strip probability. -/
theorem ae_quenchedBridge_logComparison (α : ℝ)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mD : Measurable (Function.uncurry D.kernel)) (mF : Measurable (Function.uncurry F.kernel))
    (mR : Measurable (Function.uncurry R.kernel))
    (a b : SpaceTime) (ha : 0 < a.1) (hb : 0 < b.1) (hab : a.2 < b.2)
    (P : Kernel (NoiseTests → ℝ) C(Icc a.2 b.2,ℝ)) [IsMarkovKernel P]
    (hLaw : (bridgeWeightedNoise F a b).bind P =
      heatBridgeSpaceTimeKernel a b • brownianClosedBridgeLaw a b)
    (hP : ∀ {n : ℕ} (τ : Fin n → Ioo a.2 b.2), StrictMono τ → ∀ᵐ ω ∂whiteNoiseLaw,
      (P ω).map (fun f i ↦ f (bridgeInteriorTime (τ i))) =
        quenchedBridgeSkeletonLaw F ω a b (Subtype.val ∘ τ))
    {c : ℝ} (hc : 0 < c) :
    let u : SHEEndpointDomain (Ici (0:ℝ)) := ⟨(a,b),ha.le,hb.le,hab⟩
    let γ (ω : NoiseTests → ℝ) := (R.kernel u ω-D.kernel u ω)/F.kernel (fullSHEEndpointOfHalfLine u) ω
    ∀ᵐ ω ∂whiteNoiseLaw, 0 < bridgeStripProbability P c ω →
      bridgeLogDiscrepancy F R a b c ω ≤ ENNReal.ofReal
        (Real.log (1+γ ω/bridgeStripProbability P c ω)-Real.log (bridgeStripProbability P c ω)) := by
  intro u γ
  filter_upwards [ae_quenchedBridge_comparison α D F R mD mF mR a b ha hb hab P hLaw hP hc,
    ae_continuousSHEVersion_order (le_refl α) D F R R,D.ae_pos_dirichlet,F.ae_pos_full]
    with ω hcmp horder hpos hFpos hp
  apply iSup_le
  intro e
  apply ENNReal.ofReal_le_ofReal
  exact log_abs_sub_le_of_bridge_comparison hp (hFpos (fullSHEEndpointOfHalfLine u))
    (hpos e.val (hc.trans_le e.property.1) (hc.trans_le e.property.2.1))
    (horder e.val).2.1 (horder e.val).2.2.1 hcmp.1 (hcmp.2 e).1 (hcmp.2 e).2

end HalfSpaceKPZ.Polymer

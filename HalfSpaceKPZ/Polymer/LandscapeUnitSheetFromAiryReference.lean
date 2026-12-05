module

public import HalfSpaceKPZ.Polymer.LandscapeUnitSheetRankedCoupling
public import HalfSpaceKPZ.Polymer.LandscapeUnitSheetRowTails
public import HalfSpaceKPZ.Polymer.LandscapeNeighborGapLawLimit

/-! # Geometric sheet identification from ranked convergence and an Airy reference -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The DOV Airy sheet stabilization identity in its coupled form. The
continuous, diagonally stationary sheet has the Airy top line as its zero-source
row, and the characteristic last-passage differences eventually equal its
increments for every positive rational source and rational endpoint pair. -/
@[expose] def AirySheetStabilization : Prop :=
  ∃ σ : ProbabilityMeasure C(ℝ × ℝ,ℝ),
    IsParabolicAirySheetLawRelativeTo parabolicAiryRankedPathLaw σ.toMeasure

/-- The reference geometric Airy sheet has the canonical ranked margin
and the exact centered one-point laws in its positive source rows. -/
@[expose] def AirySheetReferenceCoupling : Prop :=
  ∃ P : ProbabilityMeasure ((ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ)),
    P.toMeasure.map Prod.fst = parabolicAiryRankedPathLaw ∧
    (∀ᵐ p ∂P.toMeasure, IsAirySheetLastPassagePair p.1 p.2) ∧
    ∀ x : {q : ℚ // 0 < q}, ∀ y : ℝ,
      (P.toMeasure.map Prod.snd).map (fun f ↦ f (x.val,y)+(y-(x.val:ℝ))^2) = gueTracyWidomMeasure

/-- The usual diagonally stationary geometric Airy sheet supplies the
reference coupling, including the centered point laws. -/
theorem airySheetReferenceCoupling_of_parabolicAirySheetLaw
    {σ : Measure C(ℝ × ℝ,ℝ)} (hσ : IsParabolicAirySheetLawRelativeTo parabolicAiryRankedPathLaw σ) :
    AirySheetReferenceCoupling := by
  obtain ⟨hShift,P,hRank,hSheet,hGeo⟩ := hσ
  refine ⟨P,hRank,hGeo,fun x y ↦ ?_⟩
  let t := y-(x.val:ℝ)
  let E (f : C(ℝ × ℝ,ℝ)) := f (0,t)+t^2
  let V (f : ℕ → C(ℝ,ℝ)) := f 0 t+t^2
  have mE : Measurable E := (ContinuousMap.measurable_eval (0,t)).add_const _
  have mV : Measurable V := ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply (0:ℕ))).add_const _
  have h := congrArg (fun μ : Measure C(ℝ × ℝ,ℝ) ↦ μ.map E) (hShift x.val)
  rw [Measure.map_map mE (continuous_airySheetDiagonalShift _).measurable] at h
  have hE : E ∘ airySheetDiagonalShift x.val = fun f ↦ f (x.val,y)+t^2 := by
    funext f
    change f ((x.val:ℝ)+0,(x.val:ℝ)+t)+t^2 = _
    rw [add_zero,show (x.val:ℝ)+t = y from by unfold t; ring]
  rw [hE] at h
  rw [hSheet,h,← hSheet,Measure.map_map mE measurable_snd]
  have hEq : (E ∘ Prod.snd) =ᵐ[P.toMeasure] (V ∘ Prod.fst) := by
    filter_upwards [hGeo] with p hp
    change p.2 (0,t)+t^2 = p.1 0 t+t^2
    rw [hp.1 t]
  rw [Measure.map_congr hEq,← Measure.map_map mV measurable_fst,hRank]
  have mTop : Measurable stationaryTopLineOfParabolicEnsemble := Measurable.of_eval fun z ↦
    ((ContinuousMap.measurable_eval z).comp (measurable_pi_apply (0:ℕ))).add_const _
  change parabolicAiryRankedPathLaw.map ((fun p : ℝ → ℝ ↦ p t) ∘ stationaryTopLineOfParabolicEnsemble) = _
  rw [← Measure.map_map (measurable_pi_apply t) mTop,parabolicAiryRankedPathLaw_map_stationaryTopLine,
    airyTopLineProcessLaw_map_eval_single]

/-- The coupled stabilization identity supplies the geometric reference. -/
theorem airySheetReferenceCoupling_of_stabilization (hStab : AirySheetStabilization) :
    AirySheetReferenceCoupling := by
  obtain ⟨σ,hσ⟩ := hStab
  exact airySheetReferenceCoupling_of_parabolicAirySheetLaw hσ

/-- With ranked convergence and a reference Airy sheet, every actual
unit-duration SHE sheet cluster satisfies the eventual rational last-passage
identities with the canonical ranked ensemble. -/
theorem landscapeUnitSheetGeometricCouplings_of_rankedConvergence_reference
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hRanked : WuKPZLineEnsembleConvergence)
    (hReference : AirySheetReferenceCoupling) :
    LandscapeUnitSheetGeometricCouplings Z parabolicAiryRankedPathLaw := by
  intro τ hτ hScale Y mY hY σ hσ
  let G (n : ℕ) := Classical.choice (nonempty_oyGaussianRankedPathVersion (hτ n))
  obtain ⟨u,π,hu,hπ,hRank,hSheet,hRow⟩ :=
    exists_subseq_oyLargeDurationUnitSheet_AiryRankedJointLimit_of_rankedConvergence
      Z mZ τ hτ hScale G (hRanked τ hτ hScale G) Y mY hY σ hσ
  have hπRank : π.toMeasure.map Prod.fst = parabolicAiryRankedPathLaw := by
    rw [← ProbabilityMeasure.toMeasure_map,hRank]
    rfl
  have hπSheet : π.toMeasure.map Prod.snd = σ.toMeasure := by
    rw [← ProbabilityMeasure.toMeasure_map,hSheet]
  refine ⟨π,hπRank,hπSheet,?_⟩
  obtain ⟨P,hP,hAP,hApoint⟩ := hReference
  obtain ⟨ρ,hρA,hρX⟩ := exists_sheetCoupling_of_common_ranked_margin P π (hP.trans hπRank.symm)
  let Ω := (ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ) × C(ℝ × ℝ,ℝ)
  let f (p : Ω) := p.1
  let A (p : Ω) := p.2.1
  let X (p : Ω) := p.2.2
  let V (p : Ω) := (f p,A p)
  let W (p : Ω) := (f p,X p)
  have mA : Measurable A := measurable_fst.comp measurable_snd
  have mX : Measurable X := measurable_snd.comp measurable_snd
  have mV : Measurable V := measurable_fst.prodMk mA
  have mW : Measurable W := measurable_fst.prodMk mX
  have hρA' : ρ.toMeasure.map V = P.toMeasure := hρA
  have hρX' : ρ.toMeasure.map W = π.toMeasure := hρX
  have hV : MeasurePreserving V ρ.toMeasure P.toMeasure := ⟨mV,hρA'⟩
  have hW : MeasurePreserving W ρ.toMeasure π.toMeasure := ⟨mW,hρX'⟩
  have hA : ∀ᵐ p ∂ρ.toMeasure, IsAirySheetLastPassagePair (f p) (A p) := hV.quasiMeasurePreserving.ae hAP
  have hTop : ∀ᵐ p ∂ρ.toMeasure, ∀ y : ℝ, X p (0,y) = f p 0 y := hW.quasiMeasurePreserving.ae hRow
  have hTailsA (x : {q : ℚ // 0 < q}) : UniformParabolicRowPointTails ρ.toMeasure x.val (fun y p ↦ A p (x.val,y)) := by
    apply uniformParabolicRowPointTails_of_sheetLaw ρ.toMeasure A mA _ x.val gueTracyWidomMeasure (hApoint x)
    change ρ.toMeasure.map (Prod.snd ∘ V) = P.toMeasure.map Prod.snd
    rw [← Measure.map_map measurable_snd mV,hρA']
  have hTailsX (x : {q : ℚ // 0 < q}) : UniformParabolicRowPointTails ρ.toMeasure x.val (fun y p ↦ X p (x.val,y)) := by
    apply uniformParabolicRowPointTails_of_sheetLaw ρ.toMeasure X mX _ x.val gueTracyWidomMeasure
      (map_landscapeUnitSheet_centered_onePoint_eq_of_tendstoInDistribution Z mZ τ hτ hScale Y hY σ hσ x.val)
    change ρ.toMeasure.map (Prod.snd ∘ W) = σ.toMeasure
    rw [← Measure.map_map measurable_snd mW,hρX',hπSheet]
  have hπBracket := landscapeNeighborGapBracketLaw_actual_of_weakLimit Z (τ ∘ u) (fun n ↦ hτ (u n))
    (hScale.comp hu.tendsto_atTop) (fun n ↦ G (u n)) (Y ∘ u) (fun n ↦ mY (u n)) (fun n ↦ hY (u n)) hπ
  have hBracket : LandscapeNeighborGapBracketLaw ρ.toMeasure f X := by
    intro a x b hax hxb w y z v hwy hyz hzv
    filter_upwards [hπBracket a x b hax hxb w y z v hwy hyz hzv] with k hk
    exact hW.quasiMeasurePreserving.ae hk
  have hGeo := ae_isAirySheetLastPassagePair_of_neighbor_gapBracketLaw ρ.toMeasure f A X hA hTop hTailsA hTailsX hBracket
  rw [← hρX',ae_map_iff mW.aemeasurable isMeasurableSet_airySheetLastPassagePairs]
  exact hGeo

end HalfSpaceKPZ.Polymer

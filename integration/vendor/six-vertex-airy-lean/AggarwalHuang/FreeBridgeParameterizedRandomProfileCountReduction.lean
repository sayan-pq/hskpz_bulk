import AggarwalHuang.FreeBridgeRandomSourceGoodEvent
import AggarwalHuang.ClosedDysonParameterizedEmpiricalQuantileBand
import AggarwalHuang.RandomProfileBracketMeasurability

/-!
# The Section 11.2 random-profile coupling from true count moments

The source and its full-path coupling are constructed.  A path position
event and actual source-uniform count moment bounds give the literal
finite classical-location brackets on a single measurable good event.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

theorem exists_freeOrderedBridge_randomProfile_goodEvent_of_count_control_parameter
    {m k : ℕ} (hm : 1 ≤ m) (hk : 0 < k)
    {x y : Fin (m+1) → ℝ} (hx : StrictAnti x) (hy : StrictAnti y) {τ : UnitTime}
    (hτ : 0 < (τ : ℝ)) (hτ' : (τ : ℝ) < 1) {scale a b τprofile : ℝ}
    (hScale : 0 < scale) (hτprofile : 0 < τprofile)
    (hX : ∀ i,scale*x i ∈ Icc a b) (hY : ∀ i,scale*y i ∈ Icc a b)
    {P : Set (Block m)} (hP : MeasurableSet P) {εpath : ℝ≥0∞}
    (hPath : freeOrderedBridgeMeasure x y Pᶜ ≤ εpath)
    (padding : ℕ) {δ E V θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (hδ : 0 ≤ δ)
    (hMean : ∀ v : closedChamber (m+1),(∀ i,v.val i ∈ Icc a b) → ∀ s : ℝ,
      let M := ((m+1:ℕ):ℝ)/(k:ℝ)
      let hM : 0 < M := div_pos (by positivity) (Nat.cast_pos.mpr hk)
      let ν := semicircleFreeConvolutionMeasure (M.toNNReal • (dysonEmpiricalLaw v.val : Measure ℝ))
        (smul_dysonEmpiricalLaw_ne_zero v.val hM) hτprofile
      |closedDysonCountMean (scale^2*((τ:ℝ)*(1-(τ:ℝ)))) v s-(k:ℝ)*ν.real (Ici s)| ≤ E)
    (hVar : ∀ v : closedChamber (m+1),(∀ i,v.val i ∈ Icc a b) → ∀ s : ℝ,
      closedDysonCountVariance (scale^2*((τ:ℝ)*(1-(τ:ℝ)))) v s ≤ V) :
    let M := ((m+1:ℕ):ℝ)/(k:ℝ)
    let hM : 0 < M := div_pos (by positivity) (Nat.cast_pos.mpr hk)
    let ν (ω : closedChamber (m+1) × Block m) := semicircleFreeConvolutionMeasure
      (M.toNNReal • (dysonEmpiricalLaw (dysonPathSource ω) : Measure ℝ))
      (smul_dysonEmpiricalLaw_ne_zero (dysonPathSource ω) hM) hτprofile
    ∃ (Q : ProbabilityMeasure (closedChamber (m+1) × Block m))
        (G : Set (closedChamber (m+1) × Block m)),
      MeasurableSet G ∧
      (Q : Measure (closedChamber (m+1) × Block m)).snd = freeOrderedBridgeMeasure x y ∧
      (∀ ω ∈ G,∀ i,dysonPathSource ω i ∈ Icc a b) ∧
      (∀ ω ∈ G,ω.2 ∈ P) ∧
      (∀ ω ∈ G,∀ i : Fin (m+1),
        finiteClassicalLocation (ν ω) (m+1) ((i.val:ℤ)+1+(padding:ℤ))-(δ:EReal) ≤
          ((scale*ω.2 i τ:ℝ):EReal) ∧
        ((scale*ω.2 i τ:ℝ):EReal) ≤
          finiteClassicalLocation (ν ω) (m+1) ((i.val:ℤ)+1-(padding:ℤ))+(δ:EReal)) ∧
      (Q : Measure (closedChamber (m+1) × Block m)) Gᶜ ≤
        εpath+ENNReal.ofReal (2*((m+1:ℕ):ℝ)*Real.exp (θ^2*V-θ*((padding:ℝ)+1/2-E))) := by
  intro M hM ν
  let A (p : closedChamber (m+1) × (Fin (m+1) → ℝ)) := p.1.val
  let H (p : closedChamber (m+1) × (Fin (m+1) → ℝ)) (i : Fin (m+1)) := p.2 i.rev
  let F := {p : closedChamber (m+1) × (Fin (m+1) → ℝ) | ∀ i : Fin (m+1),
    let μ := semicircleFreeConvolutionMeasure (M.toNNReal • (dysonEmpiricalLaw (A p) : Measure ℝ))
      (smul_dysonEmpiricalLaw_ne_zero (A p) hM) hτprofile
    finiteClassicalLocation μ (m+1) ((i.val:ℤ)+1+(padding:ℤ))-(δ:EReal) ≤ ((H p i:ℝ):EReal) ∧
      ((H p i:ℝ):EReal) ≤ finiteClassicalLocation μ (m+1) ((i.val:ℤ)+1-(padding:ℤ))+(δ:EReal)}
  have hA : Measurable A := measurable_subtype_coe.comp measurable_fst
  have hH : Measurable H := Measurable.of_eval fun i => (measurable_pi_apply i.rev).comp measurable_snd
  have hF : MeasurableSet F := by
    simpa only [F,one_mul] using measurableSet_randomSourceProfileRankBrackets A H hA hH hM hτprofile padding 1 δ
  have hTime : 0 < scale^2*((τ:ℝ)*(1-(τ:ℝ))) :=
    mul_pos (sq_pos_of_pos hScale) (mul_pos hτ (sub_pos.mpr hτ'))
  have hRank (v : closedChamber (m+1)) (hv : ∀ i,v.val i ∈ Icc a b) :
      dysonMotionMeasure (scale^2*((τ:ℝ)*(1-(τ:ℝ)))) v (Prod.mk v ⁻¹' Fᶜ) ≤
        ENNReal.ofReal (2*((m+1:ℕ):ℝ)*Real.exp (θ^2*V-θ*((padding:ℝ)+1/2-E))) := by
    exact closedDyson_empirical_finiteClassicalLocation_band_tail_of_count_control_parameter
      hm hk hTime hτprofile v padding hθ hδ (hMean v hv) (hVar v hv)
  obtain ⟨Q,G,hG,hLaw,hSource,hPosition,hBand,hBad⟩ :=
    exists_freeOrderedBridge_randomSource_goodEvent hx hy hτ hτ' hScale hX hY hP hPath hF.compl hRank
  refine ⟨Q,G,hG,hLaw,hSource,hPosition,?_,hBad⟩
  intro ω hω
  have h := hBand ω hω
  simpa only [F,A,H,mem_compl_iff,mem_setOf_eq,not_not,ν,dysonPathSource,
    scaledBridgeIncreasingSnapshot,bridgeIncreasingSnapshot,Fin.rev_rev] using h

end
end AggarwalHuang

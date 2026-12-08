import AggarwalHuang.ProfileDerandomizationFreeBridge
import AggarwalHuang.FreeBridgeParameterizedRandomProfileCountReduction

/-!
# The count-controlled random profile is measurable from the bridge path

The source--path good event is constructed from the actual Dyson count
estimates and then derandomized. The selected empirical source, hence
its actual convolution density, depends measurably on the observed
bridge path alone. The failure estimate is unchanged.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

theorem exists_freeOrderedBridge_path_profile_goodEvent_of_count_control_parameter
    {m k : ℕ} (hm : 1 ≤ m) (hk : 0 < k)
    {x y : Fin (m+1) → ℝ} (hx : StrictAnti x) (hy : StrictAnti y) {τ : UnitTime}
    (hτ : 0 < (τ:ℝ)) (hτ' : (τ:ℝ) < 1) {scale a b τprofile : ℝ}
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
    ∃ (A : Block m → Fin (m+1) → ℝ) (G : Set (Block m)),
      Measurable A ∧ MeasurableSet G ∧ (∀ p,Monotone (A p)) ∧
      (∀ p ∈ G,∀ i,A p i ∈ Icc a b) ∧ (∀ p ∈ G,p ∈ P) ∧
      (∀ p ∈ G,∀ i : Fin (m+1),
        let ν := semicircleFreeConvolutionMeasure (M.toNNReal • (dysonEmpiricalLaw (A p) : Measure ℝ))
          (smul_dysonEmpiricalLaw_ne_zero (A p) hM) hτprofile
        finiteClassicalLocation ν (m+1) ((i.val:ℤ)+1+(padding:ℤ))-(δ:EReal) ≤
          ((scale*p i τ:ℝ):EReal) ∧
        ((scale*p i τ:ℝ):EReal) ≤
          finiteClassicalLocation ν (m+1) ((i.val:ℤ)+1-(padding:ℤ))+(δ:EReal)) ∧
      freeOrderedBridgeMeasure x y Gᶜ ≤
        εpath+ENNReal.ofReal (2*((m+1:ℕ):ℝ)*Real.exp (θ^2*V-θ*((padding:ℝ)+1/2-E))) := by
  intro M hM
  obtain ⟨Q,H,hH,hLaw,hSource,hPosition,hBand,hBad⟩ :=
    exists_freeOrderedBridge_randomProfile_goodEvent_of_count_control_parameter hm hk hx hy hτ hτ' hScale hτprofile
      hX hY hP hPath padding hθ hδ hMean hVar
  obtain ⟨A,G,hA,hG,hGood,hGbad⟩ :=
    exists_freeOrderedBridge_path_measurable_source_good_event Q hx hy hLaw hH
  refine ⟨fun p => (A p).val,G,measurable_subtype_coe.comp hA,hG,fun p => (A p).property,
    ?_,?_,?_,hGbad.trans hBad⟩
  · intro p hp i
    exact hSource (A p,p) (hGood p hp) i
  · intro p hp
    exact hPosition (A p,p) (hGood p hp)
  · intro p hp i
    exact hBand (A p,p) (hGood p hp) i

end
end AggarwalHuang

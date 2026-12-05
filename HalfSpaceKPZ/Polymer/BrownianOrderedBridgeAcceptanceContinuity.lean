module

public import HalfSpaceKPZ.Polymer.BrownianAvoidingBridgeNoBoundary

/-! # Endpoint continuity of ordered Brownian bridge survival -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Chamber survival probabilities vary continuously at strictly
increasing endpoints, for any fixed positive bridge duration. -/
theorem continuousAt_brownianOrderedBridgeSurvivalProbability {n : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y) :
    ContinuousAt (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
      (Measure.pi fun _ : Fin n ↦ brownianPathLaw).real
        {w | ∀ t ≤ T, StrictMono (fun i ↦ brownianBridgePath T (q.1 i) (q.2 i) (w i) t)}) (x,y) := by
  let P := (Fin n → ℝ) × (Fin n → ℝ)
  let U := BrownianBridgeFamily n
  let μ := Measure.pi (fun _ : Fin n ↦ brownianPathLaw)
  let P₀ : BrownianBridgeBandParameters n 0 0 := (x,y,Fin.elim0,Fin.elim0)
  let B (q : P) (w : U) (i : Fin n) := brownianBridgePath T (q.1 i) (q.2 i) (w i)
  have hB : Continuous (fun p : P × U ↦ B p.1 p.2) := by
    let D (q : P) : BrownianBridgeBandParameters n 0 0 := (q.1,q.2,Fin.elim0,Fin.elim0)
    have hD : Continuous D := continuous_fst.prodMk
      (continuous_snd.prodMk (continuous_const.prodMk continuous_const))
    have h : Continuous (fun p : P × U ↦ (D p.1,p.2)) := (hD.comp continuous_fst).prodMk continuous_snd
    convert (continuous_continuousBridgeFamilyReferenceMap (n := n) (l := 0) (u := 0) 1 hT).comp h using 1
    funext p i
    simp only [B,D,Function.comp_apply,continuousBridgeFamilyReferenceMap,div_one,one_smul]
  let A : Set U := {p | ∀ t ≤ T, StrictMono (fun i ↦ p i t)}
  let C : Set U := {p | ∀ t ≤ T, Monotone (fun i ↦ p i t)}
  have hA : IsOpen A := by
    convert (isOpen_jointBrownianBridgeBandEvent (n := n) (l := 0) (u := 0) T).preimage
      (show Continuous (fun p : U ↦ (P₀,-p)) from continuous_const.prodMk continuous_neg) using 1
    ext p
    simp only [A,jointBrownianBridgeBandEvent,brownianBridgeBandEvent,mem_ofPred_eq,Set.mem_preimage]
    constructor
    · intro h
      exact ⟨fun i j hij t ht ↦ neg_lt_neg (h t ht hij),fun _ j ↦ j.elim0,fun _ j ↦ j.elim0⟩
    · exact fun h t ht i j hij ↦ neg_lt_neg_iff.mp (h.1 i j hij t ht)
  have hC : IsClosed C := by
    rw [show C = ⋂ t : Iic T, ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i ≤ j, {p : U | p i t ≤ p j t} by
      ext p
      simp only [C,mem_ofPred_eq,mem_iInter,Subtype.forall,mem_Iic]
      exact ⟨fun h t ht i j hij ↦ h t ht hij,fun h t ht i j hij ↦ h t ht i j hij⟩]
    exact isClosed_iInter fun t ↦ isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le ((continuous_eval_const t.val).comp (continuous_apply i))
        ((continuous_eval_const t.val).comp (continuous_apply j))
  have hAC : A ⊆ C := fun _ h t ht ↦ (h t ht).monotone
  let W (q : P) := B q ⁻¹' A
  have mW (q : P) : MeasurableSet (W q) := hA.measurableSet.preimage
    (hB.comp (continuous_const.prodMk continuous_id)).measurable
  have hPair (i j : Fin n) : ∀ᵐ w ∂μ,
      i < j → (∀ t ≤ T, B (x,y) w i t ≤ B (x,y) w j t) → ∀ t ≤ T, B (x,y) w i t < B (x,y) w j t := by
    by_cases hij : i < j
    · exact (ae_brownianBridgeFamily_strict_iff_weak hT x y (fun _ : Fin 1 ↦ i) (fun _ : Fin 1 ↦ j)
        (fun _ ↦ hx hij) (fun _ ↦ hy hij)).mono fun _ h _ ↦ (h 0).mpr
    · exact Eventually.of_forall (fun _ h ↦ (hij h).elim)
  have hReg : ∀ᵐ w ∂μ, B (x,y) w ∈ C → B (x,y) w ∈ A := by
    filter_upwards [ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (hPair i))] with w hw h t ht i j hij
    exact hw i j hij (fun s hs ↦ h s hs hij.le) t ht
  have hStable : ∀ᵐ w ∂μ, ∀ᶠ q in 𝓝 (x,y), w ∈ W q ↔ w ∈ W (x,y) := by
    filter_upwards [hReg] with w hw
    have h := hB.comp (continuous_id.prodMk (continuous_const (y := w)))
    by_cases ha : w ∈ W (x,y)
    · have hh : ∀ᶠ q in 𝓝 (x,y), w ∈ W q := (hA.preimage h).mem_nhds ha
      exact hh.mono fun _ hq ↦ iff_of_true hq ha
    · have hc : B (x,y) w ∉ C := fun h ↦ ha (hw h)
      have hh : ∀ᶠ q in 𝓝 (x,y), B q w ∉ C := (hC.isOpen_compl.preimage h).mem_nhds hc
      exact hh.mono fun _ hq ↦ iff_of_false (fun hb ↦ hq (hAC hb)) ha
  change ContinuousAt (fun q ↦ μ.real (W q)) (x,y)
  simp_rw [← integral_indicator_one (mW _)]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1:ℝ))
  · exact Eventually.of_forall fun q ↦ (measurable_const.indicator (mW q)).aestronglyMeasurable
  · exact Eventually.of_forall fun q ↦ Eventually.of_forall fun w ↦ by
      by_cases h : w ∈ W q <;> simp [indicator_of_mem,indicator_of_notMem,h]
  · exact integrable_const _
  · filter_upwards [hStable] with w hw
    apply tendsto_const_nhds.congr'
    filter_upwards [hw] with q hq
    by_cases h : w ∈ W (x,y) <;> simp [indicator_of_mem,indicator_of_notMem,h,hq]

end HalfSpaceKPZ.Polymer

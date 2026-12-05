module

public import HalfSpaceKPZ.Polymer.QuenchedBridgePath
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Transfer of a continuous reference bridge to the quenched law

A continuous deterministic bridge with the prescribed heat-kernel marginals
supplies a measurable continuous extension of the random coordinate bridge.
Only a countable dense collection of observation times is needed to recover
the extension. -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ

/-- The inclusion of the open time interval into its closure. -/
@[expose] def bridgeInteriorTime {s t : ℝ} (u : Ioo s t) : Icc s t :=
  ⟨u.val, u.property.1.le, u.property.2.le⟩

theorem denseRange_bridgeInteriorTime {s t : ℝ} (h : s < t) :
    DenseRange (bridgeInteriorTime : Ioo s t → Icc s t) := by
  intro x
  rw [closure_subtype]
  have he : Subtype.val '' range (bridgeInteriorTime : Ioo s t → Icc s t) = Ioo s t := by
    rw [← range_comp]
    exact Subtype.range_coe
  rw [he, closure_Ioo h.ne]
  exact x.property

/-- A continuous deterministic reference law with the heat-kernel finite
marginals furnishes a quenched closed-interval path kernel. Its weighted
average agrees with the reference law on all measurable path events. -/
theorem exists_quenchedContinuousBridge_of_reference
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (hZ : Measurable (Function.uncurry Z.kernel)) (a b : SpaceTime) (hab : a.2 < b.2)
    (R : Measure C(Icc a.2 b.2, ℝ)) [IsProbabilityMeasure R]
    (hR : IsProjectiveLimit (α := fun _ : Ioo a.2 b.2 ↦ ℝ)
      (R.map (fun f u ↦ f (bridgeInteriorTime u))) (bridgeFiniteLaw fullChainKernel a b Subtype.val)) :
    ∃ L : Kernel (NoiseTests → ℝ) C(Icc a.2 b.2, ℝ), IsMarkovKernel L ∧
      (bridgeWeightedNoise Z a b).bind L = heatBridgeSpaceTimeKernel a b • R ∧
      ∀ {n : ℕ} (τ : Fin n → Ioo a.2 b.2), StrictMono τ → ∀ᵐ ω ∂whiteNoiseLaw,
        (L ω).map (fun f i ↦ f (bridgeInteriorTime (τ i))) =
          quenchedBridgeSkeletonLaw Z ω a b (Subtype.val ∘ τ) := by
  let I := Ioo a.2 b.2
  let J := Icc a.2 b.2
  let e : I → J := bridgeInteriorTime
  have he : Continuous e := continuous_subtypeVal.subtype_mk _
  let G (f : C(J, ℝ)) (i : I) := f (e i)
  have hG : Measurable G := Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (e i)
  let Q := R.map G
  let _ : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map_iff hG.aemeasurable |>.mpr inferInstance
  have ht : StrictMono (Subtype.val : I → ℝ) := fun _ _ h ↦ h
  obtain ⟨P,hPm,hP⟩ := exists_quenchedBridgeProductLaw Z hZ a b hab
    (Subtype.val : I → ℝ) ht Subtype.property
  let _ := hPm
  have hLaw := bind_bridgeWeightedNoise_eq_heatBridge Z hZ a b hab
    (Subtype.val : I → ℝ) ht Subtype.property P hP Q hR
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense I
  let _ : Countable D := hDc.to_subtype
  let _ : StandardBorelSpace C(J, ℝ) := by
    dsimp [J]
    infer_instance
  let H (f : C(J, ℝ)) (u : D) := f (e u.val)
  have hm : Measurable H := Measurable.of_eval fun u ↦ ContinuousMap.measurable_eval (e u.val)
  have hinj : Function.Injective H := by
    intro f g hfg
    have hd : DenseRange (e ∘ (Subtype.val : D → I)) :=
      (denseRange_bridgeInteriorTime hab).comp hDd.denseRange_subtypeVal he
    exact DFunLike.ext' (hd.equalizer f.continuous g.continuous hfg)
  have hH := hm.measurableEmbedding hinj
  let T (f : I → ℝ) (u : D) := f u.val
  have hT : Measurable T := Measurable.of_eval fun u ↦ measurable_pi_apply u.val
  let E : (I → ℝ) → C(J, ℝ) := hH.invFun ∘ T
  have hE : Measurable E := hH.measurable_invFun.comp hT
  have hLeft : Function.LeftInverse E G := hH.leftInverse_invFun
  let L := P.map E
  have hL (ω : NoiseTests → ℝ) : L ω = (P ω).map E := Kernel.map_apply _ hE _
  refine ⟨L, Kernel.IsMarkovKernel.map P hE, ?_, ?_⟩
  · change (bridgeWeightedNoise Z a b).bind (fun ω ↦ L ω) = _
    simp_rw [hL]
    rw [← Measure.map_bind P.measurable.aemeasurable hE.aemeasurable, hLaw,
      Measure.map_smul _ hE.aemeasurable, Measure.map_map hE hG,
      show E ∘ G = id from funext hLeft, Measure.map_id]
  · intro n τ hτ
    let A (f : I → ℝ) (i : Fin n) := f (τ i)
    let B (f : I → ℝ) (i : Fin n) := E f (e (τ i))
    have hA : Measurable A := Measurable.of_eval fun i ↦ measurable_pi_apply (τ i)
    have hB : Measurable B := Measurable.of_eval fun i ↦
      (ContinuousMap.measurable_eval (e (τ i))).comp hE
    have hEq : A =ᵐ[Q] B := by
      apply (ae_map_iff hG.aemeasurable (measurableSet_eq_fun hA hB)).mpr
      exact ae_of_all _ fun f ↦ funext fun i ↦ congrArg (fun q : C(J, ℝ) ↦ q (e (τ i))) (hLeft f).symm
    have hEq' : A =ᵐ[(bridgeWeightedNoise Z a b).bind P] B := by
      rw [hLaw]
      exact Measure.ae_smul_measure hEq _
    have hEB : ∀ᵐ ω ∂whiteNoiseLaw, A =ᵐ[P ω] B :=
      (ae_bridgeWeightedNoise_iff Z hZ hab _).mp
        (Measure.ae_ae_of_ae_bind P.measurable.aemeasurable hEq')
    filter_upwards [hP,hEB] with ω hω hEqω
    have hM : Measurable (fun f : C(J, ℝ) ↦ fun i ↦ f (e (τ i))) :=
      Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (e (τ i))
    rw [hL, Measure.map_map hM hE]
    exact (Measure.map_congr hEqω.symm).trans (map_inhomogeneousBridgePathLaw_coordinates
      a b Subtype.val hω τ hτ)

end HalfSpaceKPZ

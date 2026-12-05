module

public import HalfSpaceKPZ.Polymer.OConnellYorFixedPinNoiseTranslation
public import HalfSpaceKPZ.Polymer.OConnellYorSinglePathTemperatureLimit
public import HalfSpaceKPZ.Probability.SHESpatialSymmetry
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! # Continuity of the fixed-pin source translation on the SHE kernel -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The isometry on noise functionals induced by any measure-preserving
physical reindexing of the control space. -/
@[expose] def oyWhiteNoiseReindexIsometry {e : ℝ × ℝ → ℝ × ℝ} (he : MeasurePreserving e volume volume) :
    Lp ℝ 2 whiteNoiseLaw →ₗᵢ[ℝ] Lp ℝ 2 whiteNoiseLaw :=
  Lp.compMeasurePreservingₗᵢ ℝ (reindexWhiteNoise he) (measurePreserving_reindexWhiteNoise he)

theorem oyWhiteNoiseReindexIsometry_wick {e : ℝ × ℝ → ℝ × ℝ} (he : MeasurePreserving e volume volume)
    (f : NoiseTests) : oyWhiteNoiseReindexIsometry he (whiteNoiseWickExpL2 f) =
      whiteNoiseWickExpL2 (Lp.compMeasurePreserving e he f) := by
  let hR := measurePreserving_reindexWhiteNoise he
  let R := reindexWhiteNoise he
  let S : NoiseTests →ₗᵢ[ℝ] NoiseTests := Lp.compMeasurePreservingₗᵢ ℝ e he
  have hNorm : ‖S f‖ = ‖f‖ := S.norm_map f
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (whiteNoiseWickExpL2 f) hR,
    hR.quasiMeasurePreserving.ae_eq_comp (coeFn_whiteNoiseWickExpL2 f),coeFn_whiteNoiseWickExpL2 (S f),
    hR.quasiMeasurePreserving.ae_eq_comp (coeFn_whiteNoiseIntegral f),coeFn_whiteNoiseIntegral (S f)]
    with ω hA hB hC hD hE
  change Lp.compMeasurePreserving R hR (whiteNoiseWickExpL2 f) ω = whiteNoiseWickExpL2 (S f) ω
  rw [hA,hB,hC]
  change whiteNoiseIntegral f (R ω) = R ω f at hD
  change exp (whiteNoiseIntegral f (R ω)-‖f‖^2/2) = exp (whiteNoiseIntegral (S f) ω-‖S f‖^2/2)
  rw [hD,hE,hNorm]
  rfl

theorem oyWhiteNoiseReindexIsometry_leftInverse {e g : ℝ × ℝ → ℝ × ℝ}
    (he : MeasurePreserving e volume volume) (hg : MeasurePreserving g volume volume)
    (h : Function.LeftInverse e g) :
    Function.LeftInverse (oyWhiteNoiseReindexIsometry hg) (oyWhiteNoiseReindexIsometry he) := by
  have hQ : reindexWhiteNoise he ∘ reindexWhiteNoise hg = id := by
    funext ω f
    change ω (Lp.compMeasurePreserving g hg (Lp.compMeasurePreserving e he f)) = ω f
    rw [← Lp.compMeasurePreserving_comp_apply f he hg]
    have hTest : Lp.compMeasurePreserving (e ∘ g) (he.comp hg) f = f := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving f (he.comp hg)] with p hp
      rw [hp,Function.comp_apply,Function.comp_apply,h p]
    rw [hTest]
  intro X
  change Lp.compMeasurePreserving _ (measurePreserving_reindexWhiteNoise hg)
    (Lp.compMeasurePreserving _ (measurePreserving_reindexWhiteNoise he) X) = X
  rw [← Lp.compMeasurePreserving_comp_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving X
    ((measurePreserving_reindexWhiteNoise he).comp (measurePreserving_reindexWhiteNoise hg))] with ω hω
  rw [hω,Function.comp_apply,hQ,id_eq]

private def oyNoiseTranslation (a : ℝ × ℝ) : C(ℝ × ℝ,ℝ × ℝ) :=
  ⟨fun p ↦ (p.1+a.1,p.2+a.2),by fun_prop⟩

private theorem continuous_oyNoiseTranslation : Continuous oyNoiseTranslation := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ (q.2.1+q.1.1,q.2.2+q.1.2))
  fun_prop

/-- Physical translations whose displacements converge act strongly on
the exact SHE noise functional. -/
theorem tendsto_oyWhiteNoiseReindexIsometry_normalizedSHE_translate {t : ℝ} (ht : 0 < t) (x y : ℝ)
    {a : ℕ → ℝ × ℝ} {d : ℝ × ℝ} (ha : Tendsto a atTop (𝓝 d)) :
    Tendsto (fun N ↦ oyWhiteNoiseReindexIsometry (measurePreserving_spaceTimeTranslate (a N).1 (a N).2)
      (oyNormalizedSHEKernel t x y ht)) atTop
      (𝓝 (oyWhiteNoiseReindexIsometry (measurePreserving_spaceTimeTranslate d.1 d.2)
        (oyNormalizedSHEKernel t x y ht))) := by
  let e (p : ℝ × ℝ) := oyNoiseTranslation p
  let he (p : ℝ × ℝ) : MeasurePreserving (e p) volume volume := measurePreserving_spaceTimeTranslate p.1 p.2
  let T (p : ℝ × ℝ) : NoiseTests →ₗᵢ[ℝ] NoiseTests := Lp.compMeasurePreservingₗᵢ ℝ (e p) (he p)
  let W (p : ℝ × ℝ) := oyWhiteNoiseReindexIsometry (he p)
  have hT (f : NoiseTests) : Tendsto (fun N ↦ T (a N) f) atTop (𝓝 (T d f)) := by
    have h := continuous_oyNoiseTranslation.continuousAt.tendsto.comp ha
    exact Tendsto.compMeasurePreservingLp tendsto_const_nhds h (fun N ↦ he (a N)) (he d) (by norm_num)
  exact tendsto_pullback_oyNormalizedSHEKernel ht x y (T ∘ a) (T d) (W ∘ a) (W d) hT
    (fun N f ↦ oyWhiteNoiseReindexIsometry_wick (he (a N)) f)
    (oyWhiteNoiseReindexIsometry_wick (he d))

/-- Removing a spatial origin shift in the noise restores the exact same
spatial shift on both SHE endpoints. -/
theorem oyWhiteNoiseReindexIsometry_normalizedSHE_translate {t : ℝ} (ht : 0 < t) (a x y : ℝ) :
    oyWhiteNoiseReindexIsometry (measurePreserving_spaceTimeTranslate (-a) 0) (oyNormalizedSHEKernel t x y ht) =
      oyNormalizedSHEKernel t (x+a) (y+a) ht := by
  let e (p : ℝ × ℝ) := (p.1+-a,p.2+0)
  let he : MeasurePreserving e volume volume := measurePreserving_spaceTimeTranslate (-a) 0
  have h : oyWhiteNoiseReindexIsometry he (fullSHEKernel 0 x t y ht) =
      fullSHEKernel 0 (x+a) t (y+a) ht := by
    change Lp.compMeasurePreserving (reindexWhiteNoise he) (measurePreserving_reindexWhiteNoise he)
      (fullSHEKernel 0 x t y ht) = _
    rw [fullSHEKernel,fullSHEKernel,←one_smul ℝ (sheChaosKernel (a := (x+a,0)) (b := (y+a,t))
      (fullSHEKernelBound (t-0)) ht)]
    refine sheChaosKernel_reindex_of_chain_eq (a := (x+a,0)) (b := (y+a,t)) (a' := (x,0)) (b' := (y,t))
      (c := 1) he (δ := 0) (fun _ ↦ rfl)
      (fullSHEKernelBound (t-0)) ht (fullSHEKernelBound (t-0)) ht ?_
    intro n z
    have hE : spatialAffineOnTime 1 0 (-a) = e := by funext p; simp [e,spatialAffineOnTime]
    have hx : e (x+a,0) = (x,0) := by simp [e]
    have hy : e (y+a,t) = (y,t) := by simp [e]
    have hK := kernelChain_full_spatialAffineOnTime (by norm_num : (1:ℝ)^2 = 1) 0 (-a) n (x+a,0)
      (y+a,t) ht z
    simpa only [hE,hx,hy,sub_zero,mul_zero,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,exp_zero]
      using hK
  change oyWhiteNoiseReindexIsometry he ((heatKernel t.toNNReal (y-x))⁻¹ • fullSHEKernel 0 x t y ht) =
    (heatKernel t.toNNReal (y+a-(x+a)))⁻¹ • fullSHEKernel 0 (x+a) t (y+a) ht
  rw [map_smul,h,add_sub_add_right_eq_sub]

end HalfSpaceKPZ.Polymer

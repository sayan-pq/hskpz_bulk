module

public import HalfSpaceKPZ.Probability.BrownianAvoidingBridgeKernel
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Uniform anti-concentration of free bridge gaps in the interior -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace HalfSpaceKPZ

/-- Interior variance of a standard Brownian bridge of duration `T`. -/
@[expose] def brownianBridgeInteriorVariance (T s : ℝ≥0) : ℝ≥0 :=
  (((s:ℝ)-(s:ℝ)*(s:ℝ)/(T:ℝ))).toNNReal

theorem brownianBridgeInteriorVariance_pos {T s : ℝ≥0} (hs : 0 < s) (hsT : s < T) :
    0 < brownianBridgeInteriorVariance T s := by
  have hS : 0 < (s:ℝ) := hs
  have hT : 0 < (T:ℝ) := hs.trans hsT
  have hST : (s:ℝ) < T := hsT
  unfold brownianBridgeInteriorVariance
  apply Real.toNNReal_pos.mpr
  apply sub_pos.mpr
  exact (div_lt_iff₀ hT).2 (mul_lt_mul_of_pos_left hST hS)

private theorem hasGaussianLaw_centeredBridge_eval (T s : ℝ≥0) :
    HasGaussianLaw (centeredBridge T (fun r (ω : C(ℝ≥0,ℝ)) ↦ ω r) s) brownianPathLaw := by
  classical
  let B (r : ℝ≥0) (ω : C(ℝ≥0,ℝ)) := ω r
  let Y (_ : Unit) := centeredBridge T B s
  have h : IsGaussianProcess Y brownianPathLaw := by
    apply isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.isGaussianProcess.of_isGaussianProcess
    intro _
    refine ⟨{s,T},{
      toFun := fun f ↦ f ⟨s,by simp⟩-(s:ℝ)/(T:ℝ)*f ⟨T,by simp⟩
      map_add' := fun f g ↦ by simp; ring
      map_smul' := fun c f ↦ by simp; ring },?_⟩
    intro ω
    rfl
  exact h.hasGaussianLaw_eval ()

theorem hasLaw_centeredBridge_eval {T s : ℝ≥0} (hT : 0 < T) (hsT : s ≤ T) :
    HasLaw (centeredBridge T (fun r (ω : C(ℝ≥0,ℝ)) ↦ ω r) s)
      (gaussianReal 0 (brownianBridgeInteriorVariance T s)) brownianPathLaw := by
  have hG := hasGaussianLaw_centeredBridge_eval T s
  refine ⟨hG.aemeasurable,?_⟩
  rw [hG.map_eq_gaussianReal]
  have hB := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal
  rw [integral_centeredBridge hB,← covariance_self hG.aemeasurable,
    covariance_centeredBridge hB hT.ne' hsT hsT,min_self]
  rfl

/-- A pinned bridge value has normal variance independent of its endpoint
values, also for an arbitrary constant diffusion coefficient. -/
theorem hasLaw_scaledBrownianBridgePath_eval {T s : ℝ≥0} (hT : 0 < T) (hsT : s ≤ T)
    (σ a b : ℝ) :
    HasLaw (fun ω ↦ scaledBrownianBridgePath σ T a b ω s)
      (gaussianReal (σ*(a/σ+(s:ℝ)/(T:ℝ)*(b/σ-a/σ)))
        (NNReal.mk (σ^2) (sq_nonneg σ)*brownianBridgeInteriorVariance T s)) brownianPathLaw := by
  have h := gaussianReal_const_mul (gaussianReal_add_const (hasLaw_centeredBridge_eval hT hsT)
    (a/σ+(s:ℝ)/(T:ℝ)*(b/σ-a/σ))) σ
  simpa only [zero_add,scaledBrownianBridgePath,brownianBridgePath,smul_apply,smul_eq_mul,
    ContinuousMap.coe_mk,bridge] using h

/-- A normal of positive variance assigns at most its maximum density
multiplied by the interval length to a centered small ball, uniformly
in its mean. -/
theorem gaussianReal_Icc_neg_le (m : ℝ) {v : ℝ≥0} (hv : 0 < v) (ε : ℝ) :
    gaussianReal m v (Icc (-ε) ε) ≤ ENNReal.ofReal (((√(2*π*(v:ℝ)))⁻¹)*(2*ε)) := by
  rw [gaussianReal_apply _ hv.ne']
  have hD : ∀ x, gaussianPDF m v x ≤ ENNReal.ofReal ((√(2*π*(v:ℝ)))⁻¹) := by
    intro x
    unfold gaussianPDF
    rw [gaussianPDFReal_def]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_of_le_one_right (inv_nonneg.mpr (sqrt_nonneg _))
    apply exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  refine (lintegral_mono hD).trans_eq ?_
  rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_neg_eq_add,← two_mul,← ENNReal.ofReal_mul]
  exact inv_nonneg.mpr (sqrt_nonneg _)

/-- For two distinct ranks under the independent bridge reference, the
interior gap has a uniform small-ball bound with explicit linear scale. -/
theorem brownianBridgeFamilyReferenceKernel_gap_smallBall {n l u : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {T s : ℝ≥0} (hs : 0 < s) (hsT : s < T) (p : BrownianBridgeBandParameters n l u)
    {i j : Fin n} (hij : i ≠ j) (ε : ℝ) :
    brownianBridgeFamilyReferenceKernel σ (hs.trans hsT) p {f | |f i s-f j s| ≤ ε} ≤
      ENNReal.ofReal (((√(2*π*((2*(⟨σ^2,sq_nonneg σ⟩*brownianBridgeInteriorVariance T s):ℝ≥0):ℝ)))⁻¹)*(2*ε)) := by
  let U := BrownianBridgeFamily n
  let ν : Measure U := Measure.pi fun _ : Fin n ↦ brownianPathLaw
  let B (z : U) (k : Fin n) := scaledBrownianBridgePath σ T (p.1 k) (p.2.1 k) (z k)
  let X (k : Fin n) (z : U) := B z k s
  let m (k : Fin n) := σ*(p.1 k/σ+(s:ℝ)/(T:ℝ)*(p.2.1 k/σ-p.1 k/σ))
  let v : ℝ≥0 := ⟨σ^2,sq_nonneg σ⟩*brownianBridgeInteriorVariance T s
  have hTi := hs.trans hsT
  have hLaw (k : Fin n) : HasLaw (X k) (gaussianReal (m k) v) ν := by
    have hπ : HasLaw (fun z : U ↦ z k) brownianPathLaw ν :=
      ⟨(measurable_pi_apply k).aemeasurable,by unfold ν; rw [Measure.pi_map_eval]; simp⟩
    exact (hasLaw_scaledBrownianBridgePath_eval hTi hsT.le σ (p.1 k) (p.2.1 k)).comp hπ
  have mX (k : Fin n) : Measurable (X k) := (ContinuousMap.measurable_eval s).comp
    (((measurable_brownianBridgePath T (p.1 k/σ) (p.2.1 k/σ)).const_smul σ).comp (measurable_pi_apply k))
  have hInd := iIndepFun_pi (μ := fun _ : Fin n ↦ brownianPathLaw) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hIJ : IndepFun (X i) (-X j) ν := (hInd.indepFun hij).comp
    ((ContinuousMap.measurable_eval s).comp ((measurable_brownianBridgePath T _ _).const_smul σ))
    (((ContinuousMap.measurable_eval s).comp ((measurable_brownianBridgePath T _ _).const_smul σ)).neg)
  have hGap := gaussianReal_add_gaussianReal_of_indepFun hIJ (hLaw i) (gaussianReal_neg (hLaw j))
  have mB : Measurable B := (continuous_continuousBridgeFamilyReferenceMap σ hTi).measurable.comp
    (measurable_const.prodMk measurable_id)
  have mG : Measurable (fun f : U ↦ f i s-f j s) :=
    ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply i)).sub
      ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply j))
  rw [brownianBridgeFamilyReferenceKernel_apply]
  change ν.map B {f | |f i s-f j s| ≤ ε} ≤ _
  have mAbs : Measurable (fun f : U ↦ |f i s-f j s|) := continuous_abs.measurable.comp mG
  rw [Measure.map_apply mB (measurableSet_le mAbs measurable_const)]
  have hSet : B ⁻¹' {f : U | |f i s-f j s| ≤ ε} = (X i + -X j) ⁻¹' Icc (-ε) ε := by
    ext z
    change |B z i s-B z j s| ≤ ε ↔ -ε ≤ B z i s + -(B z j s) ∧ B z i s + -(B z j s) ≤ ε
    rw [abs_le,sub_eq_add_neg]
  rw [hSet,← Measure.map_apply ((mX i).add (mX j).neg)]
  · rw [hGap,← two_mul]
    have hv : 0 < v := mul_pos (by exact_mod_cast sq_pos_of_pos hσ) (brownianBridgeInteriorVariance_pos hs hsT)
    exact gaussianReal_Icc_neg_le _ (mul_pos (by norm_num) hv) ε
  · exact measurableSet_Icc

end HalfSpaceKPZ

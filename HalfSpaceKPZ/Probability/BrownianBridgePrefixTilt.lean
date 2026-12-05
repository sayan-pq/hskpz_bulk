module

public import HalfSpaceKPZ.Probability.BrownianBridgeBlockResampling
public import HalfSpaceKPZ.Probability.BrownianPinnedResidual
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic.FinCases

/-! # An independent Gaussian tilt on an initial interval of a Brownian bridge -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

namespace HalfSpaceKPZ

/-- The centered observation at the interior knot `m` of a bridge of duration `T`. -/
@[expose] def brownianBridgePrefixTilt (m T : ℝ≥0) (p : C(ℝ≥0,ℝ)) : ℝ :=
  centeredBridge T (fun t (p : C(ℝ≥0,ℝ)) ↦ p t) m p

theorem measurable_brownianBridgePrefixTilt (m T : ℝ≥0) :
    Measurable (brownianBridgePrefixTilt m T) :=
  (ContinuousMap.measurable_eval m).sub ((ContinuousMap.measurable_eval T).const_mul _)

/-- The centered bridge at the earlier stopping point plus the prescribed
endpoint interpolation of the full bridge. The process is stopped at `m`. -/
@[expose] def brownianBridgePrefixResidual (σ : ℝ) (m T : ℝ≥0) (x y : ℝ)
    (p : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  ⟨fun t ↦ σ*(p (min t m)-(min t m:ℝ)/(m:ℝ)*p m)+
    (x+(min t m:ℝ)/(T:ℝ)*(y-x)), by fun_prop⟩

theorem measurable_brownianBridgePrefixResidual (σ : ℝ) (m T : ℝ≥0) (x y : ℝ) :
    Measurable (brownianBridgePrefixResidual σ m T x y) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (((ContinuousMap.measurable_eval (min t m)).sub
    ((ContinuousMap.measurable_eval m).const_mul _)).const_mul _).add_const _

/-- Up to the knot `m` the bridge is the residual plus an independent
Gaussian observation multiplied by the linear function `σ·t/m`. -/
theorem scaledBrownianBridgePath_eq_prefixTilt {σ : ℝ} (hσ : σ ≠ 0)
    {m : ℝ≥0} (hm : 0 < m) (T : ℝ≥0) (x y : ℝ) (p : C(ℝ≥0,ℝ)) {t : ℝ≥0} (ht : t ≤ m) :
    scaledBrownianBridgePath σ T x y p t = brownianBridgePrefixResidual σ m T x y p t+
      brownianBridgePrefixTilt m T p*(σ/(m:ℝ))*(t:ℝ) := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have htr : (t:ℝ) ≤ (m:ℝ) := ht
  simp only [scaledBrownianBridgePath,smul_apply,smul_eq_mul,
    brownianBridgePath,ContinuousMap.coe_mk,bridge,centeredBridge,brownianBridgePrefixResidual,
    brownianBridgePrefixTilt,min_eq_left ht,min_eq_left htr]
  field_simp
  ring

/-- The full prefix residual is independent of the centered observation
at the knot removed from the bridge. -/
theorem indepFun_brownianBridgePrefixResidual_tilt (σ : ℝ) {m T : ℝ≥0}
    (hm : 0 < m) (hmT : m < T) (x y : ℝ) :
    IndepFun (brownianBridgePrefixResidual σ m T x y) (brownianBridgePrefixTilt m T) brownianPathLaw := by
  let τ : Fin 3 → ℝ≥0 := ![0,m,T]
  have hτ : StrictMono τ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [τ,show 0 < T from hm.trans hmT]
  let c (t : ℝ≥0) := min t m
  let j (_ : ℝ≥0) : Fin 2 := 0
  have hLo (t : ℝ≥0) : τ (j t).castSucc ≤ c t := by simp [τ,j]
  have hHi (t : ℝ≥0) : c t ≤ τ (j t).succ := by
    have he : (0:Fin 2).succ = (1:Fin 3) := by decide
    simpa only [j,he,τ,Matrix.cons_val_one,Matrix.cons_val_zero] using min_le_right t m
  let X (p : C(ℝ≥0,ℝ)) (t : ℝ≥0) := brownianAffineResidual (τ (j t).castSucc) (τ (j t).succ) (c t) p
  let V (p : C(ℝ≥0,ℝ)) (i : Fin 3) := p (τ i)
  let F (p : ℝ≥0 → ℝ) (t : ℝ≥0) := σ*p t+(x+(c t:ℝ)/(T:ℝ)*(y-x))
  let H (p : Fin 3 → ℝ) := p 1-(m:ℝ)/(T:ℝ)*p 2
  have mF : Measurable F := Measurable.of_eval fun t ↦ ((measurable_pi_apply t).const_mul _).add_const _
  have mH : Measurable H := (measurable_pi_apply 1).sub ((measurable_pi_apply 2).const_mul _)
  have hI := (indepFun_brownianAffineResidual_grid τ hτ c j hLo hHi).comp mF mH
  have hX : F ∘ X =ᵐ[brownianPathLaw] fun p ↦ (brownianBridgePrefixResidual σ m T x y p : ℝ≥0 → ℝ) := by
    filter_upwards [isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.eval_zero_ae_eq_zero] with p hp
    funext t
    have he : (0:Fin 2).succ = (1:Fin 3) := by decide
    simp [F,X,τ,c,j,he,brownianAffineResidual,brownianBridgePrefixResidual,hp]
  have hV : H ∘ V = brownianBridgePrefixTilt m T := by
    funext p
    simp [H,V,τ,brownianBridgePrefixTilt,centeredBridge]
  have hI' : IndepFun (fun p ↦ (brownianBridgePrefixResidual σ m T x y p : ℝ≥0 → ℝ))
      (brownianBridgePrefixTilt m T) brownianPathLaw := hI.congr hX (EventuallyEq.of_eq hV)
  let e : C(ℝ≥0,ℝ) → ℝ≥0 → ℝ := fun f ↦ f
  have hComap : MeasurableSpace.comap e (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)) =
      (inferInstance : MeasurableSpace C(ℝ≥0,ℝ)) := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    change MeasurableSpace.comap e (⨆ t : ℝ≥0, MeasurableSpace.comap (fun f : ℝ≥0 → ℝ ↦ f t) inferInstance) = _
    simp only [MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp]
    rfl
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hI' ⊢
  intro A B mA mB
  have mA' : MeasurableSet[MeasurableSpace.comap e (inferInstance : MeasurableSpace (ℝ≥0 → ℝ))] A :=
    hComap ▸ mA
  obtain ⟨U,mU,rfl⟩ := (MeasurableSpace.measurableSet_comap (f := e)).mp mA'
  exact hI' U B mU mB

/-- The interior observation is a nondegenerate Gaussian, so countably
many exceptional tilt parameters have probability zero. -/
theorem nullSingletonClass_brownianBridgePrefixTilt {m T : ℝ≥0}
    (hm : 0 < m) (hmT : m < T) : NullSingletonClass (brownianPathLaw.map (brownianBridgePrefixTilt m T)) := by
  let G := brownianBridgePrefixTilt m T
  have hB := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal
  have hGaussian : HasGaussianLaw G brownianPathLaw := by
    classical
    have hG : IsGaussianProcess (fun _ : Unit ↦ G) brownianPathLaw := by
      apply hB.isGaussianProcess.of_isGaussianProcess
      intro _
      refine ⟨{m,T},
        { toFun := fun f ↦ f ⟨m,by simp⟩-(m:ℝ)/(T:ℝ)*f ⟨T,by simp⟩
          map_add' := by intro u v; simp; ring
          map_smul' := by intro a v; simp; ring },fun _ ↦ rfl⟩
    exact hG.hasGaussianLaw_eval ()
  have hT := hm.trans hmT
  have hVar : Var[G;brownianPathLaw] = (m:ℝ)-(m:ℝ)*(m:ℝ)/(T:ℝ) := by
    rw [← covariance_self (measurable_brownianBridgePrefixTilt m T).aemeasurable]
    exact (covariance_centeredBridge hB hT.ne' hmT.le hmT.le).trans (by rw [min_self])
  have hr : 0 < (m:ℝ)-(m:ℝ)*(m:ℝ)/(T:ℝ) := by
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    have hmT' : (m:ℝ) < (T:ℝ) := by exact_mod_cast hmT
    have hRatio : (m:ℝ)/(T:ℝ) < 1 := (div_lt_one (hm'.trans hmT')).mpr hmT'
    rw [mul_div_assoc,← mul_one_sub]
    exact mul_pos hm' (sub_pos.mpr hRatio)
  change NullSingletonClass (brownianPathLaw.map G)
  rw [hGaussian.map_eq_gaussianReal,hVar]
  exact nullSingletonClass_gaussianReal (by positivity)

end HalfSpaceKPZ

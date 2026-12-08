import AggarwalHuang.CompactParameterCauchyPullback
import AggarwalHuang.DysonDistinctAscentFiniteCauchy
import AggarwalHuang.RadialFarEndpointLogTransfer
import AggarwalHuang.DysonSignedGraphResidueAnalyticPointKernel

/-! # Finite radial arms of distinct actual ascent observations have Cauchy L1 -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

def dysonClosedRadialArmInterval (r T : ℝ) (left : Bool) : Set ℝ :=
  if left then Icc (-T) (-r) else Icc r T

theorem measurableSet_dysonClosedRadialArmInterval (r T : ℝ) (left : Bool) :
    MeasurableSet (dysonClosedRadialArmInterval r T left) := by
  cases left <;> exact measurableSet_Icc

theorem dysonClosedRadialArmInterval_abs_bounds {r T p : ℝ} (hr : 0 < r)
    (left : Bool) (hp : p ∈ dysonClosedRadialArmInterval r T left) :
    r ≤ |p| ∧ |p| ≤ T := by
  cases left
  · change p ∈ Icc r T at hp
    simpa only [mem_Icc,abs_of_pos (hr.trans_le hp.1)] using hp
  · change p ∈ Icc (-T) (-r) at hp
    rw [abs_of_neg (by linarith only [hp.2,hr])]
    exact ⟨by linarith only [hp.2],by linarith only [hp.1]⟩

theorem radialFarArmPhaseBranch_closed_agrees (S : ℝ → ℂ) (hS : Continuous S)
    {κ r T : ℝ} (hκ : 0 < κ) (hr : 0 < r) (left : Bool) (s : ℂ) :
    ∀ p ∈ dysonClosedRadialArmInterval r T left,
      positiveCurveExtension (radialFarArmPhaseBranch S hS κ left) s
        (dysonRadialPhaseParameter κ p)=S p := by
  intro p hp
  apply radialFarArmPhaseBranch_agrees S hS hκ (half_pos hr) left s p
  cases left
  · change r ≤ p ∧ p ≤ T at hp
    change r/2 < p
    linarith only [hp.1,hr]
  · change -T ≤ p ∧ p ≤ -r at hp
    change p < -(r/2)
    linarith only [hp.2,hr]

theorem radialFarArmPhaseBranch_ascent_properties {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v : ℝ} (hv : 0 < v) (S : ℝ → ℂ) (hS : Continuous S)
    (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ)) (left : Bool) :
    let Z := radialFarArmPhaseBranch S hS ‖dysonSaddleHessian x u v‖ left
    (∀ q,0 < (Z q).im) ∧
      ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (Z q)=
        finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ) := by
  cases left
  · exact dysonRadialPhaseBranch_properties x hv S hS hUpper hPhase
  · exact dysonRadialPhaseBranch_properties x hv (fun p => S (-p))
      (hS.comp continuous_neg) (fun p => hUpper (-p))
      (fun p => by simpa only [neg_sq] using hPhase (-p))

theorem dyson_distinct_radial_arms_cauchy_integrable
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ r₁ T₁ r₂ T₂ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hObs : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (S₁ S₂ : ℝ → ℂ) (hS₁ : Continuous S₁) (hS₂ : Continuous S₂)
    (hUpper₁ : ∀ p,0 < (S₁ p).im) (hUpper₂ : ∀ p,0 < (S₂ p).im)
    (hPhase₁ : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ p)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*p^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ p)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*p^2/2:ℝ):ℂ))
    (hr₁ : 0 < r₁) (hrT₁ : r₁ ≤ T₁) (hr₂ : 0 < r₂) (hrT₂ : r₂ ≤ T₂)
    (left₁ left₂ : Bool) :
    Integrable (fun p : ℝ × ℝ => (S₁ p.1-S₂ p.2)⁻¹)
      ((volume.restrict (dysonClosedRadialArmInterval r₁ T₁ left₁)).prod
        (volume.restrict (dysonClosedRadialArmInterval r₂ T₂ left₂))) := by
  let κ₁ := ‖dysonSaddleHessian x u₁ v₁‖
  let κ₂ := ‖dysonSaddleHessian x u₂ v₂‖
  have hκ₁ : 0 < κ₁ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hκ₂ : 0 < κ₂ := (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  let W := radialFarArmPhaseBranch S₁ hS₁ κ₁ left₁
  let Z := radialFarArmPhaseBranch S₂ hS₂ κ₂ left₂
  let U := positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁)
  let V := positiveCurveExtension Z (stieltjesSpectralPoint u₂ v₂)
  have hW := radialFarArmPhaseBranch_ascent_properties x hv₁ S₁ hS₁ hUpper₁ hPhase₁ left₁
  have hZ := radialFarArmPhaseBranch_ascent_properties x hv₂ S₂ hS₂ hUpper₂ hPhase₂ left₂
  have hEnds {κ r T : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hrT : r ≤ T) :
      0 < κ*r^2/2 ∧ κ*r^2/2 ≤ κ*T^2/2 := by
    refine ⟨by positivity,?_⟩
    have hSq := (sq_le_sq₀ hr.le (hr.trans_le hrT).le).mpr hrT
    nlinarith only [mul_le_mul_of_nonneg_left hSq hκ.le]
  have hI := (dyson_distinct_ascent_finite_cauchy_integrable_and_ae_noncollision x ht hv₁ hv₂
    hMass₁ hMass₂ hObs W Z hW.1 hZ.1 hW.2 hZ.2
    (hEnds hκ₁ hr₁ hrT₁).1 (hEnds hκ₁ hr₁ hrT₁).2
    (hEnds hκ₂ hr₂ hrT₂).1 (hEnds hκ₂ hr₂ hrT₂).2).1
  let F : ℝ × ℝ → ℂ := fun p => (U p.1-V p.2)⁻¹
  have hFM : Measurable F := ((measurable_positiveComplexCurveExtension W _).comp measurable_fst |>.sub
    ((measurable_positiveComplexCurveExtension Z _).comp measurable_snd)).inv
  have hMap {κ r T : ℝ} (hκ : 0 < κ) (hr : 0 < r) (left : Bool) :
      MapsTo (dysonRadialPhaseParameter κ) (dysonClosedRadialArmInterval r T left)
        (Icc (κ*r^2/2) (κ*T^2/2)) := by
    intro p hp
    obtain ⟨hL,hU⟩ := dysonClosedRadialArmInterval_abs_bounds hr left hp
    have hR : 0 ≤ T := (hr.le.trans hL).trans hU
    have hL' := (sq_le_sq₀ hr.le (abs_nonneg p)).mpr hL
    have hU' := (sq_le_sq₀ (abs_nonneg p) hR).mpr hU
    rw [sq_abs] at hL' hU'
    constructor <;> dsimp only [dysonRadialPhaseParameter]
    · nlinarith only [mul_le_mul_of_nonneg_left hL' hκ.le]
    · nlinarith only [mul_le_mul_of_nonneg_left hU' hκ.le]
  have hInj {κ r T : ℝ} (hκ : 0 < κ) (hr : 0 < r) (left : Bool) :
      InjOn (dysonRadialPhaseParameter κ) (dysonClosedRadialArmInterval r T left) := by
    apply (injOn_dysonRadialPhaseParameter_far hκ (half_pos hr) left).mono
    intro p hp
    cases left
    · change r ≤ p ∧ p ≤ T at hp
      change r/2 < p
      linarith only [hp.1,hr]
    · change -T ≤ p ∧ p ≤ -r at hp
      change p < -(r/2)
      linarith only [hp.2,hr]
  have hPull := integrable_compact_twoParameter_pullback
    (dysonRadialPhaseParameter κ₁) (dysonRadialPhaseParameter κ₂)
    (fun p => κ₁*p) (fun p => κ₂*p)
    (measurableSet_dysonClosedRadialArmInterval r₁ T₁ left₁)
    (measurableSet_dysonClosedRadialArmInterval r₂ T₂ left₂)
    (fun p _ => hasDerivAt_dysonRadialPhaseParameter κ₁ p)
    (fun p _ => hasDerivAt_dysonRadialPhaseParameter κ₂ p)
    (hInj hκ₁ hr₁ left₁) (hInj hκ₂ hr₂ left₂)
    (hMap hκ₁ hr₁ left₁) (hMap hκ₂ hr₂ left₂)
    (c := (κ₁*r₁)*(κ₂*r₂)) (by positivity)
    (by
      intro p hp
      have h₁ := (dysonClosedRadialArmInterval_abs_bounds hr₁ left₁ hp.1).1
      have h₂ := (dysonClosedRadialArmInterval_abs_bounds hr₂ left₂ hp.2).1
      rw [abs_mul,abs_mul,abs_mul,abs_of_pos hκ₁,abs_of_pos hκ₂]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ hκ₁.le)
        (mul_le_mul_of_nonneg_left h₂ hκ₂.le) (by positivity) (by positivity)) F
    (by simpa only [F,U,V,Measure.prod_restrict,IntegrableOn] using hI)
    (by
      apply Measurable.aestronglyMeasurable
      apply hFM.comp
      unfold dysonRadialPhaseParameter
      fun_prop)
  rw [IntegrableOn,←Measure.prod_restrict] at hPull
  apply hPull.congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (measurableSet_dysonClosedRadialArmInterval r₁ T₁ left₁)),
    Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (measurableSet_dysonClosedRadialArmInterval r₂ T₂ left₂))] with p hp hq
  dsimp only [F,U,V,W,Z]
  rw [radialFarArmPhaseBranch_closed_agrees S₁ hS₁ hκ₁ hr₁ left₁ _ _ hp,
    radialFarArmPhaseBranch_closed_agrees S₂ hS₂ hκ₂ hr₂ left₂ _ _ hq]

end
end AggarwalHuang

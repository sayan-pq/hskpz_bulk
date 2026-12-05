module

public import HalfSpaceKPZ.Polymer.FullStationaryProfileLaw
public import HalfSpaceKPZ.Polymer.LandscapeSHEComposition
public import HalfSpaceKPZ.Probability.BrownianScaling
public import HalfSpaceKPZ.Probability.BrownianDrift

/-! # Exact stationary Brownian initial law in landscape scaling -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- In landscape units the initial Brownian height has variance two. -/
@[expose] def landscapeBrownianStart (b : ℝ) (p : BrownianPathPair) (x : ℝ) : ℝ :=
  √2 * twoSidedBrownianPath p x + b*x

/-- The continuous drifted variance-two initial profile. -/
@[expose] def landscapeBrownianStartPath (b : ℝ) (p : BrownianPathPair) : C(ℝ,ℝ) :=
  ⟨landscapeBrownianStart b p,
    ((twoSidedBrownianPath p).continuous.const_mul _).add (continuous_id.const_mul _)⟩

theorem measurable_landscapeBrownianStartPath (b : ℝ) : Measurable (landscapeBrownianStartPath b) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  change Measurable (fun p : BrownianPathPair ↦ √2*twoSidedBrownianPath p x+b*x)
  exact (((ContinuousMap.measurable_eval x).comp measurable_twoSidedBrownianPath).const_mul _).add_const _

/-- A Brownian initial profile with any fixed linear drift lies below an
arbitrarily shallow positive parabola with a random finite offset. -/
theorem ae_landscapeBrownianStart_bddAbove_quadratic (b : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ p ∂brownianPathPairLaw, ∃ K : ℝ, ∀ x : ℝ, landscapeBrownianStart b p x ≤ K+a*x^2 := by
  have hF := (measurePreserving_fst (μ := brownianPathLaw) (ν := brownianPathLaw)).quasiMeasurePreserving.ae
    (ae_brownianDriftPath_le_sup one_pos)
  have hS := (measurePreserving_snd (μ := brownianPathLaw) (ν := brownianPathLaw)).quasiMeasurePreserving.ae
    (ae_brownianDriftPath_le_sup one_pos)
  change ∀ᵐ p ∂(brownianPathLaw.prod brownianPathLaw), _
  filter_upwards [hF,hS] with p hp hq
  let B := max (brownianDriftSup 1 p.1-p.1 0) (brownianDriftSup 1 p.2-p.2 0)
  have hB (x : ℝ) : twoSidedBrownianPath p x ≤ B+|x| := by
    by_cases hx : 0 ≤ x
    · have hx' : (x.toNNReal:ℝ) = x := Real.coe_toNNReal _ hx
      have h := hp x.toNNReal
      rw [hx',one_mul] at h
      have hEval : twoSidedBrownianPath p x = p.1 x.toNNReal-p.1 0 := by
        rw [← twoSidedBrownianPath_nonneg p x.toNNReal, hx']
      rw [hEval,abs_of_nonneg hx]
      have hMax := le_max_left (brownianDriftSup 1 p.1-p.1 0) (brownianDriftSup 1 p.2-p.2 0)
      change _ ≤ B at hMax
      linarith only [h,hMax]
    · have hx₀ : 0 ≤ -x := neg_nonneg.mpr (le_of_not_ge hx)
      have hx' : ((-x).toNNReal:ℝ) = -x := Real.coe_toNNReal _ hx₀
      have h := hq (-x).toNNReal
      rw [hx',one_mul] at h
      have hEval : twoSidedBrownianPath p x = p.2 (-x).toNNReal-p.2 0 := by
        rw [← twoSidedBrownianPath_nonpos p (-x).toNNReal, hx',neg_neg]
      rw [hEval,abs_of_nonpos (le_of_not_ge hx)]
      have hMax := le_max_right (brownianDriftSup 1 p.1-p.1 0) (brownianDriftSup 1 p.2-p.2 0)
      change _ ≤ B at hMax
      linarith only [h,hMax]
  let d := √2+|b|
  refine ⟨√2*B+d^2/(4*a),fun x ↦ ?_⟩
  have hLast : d*|x| ≤ d^2/(4*a)+a*x^2 := by
    have hM : d*|x|-a*x^2 ≤ d^2/(4*a) := (le_div_iff₀ (by positivity)).mpr (by
      rw [← sq_abs x]
      nlinarith only [sq_nonneg (2*a*|x|-d)])
    linarith only [hM]
  have hAux := (le_abs_self (b*x)).trans_eq (abs_mul b x)
  have hScaled := mul_le_mul_of_nonneg_left (hB x) (sqrt_nonneg 2)
  unfold landscapeBrownianStart
  unfold d at hLast
  linarith only [hAux,hScaled,hLast]

@[expose] def landscapeBrownianStartHeight
    (F : ContinuousSHEVersion fullSHEKernelBound univ) {T : ℝ} (hT : 0 < T)
    (b y : ℝ) (p : BrownianPathPair × (NoiseTests → ℝ)) : ℝ :=
  log (∫ x : ℝ, exp (landscapeSHEInverseTemperature T *
    (landscapeBrownianStart b p.1 x +
      landscapeSHEHeight F hT ⟨((x,0),(y,1)),mem_univ _,mem_univ _,zero_lt_one⟩ p.2))) /
    landscapeSHEInverseTemperature T

private theorem landscapeSHESpatialScale_eq_twice_inverseTemperature_sq {T : ℝ} (hT : 0 < T) :
    landscapeSHESpatialScale T = 2 * (landscapeSHEInverseTemperature T)^2 := by
  unfold landscapeSHESpatialScale landscapeSHEInverseTemperature
  rw [div_pow,← Real.rpow_mul_natCast hT.le,← Real.rpow_mul_natCast two_pos.le]
  norm_num
  have h2 : (2:ℝ)^(1/3:ℝ)*(2:ℝ)^(2/3:ℝ) = 2 := by
    rw [← Real.rpow_add two_pos]
    norm_num
  field_simp
  nlinarith only [h2,congrArg (fun z : ℝ ↦ T^(2/3:ℝ)*z) h2]

private def brownianPairScale (c : ℝ≥0) : BrownianPathPair → BrownianPathPair :=
  Prod.map (scaledBrownianPath c) (scaledBrownianPath c)

private theorem measurePreserving_brownianPairScale {c : ℝ≥0} (hc : 0 < c) :
    MeasurePreserving (brownianPairScale c) brownianPathPairLaw brownianPathPairLaw where
  measurable := (measurable_scaledBrownianPath c).prodMap (measurable_scaledBrownianPath c)
  map_eq := by
    unfold brownianPairScale brownianPathPairLaw
    rw [← Measure.map_prod_map _ _ (measurable_scaledBrownianPath c) (measurable_scaledBrownianPath c),
      (hasLaw_scaledBrownianPath hc).map_eq]

private theorem twoSidedBrownianPath_brownianPairScale (c : ℝ≥0) (p : BrownianPathPair) (x : ℝ) :
    twoSidedBrownianPath (brownianPairScale c p) x =
      (c:ℝ)⁻¹ * twoSidedBrownianPath p ((c:ℝ)^2*x) := by
  cases le_total 0 x with
  | inl hx =>
    lift x to ℝ≥0 using hx
    have hArg : (c:ℝ)^2*(x:ℝ) = ((c^2*x:ℝ≥0):ℝ) := by
      rw [NNReal.coe_mul,NNReal.coe_pow]
    rw [hArg,twoSidedBrownianPath_nonneg,twoSidedBrownianPath_nonneg]
    change (c:ℝ)⁻¹*p.1 (c^2*x)-(c:ℝ)⁻¹*p.1 (c^2*0) = _
    rw [mul_zero,mul_sub]
  | inr hx =>
    lift -x to ℝ≥0 using neg_nonneg.mpr hx with y hy
    have hx : x = -(y:ℝ) := by rw [hy,neg_neg]
    have hArg : (c:ℝ)^2*(-(y:ℝ)) = -((c^2*y:ℝ≥0):ℝ) := by
      rw [NNReal.coe_mul,NNReal.coe_pow,mul_neg]
    rw [hx,hArg,twoSidedBrownianPath_nonpos,twoSidedBrownianPath_nonpos]
    change (c:ℝ)⁻¹*p.2 (c^2*y)-(c:ℝ)⁻¹*p.2 (c^2*0) = _
    rw [mul_zero,mul_sub]

private theorem ae_landscapeBrownianStartHeight_eq_physical
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) {T : ℝ} (hT : 0 < T) (b y : ℝ) :
    let σ := landscapeSHESpatialScale T
    let β := landscapeSHEInverseTemperature T
    let c := (√σ).toNNReal
    ∀ᵐ p ∂(brownianPathPairLaw.prod whiteNoiseLaw),
      landscapeBrownianStartHeight F hT b y p =
        (log (twoSidedStationarySHEPartition hT F (b*β/σ) (σ*y)
            (brownianPairScale c⁻¹ p.1,p.2)) + T/24-log σ)/β := by
  intro σ β c
  have hσ : 0 < σ := landscapeSHESpatialScale_pos hT
  have hβ : 0 < β := landscapeSHEInverseTemperature_pos hT
  have hc : 0 < c := Real.toNNReal_pos.mpr (sqrt_pos.mpr hσ)
  have hcReal : (c:ℝ) = √σ := Real.coe_toNNReal _ (sqrt_nonneg _)
  have hSquare : (c:ℝ)^2 = σ := by rw [hcReal,sq_sqrt hσ.le]
  have hRoot : (c:ℝ) = β*√2 := by
    rw [hcReal,show σ = 2*β^2 from landscapeSHESpatialScale_eq_twice_inverseTemperature_sq hT,
      sqrt_mul two_pos.le,sqrt_sq hβ.le,mul_comm]
  let M := brownianPathPairLaw.prod whiteNoiseLaw
  let S : BrownianPathPair × (NoiseTests → ℝ) → BrownianPathPair × (NoiseTests → ℝ) :=
    Prod.map (brownianPairScale c⁻¹) id
  have hS : MeasurePreserving S M M := (measurePreserving_brownianPairScale (inv_pos.mpr hc)).prod
    (MeasurePreserving.id _)
  let α := b*β/σ
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae F.ae_pos_full,
    hS.quasiMeasurePreserving.ae (ae_twoSidedStationarySHEPartition_pos hT F mF α (σ*y))] with p hp hP
  let K (x : ℝ) := twoSidedBrownianInitialWeight α x (S p).1 *
    F.kernel ⟨((x,0),(σ*y,T)),mem_univ _,mem_univ _,hT⟩ p.2
  let P := twoSidedStationarySHEPartition hT F α (σ*y) (S p)
  have hEval (x : ℝ) : twoSidedBrownianPath (S p).1 (σ*x) =
      β*√2*twoSidedBrownianPath p.1 x := by
    change twoSidedBrownianPath (brownianPairScale c⁻¹ p.1) (σ*x) = _
    rw [twoSidedBrownianPath_brownianPairScale,NNReal.coe_inv,inv_inv,inv_pow,hSquare,
      ← mul_assoc,inv_mul_cancel₀ hσ.ne',one_mul,hRoot]
  have hK (x : ℝ) :
      exp (β*(landscapeBrownianStart b p.1 x +
        landscapeSHEHeight F hT ⟨((x,0),(y,1)),mem_univ _,mem_univ _,zero_lt_one⟩ p.2)) =
        exp (T/24)*K (σ*x) := by
    unfold landscapeBrownianStart K twoSidedBrownianInitialWeight
    rw [mul_add,exp_add,landscapeSHEHeight_exp _ hT _ (hp _),hEval]
    have hE : bulkRescaledEndpoints hT 0 ⟨((x,0),(y,1)),mem_univ _,mem_univ _,zero_lt_one⟩ =
        ⟨((σ*x,0),(σ*y,T)),mem_univ _,mem_univ _,hT⟩ := by
      apply Subtype.ext
      simp [bulkRescaledEndpoints,bulkRescaledPosition,σ,landscapeSHESpatialScale,mul_comm,mul_left_comm]
    rw [hE,show β*(√2*twoSidedBrownianPath p.1 x+b*x) =
        β*√2*twoSidedBrownianPath p.1 x+α*(σ*x) by
      unfold α
      field_simp [hσ.ne']]
    simp only [sub_zero,mul_one]
    ring
  have hInt := integral_congr_ae (ae_of_all volume hK)
  unfold landscapeBrownianStartHeight
  change log _ / β = (log P+T/24-log σ)/β
  rw [hInt,integral_const_mul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hσ),smul_eq_mul]
  change log (exp (T/24)*(σ⁻¹*P))/β = (log P+T/24-log σ)/β
  rw [log_mul (exp_pos _).ne' (mul_pos (inv_pos.mpr hσ) hP).ne',
    log_mul (inv_pos.mpr hσ).ne' hP.ne',log_exp,log_inv]
  ring

/-- The recentered full-line stationary reward at any finite set of
targets has the same drifted variance-two Brownian law as its input. -/
theorem map_landscapeBrownianStartHeight_centered
    {I : Type*} [Fintype I] (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) {T : ℝ} (hT : 0 < T)
    (b : ℝ) (y : I → ℝ) :
    (brownianPathPairLaw.prod whiteNoiseLaw).map (fun p i ↦
      landscapeBrownianStartHeight F hT b (y i) p - landscapeBrownianStartHeight F hT b 0 p) =
      brownianPathPairLaw.map (fun p i ↦ landscapeBrownianStart b p (y i)) := by
  let σ := landscapeSHESpatialScale T
  let β := landscapeSHEInverseTemperature T
  let c := (√σ).toNNReal
  let α := b*β/σ
  have hσ : 0 < σ := landscapeSHESpatialScale_pos hT
  have hβ : 0 < β := landscapeSHEInverseTemperature_pos hT
  have hc : 0 < c := Real.toNNReal_pos.mpr (sqrt_pos.mpr hσ)
  have hcReal : (c:ℝ) = √σ := Real.coe_toNNReal _ (sqrt_nonneg _)
  have hSquare : (c:ℝ)^2 = σ := by rw [hcReal,sq_sqrt hσ.le]
  have hRoot : (c:ℝ) = β*√2 := by
    rw [hcReal,show σ = 2*β^2 from landscapeSHESpatialScale_eq_twice_inverseTemperature_sq hT,
      sqrt_mul two_pos.le,sqrt_sq hβ.le,mul_comm]
  let M := brownianPathPairLaw.prod whiteNoiseLaw
  let S : BrownianPathPair × (NoiseTests → ℝ) → BrownianPathPair × (NoiseTests → ℝ) :=
    Prod.map (brownianPairScale c⁻¹) id
  have hS : MeasurePreserving S M M := (measurePreserving_brownianPairScale (inv_pos.mpr hc)).prod
    (MeasurePreserving.id _)
  let P (p : BrownianPathPair × (NoiseTests → ℝ)) (i : I) :=
    log (twoSidedStationarySHEPartition hT F α (σ*y i) p) -
      log (twoSidedStationarySHEPartition hT F α (σ*0) p)
  let D (f : I → ℝ) (i : I) := f i/β
  let G (p : BrownianPathPair) (i : I) := twoSidedBrownianPath p (σ*y i)+α*(σ*y i)
  have mP : Measurable P := Measurable.of_eval fun i ↦
    (measurable_log.comp (measurable_twoSidedStationarySHEPartition hT F mF α (σ*y i))).sub
      (measurable_log.comp (measurable_twoSidedStationarySHEPartition hT F mF α (σ*0)))
  have mD : Measurable D := Measurable.of_eval fun i ↦
    (measurable_pi_apply i : Measurable (fun f : I → ℝ ↦ f i)).div_const β
  have mG : Measurable G := Measurable.of_eval fun i ↦
    ((ContinuousMap.measurable_eval (σ*y i)).comp measurable_twoSidedBrownianPath).add_const (α*(σ*y i))
  have hEq : (fun p i ↦ landscapeBrownianStartHeight F hT b (y i) p -
      landscapeBrownianStartHeight F hT b 0 p) =ᵐ[M] (D ∘ P) ∘ S := by
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_landscapeBrownianStartHeight_eq_physical F mF hT b (y i),
      ae_landscapeBrownianStartHeight_eq_physical F mF hT b 0] with p hy h0
    funext i
    let H (a : ℝ) := log (twoSidedStationarySHEPartition hT F α (σ*a) (S p))
    have hYi : landscapeBrownianStartHeight F hT b (y i) p = (H (y i)+T/24-log σ)/β := hy i
    have hZ : landscapeBrownianStartHeight F hT b 0 p = (H 0+T/24-log σ)/β := h0
    rw [hYi,hZ]
    change _ = (H (y i)-H 0)/β
    ring
  rw [Measure.map_congr hEq,← Measure.map_map (mD.comp mP) hS.measurable,hS.map_eq,
    ← Measure.map_map mD mP]
  obtain ⟨D₀⟩ := nonempty_continuousSHEVersion_dirichlet
  obtain ⟨R,mR,_,_⟩ := (nonempty_continuousSHEVersion_robin α).some.exists_jointlyMeasurable
  have hG : M.map P = brownianPathPairLaw.map G := by
    simpa only [P,G,M,mul_zero] using map_twoSidedStationarySHE_logProfile_fdd hT D₀ F R mF mR (fun i ↦ σ*y i)
  rw [hG,Measure.map_map mD mG]
  have hMap : D ∘ G = (fun p i ↦ landscapeBrownianStart b p (y i)) ∘ brownianPairScale c := by
    funext p i
    change _ = √2*twoSidedBrownianPath (brownianPairScale c p) (y i)+b*y i
    rw [twoSidedBrownianPath_brownianPairScale,hSquare]
    change (twoSidedBrownianPath p (σ*y i)+α*(σ*y i))/β = _
    rw [hRoot]
    unfold α
    field_simp [hσ.ne',hβ.ne',sqrt_ne_zero'.mpr two_pos]
  rw [hMap,← Measure.map_map ?_ (measurePreserving_brownianPairScale hc).measurable,
    (measurePreserving_brownianPairScale hc).map_eq]
  exact Measurable.of_eval fun i ↦
    (((ContinuousMap.measurable_eval (y i)).comp measurable_twoSidedBrownianPath).const_mul (√2)).add_const (b*y i)

end HalfSpaceKPZ.Polymer

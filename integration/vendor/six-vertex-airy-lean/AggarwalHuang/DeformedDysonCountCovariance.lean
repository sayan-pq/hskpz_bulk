import AggarwalHuang.DeformedDysonVarianceIntegral
import AggarwalHuang.DeformedDysonCountMoments
import Mathlib.Probability.Moments.Covariance

/-!
# Exact covariance and cross-threshold kernel products

Arbitrary-region factorial moments give the covariance of disjoint
counts. Finite-rank kernel integration identifies its compression trace.
Complementing one region gives the positive covariance of the two
upper-half-line counts and its Cauchy--Schwarz variance bound.
-/

namespace AggarwalHuang

open Set MeasureTheory Matrix ProbabilityTheory
open SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

/-- A finite particle count belongs to `L²` for every measurable region. -/
theorem memLp_real_dysonCountIn {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ]
    {S : Set ℝ} (hS : MeasurableSet S) :
    MemLp (fun y : Fin n → ℝ => (dysonCountIn S y:ℝ)) 2 μ := by
  have hMeas : Measurable (fun y : Fin n → ℝ => (dysonCountIn S y:ℝ)) :=
    (Measurable.of_discrete (f := fun j : ℕ => (j:ℝ))).comp (measurable_dysonCountIn hS)
  exact memLp_of_bounded (a := 0) (b := n)
    (ae_of_all _ fun y => ⟨Nat.cast_nonneg _,by
      exact_mod_cast (show dysonCountIn S y ≤ n by simpa using dysonCountIn_le_card S y)⟩)
    hMeas.aestronglyMeasurable 2

/-- The mean of an arbitrary measurable-region count is its compression
trace, by the first factorial moment. -/
theorem integral_dysonCountIn_deformed_trace {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) {S : Set ℝ} (hS : MeasurableSet S) :
    (∫ y,(dysonCountIn S y:ℝ) ∂dysonMotionMeasure t ⟨x.val,x.property.monotone⟩)=
      (dysonRegionCompression t x.val S).trace := by
  have h := integral_choose_dysonCountIn_deformed ht x hS 1
  rw [dysonRegionCorrelationIntegral,integral_dysonDeformedRegionDet_eq_sum_submatrixDet ht x.val S] at h
  simpa only [Nat.choose_one_right,sum_submatrixDet_one,Nat.factorial_one,Nat.cast_one,div_one] using h

private theorem variance_natCount_of_factorialMoments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : Ω → ℕ) {a b : ℝ} (hLp : MemLp (fun y => (N y : ℝ)) 2 μ)
    (hChoose : Integrable (fun y => ((N y).choose 2 : ℝ)) μ)
    (hMean : (∫ y, (N y : ℝ) ∂μ) = a)
    (hFact : (∫ y, ((N y).choose 2 : ℝ) ∂μ) = (a^2-b)/2) :
    variance (fun y => (N y : ℝ)) μ = a - b := by
  have hSq : (∫ y, (N y : ℝ)^2 ∂μ) = a + (a^2-b) := by
    have hEq (y : Ω) : (N y : ℝ)^2 = (N y : ℝ) + 2*((N y).choose 2 : ℝ) := by
      rw [Nat.cast_choose_two]
      ring
    simp_rw [hEq]
    rw [integral_add (hLp.integrable (by norm_num)) (hChoose.const_mul _),
      integral_const_mul, hMean, hFact]
    ring
  rw [variance_eq_sub hLp]
  change (∫ y, (N y : ℝ)^2 ∂μ) - (∫ y, (N y : ℝ) ∂μ)^2 = _
  rw [hSq, hMean]
  ring

/-- The actual variance of an arbitrary region is the trace defect of
its finite biorthogonal compression. -/
theorem variance_dysonCountIn_deformed_trace {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) {S : Set ℝ} (hS : MeasurableSet S) :
    let μ := dysonMotionMeasure t ⟨x.val,x.property.monotone⟩
    let C := dysonRegionCompression t x.val S
    variance (fun y => (dysonCountIn S y:ℝ)) μ=C.trace-(C*C).trace := by
  intro μ C
  haveI : IsProbabilityMeasure μ := dysonMotionMeasure_isProbability ht _
  let N (y : Fin n → ℝ) := (dysonCountIn S y:ℝ)
  have hLp : MemLp N 2 μ := memLp_real_dysonCountIn μ hS
  have hMean : (∫ y,N y ∂μ)=C.trace := integral_dysonCountIn_deformed_trace ht x hS
  have hFact : (∫ y,((dysonCountIn S y).choose 2:ℝ) ∂μ)=
      (C.trace^2-(C*C).trace)/2 := by
    have h := integral_choose_dysonCountIn_deformed ht x hS 2
    rw [dysonRegionCorrelationIntegral,integral_dysonDeformedRegionDet_eq_sum_submatrixDet ht x.val S] at h
    simpa only [sum_submatrixDet_two,Nat.factorial_two,Nat.cast_ofNat] using h
  exact variance_natCount_of_factorialMoments μ (dysonCountIn S) hLp
    (integrable_choose_dysonCountIn μ hS 2) hMean hFact

theorem dysonCountIn_union_of_disjoint {ι : Type*} [Fintype ι]
    {S T : Set ℝ} (hDisj : Disjoint S T) (y : ι → ℝ) :
    dysonCountIn (S ∪ T) y=dysonCountIn S y+dysonCountIn T y := by
  classical
  unfold dysonCountIn
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hS : y i ∈ S
  · have hT : y i ∉ T := fun hT => disjoint_left.mp hDisj hS hT
    simp only [mem_union,hS,hT,true_or,if_true,if_false,add_zero]
  · by_cases hT : y i ∈ T <;> simp [hS,hT]

theorem dysonRegionCompression_union_of_disjoint {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : Fin n → ℝ) {S T : Set ℝ} (hT : MeasurableSet T) (hDisj : Disjoint S T) :
    dysonRegionCompression t x (S ∪ T)=dysonRegionCompression t x S+dysonRegionCompression t x T := by
  ext i j
  exact setIntegral_union hDisj hT (integrable_heatDensity_mul_dysonDual ht x i j).integrableOn
    (integrable_heatDensity_mul_dysonDual ht x i j).integrableOn

/-- Disjoint-region counts have covariance equal to the negative trace
of the product of their region compressions. -/
theorem covariance_dysonCountIn_deformed_disjoint {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : strictChamber n) {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hDisj : Disjoint S T) :
    covariance (fun y => (dysonCountIn S y:ℝ)) (fun y => (dysonCountIn T y:ℝ))
      (dysonMotionMeasure t ⟨x.val,x.property.monotone⟩)=
        -((dysonRegionCompression t x.val S)*(dysonRegionCompression t x.val T)).trace := by
  let μ := dysonMotionMeasure t ⟨x.val,x.property.monotone⟩
  haveI : IsProbabilityMeasure μ := dysonMotionMeasure_isProbability ht _
  let A := dysonRegionCompression t x.val S
  let B := dysonRegionCompression t x.val T
  have hVarS := variance_dysonCountIn_deformed_trace ht x hS
  have hVarT := variance_dysonCountIn_deformed_trace ht x hT
  have hVarUnion := variance_dysonCountIn_deformed_trace ht x (hS.union hT)
  dsimp only at hVarS hVarT hVarUnion
  have hCount : (fun y : Fin n → ℝ => (dysonCountIn (S ∪ T) y:ℝ))=
      (fun y => (dysonCountIn S y:ℝ)+(dysonCountIn T y:ℝ)) := by
    funext y
    rw [dysonCountIn_union_of_disjoint hDisj,Nat.cast_add]
  rw [hCount,variance_fun_add (memLp_real_dysonCountIn μ hS) (memLp_real_dysonCountIn μ hT),
    dysonRegionCompression_union_of_disjoint ht x.val hT hDisj,
    add_mul,mul_add,mul_add,Matrix.trace_add,Matrix.trace_add,Matrix.trace_add,
    Matrix.trace_add,Matrix.trace_mul_comm B A,hVarS,hVarT] at hVarUnion
  linarith only [hVarUnion]

/-- Any rectangular reverse-product integral is the trace of the two
region compressions. Absolute convergence holds on the whole plane. -/
theorem integral_dysonDeformedKernel_reverseProduct_prod_eq_trace
    {n : ℕ} {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) (S T : Set ℝ) :
    (∫ p in S ×ˢ T,dysonDeformedKernel t x p.1 p.2*dysonDeformedKernel t x p.2 p.1
      ∂((volume : Measure ℝ).prod volume))=
        ((dysonRegionCompression t x S)*(dysonRegionCompression t x T)).trace := by
  rw [setIntegral_prod _ (integrable_dysonDeformedKernel_reverseProduct ht x).restrict]
  symm
  let C := dysonRegionCompression t x S
  let D := dysonRegionCompression t x T
  let H (i : Fin n) (y : ℝ) := heatDensity t (y-x i)
  let P (i : Fin n) (y : ℝ) := dysonDualPolynomial t x i y
  have hInt (i j : Fin n) : Integrable (fun y => H i y*P j y) volume :=
    integrable_heatDensity_mul_dysonDual ht x i j
  have hF (y : ℝ) :
      (∫ z in T,dysonDeformedKernel t x y z*dysonDeformedKernel t x z y)=
        ∑ i : Fin n,∑ j : Fin n,(H i y*P j y)*D j i := by
    have he (z : ℝ) : dysonDeformedKernel t x y z*dysonDeformedKernel t x z y=
        ∑ i : Fin n,∑ j : Fin n,(H i y*P j y)*(H j z*P i z) := by
      simp only [dysonDeformedKernel_eq_dual_sum,Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [H,P]
      ring
    simp_rw [he]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
      ((hInt j i).const_mul _).restrict)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => ((hInt j i).const_mul _).restrict)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul]
    rfl
  change (C*D).trace=_
  rw [Matrix.trace]
  simp_rw [hF]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    ((hInt i j).mul_const _).restrict)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => ((hInt i j).mul_const _).restrict)]
  change (C*D) i i=_
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_mul_const]
  rfl

theorem real_dysonCountIn_Iic_eq_sub_gueCountAbove {n : ℕ} (s : ℝ) (y : Fin n → ℝ) :
    (dysonCountIn (Iic s) y:ℝ)=(n:ℝ)-(gueCountAbove s y:ℝ) := by
  classical
  have hDisj : Disjoint (Iic s) (Ioi s) := Iic_disjoint_Ioi le_rfl
  have hUnion := dysonCountIn_union_of_disjoint hDisj y
  rw [Iic_union_Ioi,dysonCountIn_Ioi] at hUnion
  have hUniv : dysonCountIn univ y=n := by simp [dysonCountIn]
  rw [hUniv] at hUnion
  have hReal : (n:ℝ)=(dysonCountIn (Iic s) y:ℝ)+(gueCountAbove s y:ℝ) := by exact_mod_cast hUnion
  linarith only [hReal]

/-- Cross-threshold reverse-product integration is the positive
covariance of the two upper-half-line counts. -/
theorem deformedDyson_crossThreshold_kernelIntegral_eq_covariance
    {n : ℕ} {t : ℝ} (ht : 0 < t) {x : Fin n → ℝ} (hx : StrictMono x)
    {s b : ℝ} (hsb : s ≤ b) :
    (∫ p in Ioi b ×ˢ Iic s,dysonDeformedKernel t x p.1 p.2*dysonDeformedKernel t x p.2 p.1
      ∂((volume : Measure ℝ).prod volume))=
      covariance (fun y => (gueCountAbove b y:ℝ)) (fun y => (gueCountAbove s y:ℝ))
        (dysonMotionMeasure t ⟨x,hx.monotone⟩) := by
  let μ := dysonMotionMeasure t ⟨x,hx.monotone⟩
  haveI : IsProbabilityMeasure μ := dysonMotionMeasure_isProbability ht _
  have hDisj : Disjoint (Ioi b) (Iic s) := disjoint_left.mpr fun _ hy₁ hy₂ =>
    hy₁.not_ge (hy₂.trans hsb)
  have hCov := covariance_dysonCountIn_deformed_disjoint ht ⟨x,hx⟩
    measurableSet_Ioi measurableSet_Iic hDisj
  have hComp : (fun y : Fin n → ℝ => (dysonCountIn (Iic s) y:ℝ))=
      (fun y => (n:ℝ)-(gueCountAbove s y:ℝ)) :=
    funext (real_dysonCountIn_Iic_eq_sub_gueCountAbove s)
  have hLp : MemLp (fun y : Fin n → ℝ => (gueCountAbove s y:ℝ)) 2 μ := by
    simpa only [dysonCountIn_Ioi] using memLp_real_dysonCountIn μ (measurableSet_Ioi (a := s))
  simp only [dysonCountIn_Ioi] at hCov
  rw [hComp,covariance_const_sub_right (hLp.integrable (by norm_num)) (n:ℝ)] at hCov
  rw [integral_dysonDeformedKernel_reverseProduct_prod_eq_trace ht x]
  linarith only [hCov]

/-- Cauchy--Schwarz for the actual centered square-integrable random
variables, stated in terms of their real variances. -/
theorem abs_covariance_le_sqrt_variance_mul
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |covariance X Y μ| ≤ Real.sqrt (variance X μ*variance Y μ) := by
  let f (ω : Ω) := X ω-(∫ z,X z ∂μ)
  let g (ω : Ω) := Y ω-(∫ z,Y z ∂μ)
  have hf : MemLp f (ENNReal.ofReal (2:ℝ)) μ := by
    change MemLp (X - fun _ => ∫ z,X z ∂μ) (ENNReal.ofReal (2:ℝ)) μ
    simpa only [ENNReal.ofReal_ofNat] using hX.sub (memLp_const (∫ z,X z ∂μ))
  have hg : MemLp g (ENNReal.ofReal (2:ℝ)) μ := by
    change MemLp (Y - fun _ => ∫ z,Y z ∂μ) (ENNReal.ofReal (2:ℝ)) μ
    simpa only [ENNReal.ofReal_ofNat] using hY.sub (memLp_const (∫ z,Y z ∂μ))
  have hHolder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf hg
  have hCS : (∫ ω,‖f ω‖*‖g ω‖ ∂μ) ≤
      Real.sqrt (∫ ω,f ω^2 ∂μ)*Real.sqrt (∫ ω,g ω^2 ∂μ) := by
    simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs,Real.sqrt_eq_rpow] using hHolder
  have hVarianceX : (∫ ω,f ω^2 ∂μ)=variance X μ := (variance_eq_integral hX.aemeasurable).symm
  have hVarianceY : (∫ ω,g ω^2 ∂μ)=variance Y μ := (variance_eq_integral hY.aemeasurable).symm
  calc
    _ = ‖∫ ω,f ω*g ω ∂μ‖ := by rw [Real.norm_eq_abs]; rfl
    _ ≤ ∫ ω,‖f ω*g ω‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ ω,‖f ω‖*‖g ω‖ ∂μ := by simp only [norm_mul]
    _ ≤ _ := hCS.trans_eq (by
      rw [hVarianceX,hVarianceY,← Real.sqrt_mul (variance_nonneg X μ)])

/-- The absolute cross-threshold kernel integral is at most the
geometric mean of the two actual deformed Dyson count variances. -/
theorem abs_deformedDyson_crossThreshold_kernelIntegral_le_sqrt_variance
    {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) {x : Fin n → ℝ} (hx : StrictMono x)
    {s b : ℝ} (hsb : s ≤ b) :
    |∫ p in Ioi b ×ˢ Iic s,dysonDeformedKernel t x p.1 p.2*dysonDeformedKernel t x p.2 p.1
      ∂((volume : Measure ℝ).prod volume)| ≤
      Real.sqrt (deformedDysonCountVariance t x b*deformedDysonCountVariance t x s) := by
  let μ := dysonMotionMeasure t ⟨x,hx.monotone⟩
  haveI : IsProbabilityMeasure μ := dysonMotionMeasure_isProbability ht _
  have hLp (a : ℝ) : MemLp (fun y : Fin n → ℝ => (gueCountAbove a y:ℝ)) 2 μ := by
    simpa only [dysonCountIn_Ioi] using memLp_real_dysonCountIn μ (measurableSet_Ioi (a := a))
  rw [deformedDyson_crossThreshold_kernelIntegral_eq_covariance ht hx hsb]
  have h := abs_covariance_le_sqrt_variance_mul μ (hLp b) (hLp s)
  rw [variance_gueCountAbove_deformed_trace hn ht ⟨x,hx⟩ b,
    variance_gueCountAbove_deformed_trace hn ht ⟨x,hx⟩ s] at h
  exact h

end
end AggarwalHuang

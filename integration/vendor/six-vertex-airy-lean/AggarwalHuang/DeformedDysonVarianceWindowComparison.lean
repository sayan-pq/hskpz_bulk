import AggarwalHuang.DeformedDysonCountCovariance

/-!
# Variance interpolation between separated count thresholds

The L² comparison is purely probabilistic. Its use with a coefficient
proportional to a window mean requires only two explicit finite
compression trace inequalities; no pointwise kernel positivity is used.
-/
namespace AggarwalHuang
open Set MeasureTheory ProbabilityTheory Matrix
open SixVertexJams.Dyson
noncomputable section

section General
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

lemma abs_covariance_le_quarter_variance_add {X U : Ω → ℝ} {C : ℝ}
    (hX : MemLp X 2 μ) (hU : MemLp U 2 μ) (hC : 0 ≤ C) (hVar : variance U μ ≤ C) :
    |covariance X U μ| ≤ variance X μ/4+C := by
  have hVX := variance_nonneg X μ
  have hVU := variance_nonneg U μ
  have hCS := abs_covariance_le_sqrt_variance_mul μ hX hU
  have hSq := Real.sq_sqrt (mul_nonneg hVX hVU)
  have hNonneg := Real.sqrt_nonneg (variance X μ*variance U μ)
  have hProduct : variance X μ*variance U μ ≤ variance X μ*C :=
    mul_le_mul_of_nonneg_left hVar hVX
  have hBound : Real.sqrt (variance X μ*variance U μ) ≤ variance X μ/4+C := by
    nlinarith [sq_nonneg (variance X μ/4-C)]
  exact hCS.trans hBound

lemma abs_covariance_le_of_variances_le {U V : Ω → ℝ} {C : ℝ}
    (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) (hC : 0 ≤ C)
    (hVU : variance U μ ≤ C) (hVV : variance V μ ≤ C) :
    |covariance U V μ| ≤ C := by
  have hCS := abs_covariance_le_sqrt_variance_mul μ hU hV
  have hProduct := mul_le_mul hVU hVV (variance_nonneg V μ) hC
  have hSq := Real.sq_sqrt (mul_nonneg (variance_nonneg U μ) (variance_nonneg V μ))
  have hNonneg := Real.sqrt_nonneg (variance U μ*variance V μ)
  have hBound : Real.sqrt (variance U μ*variance V μ) ≤ C := by nlinarith
  exact hCS.trans hBound

theorem variance_le_two_abs_covariance_add_six_window_bound
    {X U V : Ω → ℝ} {C : ℝ} (hX : MemLp X 2 μ) (hU : MemLp U 2 μ) (hV : MemLp V 2 μ)
    (hC : 0 ≤ C) (hVU : variance U μ ≤ C) (hVV : variance V μ ≤ C) :
    variance X μ ≤ 2*|covariance (X-U) (X+V) μ|+6*C := by
  have hExpand : covariance (X-U) (X+V) μ=
      variance X μ+covariance X V μ-covariance U X μ-covariance U V μ := by
    rw [covariance_sub_left hX hU (hX.add hV),covariance_add_right hX hX hV,
      covariance_add_right hU hX hV,covariance_self hX.aemeasurable]
    ring
  have hXV := abs_covariance_le_quarter_variance_add μ hX hV hC hVV
  have hUX : |covariance U X μ| ≤ variance X μ/4+C := by
    rw [covariance_comm]
    exact abs_covariance_le_quarter_variance_add μ hX hU hC hVU
  have hUV := abs_covariance_le_of_variances_le μ hU hV hC hVU hVV
  have hBase : variance X μ ≤ |covariance (X-U) (X+V) μ|+
      |covariance X V μ|+|covariance U X μ|+|covariance U V μ| := by
    linarith [le_abs_self (covariance (X-U) (X+V) μ),
      neg_abs_le (covariance X V μ),le_abs_self (covariance U X μ),le_abs_self (covariance U V μ)]
  linarith

theorem variance_middle_le_two_abs_covariance_add_six_window_bound
    {Nₛ Nₐ Nᵦ : Ω → ℝ} {C : ℝ}
    (hNs : MemLp Nₛ 2 μ) (hNa : MemLp Nₐ 2 μ) (hNb : MemLp Nᵦ 2 μ)
    (hC : 0 ≤ C) (hU : variance (Nₛ-Nₐ) μ ≤ C) (hV : variance (Nᵦ-Nₛ) μ ≤ C) :
    variance Nₛ μ ≤ 2*|covariance Nₐ Nᵦ μ|+6*C := by
  have h := variance_le_two_abs_covariance_add_six_window_bound μ hNs (hNs.sub hNa) (hNb.sub hNs) hC hU hV
  have hLeft : Nₛ-(Nₛ-Nₐ)=Nₐ := by funext ω;simp only [Pi.sub_apply];ring
  have hRight : Nₛ+(Nᵦ-Nₛ)=Nᵦ := by funext ω;simp only [Pi.sub_apply,Pi.add_apply];ring
  rwa [hLeft,hRight] at h
end General

/-- The precise finite spectral input needed for the variance-to-mean
bound of a measurable region. -/
theorem variance_dysonCountIn_le_mean_of_trace_square_nonneg {n : ℕ} {t : ℝ}
    (ht : 0 < t) (x : strictChamber n) {S : Set ℝ} (hS : MeasurableSet S)
    (hTrace : 0 ≤ ((dysonRegionCompression t x.val S)*(dysonRegionCompression t x.val S)).trace) :
    variance (fun y => (dysonCountIn S y:ℝ)) (dysonMotionMeasure t ⟨x.val,x.property.monotone⟩) ≤
      ∫ y,(dysonCountIn S y:ℝ) ∂dysonMotionMeasure t ⟨x.val,x.property.monotone⟩ := by
  rw [variance_dysonCountIn_deformed_trace ht x hS,integral_dysonCountIn_deformed_trace ht x hS]
  exact sub_le_self _ hTrace


theorem dysonCountIn_mono_set {ι : Type*} [Fintype ι] {S T : Set ℝ}
    (hST : S ⊆ T) (y : ι → ℝ) : dysonCountIn S y ≤ dysonCountIn T y := by
  classical
  unfold dysonCountIn
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : y i ∈ S
  · simp only [if_pos hi,if_pos (hST hi),le_refl]
  · simp only [if_neg hi]
    exact Nat.zero_le _

theorem real_gueCountAbove_sub_eq_window_count {ι : Type*} [Fintype ι]
    {b a : ℝ} (hba : b ≤ a) (y : ι → ℝ) :
    (gueCountAbove b y:ℝ)-(gueCountAbove a y:ℝ)=(dysonCountIn (Ioc b a) y:ℝ) := by
  have hDisj : Disjoint (Ioi a) (Ioc b a) := disjoint_left.mpr (fun _ hI hJ => hI.not_ge hJ.2)
  have hSet : Ioi a ∪ Ioc b a=Ioi b := by
    ext q
    constructor
    · intro h
      rcases h with h | h
      · exact hba.trans_lt h
      · exact h.1
    · intro h
      by_cases hqa : q ≤ a
      · exact Or.inr ⟨h,hqa⟩
      · exact Or.inl (lt_of_not_ge hqa)
  have hCount := dysonCountIn_union_of_disjoint hDisj y
  rw [hSet,dysonCountIn_Ioi,dysonCountIn_Ioi] at hCount
  have hReal := congrArg (fun k : ℕ => (k:ℝ)) hCount
  push_cast at hReal
  linarith

/-- Conditional only on the two explicitly displayed finite trace
inequalities for the adjacent windows. These are precisely the spectral
facts that yield each window's variance-to-mean estimate. -/
theorem variance_gueCountAbove_le_separated_covariance_and_window_mean
    {n : ℕ} {t : ℝ} (ht : 0 < t) (x : strictChamber n)
    {b s a : ℝ} (hbs : b ≤ s) (hsa : s ≤ a)
    (hUpperTrace : 0 ≤ ((dysonRegionCompression t x.val (Ioc s a))*
      (dysonRegionCompression t x.val (Ioc s a))).trace)
    (hLowerTrace : 0 ≤ ((dysonRegionCompression t x.val (Ioc b s))*
      (dysonRegionCompression t x.val (Ioc b s))).trace) :
    let μ := dysonMotionMeasure t ⟨x.val,x.property.monotone⟩
    variance (fun y => (gueCountAbove s y:ℝ)) μ ≤
      2*|covariance (fun y => (gueCountAbove a y:ℝ)) (fun y => (gueCountAbove b y:ℝ)) μ|+
      6*(∫ y,(dysonCountIn (Ioc b a) y:ℝ) ∂μ) := by
  intro μ
  haveI : IsProbabilityMeasure μ := dysonMotionMeasure_isProbability ht _
  let Ns (y : Fin n → ℝ) := (gueCountAbove s y:ℝ)
  let Na (y : Fin n → ℝ) := (gueCountAbove a y:ℝ)
  let Nb (y : Fin n → ℝ) := (gueCountAbove b y:ℝ)
  let U (y : Fin n → ℝ) := (dysonCountIn (Ioc s a) y:ℝ)
  let V (y : Fin n → ℝ) := (dysonCountIn (Ioc b s) y:ℝ)
  let M (y : Fin n → ℝ) := (dysonCountIn (Ioc b a) y:ℝ)
  have hNs : MemLp Ns 2 μ := by
    simpa only [Ns,dysonCountIn_Ioi] using memLp_real_dysonCountIn μ (measurableSet_Ioi (a := s))
  have hNa : MemLp Na 2 μ := by
    simpa only [Na,dysonCountIn_Ioi] using memLp_real_dysonCountIn μ (measurableSet_Ioi (a := a))
  have hNb : MemLp Nb 2 μ := by
    simpa only [Nb,dysonCountIn_Ioi] using memLp_real_dysonCountIn μ (measurableSet_Ioi (a := b))
  have hU : MemLp U 2 μ := memLp_real_dysonCountIn μ measurableSet_Ioc
  have hV : MemLp V 2 μ := memLp_real_dysonCountIn μ measurableSet_Ioc
  have hM : MemLp M 2 μ := memLp_real_dysonCountIn μ measurableSet_Ioc
  have hUM : ∀ y,U y ≤ M y := by
    intro y
    dsimp only [U,M]
    exact_mod_cast dysonCountIn_mono_set (show Ioc s a ⊆ Ioc b a from fun _ h => ⟨hbs.trans_lt h.1,h.2⟩) y
  have hVM : ∀ y,V y ≤ M y := by
    intro y
    dsimp only [V,M]
    exact_mod_cast dysonCountIn_mono_set (show Ioc b s ⊆ Ioc b a from fun _ h => ⟨h.1,h.2.trans hsa⟩) y
  have hUpper : variance U μ ≤ ∫ y,M y ∂μ :=
    (variance_dysonCountIn_le_mean_of_trace_square_nonneg ht x measurableSet_Ioc hUpperTrace).trans
      (integral_mono (hU.integrable (by norm_num)) (hM.integrable (by norm_num)) hUM)
  have hLower : variance V μ ≤ ∫ y,M y ∂μ :=
    (variance_dysonCountIn_le_mean_of_trace_square_nonneg ht x measurableSet_Ioc hLowerTrace).trans
      (integral_mono (hV.integrable (by norm_num)) (hM.integrable (by norm_num)) hVM)
  have hEqU : Ns-Na=U := funext (real_gueCountAbove_sub_eq_window_count hsa)
  have hEqV : Nb-Ns=V := funext (real_gueCountAbove_sub_eq_window_count hbs)
  have hC : 0 ≤ ∫ y,M y ∂μ := integral_nonneg (fun _ => Nat.cast_nonneg _)
  have h := variance_middle_le_two_abs_covariance_add_six_window_bound μ hNs hNa hNb hC
    (hEqU ▸ hUpper) (hEqV ▸ hLower)
  exact h

end
end AggarwalHuang

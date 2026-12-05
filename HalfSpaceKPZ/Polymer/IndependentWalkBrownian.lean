module

public import HalfSpaceKPZ.Polymer.ArrayCharacteristic
public import HalfSpaceKPZ.Probability.BrownianContinuous
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Brownian finite-dimensional limits for independent partial sums -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology InnerProductSpace

namespace HalfSpaceKPZ.Polymer

private theorem brownian_linear_combination {J : Type*} [Fintype J]
    (t : J → ℝ≥0) (c : J → ℝ) :
    ∃ σ : ℝ≥0, (σ : ℝ) = ∑ j, ∑ k, c j * c k * ((min (t j) (t k) : ℝ≥0) : ℝ) ∧
      HasLaw (fun p : C(ℝ≥0,ℝ) ↦ ∑ j, c j * p (t j)) (gaussianReal 0 σ) brownianPathLaw := by
  classical
  let S := Finset.univ.image t
  let E := S → ℝ
  let k (j : J) : S := ⟨t j,Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  let L : E →L[ℝ] ℝ := ∑ j, c j • ContinuousLinearMap.proj (k j)
  let f (p : C(ℝ≥0,ℝ)) := ∑ j, c j * p (t j)
  let X (j : J) (p : C(ℝ≥0,ℝ)) := c j * p (t j)
  have hb := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal
  have hgauss : HasGaussianLaw f brownianPathLaw := by
    have h := (hb.isGaussianProcess.hasGaussianLaw S).map L
    have he : (fun p : C(ℝ≥0,ℝ) ↦ L (fun j : S ↦ p j.val)) = f := by
      funext p
      simp [L,k,f,smul_eq_mul]
      exact Finset.sum_congr rfl (fun _ _ ↦ rfl)
    exact he ▸ h
  let V := variance f brownianPathLaw
  let σ : ℝ≥0 := ⟨V,variance_nonneg _ _⟩
  have hL j : MemLp (X j) 2 brownianPathLaw :=
    (hb.isGaussianProcess.hasGaussianLaw_eval (t j)).memLp_two.const_mul (c j)
  have hmean : (∫ p, f p ∂brownianPathLaw) = 0 := by
    unfold f
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul,hb.integral_eval,mul_zero,Finset.sum_const_zero]
    · exact fun j _ ↦ (hL j).integrable (by norm_num)
  have hcov : V = ∑ j, ∑ k, c j * c k * ((min (t j) (t k) : ℝ≥0) : ℝ) := by
    change variance (fun p ↦ ∑ j, X j p) brownianPathLaw = _
    rw [variance_fun_sum hL]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    unfold X
    simp only [covariance_const_mul_left, covariance_const_mul_right,hb.covariance_eval]
    ring
  exact ⟨σ,hcov,⟨hgauss.aemeasurable,by
    rw [hgauss.map_eq_gaussianReal,hmean]
    change gaussianReal 0 (Real.toNNReal V) = gaussianReal 0 σ
    rw [Real.toNNReal_of_nonneg (variance_nonneg _ _)]
    rfl⟩⟩

private theorem sum_range_proj_sq {J : Type*} [Fintype J] (m : J → ℕ) (c : J → ℝ) :
    (∑ i ∈ Finset.range (Finset.univ.sup m), (∑ j, if i < m j then c j else 0)^2) =
      ∑ j, ∑ k, c j * c k * (min (m j) (m k) : ℕ) := by
  classical
  have he (i : ℕ) : (∑ j, if i < m j then c j else 0)^2 =
      ∑ j, ∑ k, if i < min (m j) (m k) then c j*c k else 0 := by
    rw [pow_two,Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    by_cases hj : i < m j <;> by_cases hk : i < m k <;> simp [hj,hk,lt_min_iff]
  simp_rw [he,Finset.sum_comm (s := Finset.range (Finset.univ.sup m))]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_filter]
  have hfilter : (Finset.range (Finset.univ.sup m)).filter (fun i ↦ i < min (m j) (m k)) =
      Finset.range (min (m j) (m k)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,and_iff_right_iff_imp]
    exact fun hi ↦ hi.trans_le ((min_le_left _ _).trans (Finset.le_sup (Finset.mem_univ j)))
  rw [hfilter,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]

private theorem inner_toLp_real {J : Type*} [Fintype J] (f : J → ℝ) (c : PiLp 2 (fun _ : J ↦ ℝ)) :
    ⟪WithLp.toLp 2 f,c⟫_ℝ = ∑ j, c j * f j := by
  simp only [PiLp.inner_apply,Real.inner_apply,mul_comm]

/-- Independent standardized increments on a mesh give the same Brownian
finite-dimensional limits whenever the variance-scaled counts converge to
the specified coordinates. Repeated observation coordinates are allowed. -/
theorem tendstoInDistribution_independentWalk_brownian {J Ω : Type*} [Fintype J]
    [MeasurableSpace Ω] {μ : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (μ n)]
    (X : ℕ → ℕ → Ω → ℝ) (m : ℕ → J → ℕ) (a : ℕ → ℝ) (t : J → ℝ≥0)
    (hi : ∀ n, iIndepFun (X n) (μ n)) (hm : ∀ n i, Measurable (X n i))
    (h₄ : ∀ n i, Integrable (fun ω ↦ X n i ω ^4) (μ n))
    (hmean : ∀ n i, ∫ ω, X n i ω ∂(μ n) = 0)
    (hvar : ∀ n i, ∫ ω, X n i ω ^2 ∂(μ n) = 1)
    {M : ℝ} (hM : 0 ≤ M) (hM₄ : ∀ᶠ n in atTop, ∀ i, ∫ ω, X n i ω ^4 ∂(μ n) ≤ M)
    (ha : Tendsto a atTop (𝓝 0))
    (ht : ∀ j, Tendsto (fun n ↦ a n ^2 * (m n j : ℝ)) atTop (𝓝 (t j : ℝ))) :
    TendstoInDistribution (fun n ω ↦ WithLp.toLp 2 (fun j ↦ a n * ∑ i ∈ Finset.range (m n j), X n i ω))
      atTop (fun p : C(ℝ≥0,ℝ) ↦ WithLp.toLp 2 (fun j ↦ p (t j))) μ brownianPathLaw := by
  classical
  let G := PiLp 2 (fun _ : J ↦ ℝ)
  let Y (p : C(ℝ≥0,ℝ)) : G := WithLp.toLp 2 (fun j ↦ p (t j))
  let S n := Finset.range (Finset.univ.sup (m n))
  let K n i : G := WithLp.toLp 2 (fun j ↦ if i < m n j then a n else 0)
  have hprojK (n i : ℕ) (c : G) :
      ⟪K n i,c⟫_ℝ = a n * ∑ j, if i < m n j then c j else 0 := by
    change ⟪WithLp.toLp 2 (fun j ↦ if i < m n j then a n else 0),c⟫_ℝ =
      a n * ∑ j, if i < m n j then c j else 0
    rw [inner_toLp_real,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  have hprojY (p : C(ℝ≥0,ℝ)) (c : G) : ⟪Y p,c⟫_ℝ = ∑ j, c j * p (t j) :=
    inner_toLp_real _ c
  have hY : Measurable Y := (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp
    (Measurable.of_eval fun j ↦ ContinuousMap.measurable_eval (t j))
  choose σ hσ hG using (fun c : G ↦ brownian_linear_combination t (fun j ↦ c j))
  have hGauss (c : G) : HasLaw (fun p ↦ ⟪Y p,c⟫_ℝ) (gaussianReal 0 (σ c)) brownianPathLaw := by
    exact (hG c).congr (Eventually.of_forall fun p ↦ (hprojY p c).symm)
  have limCov (c : G) : Tendsto (fun n ↦ ∑ i ∈ S n, ⟪K n i,c⟫_ℝ^2) atTop (𝓝 (σ c : ℝ)) := by
    have he (n : ℕ) : (∑ i ∈ S n, ⟪K n i,c⟫_ℝ^2) =
        ∑ j, ∑ k, c j * c k * min (a n^2 * (m n j : ℝ)) (a n^2 * (m n k : ℝ)) := by
      change (∑ i ∈ Finset.range (Finset.univ.sup (m n)), _) = _
      simp_rw [hprojK, mul_pow,← Finset.mul_sum,sum_range_proj_sq]
      simp only [Finset.mul_sum,← mul_min_of_nonneg _ _ (sq_nonneg _),Nat.cast_min]
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [he,hσ]
    exact tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun k _ ↦
      ((ht j).min (ht k)).const_mul _
  have hrows (c : G) : ∃ (C : ℝ) (δ : ℕ → ℝ), Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (∀ i ∈ S n, |⟪K n i,c⟫_ℝ| ≤ δ n) ∧
        (∑ i ∈ S n, ⟪K n i,c⟫_ℝ^2) ≤ C ∧ ∀ i ∈ S n, ∫ ω, X n i ω ^4 ∂(μ n) ≤ M := by
    let δ (n : ℕ) := |a n| * ∑ j, |c j|
    have hδ : Tendsto δ atTop (𝓝 0) := by simpa only [abs_zero,zero_mul] using ha.abs.mul_const (∑ j, |c j|)
    refine ⟨(σ c : ℝ)+1,δ,hδ,?_⟩
    filter_upwards [hM₄,(limCov c).eventually_lt_const (by linarith : (σ c : ℝ) < (σ c : ℝ)+1)]
      with n hn hv
    refine ⟨?_,hv.le,fun i _ ↦ hn i⟩
    intro i _
    rw [hprojK,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum fun j _ ↦ by split_ifs <;> simp
  have h := tendstoInDistribution_weighted_indep_sum_gaussian_joint S X K hi
    (fun n i _ ↦ hm n i) (fun n i _ ↦ h₄ n i) (fun n i _ ↦ hmean n i) (fun n i _ ↦ hvar n i)
    hM hY σ hGauss limCov hrows
  refine h.congr (fun n ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  apply WithLp.ofLp_injective
  funext j
  change (∑ i ∈ S n, X n i ω • K n i) j = a n * ∑ i ∈ Finset.range (m n j), X n i ω
  have hEval : (∑ i ∈ S n, X n i ω • K n i) j =
      ∑ i ∈ S n, X n i ω * (if i < m n j then a n else 0) := by
    change (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : J ↦ ℝ) j) (∑ i ∈ S n, X n i ω • K n i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    rfl
  rw [hEval,Finset.mul_sum]
  have hsub : Finset.range (m n j) ⊆ S n := Finset.range_subset_range.mpr (Finset.le_sup (Finset.mem_univ j))
  rw [← Finset.sum_subset hsub (by
    intro i _ hi'
    simp [show ¬i < m n j from fun hlt ↦ hi' (Finset.mem_range.mpr hlt)])]
  exact Finset.sum_congr rfl fun i hi' ↦ by simp [Finset.mem_range.mp hi',mul_comm]

end HalfSpaceKPZ.Polymer

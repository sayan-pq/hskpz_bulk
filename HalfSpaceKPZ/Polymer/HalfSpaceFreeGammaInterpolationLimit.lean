module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaInterpolation
public import HalfSpaceKPZ.Polymer.IndependentWalkBrownian
public import HalfSpaceKPZ.Probability.Limits

/-! # Finite-dimensional convergence of polygonally interpolated walks -/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The generic independent-walk finite-dimensional Brownian limit is
preserved by polygonal interpolation. The mesh need only give asymptotic
unit variance after rescaling the standardized increments. -/
theorem tendstoInDistribution_polygonalFreeWalk_brownian {J Ω : Type*} [Fintype J]
    [MeasurableSpace Ω] {μ : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (μ n)]
    (X : ℕ → ℕ → Ω → ℝ) (a δ : ℕ → ℝ) (n : ℕ → ℕ) (t : J → ℝ≥0)
    (hδ : ∀ N, 0 < δ N) (ht : ∀ N j, (t j:ℝ) ≤ δ N*n N)
    (hi : ∀ N, iIndepFun (X N) (μ N)) (hm : ∀ N i, Measurable (X N i))
    (h₄ : ∀ N i, Integrable (fun ω => X N i ω^4) (μ N))
    (hmean : ∀ N i, ∫ ω, X N i ω ∂(μ N) = 0)
    (hvar : ∀ N i, ∫ ω, X N i ω^2 ∂(μ N) = 1)
    {M : ℝ} (hM : 0 ≤ M) (hM₄ : ∀ᶠ N in atTop, ∀ i, ∫ ω, X N i ω^4 ∂(μ N) ≤ M)
    (ha : Tendsto a atTop (𝓝 0))
    (hc : ∀ j, Tendsto (fun N => a N^2*(⌊(t j:ℝ)/δ N⌋₊:ℝ)) atTop (𝓝 (t j:ℝ))) :
    TendstoInDistribution (fun N ω => WithLp.toLp 2 (fun j =>
      polygonalFreeWalk (fun i v => a N*X N i v) (n N) (δ N) 0 ω (t j:ℝ)))
      atTop (fun p : C(ℝ≥0,ℝ) => WithLp.toLp 2 (fun j => p (t j))) μ brownianPathLaw := by
  let m (N : ℕ) (j : J) := ⌊(t j:ℝ)/δ N⌋₊
  let F (N : ℕ) (ω : Ω) := WithLp.toLp 2 (fun j => a N*∑ i ∈ range (m N j), X N i ω)
  let G (N : ℕ) (ω : Ω) := WithLp.toLp 2 (fun j =>
    polygonalFreeWalk (fun i v => a N*X N i v) (n N) (δ N) 0 ω (t j:ℝ))
  let c (N : ℕ) (j : J) := (t j:ℝ)/δ N-(m N j:ℝ)
  have hc₀ (N : ℕ) (j : J) : 0 ≤ c N j :=
    sub_nonneg.mpr (Nat.floor_le (div_nonneg (t j).property (hδ N).le))
  have hc₁ (N : ℕ) (j : J) : c N j ≤ 1 := by dsimp [c,m]; linarith [Nat.lt_floor_add_one ((t j:ℝ)/δ N)]
  have mF (N : ℕ) : Measurable (F N) := (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp
    (Measurable.of_eval fun j => (Finset.measurable_sum _ (fun i _ => hm N i)).const_mul _)
  have mG (N : ℕ) : Measurable (G N) := (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp
    (Measurable.of_eval fun j => (ContinuousMap.measurable_eval (t j:ℝ)).comp
      (measurable_polygonalFreeWalk _ (fun i => (hm N i).const_mul _) _ _ _))
  have h := tendstoInDistribution_independentWalk_brownian X m a t hi hm h₄ hmean hvar hM hM₄ ha hc
  apply tendstoInDistribution_of_coupled_dist (X := F) (Y := G) h mF mG
  intro ε hε
  let D (N : ℕ) (ω : Ω) := ∑ j : J, (c N j*a N*X N (m N j) ω)^2
  have hD (N : ℕ) (ω : Ω) : dist (F N ω) (G N ω)^2 = D N ω := by
    rw [dist_comm,dist_eq_norm,EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    change (polygonalFreeWalk (fun i v => a N*X N i v) (n N) (δ N) 0 ω (t j:ℝ)-
      a N*∑ i ∈ range (m N j), X N i ω)^2 = _
    have he := polygonalFreeWalk_apply_floor (fun i v => a N*X N i v) (n N) (hδ N) 0 ω
      (t j).property (ht N j)
    dsimp only at he
    refine (congrArg (fun x : ℝ => (x-a N*∑ i ∈ range (m N j), X N i ω)^2) he).trans ?_
    change (0+(∑ i ∈ range (m N j), a N*X N i ω)+c N j*(a N*X N (m N j) ω)-
      a N*∑ i ∈ range (m N j), X N i ω)^2 = _
    rw [← Finset.mul_sum]
    ring
  have hD₀ (N : ℕ) (ω : Ω) : 0 ≤ D N ω := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h₂I (N i : ℕ) : Integrable (fun ω => X N i ω^2) (μ N) := by
    apply ((integrable_const (1:ℝ)).add (h₄ N i)).mono'
      ((hm N i).pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun ω => by
      change ‖X N i ω^2‖ ≤ 1+X N i ω^4
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg ((X N i ω)^2-1)]
  have hDint (N : ℕ) : Integrable (D N) (μ N) := by
    unfold D
    apply integrable_finsetSum
    intro j _
    simp_rw [mul_pow]
    exact (h₂I N _).const_mul _
  have hDmean (N : ℕ) : (∫ ω, D N ω ∂μ N) ≤ (Fintype.card J:ℝ)*a N^2 := by
    unfold D
    rw [integral_finsetSum _ (fun j _ => ?_)]
    · simp_rw [mul_pow,integral_const_mul,hvar,mul_one]
      calc
        _ ≤ ∑ _ : J, a N^2 := Finset.sum_le_sum fun j _ =>
          mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hc₀ N j) (hc₁ N j))
        _ = _ := by simp [nsmul_eq_mul]
    · simp_rw [mul_pow]
      exact (h₂I N _).const_mul _
  have hBound (N : ℕ) : (μ N).real {ω | ε ≤ dist (F N ω) (G N ω)} ≤ (Fintype.card J:ℝ)*a N^2/ε^2 := by
    apply (le_div_iff₀ (by positivity)).2
    have hA : {ω | ε ≤ dist (F N ω) (G N ω)} ⊆ {ω | ε^2 ≤ D N ω} := by
      intro ω hω
      change ε^2 ≤ D N ω
      rw [← hD N ω]
      exact pow_le_pow_left₀ hε.le hω 2
    calc
      _ ≤ (μ N).real {ω | ε^2 ≤ D N ω}*ε^2 :=
        mul_le_mul_of_nonneg_right (measureReal_mono hA) (sq_nonneg _)
      _ = ε^2*(μ N).real {ω | ε^2 ≤ D N ω} := mul_comm _ _
      _ ≤ _ := (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall (hD₀ N))
        (hDint N) (ε^2)).trans (hDmean N)
  have hlim : Tendsto (fun N => (Fintype.card J:ℝ)*a N^2/ε^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div] using ((ha.pow 2).const_mul _).div_const _
  exact squeeze_zero (fun _ => ENNReal.toReal_nonneg) hBound hlim

end HalfSpaceKPZ.Polymer

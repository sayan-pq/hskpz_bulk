module

public import HalfSpaceKPZ.Probability.PoissonCenteredMoments

/-! # The microscopic error between word ramps and the bin-endpoint interpolation -/

noncomputable section
public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- A finite set of unit-time Poisson label counts stays below the
threshold with a fourth-moment union bound. Independence is unnecessary. -/
theorem measureReal_exists_poisson_one_count_ge {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : I → Ω → ℕ)
    (mX : ∀ i, Measurable (X i)) (hX : ∀ i, μ.map (X i)=poissonMeasure 1) {R : ℝ} (hR : 2≤R) :
    μ.real {ω | ∃ i, R ≤ (X i ω:ℝ)} ≤ 64*(Fintype.card I:ℝ)/R^4 := by
  let A (i : I) : Set Ω := {ω | R ≤ (X i ω:ℝ)}
  let G (i : I) (ω : Ω) := ((X i ω:ℝ)-1)^4
  have hAmount : 0<(R/2)^4 := pow_pos (by linarith only [hR]) _
  have hBound (i : I) : μ.real (A i)≤64/R^4 := by
    have hMap : Integrable (fun n : ℕ ↦ ((n:ℝ)-1)^4) (μ.map (X i)) := by
      rw [hX i]
      simpa only [NNReal.coe_one] using integrable_poisson_centered_pow_four 1
    have hMeas : Measurable (fun n : ℕ ↦ ((n:ℝ)-1)^4) := measurable_of_countable _
    have hI : Integrable (G i) μ := hMap.comp_measurable (mX i)
    have hV : (∫ ω, G i ω ∂μ) = 4 := by
      rw [← integral_map (mX i).aemeasurable hMeas.aestronglyMeasurable,hX i]
      have h := integral_poisson_centered_pow_four (1:ℝ≥0)
      norm_num at h
      exact h
    have hsub : A i ⊆ {ω | (R/2)^4≤G i ω} := by
      intro ω hω
      change R≤(X i ω:ℝ) at hω
      change (R/2)^4≤((X i ω:ℝ)-1)^4
      exact pow_le_pow_left₀ (by linarith only [hR] : 0≤R/2)
        (by linarith only [hR,hω] : R/2≤(X i ω:ℝ)-1) 4
    have hMark := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (ae_of_all _ fun ω ↦ by dsimp [G]; positivity) hI ((R/2)^4)
    rw [hV] at hMark
    have h := (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hAmount.le).trans hMark
    apply (le_div_iff₀ (pow_pos (by linarith only [hR]) _)).mpr
    calc
      μ.real (A i)*R^4 = 16*((R/2)^4*μ.real (A i)) := by ring
      _ ≤ 64 := by linarith only [h]
  have hA : {ω | ∃ i, R≤(X i ω:ℝ)} = ⋃ i, A i := by ext ω; simp [A]
  rw [hA]
  refine (measureReal_iUnion_fintype_le A).trans ?_
  exact (sum_le_sum fun i _ ↦ hBound i).trans_eq (by simp; ring)

/-- For a linear number of microscopic bins, the largest raw count,
scaled diffusively, converges to zero in probability. -/
theorem tendsto_measureReal_exists_poisson_one_count_ge_sqrt
    {Ω : ℕ → Type*} {I : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (I n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, I n → Ω n → ℕ) (mX : ∀ n i, Measurable (X n i))
    (hX : ∀ n i, (μ n).map (X n i)=poissonMeasure 1) {C ε : ℝ} (hε : 0<ε)
    (hCards : ∀ᶠ n in atTop, (Fintype.card (I n):ℝ)≤C*(n:ℝ)) :
    Tendsto (fun n ↦ (μ n).real {ω | ∃ i, ε*Real.sqrt (n:ℝ) ≤ (X n i ω:ℝ)}) atTop (𝓝 0) := by
  have hT : Tendsto (fun n : ℕ ↦ ε*Real.sqrt (n:ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hε
  have hBound : ∀ᶠ n in atTop,
      (μ n).real {ω | ∃ i, ε*Real.sqrt (n:ℝ) ≤ (X n i ω:ℝ)} ≤ (64*C/ε^4)/(n:ℝ) := by
    filter_upwards [hT.eventually_ge_atTop 2,hCards,eventually_gt_atTop (0:ℕ)] with n hn hcard hn₀
    refine (measureReal_exists_poisson_one_count_ge (μ n) (X n) (mX n) (hX n) hn).trans ?_
    rw [mul_pow,show Real.sqrt (n:ℝ)^4 = (n:ℝ)^2 by rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt (Nat.cast_nonneg _)]]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num)) (by positivity)).trans_eq ?_
    have h : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn₀.ne'
    field_simp [hε.ne',h]
  have hUpper : Tendsto (fun n : ℕ ↦ (64*C/ε^4)/(n:ℝ)) atTop (𝓝 0) := by
    let b := 64*C/ε^4
    have h : Tendsto (fun n : ℕ ↦ b*(n:ℝ)⁻¹) atTop (𝓝 (b*0)) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul b
    rw [mul_zero] at h
    change Tendsto (fun n : ℕ ↦ b/(n:ℝ)) atTop (𝓝 0)
    simpa only [div_eq_mul_inv] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    hUpper
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hBound

end HalfSpaceKPZ.Polymer

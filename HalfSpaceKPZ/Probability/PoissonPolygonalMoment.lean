module

public import HalfSpaceKPZ.Probability.PoissonCenteredMoments
public import HalfSpaceKPZ.Probability.LinearInterpolationMoments

/-! # Uniform eighth-moment increments of the polygonal Poisson drivers -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ

/-- The centered and diffusive Poisson driver at its integer grid index. -/
@[expose] def poissonCenteredGrid {Ω : Type*} (N : ℕ) (Z : ℕ → Ω → ℕ)
    (i : ℤ) (ω : Ω) : ℝ :=
  ((Z i.toNat ω:ℝ)-(i.toNat:ℝ))/√(N:ℝ)

/-- Linear interpolation at microscopic time spacing `1/N`. -/
@[expose] def poissonCenteredPolygonal {Ω : Type*} (N : ℕ) (Z : ℕ → Ω → ℕ)
    (t : ℝ) (ω : Ω) : ℝ :=
  linearInterpolate (fun i ↦ poissonCenteredGrid N Z i ω) ((N:ℝ)*t)

theorem continuous_poissonCenteredPolygonal {Ω : Type*} (N : ℕ) (Z : ℕ → Ω → ℕ) (ω : Ω) :
    Continuous (fun t ↦ poissonCenteredPolygonal N Z t ω) :=
  (continuous_linearInterpolate _).comp (continuous_const.mul continuous_id)

private theorem hasLpIncrement_eight_of_integral_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {U V : Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hm : AEStronglyMeasurable (fun ω ↦ U ω-V ω) μ)
    (hi : Integrable (fun ω ↦ (U ω-V ω)^8) μ)
    (hI : (∫ ω, (U ω-V ω)^8 ∂μ) ≤ B^8) :
    HasLpIncrement μ 8 U V B := by
  let _ : Fact (1 ≤ (8:ℝ≥0∞)) := ⟨by norm_num⟩
  let f (ω : Ω) := U ω-V ω
  have hPow : eLpNorm f 8 μ ^ (8:ℕ) = ENNReal.ofReal (∫ ω, f ω^8 ∂μ) := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := (8:ℝ≥0)) (by norm_num) hm
    change eLpNorm f 8 μ ^ (8:ℕ) = _
    have he : (fun ω ↦ ‖f ω‖ₑ ^ (8:ℕ)) = fun ω ↦ ENNReal.ofReal (f ω^8) := by
      funext ω
      rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),Real.norm_eq_abs]
      congr 1
      rw [show (8:ℕ) = 2*4 by decide,pow_mul,pow_mul,sq_abs]
    rw [show eLpNorm f 8 μ ^ (8:ℕ) = ∫⁻ ω, ‖f ω‖ₑ ^ (8:ℕ) ∂μ by
      simpa only [NNReal.coe_ofNat,ENNReal.coe_ofNat,ENNReal.rpow_ofNat] using h,he,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω ↦ by positivity)]
  have hLp : MemLp f 8 μ := by
    apply (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (8:ℝ≥0∞) ≠ 0)).mpr
    apply lt_top_iff_ne_top.mpr
    intro he
    rw [he,ENNReal.top_pow (by decide : (8:ℕ) ≠ 0)] at hPow
    exact ENNReal.ofReal_ne_top hPow.symm
  let F := hLp.toLp f
  refine ⟨F,hLp.coeFn_toLp,?_⟩
  have hFN : ‖F‖ = (eLpNorm f 8 μ).toReal := by
    rw [Lp.norm_def,eLpNorm_congr_ae hLp.coeFn_toLp]
  apply (pow_le_pow_iff_left₀ (norm_nonneg F) hB (by decide : (8:ℕ) ≠ 0)).mp
  rw [hFN,← ENNReal.toReal_pow,hPow,ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)]
  exact hI

/-- Every scaled grid increment has a uniform one-half Hölder bound in
the eighth moment. The rate on one microscopic bin is exactly one. -/
theorem hasLpIncrement_poissonCenteredGrid {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} (hN : 0 < N) (Z : ℕ → Ω → ℕ) (mZ : ∀ i, Measurable (Z i))
    (hMono : ∀ᵐ ω ∂μ, Monotone (fun i ↦ Z i ω))
    (hInc : ∀ i j : ℕ, i ≤ j →
      HasLaw (fun ω ↦ Z j ω-Z i ω) (poissonMeasure ((j-i:ℕ):ℝ≥0)) μ)
    {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    HasLpIncrement μ 8 (poissonCenteredGrid N Z i) (poissonCenteredGrid N Z j)
      (715*((N:ℝ)⁻¹*|(i:ℝ)-(j:ℝ)|)^(1/2:ℝ)) := by
  let _ : Fact (1 ≤ (8:ℝ≥0∞)) := ⟨by norm_num⟩
  wlog hij : j ≤ i generalizing i j
  · rw [abs_sub_comm]
    exact (this hj hi (le_of_not_ge hij)).symm
  let k := i.toNat-j.toNat
  let r : ℝ≥0 := (k:ℝ≥0)
  let B : ℝ := 715*((N:ℝ)⁻¹*(k:ℝ))^(1/2:ℝ)
  have hB : 0 ≤ B := by unfold B; positivity
  have hNat : j.toNat ≤ i.toNat := Int.toNat_le_toNat hij
  have hCast : |(i:ℝ)-(j:ℝ)| = (k:ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr hij)),Nat.cast_sub hNat]
    exact congrArg₂ (·-·)
      (by exact_mod_cast (Int.toNat_of_nonneg hi).symm)
      (by exact_mod_cast (Int.toNat_of_nonneg hj).symm)
  rw [hCast]
  apply hasLpIncrement_eight_of_integral_pow_le hB
  · have h (j : ℤ) : Measurable (poissonCenteredGrid N Z j) := by
      unfold poissonCenteredGrid
      exact ((((Measurable.of_discrete : Measurable ((↑) : ℕ → ℝ)).comp (mZ j.toNat)).sub_const _).div_const _)
    exact ((h i).sub (h j)).aestronglyMeasurable
  · let g (q : ℕ) := (((q:ℝ)-(r:ℝ))/√(N:ℝ))^8
    have hiG : Integrable g (poissonMeasure r) := by
      simpa only [g,div_eq_mul_inv,mul_pow,inv_pow] using
        (integrable_poisson_centered_pow_eight r).mul_const ((√(N:ℝ))^8)⁻¹
    refine ((hInc j.toNat i.toNat hNat).integrable_comp hiG).congr ?_
    filter_upwards [hMono] with ω hω
    have hz := hω hNat
    change g (Z i.toNat ω-Z j.toNat ω) =
      (poissonCenteredGrid N Z i ω-poissonCenteredGrid N Z j ω)^8
    unfold g poissonCenteredGrid
    rw [Nat.cast_sub hz]
    change (((Z i.toNat ω:ℝ)-(Z j.toNat ω:ℝ)-(k:ℝ))/√(N:ℝ))^8 = _
    rw [Nat.cast_sub hNat]
    ring
  · let g (q : ℕ) := (((q:ℝ)-(r:ℝ))/√(N:ℝ))^8
    have he : (fun ω ↦ (poissonCenteredGrid N Z i ω-poissonCenteredGrid N Z j ω)^8) =ᵐ[μ]
        (fun ω ↦ g (Z i.toNat ω-Z j.toNat ω)) := by
      filter_upwards [hMono] with ω hω
      unfold g poissonCenteredGrid
      rw [Nat.cast_sub (hω hNat)]
      change _ = (((Z i.toNat ω:ℝ)-(Z j.toNat ω:ℝ)-(k:ℝ))/√(N:ℝ))^8
      rw [Nat.cast_sub hNat]
      ring
    rw [integral_congr_ae he]
    change (∫ ω, (g ∘ (fun ω ↦ Z i.toNat ω-Z j.toNat ω)) ω ∂μ) ≤ B^8
    rw [(hInc j.toNat i.toNat hNat).integral_comp (Measurable.of_discrete : Measurable g).aestronglyMeasurable]
    unfold g
    simp_rw [div_pow]
    rw [integral_div,integral_poisson_centered_pow_eight]
    rw [show (8:ℕ) = 2*4 by decide,pow_mul,Real.sq_sqrt (Nat.cast_nonneg N)]
    change ((k:ℝ)+119*(k:ℝ)^2+490*(k:ℝ)^3+105*(k:ℝ)^4)/(N:ℝ)^4 ≤ B^8
    have hk (n : ℕ) (hn : n ≤ 4) (hn₀ : 0 < n) : (k:ℝ)^n ≤ (k:ℝ)^4 := by
      by_cases hk₀ : k = 0
      · simp [hk₀,zero_pow hn₀.ne']
      · exact pow_le_pow_right₀ (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk₀)) hn
    have hK : (k:ℝ)+119*(k:ℝ)^2+490*(k:ℝ)^3+105*(k:ℝ)^4 ≤ 715*(k:ℝ)^4 := by
      linarith [hk 1 (by decide) (by decide),hk 2 (by decide) (by decide),hk 3 (by decide) (by decide)]
    refine (div_le_div_of_nonneg_right hK (by positivity)).trans ?_
    have hP : (((N:ℝ)⁻¹*(k:ℝ))^(1/2:ℝ))^8 = ((N:ℝ)⁻¹*(k:ℝ))^4 := by
      rw [← Real.rpow_mul_natCast (by positivity),show (1/2:ℝ)*(8:ℕ) = (4:ℕ) by norm_num,Real.rpow_natCast]
    unfold B
    rw [mul_pow,hP,mul_pow,inv_pow,div_eq_inv_mul]
    have hQ := mul_le_mul_of_nonneg_right (show (715:ℝ) ≤ 715^8 by norm_num)
      (show 0 ≤ ((N:ℝ)^4)⁻¹*(k:ℝ)^4 by positivity)
    convert hQ using 1
    ring

/-- The continuous polygonal process inherits the eighth-moment
one-half Hölder bound at arbitrary nonnegative physical times. -/
theorem hasLpIncrement_poissonCenteredPolygonal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} (hN : 0 < N) (Z : ℕ → Ω → ℕ) (mZ : ∀ i, Measurable (Z i))
    (hMono : ∀ᵐ ω ∂μ, Monotone (fun i ↦ Z i ω))
    (hInc : ∀ i j : ℕ, i ≤ j →
      HasLaw (fun ω ↦ Z j ω-Z i ω) (poissonMeasure ((j-i:ℕ):ℝ≥0)) μ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    HasLpIncrement μ 8 (poissonCenteredPolygonal N Z s) (poissonCenteredPolygonal N Z t)
      (2145*|s-t|^(1/2:ℝ)) := by
  let _ : Fact (1 ≤ (8:ℝ≥0∞)) := ⟨by norm_num⟩
  wlog hst : t ≤ s generalizing s t
  · rw [abs_sub_comm]
    exact (this ht hs (le_of_not_ge hst)).symm
  let u := (N:ℝ)*t
  let v := (N:ℝ)*s
  have huv : u ≤ v := mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg _)
  have h₀ : 0 ≤ ⌊u⌋ := Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) ht)
  have hP := hasLpIncrement_linearInterpolate (poissonCenteredGrid N Z)
    (B := 715) (θ := 1/2) (h := (N:ℝ)⁻¹)
    (by norm_num) (by norm_num) (by norm_num) (by positivity) huv
    (fun i j hi _ hj _ ↦ hasLpIncrement_poissonCenteredGrid hN Z mZ hMono hInc (h₀.trans hi) (h₀.trans hj))
  have hDiff : (N:ℝ)⁻¹*(v-u) = s-t := by
    unfold v u
    rw [← mul_sub,← mul_assoc,inv_mul_cancel₀ (Nat.cast_pos.mpr hN).ne',one_mul]
  rw [hDiff] at hP
  rw [abs_of_nonneg (sub_nonneg.mpr hst)]
  norm_num only [Nat.reduceMul] at hP
  exact hP

/-- Moment form of the uniform polygonal bound for the compact path law. -/
theorem moment_poissonCenteredPolygonal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} (hN : 0 < N) (Z : ℕ → Ω → ℕ) (mZ : ∀ i, Measurable (Z i))
    (hMono : ∀ᵐ ω ∂μ, Monotone (fun i ↦ Z i ω))
    (hInc : ∀ i j : ℕ, i ≤ j →
      HasLaw (fun ω ↦ Z j ω-Z i ω) (poissonMeasure ((j-i:ℕ):ℝ≥0)) μ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    let F (ω : Ω) := (poissonCenteredPolygonal N Z s ω-poissonCenteredPolygonal N Z t ω)^8
    Integrable F μ ∧ (∫ ω, F ω ∂μ) ≤ (2145:ℝ)^8*dist s t^4 := by
  intro H
  let _ : Fact (1 ≤ (8:ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨F,hF,hB⟩ := hasLpIncrement_poissonCenteredPolygonal hN Z mZ hMono hInc hs ht
  have hMem : MemLp F ((8:ℕ):ℝ≥0∞) μ := by simpa only [Nat.cast_ofNat] using Lp.memLp F
  have hI := hMem.integrable_norm_pow (by decide : (8:ℕ) ≠ 0)
  have he : (fun ω ↦ ‖F ω‖^8) =ᵐ[μ] H := by
    filter_upwards [hF] with ω hω
    rw [Real.norm_eq_abs,hω,show (8:ℕ)=2*4 by decide,pow_mul,sq_abs,← pow_mul]
  refine ⟨hI.congr he,?_⟩
  have hL : eLpNorm F 8 μ ^ (8:ℕ) = ∫⁻ ω, ‖F ω‖ₑ ^ (8:ℕ) ∂μ := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := (8:ℝ≥0)) (by norm_num)
      (Lp.aestronglyMeasurable F)
    simpa only [NNReal.coe_ofNat,ENNReal.coe_ofNat,ENNReal.rpow_ofNat] using h
  have hMom : (∫ ω, ‖F ω‖^8 ∂μ) = ‖F‖^8 := by
    rw [Lp.norm_def,← ENNReal.toReal_pow,hL]
    have hE (ω : Ω) : ‖F ω‖ₑ ^ (8:ℕ) = ENNReal.ofReal (‖F ω‖^8) := by
      rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
    simp_rw [hE]
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ by positivity),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)]
  rw [← integral_congr_ae he,hMom]
  refine (pow_le_pow_left₀ (norm_nonneg F) hB _).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast (abs_nonneg _),
    show (1/2:ℝ)*(8:ℕ) = (4:ℕ) by norm_num,Real.rpow_natCast,Real.dist_eq]

end HalfSpaceKPZ

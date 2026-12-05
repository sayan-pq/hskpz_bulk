module

public import HalfSpaceKPZ.Polymer.OConnellYorBadTimeProducts
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Small integrated mass of forbidden time sets in higher overlap moments -/

noncomputable section

public section

open Filter MeasureTheory Set

namespace HalfSpaceKPZ.Polymer

private theorem exceptional_one_le_truncation (n : ℕ) {X Y A : ℝ}
    (hX : 0 ≤ X) (hY₀ : 0 ≤ Y) (hYX : Y ≤ X) (hA : 0 < A) :
    Y*X^(n+1) ≤ A^(n+1)*Y+X^(n+3)/A := by
  by_cases h : X ≤ A
  · calc
      _ ≤ A^(n+1)*Y := by rw [mul_comm Y]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hX h _) hY₀
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · calc
      _ ≤ X^(n+2) := by
        rw [show X^(n+2) = X*X^(n+1) from pow_succ' X (n+1)]
        exact mul_le_mul_of_nonneg_right hYX (pow_nonneg hX _)
      _ ≤ X^(n+3)/A := by
        apply (le_div_iff₀ hA).mpr
        rw [show X^(n+3) = X^(n+2)*X from pow_succ X (n+2)]
        exact mul_le_mul_of_nonneg_left (not_le.mp h).le (pow_nonneg hX _)
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

private theorem exceptional_two_le_truncation (n : ℕ) {X Z A : ℝ}
    (hX : 0 ≤ X) (hZ₀ : 0 ≤ Z) (hZX : Z ≤ X^2) (hA : 0 < A) :
    Z*X^n ≤ A^n*Z+X^(n+3)/A := by
  by_cases h : X ≤ A
  · calc
      _ ≤ A^n*Z := by rw [mul_comm Z]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hX h _) hZ₀
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · calc
      _ ≤ X^(n+2) := by
        rw [show X^(n+2) = X^2*X^n by rw [pow_add,mul_comm]]
        exact mul_le_mul_of_nonneg_right hZX (pow_nonneg hX _)
      _ ≤ X^(n+3)/A := by
        apply (le_div_iff₀ hA).mpr
        rw [show X^(n+3) = X^(n+2)*X from pow_succ X (n+2)]
        exact mul_le_mul_of_nonneg_left (not_le.mp h).le (pow_nonneg hX _)
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- Integrated truncation of higher ordered overlap moments. `X` is the
whole time mass, `Y` and `Z` the one- and two-coordinate exceptional masses,
and `F` any restriction of the higher product moment to forbidden tuples. -/
theorem integral_oyBadTimeReduction_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (n : ℕ) {X Y Z F : Ω → ℝ}
    (hF : Integrable F μ) (hY : Integrable Y μ) (hZ : Integrable Z μ)
    (hM : Integrable (fun ω ↦ X ω^(n+3)) μ)
    (hPoint : ∀ᵐ ω ∂μ, 0 ≤ X ω ∧ 0 ≤ Y ω ∧ Y ω ≤ X ω ∧ 0 ≤ Z ω ∧ Z ω ≤ X ω^2 ∧
      F ω ≤ (n+2:ℝ)*(Y ω*X ω^(n+1))+(n+2:ℝ)^2*(Z ω*X ω^n))
    {A : ℝ} (hA : 0 < A) :
    (∫ ω, F ω ∂μ) ≤
      (n+2:ℝ)*A^(n+1)*(∫ ω,Y ω ∂μ)+(n+2:ℝ)^2*A^n*(∫ ω,Z ω ∂μ)+
      ((n+2:ℝ)+(n+2:ℝ)^2)*(∫ ω,X ω^(n+3) ∂μ)/A := by
  let K : ℝ := (n+2:ℝ)
  have hK : 0 < K := by unfold K; positivity
  let G (ω : Ω) := K*A^(n+1)*Y ω+K^2*A^n*Z ω+(K+K^2)/A*X ω^(n+3)
  have hG : Integrable G μ :=
    ((hY.const_mul _).add (hZ.const_mul _)).add (hM.const_mul _)
  calc
    _ ≤ ∫ ω, G ω ∂μ := by
      apply integral_mono_ae hF hG
      filter_upwards [hPoint] with ω ⟨hX,hY₀,hYX,hZ₀,hZX,h⟩
      have h₁ := exceptional_one_le_truncation n hX hY₀ hYX hA
      have h₂ := exceptional_two_le_truncation n hX hZ₀ hZX hA
      refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left h₁ hK.le)
        (mul_le_mul_of_nonneg_left h₂ (sq_nonneg K))).trans (le_of_eq ?_))
      dsimp only [G]
      ring
    _ = _ := by
      have hY' := hY.const_mul (K*A^(n+1))
      have hZ' := hZ.const_mul (K^2*A^n)
      have hM' := hM.const_mul ((K+K^2)/A)
      have hYZ := integral_add hY' hZ'
      have hYZM := integral_add (hY'.add hZ') hM'
      simp only [Pi.add_apply] at hYZ hYZM
      rw [show (∫ ω,G ω ∂μ) = _ from hYZM,hYZ]
      simp only [integral_const_mul]
      unfold K
      ring

/-- Uniform smallness of a higher forbidden-time moment follows from a
bounded higher whole-overlap moment and small one- and two-coordinate moments. -/
theorem exists_oyBadTimeMoment_threshold (n : ℕ) {M ε : ℝ} (hM₀ : 0 ≤ M) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {X Y Z F : Ω → ℝ},
      Integrable F μ → Integrable Y μ → Integrable Z μ → Integrable (fun ω ↦ X ω^(n+3)) μ →
      (∀ᵐ ω ∂μ, 0 ≤ X ω ∧ 0 ≤ Y ω ∧ Y ω ≤ X ω ∧ 0 ≤ Z ω ∧ Z ω ≤ X ω^2 ∧
        F ω ≤ (n+2:ℝ)*(Y ω*X ω^(n+1))+(n+2:ℝ)^2*(Z ω*X ω^n)) →
      (∫ ω,X ω^(n+3) ∂μ) ≤ M → (∫ ω,Y ω ∂μ) ≤ η → (∫ ω,Z ω ∂μ) ≤ η →
      (∫ ω,F ω ∂μ) < ε := by
  let K : ℝ := (n+2:ℝ)
  let A := 1+4*(K+K^2)*M/ε
  have hK : 0 < K := by unfold K; positivity
  have hA : 0 < A := by unfold A; positivity
  let D := K*A^(n+1)+K^2*A^n
  have hD : 0 < D := by unfold D; positivity
  refine ⟨ε/(4*D),by positivity,?_⟩
  intro Ω _ μ X Y Z F hF hY hZ hX hPoint hInt hIntY hIntZ
  have hTail : (K+K^2)*M/A < ε/2 := by
    apply (div_lt_iff₀ hA).mpr
    have hEq : ε/2*A = ε/2+2*(K+K^2)*M := by unfold A; field_simp [hε.ne']; ring
    rw [hEq]
    have hNonneg : 0 ≤ (K+K^2)*M := by positivity
    linarith
  calc
    _ ≤ K*A^(n+1)*(ε/(4*D))+K^2*A^n*(ε/(4*D))+(K+K^2)*M/A := by
      refine (integral_oyBadTimeReduction_le μ n hF hY hZ hX hPoint hA).trans ?_
      gcongr
    _ = ε/4+(K+K^2)*M/A := by
      rw [← add_mul,← show D = K*A^(n+1)+K^2*A^n from rfl]
      field_simp [hD.ne']
    _ < ε := by linarith

/-- A uniform exponential overlap moment bounds every higher whole-overlap
moment appearing in the truncation criterion. -/
theorem integral_oyOverlap_pow_le_factorial_exp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d : ℕ) {X : Ω → ℝ} (hX : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (hXm : AEStronglyMeasurable X μ) (hExp : Integrable (fun ω ↦ Real.exp (X ω)) μ) :
    Integrable (fun ω ↦ X ω^d) μ ∧
      (∫ ω,X ω^d ∂μ) ≤ (d.factorial:ℝ)*(∫ ω, Real.exp (X ω) ∂μ) := by
  have hBound : ∀ᵐ ω ∂μ, X ω^d ≤ (d.factorial:ℝ)*Real.exp (X ω) := by
    filter_upwards [hX] with ω hω
    simpa only [mul_comm] using (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos d))).mp
      (Real.pow_div_factorial_le_exp (X ω) hω d)
  have hDom : Integrable (fun ω ↦ (d.factorial:ℝ)*Real.exp (X ω)) μ := hExp.const_mul _
  have hInt : Integrable (fun ω ↦ X ω^d) μ := by
    apply hDom.mono' ((continuous_id.pow d).comp_aestronglyMeasurable hXm)
    filter_upwards [hBound,hX] with ω hBound hω
    change ‖X ω^d‖ ≤ _
    simpa only [Real.norm_of_nonneg (pow_nonneg hω _)] using hBound
  refine ⟨hInt,?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hInt hDom hBound

end HalfSpaceKPZ.Polymer

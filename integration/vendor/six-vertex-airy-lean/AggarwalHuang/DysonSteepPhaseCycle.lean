import AggarwalHuang.FourPolePairDomination
import AggarwalHuang.DysonMixedSteepPolePairContinuity
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Genuine four-branch steep-phase cycles

The two descending and two ascending phases cancel their critical
values exactly. Four weighted inverse-gradient pole-pair L¹ estimates
then imply integrability of the actual four-pole cycle.
-/
namespace AggarwalHuang
open Set Complex MeasureTheory
noncomputable section

theorem measurable_positiveComplexCurveExtension (W : C(Ioi (0:ℝ),ℂ)) (s : ℂ) :
    Measurable (positiveCurveExtension W s) := by
  have h := (continuousOn_positiveCurveExtension_Ioi W s).measurable_piecewise
    (continuousOn_const (c := s)) measurableSet_Ioi
  convert h using 1
  funext q
  by_cases hq : 0 < q <;> simp [Set.piecewise,positiveCurveExtension,hq]

theorem measurable_finiteDysonPhase {n : ℕ} (x : Fin n → ℝ) (t E : ℝ) :
    Measurable (finiteDysonPhase t E x) := by
  unfold finiteDysonPhase
  fun_prop

/-- The signed product of the four true inverse-gradient velocities:
minus for each descent branch and plus for each ascent branch. -/
def dysonSteepPhaseCycleGradientFactor {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ)
    (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  (-(deriv (finiteDysonPhase t a x) (positiveCurveExtension W₁ sₐ p.1.1))⁻¹)*
  (-(deriv (finiteDysonPhase t b x) (positiveCurveExtension W₂ sᵦ p.2.1))⁻¹)*
  ((deriv (finiteDysonPhase t b x) (positiveCurveExtension Z₁ sᵦ p.1.2))⁻¹)*
  ((deriv (finiteDysonPhase t a x) (positiveCurveExtension Z₂ sₐ p.2.2))⁻¹)

/-- Interleaved coordinates are `((q₁,r₁),(q₂,r₂))`. -/
def dysonSteepPhaseCycle {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ)
    (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  dysonSteepPhaseCycleGradientFactor x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ p *
    Complex.exp (finiteDysonPhase t a x (positiveCurveExtension W₁ sₐ p.1.1)+
      finiteDysonPhase t b x (positiveCurveExtension W₂ sᵦ p.2.1)-
      finiteDysonPhase t b x (positiveCurveExtension Z₁ sᵦ p.1.2)-
      finiteDysonPhase t a x (positiveCurveExtension Z₂ sₐ p.2.2)) /
    ((positiveCurveExtension W₁ sₐ p.1.1-positiveCurveExtension Z₁ sᵦ p.1.2)*
      (positiveCurveExtension W₁ sₐ p.1.1-positiveCurveExtension Z₂ sₐ p.2.2)*
      (positiveCurveExtension W₂ sᵦ p.2.1-positiveCurveExtension Z₁ sᵦ p.1.2)*
      (positiveCurveExtension W₂ sᵦ p.2.1-positiveCurveExtension Z₂ sₐ p.2.2))

/-- The weighted pair kernel is exactly the existing genuine
mixed-observation inverse-gradient kernel. -/
def dysonSteepPhaseWeightedPair {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (sW sZ : ℂ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-p.1-p.2)*dysonMixedSteepPolePairKernel x t a b W Z sW sZ p

theorem dysonSteepPhaseWeightedPair_nonneg {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (sW sZ : ℂ) (p : ℝ × ℝ) :
    0 ≤ dysonSteepPhaseWeightedPair x t a b W Z sW sZ p := by
  unfold dysonSteepPhaseWeightedPair dysonMixedSteepPolePairKernel
  positivity

theorem norm_dysonSteepPhaseCycleGradientFactor {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    ‖dysonSteepPhaseCycleGradientFactor x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ p‖ =
      (‖deriv (finiteDysonPhase t a x) (positiveCurveExtension W₁ sₐ p.1.1)‖*
        ‖deriv (finiteDysonPhase t b x) (positiveCurveExtension W₂ sᵦ p.2.1)‖*
        ‖deriv (finiteDysonPhase t b x) (positiveCurveExtension Z₁ sᵦ p.1.2)‖*
        ‖deriv (finiteDysonPhase t a x) (positiveCurveExtension Z₂ sₐ p.2.2)‖)⁻¹ := by
  simp only [dysonSteepPhaseCycleGradientFactor,norm_mul,norm_neg,norm_inv,mul_inv_rev]
  ring

theorem measurable_dysonSteepPhaseCycle {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ) :
    Measurable (dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ) := by
  have hW₁ := measurable_positiveComplexCurveExtension W₁ sₐ
  have hW₂ := measurable_positiveComplexCurveExtension W₂ sᵦ
  have hZ₁ := measurable_positiveComplexCurveExtension Z₁ sᵦ
  have hZ₂ := measurable_positiveComplexCurveExtension Z₂ sₐ
  have hDa := measurable_deriv (finiteDysonPhase t a x)
  have hDb := measurable_deriv (finiteDysonPhase t b x)
  have hFa := measurable_finiteDysonPhase x t a
  have hFb := measurable_finiteDysonPhase x t b
  unfold dysonSteepPhaseCycle dysonSteepPhaseCycleGradientFactor
  fun_prop

/-- No pole hypothesis is required for the algebraic domination: at a
zero pole Lean's totalized quotient is zero, while the pairings are
nonnegative. Genuine contour applications separately establish separation. -/
theorem norm_fourPole_cycle_le_pairings_total
    (a₁ a₂ b₁ b₂ w₁ w₂ z₁ z₂ : ℂ) :
    ‖a₁*a₂*b₁*b₂/((w₁-z₁)*(w₁-z₂)*(w₂-z₁)*(w₂-z₂))‖ ≤
      (fourPolePairKernel a₁ b₁ w₁ z₁*fourPolePairKernel a₂ b₂ w₂ z₂+
        fourPolePairKernel a₁ b₂ w₁ z₂*fourPolePairKernel a₂ b₁ w₂ z₁)/2 := by
  by_cases h₁₁ : w₁=z₁
  · simp only [h₁₁,sub_self,zero_mul,div_zero,norm_zero]
    unfold fourPolePairKernel
    positivity
  by_cases h₁₂ : w₁=z₂
  · simp only [h₁₂,sub_self,zero_mul,mul_zero,div_zero,norm_zero]
    unfold fourPolePairKernel
    positivity
  by_cases h₂₁ : w₂=z₁
  · simp only [h₂₁,sub_self,zero_mul,mul_zero,div_zero,norm_zero]
    unfold fourPolePairKernel
    positivity
  by_cases h₂₂ : w₂=z₂
  · simp only [h₂₂,sub_self,mul_zero,div_zero,norm_zero]
    unfold fourPolePairKernel
    positivity
  exact norm_fourPole_cycle_le_pairings a₁ a₂ b₁ b₂ w₁ w₂ z₁ z₂ h₁₁ h₁₂ h₂₁ h₂₂

section ExactPhases
variable {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
  (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ)
  (hW₁ : ∀ q, finiteDysonPhase t a x (W₁ q)=finiteDysonPhase t a x sₐ-(q.val:ℂ))
  (hW₂ : ∀ q, finiteDysonPhase t b x (W₂ q)=finiteDysonPhase t b x sᵦ-(q.val:ℂ))
  (hZ₁ : ∀ r, finiteDysonPhase t b x (Z₁ r)=finiteDysonPhase t b x sᵦ+(r.val:ℂ))
  (hZ₂ : ∀ r, finiteDysonPhase t a x (Z₂ r)=finiteDysonPhase t a x sₐ+(r.val:ℂ))

include hW₁ hW₂ hZ₁ hZ₂

theorem dysonSteepPhaseCycle_exponential_eq {p : (ℝ × ℝ) × (ℝ × ℝ)}
    (hp : p ∈ (Ioi (0:ℝ) ×ˢ Ioi 0) ×ˢ (Ioi 0 ×ˢ Ioi 0)) :
    Complex.exp (finiteDysonPhase t a x (positiveCurveExtension W₁ sₐ p.1.1)+
      finiteDysonPhase t b x (positiveCurveExtension W₂ sᵦ p.2.1)-
      finiteDysonPhase t b x (positiveCurveExtension Z₁ sᵦ p.1.2)-
      finiteDysonPhase t a x (positiveCurveExtension Z₂ sₐ p.2.2)) =
      (Real.exp (-p.1.1-p.1.2-p.2.1-p.2.2):ℂ) := by
  rw [positiveCurveExtension_of_pos W₁ sₐ hp.1.1,
    positiveCurveExtension_of_pos W₂ sᵦ hp.2.1,
    positiveCurveExtension_of_pos Z₁ sᵦ hp.1.2,
    positiveCurveExtension_of_pos Z₂ sₐ hp.2.2,hW₁,hW₂,hZ₁,hZ₂]
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 800000 in
theorem norm_dysonSteepPhaseCycle_le_pairings {p : (ℝ × ℝ) × (ℝ × ℝ)}
    (hp : p ∈ (Ioi (0:ℝ) ×ˢ Ioi 0) ×ˢ (Ioi 0 ×ˢ Ioi 0)) :
    ‖dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ p‖ ≤
      (dysonSteepPhaseWeightedPair x t a b W₁ Z₁ sₐ sᵦ p.1*
        dysonSteepPhaseWeightedPair x t b a W₂ Z₂ sᵦ sₐ p.2+
        dysonSteepPhaseWeightedPair x t a a W₁ Z₂ sₐ sₐ (p.1.1,p.2.2)*
        dysonSteepPhaseWeightedPair x t b b W₂ Z₁ sᵦ sᵦ (p.2.1,p.1.2))/2 := by
  let w₁ := positiveCurveExtension W₁ sₐ p.1.1
  let w₂ := positiveCurveExtension W₂ sᵦ p.2.1
  let z₁ := positiveCurveExtension Z₁ sᵦ p.1.2
  let z₂ := positiveCurveExtension Z₂ sₐ p.2.2
  let a₁ := -(deriv (finiteDysonPhase t a x) w₁)⁻¹
  let a₂ := -(deriv (finiteDysonPhase t b x) w₂)⁻¹
  let b₁ := (deriv (finiteDysonPhase t b x) z₁)⁻¹
  let b₂ := (deriv (finiteDysonPhase t a x) z₂)⁻¹
  let e := Real.exp (-p.1.1-p.1.2-p.2.1-p.2.2)
  have hRaw := norm_fourPole_cycle_le_pairings_total a₁ a₂ b₁ b₂ w₁ w₂ z₁ z₂
  have hNorm : ‖dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ p‖ =
      e*‖a₁*a₂*b₁*b₂/((w₁-z₁)*(w₁-z₂)*(w₂-z₁)*(w₂-z₂))‖ := by
    unfold dysonSteepPhaseCycle
    rw [dysonSteepPhaseCycle_exponential_eq x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ hW₁ hW₂ hZ₁ hZ₂ hp]
    simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
    dsimp only [e,a₁,a₂,b₁,b₂,w₁,w₂,z₁,z₂,dysonSteepPhaseCycleGradientFactor]
    simp only [norm_mul]
    ring
  have he : 0 ≤ e := Real.exp_nonneg _
  rw [hNorm]
  refine (mul_le_mul_of_nonneg_left hRaw he).trans_eq ?_
  have hE₁ : Real.exp (-p.1.1-p.1.2)*Real.exp (-p.2.1-p.2.2)=e := by
    rw [←Real.exp_add]
    change Real.exp _ = Real.exp (-p.1.1-p.1.2-p.2.1-p.2.2)
    congr 1
    ring
  have hE₂ : Real.exp (-p.1.1-p.2.2)*Real.exp (-p.2.1-p.1.2)=e := by
    rw [←Real.exp_add]
    change Real.exp _ = Real.exp (-p.1.1-p.1.2-p.2.1-p.2.2)
    congr 1
    ring
  have hIdentity (A B C D : ℝ) :
      e*((A*B+C*D)/2) =
        ((Real.exp (-p.1.1-p.1.2)*A)*(Real.exp (-p.2.1-p.2.2)*B)+
          (Real.exp (-p.1.1-p.2.2)*C)*(Real.exp (-p.2.1-p.1.2)*D))/2 := by
    calc
      _ = (e*A*B+e*C*D)/2 := by ring
      _ = ((Real.exp (-p.1.1-p.1.2)*Real.exp (-p.2.1-p.2.2))*A*B+
        (Real.exp (-p.1.1-p.2.2)*Real.exp (-p.2.1-p.1.2))*C*D)/2 := by rw [hE₁,hE₂]
      _ = _ := by ring
  simpa only [dysonSteepPhaseWeightedPair,dysonMixedSteepPolePairKernel,
    fourPolePairKernel,a₁,a₂,b₁,b₂,w₁,w₂,z₁,z₂,norm_neg] using
      hIdentity (fourPolePairKernel a₁ b₁ w₁ z₁) (fourPolePairKernel a₂ b₂ w₂ z₂)
        (fourPolePairKernel a₁ b₂ w₁ z₂) (fourPolePairKernel a₂ b₁ w₂ z₁)

/-- Four genuine pairwise L¹ estimates give the complete actual cycle
L¹ estimate, with the precise arithmetic mean of paired integrals. -/
theorem integrable_and_integral_norm_dysonSteepPhaseCycle_le_pair_integrals
    {ε : ℝ} (hε : 0 < ε)
    (h₁₁ : Integrable (dysonSteepPhaseWeightedPair x t a b W₁ Z₁ sₐ sᵦ)
      (((volume : Measure ℝ).restrict (Ioi ε)).prod ((volume : Measure ℝ).restrict (Ioi ε))))
    (h₂₂ : Integrable (dysonSteepPhaseWeightedPair x t b a W₂ Z₂ sᵦ sₐ)
      (((volume : Measure ℝ).restrict (Ioi ε)).prod ((volume : Measure ℝ).restrict (Ioi ε))))
    (h₁₂ : Integrable (dysonSteepPhaseWeightedPair x t a a W₁ Z₂ sₐ sₐ)
      (((volume : Measure ℝ).restrict (Ioi ε)).prod ((volume : Measure ℝ).restrict (Ioi ε))))
    (h₂₁ : Integrable (dysonSteepPhaseWeightedPair x t b b W₂ Z₁ sᵦ sᵦ)
      (((volume : Measure ℝ).restrict (Ioi ε)).prod ((volume : Measure ℝ).restrict (Ioi ε)))) :
    let μ := (volume : Measure ℝ).restrict (Ioi ε)
    Integrable (dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ) ((μ.prod μ).prod (μ.prod μ)) ∧
      (∫ p, ‖dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ p‖ ∂((μ.prod μ).prod (μ.prod μ))) ≤
        ((∫ p,dysonSteepPhaseWeightedPair x t a b W₁ Z₁ sₐ sᵦ p ∂μ.prod μ)*
          (∫ p,dysonSteepPhaseWeightedPair x t b a W₂ Z₂ sᵦ sₐ p ∂μ.prod μ)+
          (∫ p,dysonSteepPhaseWeightedPair x t a a W₁ Z₂ sₐ sₐ p ∂μ.prod μ)*
          (∫ p,dysonSteepPhaseWeightedPair x t b b W₂ Z₁ sᵦ sᵦ p ∂μ.prod μ))/2 := by
  intro μ
  have hAe : ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ) ∂((μ.prod μ).prod (μ.prod μ)),
      p ∈ (Ioi (0:ℝ) ×ˢ Ioi 0) ×ˢ (Ioi 0 ×ˢ Ioi 0) := by
    dsimp only [μ]
    rw [Measure.prod_restrict,Measure.prod_restrict]
    filter_upwards [ae_restrict_mem
      ((measurableSet_Ioi.prod measurableSet_Ioi).prod (measurableSet_Ioi.prod measurableSet_Ioi))]
      with p hp
    exact ⟨⟨hε.trans hp.1.1,hε.trans hp.1.2⟩,⟨hε.trans hp.2.1,hε.trans hp.2.2⟩⟩
  exact integrable_and_integral_norm_le_of_four_pair_bounds μ μ μ μ
    (dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ)
    (dysonSteepPhaseWeightedPair x t a b W₁ Z₁ sₐ sᵦ)
    (dysonSteepPhaseWeightedPair x t b a W₂ Z₂ sᵦ sₐ)
    (dysonSteepPhaseWeightedPair x t a a W₁ Z₂ sₐ sₐ)
    (dysonSteepPhaseWeightedPair x t b b W₂ Z₁ sᵦ sᵦ)
    (measurable_dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ).aestronglyMeasurable
    h₁₁ h₂₂ h₁₂ h₂₁ (hAe.mono fun p hp =>
      norm_dysonSteepPhaseCycle_le_pairings x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ hW₁ hW₂ hZ₁ hZ₂ hp)

/-- A common bound for the four weighted pole-pair integrals gives the
square bound for both the absolute cycle integral and its norm. -/
theorem integrable_and_integral_norm_dysonSteepPhaseCycle_le_sq
    {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    (h₁₁ : Integrable (dysonSteepPhaseWeightedPair x t a b W₁ Z₁ sₐ sᵦ)
      (((volume : Measure ℝ).restrict (Ioi ε)).prod ((volume : Measure ℝ).restrict (Ioi ε))))
    (h₂₂ : Integrable (dysonSteepPhaseWeightedPair x t b a W₂ Z₂ sᵦ sₐ)
      (((volume : Measure ℝ).restrict (Ioi ε)).prod ((volume : Measure ℝ).restrict (Ioi ε))))
    (h₁₂ : Integrable (dysonSteepPhaseWeightedPair x t a a W₁ Z₂ sₐ sₐ)
      (((volume : Measure ℝ).restrict (Ioi ε)).prod ((volume : Measure ℝ).restrict (Ioi ε))))
    (h₂₁ : Integrable (dysonSteepPhaseWeightedPair x t b b W₂ Z₁ sᵦ sᵦ)
      (((volume : Measure ℝ).restrict (Ioi ε)).prod ((volume : Measure ℝ).restrict (Ioi ε))))
    (hL₁₁ : (∫ p,dysonSteepPhaseWeightedPair x t a b W₁ Z₁ sₐ sᵦ p
      ∂((volume : Measure ℝ).restrict (Ioi ε)).prod ((volume : Measure ℝ).restrict (Ioi ε))) ≤ L)
    (hL₂₂ : (∫ p,dysonSteepPhaseWeightedPair x t b a W₂ Z₂ sᵦ sₐ p
      ∂((volume : Measure ℝ).restrict (Ioi ε)).prod ((volume : Measure ℝ).restrict (Ioi ε))) ≤ L)
    (hL₁₂ : (∫ p,dysonSteepPhaseWeightedPair x t a a W₁ Z₂ sₐ sₐ p
      ∂((volume : Measure ℝ).restrict (Ioi ε)).prod ((volume : Measure ℝ).restrict (Ioi ε))) ≤ L)
    (hL₂₁ : (∫ p,dysonSteepPhaseWeightedPair x t b b W₂ Z₁ sᵦ sᵦ p
      ∂((volume : Measure ℝ).restrict (Ioi ε)).prod ((volume : Measure ℝ).restrict (Ioi ε))) ≤ L) :
    let μ := (volume : Measure ℝ).restrict (Ioi ε)
    Integrable (dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ) ((μ.prod μ).prod (μ.prod μ)) ∧
      (∫ p, ‖dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ p‖ ∂((μ.prod μ).prod (μ.prod μ))) ≤ L^2 ∧
      ‖∫ p,dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ p ∂((μ.prod μ).prod (μ.prod μ))‖ ≤ L^2 := by
  intro μ
  obtain ⟨hInt,hBound⟩ := integrable_and_integral_norm_dysonSteepPhaseCycle_le_pair_integrals
    x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ hW₁ hW₂ hZ₁ hZ₂ hε h₁₁ h₂₂ h₁₂ h₂₁
  have hNonneg₁₁ : 0 ≤ ∫ p,dysonSteepPhaseWeightedPair x t a b W₁ Z₁ sₐ sᵦ p ∂μ.prod μ :=
    integral_nonneg (dysonSteepPhaseWeightedPair_nonneg x t a b W₁ Z₁ sₐ sᵦ)
  have hNonneg₁₂ : 0 ≤ ∫ p,dysonSteepPhaseWeightedPair x t a a W₁ Z₂ sₐ sₐ p ∂μ.prod μ :=
    integral_nonneg (dysonSteepPhaseWeightedPair_nonneg x t a a W₁ Z₂ sₐ sₐ)
  have hNonneg₂₂ : 0 ≤ ∫ p,dysonSteepPhaseWeightedPair x t b a W₂ Z₂ sᵦ sₐ p ∂μ.prod μ :=
    integral_nonneg (dysonSteepPhaseWeightedPair_nonneg x t b a W₂ Z₂ sᵦ sₐ)
  have hNonneg₂₁ : 0 ≤ ∫ p,dysonSteepPhaseWeightedPair x t b b W₂ Z₁ sᵦ sᵦ p ∂μ.prod μ :=
    integral_nonneg (dysonSteepPhaseWeightedPair_nonneg x t b b W₂ Z₁ sᵦ sᵦ)
  have hProd₁ := mul_le_mul hL₁₁ hL₂₂ hNonneg₂₂ hL
  have hProd₂ := mul_le_mul hL₁₂ hL₂₁ hNonneg₂₁ hL
  have hFinal : (∫ p, ‖dysonSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ p‖
      ∂((μ.prod μ).prod (μ.prod μ))) ≤ L^2 := by
    exact hBound.trans (by nlinarith only [hProd₁,hProd₂])
  exact ⟨hInt,hFinal,(norm_integral_le_integral_norm _).trans hFinal⟩

end ExactPhases
end
end AggarwalHuang

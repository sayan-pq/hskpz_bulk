import AggarwalHuang.DysonSignedSteepPolePair
import AggarwalHuang.DysonSteepPhaseCycle

/-!
# Four-branch steep cycles with independent conjugation choices

The actual phase of each reflected upper branch has the same real
part. Thus every choice of the four conjugation flags retains the
exponential decay and the two-pairing L¹ estimate.
-/
namespace AggarwalHuang
open Set Complex MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem finiteDysonPhase_dysonConjugateIf_of_upper {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) {w : ℂ} (hw : 0 < w.im) (e : Bool) :
    finiteDysonPhase t E x (dysonConjugateIf e w)=
      dysonConjugateIf e (finiteDysonPhase t E x w) := by
  cases e
  · rfl
  · apply finiteDysonPhase_conj
    intro i
    exact Complex.mem_slitPlane_iff.mpr (Or.inr (by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hw.ne'))

theorem re_finiteDysonPhase_dysonConjugateIf_of_upper {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) {w : ℂ} (hw : 0 < w.im) (e : Bool) :
    (finiteDysonPhase t E x (dysonConjugateIf e w)).re=(finiteDysonPhase t E x w).re := by
  rw [finiteDysonPhase_dysonConjugateIf_of_upper x t E hw e]
  cases e <;> rfl

def dysonSignedSteepPhaseCycleGradientFactor {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ) (eW₁ eW₂ eZ₁ eZ₂ : Bool)
    (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  dysonConjugateIf eW₁ (-(deriv (finiteDysonPhase t a x) (positiveCurveExtension W₁ sₐ p.1.1))⁻¹)*
  dysonConjugateIf eW₂ (-(deriv (finiteDysonPhase t b x) (positiveCurveExtension W₂ sᵦ p.2.1))⁻¹)*
  dysonConjugateIf eZ₁ ((deriv (finiteDysonPhase t b x) (positiveCurveExtension Z₁ sᵦ p.1.2))⁻¹)*
  dysonConjugateIf eZ₂ ((deriv (finiteDysonPhase t a x) (positiveCurveExtension Z₂ sₐ p.2.2))⁻¹)

def dysonSignedSteepPhaseCycle {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ) (eW₁ eW₂ eZ₁ eZ₂ : Bool)
    (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  dysonSignedSteepPhaseCycleGradientFactor x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ eW₁ eW₂ eZ₁ eZ₂ p *
    Complex.exp (finiteDysonPhase t a x (dysonConjugateIf eW₁ (positiveCurveExtension W₁ sₐ p.1.1))-
      finiteDysonPhase t b x (dysonConjugateIf eZ₁ (positiveCurveExtension Z₁ sᵦ p.1.2))+
      finiteDysonPhase t b x (dysonConjugateIf eW₂ (positiveCurveExtension W₂ sᵦ p.2.1))-
      finiteDysonPhase t a x (dysonConjugateIf eZ₂ (positiveCurveExtension Z₂ sₐ p.2.2))) /
    ((dysonConjugateIf eW₁ (positiveCurveExtension W₁ sₐ p.1.1)-
        dysonConjugateIf eZ₁ (positiveCurveExtension Z₁ sᵦ p.1.2))*
      (dysonConjugateIf eW₁ (positiveCurveExtension W₁ sₐ p.1.1)-
        dysonConjugateIf eZ₂ (positiveCurveExtension Z₂ sₐ p.2.2))*
      (dysonConjugateIf eW₂ (positiveCurveExtension W₂ sᵦ p.2.1)-
        dysonConjugateIf eZ₁ (positiveCurveExtension Z₁ sᵦ p.1.2))*
      (dysonConjugateIf eW₂ (positiveCurveExtension W₂ sᵦ p.2.1)-
        dysonConjugateIf eZ₂ (positiveCurveExtension Z₂ sₐ p.2.2)))

theorem norm_dysonSignedSteepPhaseCycleGradientFactor {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ) (eW₁ eW₂ eZ₁ eZ₂ : Bool)
    (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    ‖dysonSignedSteepPhaseCycleGradientFactor x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ eW₁ eW₂ eZ₁ eZ₂ p‖=
      ‖dysonSteepPhaseCycleGradientFactor x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ p‖ := by
  simp only [dysonSignedSteepPhaseCycleGradientFactor,dysonSteepPhaseCycleGradientFactor,
    norm_mul,norm_dysonConjugateIf]

theorem measurable_dysonSignedSteepPhaseCycle {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ) (eW₁ eW₂ eZ₁ eZ₂ : Bool) :
    Measurable (dysonSignedSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ eW₁ eW₂ eZ₁ eZ₂) := by
  have hW₁ := measurable_positiveComplexCurveExtension W₁ sₐ
  have hW₂ := measurable_positiveComplexCurveExtension W₂ sᵦ
  have hZ₁ := measurable_positiveComplexCurveExtension Z₁ sᵦ
  have hZ₂ := measurable_positiveComplexCurveExtension Z₂ sₐ
  have hDa := measurable_deriv (finiteDysonPhase t a x)
  have hDb := measurable_deriv (finiteDysonPhase t b x)
  have hFa := measurable_finiteDysonPhase x t a
  have hFb := measurable_finiteDysonPhase x t b
  have hCW₁ := (continuous_dysonConjugateIf eW₁).measurable
  have hCW₂ := (continuous_dysonConjugateIf eW₂).measurable
  have hCZ₁ := (continuous_dysonConjugateIf eZ₁).measurable
  have hCZ₂ := (continuous_dysonConjugateIf eZ₂).measurable
  unfold dysonSignedSteepPhaseCycle dysonSignedSteepPhaseCycleGradientFactor
  fun_prop

section ExactPhases
variable {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
  (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ) (eW₁ eW₂ eZ₁ eZ₂ : Bool)
  (hWU₁ : ∀ q,0 < (W₁ q).im) (hWU₂ : ∀ q,0 < (W₂ q).im)
  (hZU₁ : ∀ q,0 < (Z₁ q).im) (hZU₂ : ∀ q,0 < (Z₂ q).im)
  (hW₁ : ∀ q, finiteDysonPhase t a x (W₁ q)=finiteDysonPhase t a x sₐ-(q.val:ℂ))
  (hW₂ : ∀ q, finiteDysonPhase t b x (W₂ q)=finiteDysonPhase t b x sᵦ-(q.val:ℂ))
  (hZ₁ : ∀ r, finiteDysonPhase t b x (Z₁ r)=finiteDysonPhase t b x sᵦ+(r.val:ℂ))
  (hZ₂ : ∀ r, finiteDysonPhase t a x (Z₂ r)=finiteDysonPhase t a x sₐ+(r.val:ℂ))
include hWU₁ hWU₂ hZU₁ hZU₂ hW₁ hW₂ hZ₁ hZ₂

theorem norm_dysonSignedSteepPhaseCycle_exponential_eq {p : (ℝ × ℝ) × (ℝ × ℝ)}
    (hp : p ∈ (Ioi (0:ℝ) ×ˢ Ioi 0) ×ˢ (Ioi 0 ×ˢ Ioi 0)) :
    ‖Complex.exp (finiteDysonPhase t a x (dysonConjugateIf eW₁ (positiveCurveExtension W₁ sₐ p.1.1))-
      finiteDysonPhase t b x (dysonConjugateIf eZ₁ (positiveCurveExtension Z₁ sᵦ p.1.2))+
      finiteDysonPhase t b x (dysonConjugateIf eW₂ (positiveCurveExtension W₂ sᵦ p.2.1))-
      finiteDysonPhase t a x (dysonConjugateIf eZ₂ (positiveCurveExtension Z₂ sₐ p.2.2)))‖=
      Real.exp (-p.1.1-p.1.2-p.2.1-p.2.2) := by
  rw [Complex.norm_exp]
  rw [positiveCurveExtension_of_pos W₁ sₐ hp.1.1,
    positiveCurveExtension_of_pos W₂ sᵦ hp.2.1,
    positiveCurveExtension_of_pos Z₁ sᵦ hp.1.2,
    positiveCurveExtension_of_pos Z₂ sₐ hp.2.2]
  simp only [Complex.add_re,Complex.sub_re]
  rw [re_finiteDysonPhase_dysonConjugateIf_of_upper x t a (hWU₁ _) eW₁,
    re_finiteDysonPhase_dysonConjugateIf_of_upper x t b (hWU₂ _) eW₂,
    re_finiteDysonPhase_dysonConjugateIf_of_upper x t b (hZU₁ _) eZ₁,
    re_finiteDysonPhase_dysonConjugateIf_of_upper x t a (hZU₂ _) eZ₂,hW₁,hW₂,hZ₁,hZ₂]
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re]
  congr 1
  ring

set_option maxHeartbeats 800000 in
theorem norm_dysonSignedSteepPhaseCycle_le_pairings {p : (ℝ × ℝ) × (ℝ × ℝ)}
    (hp : p ∈ (Ioi (0:ℝ) ×ˢ Ioi 0) ×ˢ (Ioi 0 ×ˢ Ioi 0)) :
    ‖dysonSignedSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ eW₁ eW₂ eZ₁ eZ₂ p‖ ≤
      (dysonSignedSteepPhaseWeightedPair x t a b W₁ Z₁ sₐ sᵦ eW₁ eZ₁ p.1*
        dysonSignedSteepPhaseWeightedPair x t b a W₂ Z₂ sᵦ sₐ eW₂ eZ₂ p.2+
        dysonSignedSteepPhaseWeightedPair x t a a W₁ Z₂ sₐ sₐ eW₁ eZ₂ (p.1.1,p.2.2)*
        dysonSignedSteepPhaseWeightedPair x t b b W₂ Z₁ sᵦ sᵦ eW₂ eZ₁ (p.2.1,p.1.2))/2 := by
  let w₁ := dysonConjugateIf eW₁ (positiveCurveExtension W₁ sₐ p.1.1)
  let w₂ := dysonConjugateIf eW₂ (positiveCurveExtension W₂ sᵦ p.2.1)
  let z₁ := dysonConjugateIf eZ₁ (positiveCurveExtension Z₁ sᵦ p.1.2)
  let z₂ := dysonConjugateIf eZ₂ (positiveCurveExtension Z₂ sₐ p.2.2)
  let a₁ := dysonConjugateIf eW₁ (-(deriv (finiteDysonPhase t a x) (positiveCurveExtension W₁ sₐ p.1.1))⁻¹)
  let a₂ := dysonConjugateIf eW₂ (-(deriv (finiteDysonPhase t b x) (positiveCurveExtension W₂ sᵦ p.2.1))⁻¹)
  let b₁ := dysonConjugateIf eZ₁ ((deriv (finiteDysonPhase t b x) (positiveCurveExtension Z₁ sᵦ p.1.2))⁻¹)
  let b₂ := dysonConjugateIf eZ₂ ((deriv (finiteDysonPhase t a x) (positiveCurveExtension Z₂ sₐ p.2.2))⁻¹)
  let e := Real.exp (-p.1.1-p.1.2-p.2.1-p.2.2)
  have hRaw := norm_fourPole_cycle_le_pairings_total a₁ a₂ b₁ b₂ w₁ w₂ z₁ z₂
  have hNorm : ‖dysonSignedSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ eW₁ eW₂ eZ₁ eZ₂ p‖ =
      e*‖a₁*a₂*b₁*b₂/((w₁-z₁)*(w₁-z₂)*(w₂-z₁)*(w₂-z₂))‖ := by
    unfold dysonSignedSteepPhaseCycle
    rw [norm_div,norm_mul,norm_dysonSignedSteepPhaseCycle_exponential_eq
      x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ eW₁ eW₂ eZ₁ eZ₂ hWU₁ hWU₂ hZU₁ hZU₂ hW₁ hW₂ hZ₁ hZ₂ hp]
    dsimp only [e,a₁,a₂,b₁,b₂,w₁,w₂,z₁,z₂,dysonSignedSteepPhaseCycleGradientFactor]
    simp only [norm_mul,norm_div]
    ring
  rw [hNorm]
  refine (mul_le_mul_of_nonneg_left hRaw (Real.exp_nonneg _)).trans_eq ?_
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
  simpa only [dysonSignedSteepPhaseWeightedPair,fourPolePairKernel,
    a₁,a₂,b₁,b₂,w₁,w₂,z₁,z₂,norm_dysonConjugateIf,norm_neg] using
      hIdentity (fourPolePairKernel a₁ b₁ w₁ z₁) (fourPolePairKernel a₂ b₂ w₂ z₂)
        (fourPolePairKernel a₁ b₂ w₁ z₂) (fourPolePairKernel a₂ b₁ w₂ z₁)

/-- Four genuine pairwise L¹ estimates give the complete actual cycle
L¹ estimate, with the precise arithmetic mean of paired integrals. -/
theorem integrable_and_integral_norm_dysonSignedSteepPhaseCycle_le_pair_integrals
    {ε : ℝ} (hε : 0 < ε)
    (h₁₁ : Integrable (dysonSignedSteepPhaseWeightedPair x t a b W₁ Z₁ sₐ sᵦ eW₁ eZ₁)
      (((volume : Measure ℝ).restrict (Ioi ε)).prod ((volume : Measure ℝ).restrict (Ioi ε))))
    (h₂₂ : Integrable (dysonSignedSteepPhaseWeightedPair x t b a W₂ Z₂ sᵦ sₐ eW₂ eZ₂)
      (((volume : Measure ℝ).restrict (Ioi ε)).prod ((volume : Measure ℝ).restrict (Ioi ε))))
    (h₁₂ : Integrable (dysonSignedSteepPhaseWeightedPair x t a a W₁ Z₂ sₐ sₐ eW₁ eZ₂)
      (((volume : Measure ℝ).restrict (Ioi ε)).prod ((volume : Measure ℝ).restrict (Ioi ε))))
    (h₂₁ : Integrable (dysonSignedSteepPhaseWeightedPair x t b b W₂ Z₁ sᵦ sᵦ eW₂ eZ₁)
      (((volume : Measure ℝ).restrict (Ioi ε)).prod ((volume : Measure ℝ).restrict (Ioi ε)))) :
    let μ := (volume : Measure ℝ).restrict (Ioi ε)
    Integrable (dysonSignedSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ eW₁ eW₂ eZ₁ eZ₂) ((μ.prod μ).prod (μ.prod μ)) ∧
      (∫ p, ‖dysonSignedSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ eW₁ eW₂ eZ₁ eZ₂ p‖ ∂((μ.prod μ).prod (μ.prod μ))) ≤
        ((∫ p,dysonSignedSteepPhaseWeightedPair x t a b W₁ Z₁ sₐ sᵦ eW₁ eZ₁ p ∂μ.prod μ)*
          (∫ p,dysonSignedSteepPhaseWeightedPair x t b a W₂ Z₂ sᵦ sₐ eW₂ eZ₂ p ∂μ.prod μ)+
          (∫ p,dysonSignedSteepPhaseWeightedPair x t a a W₁ Z₂ sₐ sₐ eW₁ eZ₂ p ∂μ.prod μ)*
          (∫ p,dysonSignedSteepPhaseWeightedPair x t b b W₂ Z₁ sᵦ sᵦ eW₂ eZ₁ p ∂μ.prod μ))/2 := by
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
    (dysonSignedSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ eW₁ eW₂ eZ₁ eZ₂)
    (dysonSignedSteepPhaseWeightedPair x t a b W₁ Z₁ sₐ sᵦ eW₁ eZ₁)
    (dysonSignedSteepPhaseWeightedPair x t b a W₂ Z₂ sᵦ sₐ eW₂ eZ₂)
    (dysonSignedSteepPhaseWeightedPair x t a a W₁ Z₂ sₐ sₐ eW₁ eZ₂)
    (dysonSignedSteepPhaseWeightedPair x t b b W₂ Z₁ sᵦ sᵦ eW₂ eZ₁)
    (measurable_dysonSignedSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ eW₁ eW₂ eZ₁ eZ₂).aestronglyMeasurable
    h₁₁ h₂₂ h₁₂ h₂₁ (hAe.mono fun p hp =>
      norm_dysonSignedSteepPhaseCycle_le_pairings x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ eW₁ eW₂ eZ₁ eZ₂ hWU₁ hWU₂ hZU₁ hZU₂ hW₁ hW₂ hZ₁ hZ₂ hp)

/-- A common bound for the four weighted pole-pair integrals gives the
square bound for both the absolute cycle integral and its norm. -/
theorem integrable_and_integral_norm_dysonSignedSteepPhaseCycle_le_sq
    {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    (h₁₁ : Integrable (dysonSignedSteepPhaseWeightedPair x t a b W₁ Z₁ sₐ sᵦ eW₁ eZ₁)
      (((volume : Measure ℝ).restrict (Ioi ε)).prod ((volume : Measure ℝ).restrict (Ioi ε))))
    (h₂₂ : Integrable (dysonSignedSteepPhaseWeightedPair x t b a W₂ Z₂ sᵦ sₐ eW₂ eZ₂)
      (((volume : Measure ℝ).restrict (Ioi ε)).prod ((volume : Measure ℝ).restrict (Ioi ε))))
    (h₁₂ : Integrable (dysonSignedSteepPhaseWeightedPair x t a a W₁ Z₂ sₐ sₐ eW₁ eZ₂)
      (((volume : Measure ℝ).restrict (Ioi ε)).prod ((volume : Measure ℝ).restrict (Ioi ε))))
    (h₂₁ : Integrable (dysonSignedSteepPhaseWeightedPair x t b b W₂ Z₁ sᵦ sᵦ eW₂ eZ₁)
      (((volume : Measure ℝ).restrict (Ioi ε)).prod ((volume : Measure ℝ).restrict (Ioi ε))))
    (hL₁₁ : (∫ p,dysonSignedSteepPhaseWeightedPair x t a b W₁ Z₁ sₐ sᵦ eW₁ eZ₁ p
      ∂((volume : Measure ℝ).restrict (Ioi ε)).prod ((volume : Measure ℝ).restrict (Ioi ε))) ≤ L)
    (hL₂₂ : (∫ p,dysonSignedSteepPhaseWeightedPair x t b a W₂ Z₂ sᵦ sₐ eW₂ eZ₂ p
      ∂((volume : Measure ℝ).restrict (Ioi ε)).prod ((volume : Measure ℝ).restrict (Ioi ε))) ≤ L)
    (hL₁₂ : (∫ p,dysonSignedSteepPhaseWeightedPair x t a a W₁ Z₂ sₐ sₐ eW₁ eZ₂ p
      ∂((volume : Measure ℝ).restrict (Ioi ε)).prod ((volume : Measure ℝ).restrict (Ioi ε))) ≤ L)
    (hL₂₁ : (∫ p,dysonSignedSteepPhaseWeightedPair x t b b W₂ Z₁ sᵦ sᵦ eW₂ eZ₁ p
      ∂((volume : Measure ℝ).restrict (Ioi ε)).prod ((volume : Measure ℝ).restrict (Ioi ε))) ≤ L) :
    let μ := (volume : Measure ℝ).restrict (Ioi ε)
    Integrable (dysonSignedSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ eW₁ eW₂ eZ₁ eZ₂) ((μ.prod μ).prod (μ.prod μ)) ∧
      (∫ p, ‖dysonSignedSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ eW₁ eW₂ eZ₁ eZ₂ p‖ ∂((μ.prod μ).prod (μ.prod μ))) ≤ L^2 ∧
      ‖∫ p,dysonSignedSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ eW₁ eW₂ eZ₁ eZ₂ p ∂((μ.prod μ).prod (μ.prod μ))‖ ≤ L^2 := by
  intro μ
  obtain ⟨hInt,hBound⟩ := integrable_and_integral_norm_dysonSignedSteepPhaseCycle_le_pair_integrals
    x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ eW₁ eW₂ eZ₁ eZ₂ hWU₁ hWU₂ hZU₁ hZU₂ hW₁ hW₂ hZ₁ hZ₂ hε h₁₁ h₂₂ h₁₂ h₂₁
  have hNonneg₁₁ : 0 ≤ ∫ p,dysonSignedSteepPhaseWeightedPair x t a b W₁ Z₁ sₐ sᵦ eW₁ eZ₁ p ∂μ.prod μ :=
    integral_nonneg (dysonSignedSteepPhaseWeightedPair_nonneg x t a b W₁ Z₁ sₐ sᵦ eW₁ eZ₁)
  have hNonneg₁₂ : 0 ≤ ∫ p,dysonSignedSteepPhaseWeightedPair x t a a W₁ Z₂ sₐ sₐ eW₁ eZ₂ p ∂μ.prod μ :=
    integral_nonneg (dysonSignedSteepPhaseWeightedPair_nonneg x t a a W₁ Z₂ sₐ sₐ eW₁ eZ₂)
  have hNonneg₂₂ : 0 ≤ ∫ p,dysonSignedSteepPhaseWeightedPair x t b a W₂ Z₂ sᵦ sₐ eW₂ eZ₂ p ∂μ.prod μ :=
    integral_nonneg (dysonSignedSteepPhaseWeightedPair_nonneg x t b a W₂ Z₂ sᵦ sₐ eW₂ eZ₂)
  have hNonneg₂₁ : 0 ≤ ∫ p,dysonSignedSteepPhaseWeightedPair x t b b W₂ Z₁ sᵦ sᵦ eW₂ eZ₁ p ∂μ.prod μ :=
    integral_nonneg (dysonSignedSteepPhaseWeightedPair_nonneg x t b b W₂ Z₁ sᵦ sᵦ eW₂ eZ₁)
  have hProd₁ := mul_le_mul hL₁₁ hL₂₂ hNonneg₂₂ hL
  have hProd₂ := mul_le_mul hL₁₂ hL₂₁ hNonneg₂₁ hL
  have hFinal : (∫ p, ‖dysonSignedSteepPhaseCycle x t a b W₁ W₂ Z₁ Z₂ sₐ sᵦ eW₁ eW₂ eZ₁ eZ₂ p‖
      ∂((μ.prod μ).prod (μ.prod μ))) ≤ L^2 := by
    exact hBound.trans (by nlinarith only [hProd₁,hProd₂])
  exact ⟨hInt,hFinal,(norm_integral_le_integral_norm _).trans hFinal⟩

end ExactPhases
end
end AggarwalHuang

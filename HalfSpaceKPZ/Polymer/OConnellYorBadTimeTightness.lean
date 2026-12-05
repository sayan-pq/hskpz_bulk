module

public import HalfSpaceKPZ.Polymer.OConnellYorBadTimeExpectation

/-! # A bad-time tightness criterion from a uniform exponential moment -/

noncomputable section

public section

open MeasureTheory Set

namespace HalfSpaceKPZ.Polymer

private theorem integrable_of_le_pow {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {X g : Ω → ℝ} {p d : ℕ} (hpd : d ≤ p) (hX : Integrable (fun ω ↦ X ω^p) μ)
    (hg : AEStronglyMeasurable g μ) (hPoint : ∀ᵐ ω ∂μ, 0 ≤ X ω ∧ 0 ≤ g ω ∧ g ω ≤ X ω^d) :
    Integrable g μ := by
  have hDom : Integrable (fun ω ↦ 1+X ω^p) μ := (integrable_const _).add hX
  apply hDom.mono' hg
  filter_upwards [hPoint] with ω ⟨hX₀,hg₀,hgX⟩
  rw [Real.norm_of_nonneg hg₀]
  refine hgX.trans ?_
  by_cases h : X ω ≤ 1
  · exact (pow_le_one₀ hX₀ h).trans (le_add_of_nonneg_right (pow_nonneg hX₀ _))
  · exact (pow_le_pow_right₀ (not_le.mp h).le hpd).trans (le_add_of_nonneg_left zero_le_one)

private theorem measureReal_pi_univ_const {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [IsFiniteMeasure ν] (k : ℕ) :
    (Measure.pi fun _ : Fin k ↦ ν).real univ = (ν.real univ)^k := by
  rw [measureReal_def,Measure.pi_univ,Fin.prod_const,ENNReal.toReal_pow,measureReal_def]

/-- For any fixed order `n+2`, uniformly bounded exponential total overlap
and small one- and two-coordinate exceptional overlap integrals imply small
full exceptional time mass. An ordered simplex restriction can be used for
`D`, or any subset of the excluded coordinate tuples. -/
theorem exists_oyBadTimeProduct_threshold {T : Type*} [MeasurableSpace T]
    (n : ℕ) {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
      (ν : Ω → Measure T) [∀ ω, IsFiniteMeasure (ν ω)]
      {B : Set T} {E : Set (T × T)} {D : Set (Fin (n+2) → T)},
      MeasurableSet B → MeasurableSet E → D ⊆ oyBadTimeTuples (n+2) B E →
      AEStronglyMeasurable (fun ω ↦ (ν ω).real univ) μ →
      AEStronglyMeasurable (fun ω ↦ (ν ω).real B) μ →
      AEStronglyMeasurable (fun ω ↦ ((ν ω).prod (ν ω)).real E) μ →
      AEStronglyMeasurable (fun ω ↦ (Measure.pi fun _ : Fin (n+2) ↦ ν ω).real D) μ →
      Integrable (fun ω ↦ Real.exp ((ν ω).real univ)) μ →
      (∫ ω, Real.exp ((ν ω).real univ) ∂μ) ≤ M →
      (∫ ω, (ν ω).real B ∂μ) ≤ η → (∫ ω, ((ν ω).prod (ν ω)).real E ∂μ) ≤ η →
      (∫ ω, (Measure.pi fun _ : Fin (n+2) ↦ ν ω).real D ∂μ) < ε := by
  obtain ⟨η,hη,hThreshold⟩ := exists_oyBadTimeMoment_threshold n
    (M := ((n+3).factorial:ℝ)*M) (mul_nonneg (Nat.cast_nonneg _) hM) hε
  refine ⟨η,hη,?_⟩
  intro Ω _ μ _ ν _ B E D hB hE hD mX mY mZ mF hExp hExpBound hY hZ
  let X (ω : Ω) := (ν ω).real univ
  let Y (ω : Ω) := (ν ω).real B
  let Z (ω : Ω) := ((ν ω).prod (ν ω)).real E
  let F (ω : Ω) := (Measure.pi fun _ : Fin (n+2) ↦ ν ω).real D
  have hX₀ (ω : Ω) : 0 ≤ X ω := measureReal_nonneg
  have hY₁ (ω : Ω) : Y ω ≤ X ω := measureReal_mono (subset_univ _)
  have hZ₂ (ω : Ω) : Z ω ≤ X ω^2 := by
    have h := measureReal_mono (μ := (ν ω).prod (ν ω)) (subset_univ E)
    simpa only [Z,X,measureReal_def, ← univ_prod_univ,Measure.prod_prod,ENNReal.toReal_mul,pow_two] using h
  have hFk (ω : Ω) : F ω ≤ X ω^(n+2) :=
    (measureReal_mono (subset_univ D)).trans_eq (measureReal_pi_univ_const (ν ω) (n+2))
  obtain ⟨hX,hMoment⟩ := integral_oyOverlap_pow_le_factorial_exp μ (n+3) (ae_of_all μ hX₀) mX hExp
  have hMoment' : (∫ ω, X ω^(n+3) ∂μ) ≤ ((n+3).factorial:ℝ)*M :=
    hMoment.trans (mul_le_mul_of_nonneg_left hExpBound (Nat.cast_nonneg _))
  have hYi : Integrable Y μ := integrable_of_le_pow μ (d := 1) (by omega) hX mY
    (ae_of_all μ fun ω ↦ ⟨hX₀ ω,measureReal_nonneg,by simpa only [pow_one] using hY₁ ω⟩)
  have hZi : Integrable Z μ := integrable_of_le_pow μ (d := 2) (by omega) hX mZ
    (ae_of_all μ fun ω ↦ ⟨hX₀ ω,measureReal_nonneg,hZ₂ ω⟩)
  have hFi : Integrable F μ := integrable_of_le_pow μ (d := n+2) (by omega) hX mF
    (ae_of_all μ fun ω ↦ ⟨hX₀ ω,measureReal_nonneg,hFk ω⟩)
  refine hThreshold μ hFi hYi hZi hX (ae_of_all μ fun ω ↦ ⟨hX₀ ω,measureReal_nonneg,
    hY₁ ω,measureReal_nonneg,hZ₂ ω,?_⟩) hMoment' hY hZ
  exact (measureReal_mono hD).trans (measureReal_oyBadTimeTuples_le (ν ω) n hB hE)

end HalfSpaceKPZ.Polymer

module

public import HalfSpaceKPZ.Polymer.BarraquandWangTrapezoidDensity
public import HalfSpaceKPZ.Polymer.BarraquandWangSpectralProfiles

/-! # Reduction of the finite Barraquand–Wang wall law to its spectral integrals -/

noncomputable section

public section

open Finset Real MeasureTheory
open scoped ComplexConjugate

namespace HalfSpaceKPZ.Polymer

/-- The strip of width `n+1` and `k` equal-rank steps contributes one
Baxter eigenvalue for each step. -/
@[expose] def bwStripSpectralMultiplier {n : ℕ} (k : ℕ) (θ ρ : ℝ)
    (ξ : Fin (n+1) → ℝ) : ℂ :=
  (∏ i, Complex.Gamma (((ρ+2*θ:ℝ):ℂ)-(ξ i:ℂ)*Complex.I))^k

/-- The common inverse-gamma normalization. The exceptional row has
`n+1` entries and the other `r` rows each have `n+1` entries. -/
@[expose] def bwGammaNormalization (r n : ℕ) (θ α : ℝ) : ℂ :=
  ((Complex.Gamma ((θ+α:ℝ):ℂ))^(n+1) *
    (Complex.Gamma ((2*θ:ℝ):ℂ))^(r*(n+1)))⁻¹

/-- The remaining identification with the explicit finite gRSK densities.
The two identities specify the same strip, shape normalization and
Sklyanin measure, before Ishii–Stade is used to compare the profiles. -/
@[expose] def BWFiniteSpectralIdentification : Prop :=
  ∀ (T m : ℤ), 0 ≤ m → m ≤ T → ∀ (θ α : ℝ), 0 < θ → 0 < θ+α →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ u : ℝ, 0 < u →
      let n := (T-m).toNat
      let C := bwGammaNormalization (T+m).toNat n θ α
      let M := bwStripSpectralMultiplier (n := n) (2*m).toNat θ ρ
      ((∫ w, exp (-(u*wallTailTrapezoidObservable T m w))
          ∂wallTailTrapezoidLaw T m θ (θ+α)):ℂ) =
        C * ∫ ξ, M ξ * (bwTrapezoidNormalization θ α n *
          (grskWhittakerTransform (bwTrapezoidLeftProfile θ α ρ) ξ *
            conj (grskWhittakerTransform (bwTrapezoidRightProfile θ ρ u) ξ))) ∂whittakerSklyaninMeasure n
      ∧
      ((∫ w, exp (-(u*wallTailRectangleObservable T m w))
          ∂wallTailRectangleLaw T m θ (θ+α)):ℂ) =
        C * ∫ ξ, M ξ *
          (grskWhittakerTransform (grskWhittakerNorthProfile (bwRectangleNorthShape θ α ρ) 1) ξ *
            conj (grskWhittakerTransform (bwRectangleRightProfile ρ u) ξ)) ∂whittakerSklyaninMeasure n

/-- The finite scalar Laplace transforms agree once the densities have
been identified with their spectral integrals and Ishii–Stade holds. -/
theorem wallTail_laplace_eq_of_spectralIdentification (hD : BWFiniteSpectralIdentification)
    (hIS : WhittakerOddBoundaryIshiiStade) {T m : ℤ} (hm : 0 ≤ m) (hTm : m ≤ T)
    {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < θ+α) {u : ℝ} (hu : 0 < u) :
    (∫ w, exp (-(u*wallTailTrapezoidObservable T m w)) ∂wallTailTrapezoidLaw T m θ (θ+α)) =
      ∫ w, exp (-(u*wallTailRectangleObservable T m w)) ∂wallTailRectangleLaw T m θ (θ+α) := by
  obtain ⟨ρ,hρ,h⟩ := hD T m hm hTm θ α hθ hα
  obtain ⟨hT,hR⟩ := h u hu
  apply Complex.ofReal_injective
  rw [integral_complex_ofReal] at hT hR
  rw [hT,hR]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only [bw_spectral_profile_product_eq_of_ishiiStade hIS hθ hα hρ hu ξ]

/-- The aligned finite ensemble identity follows from the explicit
spectral density identification and the remaining right-transform
evaluation. -/
theorem raw_wallTail_map_eq_of_spectralIdentification (hD : BWFiniteSpectralIdentification)
    (hIS : WhittakerOddBoundaryIshiiStade) {N : ℕ} {α t x : ℝ} (ha : 1 ≤ latticeTheta N+α)
    (hm : 0 ≤ ⌊x*Real.sqrt (N:ℝ)/2⌋) (hTm : ⌊x*Real.sqrt (N:ℝ)/2⌋ ≤ ⌊t*(N:ℝ)/2⌋) :
    (environmentLaw (latticeTheta N)).map (unnormalizedRobinWallTailSum N α t x) =
      ((exceptionalRowLaw α N).prod (environmentLaw (latticeTheta N))).map
        (unnormalizedExceptionalWallRectangle N t x) := by
  let T := ⌊t*(N:ℝ)/2⌋
  let m := ⌊x*Real.sqrt (N:ℝ)/2⌋
  let θ := latticeTheta N
  have hθ : 0 < θ := by unfold θ latticeTheta; positivity
  have hα : 0 < θ+α := zero_lt_one.trans_le ha
  refine (raw_map_eq_iff_finite_array_laplace ha t x).mpr ?_
  dsimp only
  intro k
  by_cases hk : k = 0
  · subst k
    have (v : wallTailTrapezoid T m) :
        IsProbabilityMeasure (inverseGammaMeasure (if v.val.1 = v.val.2 then θ+α else 2*θ)) :=
      isProbabilityMeasure_inverseGammaMeasure (by split_ifs <;> positivity)
    have (v : wallTailRectangle T m) :
        IsProbabilityMeasure (inverseGammaMeasure (if v.val.2 = 0 then θ+α else 2*θ)) :=
      isProbabilityMeasure_inverseGammaMeasure (by split_ifs <;> positivity)
    have : IsProbabilityMeasure (wallTailTrapezoidLaw T m θ (θ+α)) := by
      unfold wallTailTrapezoidLaw
      infer_instance
    have : IsProbabilityMeasure (wallTailRectangleLaw T m θ (θ+α)) := by
      unfold wallTailRectangleLaw
      infer_instance
    simp only [Nat.cast_zero,neg_zero,zero_mul,exp_zero]
    change (∫ _, (1:ℝ) ∂wallTailTrapezoidLaw T m θ (θ+α)) =
      ∫ _, (1:ℝ) ∂wallTailRectangleLaw T m θ (θ+α)
    simp
  · simpa only [neg_mul] using wallTail_laplace_eq_of_spectralIdentification hD hIS hm hTm hθ hα
      (show 0 < (k:ℝ) from Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))

end HalfSpaceKPZ.Polymer

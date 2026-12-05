module

public import HalfSpaceKPZ.Polymer.BarraquandWangTrapezoidSmoothedSpectral

/-! # Reducing the actual finite spectral comparison to removal of virtual smoothing -/

noncomputable section

public section

open Filter Finset MeasureTheory Real
open scoped ComplexConjugate Topology

namespace HalfSpaceKPZ.Polymer

/-- The physical limit needed to remove the normalized virtual Baxter link
from the trapezoid left boundary after Plancherel has been applied. -/
@[expose] def BWTrapezoidVirtualPhysicalLimit : Prop :=
  ∀ (T m : ℤ), 0 ≤ m → m ≤ T → ∀ (θ α ρ u : ℝ), 0 < θ → 0 < θ+α →
    0 < ρ → 0 < u → 1+|α| < ρ+θ →
    let n := (T-m).toNat
    let h := (2*m).toNat
    Tendsto (fun N : ℕ ↦ bwTrapezoidSmoothedPairing n h θ α ρ u ((N:ℝ)+1))
      atTop (𝓝 (bwTrapezoidStripIntegral n h θ α ρ u))

/-- The two exact finite spectral formulas follow once the physical
smoothing limit and the right Ishii–Stade transform are available. -/
theorem bwFiniteSpectralIdentification_of_virtualPhysicalLimit
    (hIS : WhittakerOddBoundaryIshiiStade) (hV : BWTrapezoidVirtualPhysicalLimit) :
    BWFiniteSpectralIdentification := by
  intro T m hm hT θ α hθ hα
  let ρ := 2+|α|+θ
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hGauge : 1+|α| < ρ+θ := by unfold ρ; linarith
  refine ⟨ρ,hρ,fun u hu ↦ ?_⟩
  let n := (T-m).toNat
  let h := (2*m).toNat
  let C := bwGammaNormalization (T+m).toNat n θ α
  let D := bwTrapezoidProfileNormalization n θ α
  have hD_eq : D = bwTrapezoidNormalization θ α n := by
    unfold D bwTrapezoidNormalization bwTrapezoidProfileNormalization
    congr 1
    push_cast
    ring
  let F := bwTrapezoidSpectralIntegrand (n := n) h θ α ρ u
  let G (ξ : Fin (n+1) → ℝ) := bwStripSpectralMultiplier h θ ρ ξ *
    (grskWhittakerTransform (bwRectangleLeftProfile θ α ρ) ξ *
      conj (grskWhittakerTransform (bwRectangleRightProfile ρ u) ξ))
  have hG : Integrable G (whittakerSklyaninMeasure n) :=
    integrable_bwRectangleSpectralIntegrand hm hT hθ hα hρ hu
  have hEq (ξ : Fin (n+1) → ℝ) : D*F ξ = G ξ := by
    simp only [F,G,hD_eq,bwTrapezoidSpectralIntegrand,bwRectangleLeftProfile]
    rw [mul_left_comm,bw_spectral_profile_product_eq_of_ishiiStade hIS hθ hα hρ hu]
  have hD : D ≠ 0 := Complex.exp_ne_zero _
  have hF : Integrable F (whittakerSklyaninMeasure n) := by
    have hb := hG.const_mul D⁻¹
    simpa only [← hEq,← mul_assoc,inv_mul_cancel₀ hD,one_mul] using hb
  have hSpecLim := tendsto_bwTrapezoidSmoothedPairing_of_integrableSpectral hθ hρ hu hGauge hF
  have hPhysLim := hV T m hm hT θ α ρ u hθ hα hρ hu hGauge
  have hI : bwTrapezoidStripIntegral n h θ α ρ u =
      ∫ ξ, F ξ ∂whittakerSklyaninMeasure n := tendsto_nhds_unique hPhysLim hSpecLim
  constructor
  · have hOrig := wallTailTrapezoidLaplace_eq_strip hm hT hθ hα ρ hu.le
    change _ = C*D*bwTrapezoidStripIntegral n h θ α ρ u at hOrig
    rw [hI] at hOrig
    rw [← hD_eq]
    change _ = C * ∫ ξ, bwStripSpectralMultiplier h θ ρ ξ *
      (D * (grskWhittakerTransform (bwTrapezoidLeftProfile θ α ρ) ξ *
        conj (grskWhittakerTransform (bwTrapezoidRightProfile θ ρ u) ξ))) ∂whittakerSklyaninMeasure n
    rw [hOrig,mul_assoc,← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    unfold F bwTrapezoidSpectralIntegrand
    ring
  · exact wallTailRectangleLaplace_eq_spectral hm hT hθ hα hρ hu

end HalfSpaceKPZ.Polymer

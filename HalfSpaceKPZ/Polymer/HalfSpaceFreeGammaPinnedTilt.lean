module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaPrefixLaw
import HalfSpaceKPZ.Polymer.GeometricRSKAnchorDensity

/-! # Pinning a free alternating walk and encoding the prefix -/

noncomputable section

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Arbitrary measurable encoding of a pinned prefix, provided its endpoint
functional reads the sum of the increments. This is the exact probability tilt
used by the prefix local limit theorem. -/
theorem map_pinnedFreeGammaPrefix_eq_probabilityTilt {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] {θ : ℝ} (hθ : 0 < θ) (m n : ℕ) (hn : 0 < n)
    (initial : Bool) (d : ℝ) (F : (Fin m → ℝ) → S) (hF : Measurable F) (endpoint : C(S,ℝ))
    (hE : ∀ x, endpoint (F x) = ∑ i,x i) :
    let Z := ENNReal.ofReal (freeLogGammaBlockDensity θ ((m+n+1)/2) ((m+n+1)%2!=0) initial d)
    let μ : ProbabilityMeasure S := ⟨(freeGammaIncrementProduct θ initial m).map F,
      (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2
        (freeGammaIncrementProduct_isProbabilityMeasure hθ initial m)⟩
    let w := freeLogGammaBridgeWeight endpoint θ hθ ((n+1)/2) ((n+1)%2!=0)
      (freeLogGammaOrientation initial m) d
    (pinnedFreeGammaIncrementLaw θ (m+n) initial d Z).map (fun x => F (fun i => x (Fin.castAdd n i))) =
      (probabilityTilt μ w (freeLogGammaBridgeWeight_pos _ _ _ _ _ _ _) : Measure S) := by
  intro Z μ w
  let U := pinnedFreeGammaIncrementLaw θ (m+n) initial d Z
  let V := freeGammaIncrementProduct θ initial m
  let G (x : Fin (m+n) → ℝ) := fun i => x (Fin.castAdd n i)
  have hZpos : 0 < Z := by
    apply ENNReal.ofReal_pos.mpr
    dsimp only [Z,freeLogGammaBlockDensity]
    split
    · exact freeLogGammaOddBlockDensity_pos hθ _ _ _
    · exact freeLogGammaPairsDensity_pos hθ _ _
  have hZtop : Z ≠ ∞ := ENNReal.ofReal_ne_top
  have hU : IsProbabilityMeasure U := pinnedFreeGammaIncrementLaw_isProbabilityMeasure hθ
    (show 0 < m+n by omega) initial d
  have hG : Measurable G := Measurable.of_eval fun i => measurable_pi_apply (Fin.castAdd n i)
  have hMap : MeasurePreserving F V (μ : Measure S) := ⟨hF,rfl⟩
  let D (s : S) := ENNReal.ofReal (w s)
  have hD : Measurable D := w.measurable.ennreal_ofReal
  have hEq : (U.map G).map F = (μ : Measure S).withDensity (fun s => D s/Z) := by
    rw [show U.map G = _ from map_prefix_pinnedFreeGammaIncrementLaw hθ m n hn initial d Z]
    have he : (fun x : Fin m → ℝ => ENNReal.ofReal (freeLogGammaBlockDensity θ ((n+1)/2)
        ((n+1)%2!=0) (freeLogGammaOrientation initial m) (d-∑ i,x i))/Z) = (fun s => D s/Z) ∘ F := by
      funext x
      simp only [Function.comp_apply,D,w,freeLogGammaBridgeWeight_apply,hE]
    rw [he]
    exact map_withDensity_of_comp hMap _ (hD.div_const _)
  have hNorm : (∫⁻ s,D s ∂(μ : Measure S))/Z = 1 := by
    have H : ((U.map G).map F) Set.univ = 1 := by
      rw [Measure.map_apply hF MeasurableSet.univ,Set.preimage_univ,Measure.map_apply hG MeasurableSet.univ,
        Set.preimage_univ,hU.measure_univ]
    rw [hEq,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at H
    simpa only [div_eq_mul_inv,lintegral_mul_const _ hD] using H
  have hwp : ∀ s, 0 < w s := freeLogGammaBridgeWeight_pos _ _ _ _ _ _ _
  have hInt : ENNReal.ofReal (∫ s,w s ∂(μ : Measure S)) = Z := by
    rw [ofReal_integral_eq_lintegral_ofReal (w.integrable _) (Eventually.of_forall fun s => (hwp s).le)]
    change (∫⁻ s,D s ∂(μ : Measure S)) = Z
    calc
      _ = ((∫⁻ s,D s ∂(μ : Measure S))/Z)*Z := (ENNReal.div_mul_cancel hZpos.ne' hZtop).symm
      _ = _ := by rw [hNorm,one_mul]
  change U.map (F ∘ G) = _
  rw [←Measure.map_map hF hG,hEq]
  change _ = (ENNReal.ofReal (∫ s,w s ∂(μ : Measure S)))⁻¹ • (μ : Measure S).withDensity D
  rw [hInt]
  ext s hs
  rw [withDensity_apply _ hs,smul_apply,smul_eq_mul,withDensity_apply _ hs]
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ hD,mul_comm]

end HalfSpaceKPZ.Polymer

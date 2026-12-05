module

public import HalfSpaceKPZ.Polymer.WhittakerPacketGraph

/-! # The Sklyanin measure and Weyl permutations in Euclidean coordinates -/

public section

open Finset MeasureTheory Real Set
open scoped ComplexConjugate ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem measurePreserving_withDensity_comp_equiv {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (e : X ≃ᵐ Y)
    {μ : Measure X} {ν : Measure Y} (he : MeasurePreserving e μ ν) (w : Y → ℝ≥0∞) :
    MeasurePreserving e (μ.withDensity (w ∘ e)) (ν.withDensity w) := by
  refine ⟨e.measurable,?_⟩
  ext S hS
  rw [Measure.map_apply e.measurable hS, withDensity_apply (w ∘ e) (e.measurable hS),withDensity_apply w hS,
    ← lintegral_indicator (e.measurable hS),← lintegral_indicator hS,
    ← he.lintegral_comp_emb e.measurableEmbedding (S.indicator w)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : e x ∈ S <;> simp [hx]

/-- Euclidean coordinates preserve the normalized Sklyanin measure. -/
theorem measurePreserving_whittakerEuclideanCoordinates (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ))
      (whittakerSklyaninMeasure n) (whittakerEuclideanMeasure n) := by
  let e := MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ)
  exact measurePreserving_withDensity_comp_equiv e (PiLp.volume_preserving_toLp _)
    (fun x ↦ ENNReal.ofReal (whittakerSpectralWeight x/whittakerNormalization n))

theorem whittakerSpectralWeight_perm {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (x : WhittakerSpectrum n) :
    whittakerSpectralWeight (whittakerSpectrumPerm σ x) = whittakerSpectralWeight x := by
  unfold whittakerSpectralWeight
  rw [← (Equiv.prodCongr σ.symm σ.symm).prod_comp]
  apply prod_congr rfl
  rintro ⟨i,j⟩ _
  simp [Equiv.prodCongr_apply,whittakerSpectrumPerm]

/-- The Weyl group acts by measure-preserving equivalences on the
Euclidean Sklyanin space. -/
theorem measurePreserving_whittakerEuclideanPerm {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) :
    MeasurePreserving (whittakerSpectrumPerm σ) (whittakerEuclideanMeasure n) (whittakerEuclideanMeasure n) := by
  let e : WhittakerSpectrum n ≃ᵐ WhittakerSpectrum n :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm).toHomeomorph.toMeasurableEquiv
  have hE : MeasurePreserving e volume volume := measurePreserving_whittakerSpectrumPerm σ
  let w (x : WhittakerSpectrum n) := ENNReal.ofReal (whittakerSpectralWeight x/whittakerNormalization n)
  have hw : w ∘ e = w := by
    funext x
    change ENNReal.ofReal (whittakerSpectralWeight (whittakerSpectrumPerm σ x)/_) = _
    rw [whittakerSpectralWeight_perm]
  change MeasurePreserving e (volume.withDensity w) (volume.withDensity w)
  have hp := measurePreserving_withDensity_comp_equiv e hE w
  simpa only [hw] using hp

end HalfSpaceKPZ.Polymer

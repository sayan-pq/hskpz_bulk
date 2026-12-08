import AggarwalHuang.HermitianBridgeSourceLimit

/-!
# Exact random-source representation of a Dyson bridge observation

Diagonal Hermitian starting matrices extend the constructed compact
source mixture to every pair of closed chamber endpoints.  Sources
stay in any common interval containing both endpoint spectra.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams SixVertexJams.Dyson

noncomputable section

theorem hermitianCoordinateSpectrum_diagonal_closedChamber {n : ℕ} (x : closedChamber n) :
    hermitianCoordinateSpectrum (diagonalHermitianCoordinates x.val) = x.val := by
  symm
  change x.val = finiteIncreasingEigenvalues
    (hermitianOfCoordinates (diagonalHermitianCoordinates x.val))
  refine finiteIncreasingEigenvalues_eq_of_prod_eq _ x.val x.property ?_
  rw [hermitianOfCoordinates_diagonal,Matrix.charpoly_diagonal]

theorem exists_compact_dysonBridge_randomSource {n : ℕ} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (x y : closedChamber n) :
    ∃ (R : ProbabilityMeasure (closedChamber n)) (C : Set (closedChamber n)),IsCompact C ∧
      (∀ᵐ v ∂(R : Measure (closedChamber n)),v ∈ C) ∧
      dysonSourceMixture (div_pos (mul_pos hs ht) (add_pos hs ht)) R =
        dysonBridgeMarginalLaw hs ht x y := by
  obtain ⟨R,C,hC,hSupport,hLaw⟩ := exists_compact_dysonSourceMixture_eq_bridgeObservation
    hs ht (diagonalHermitianCoordinates x.val) y
  refine ⟨R,C,hC,hSupport,?_⟩
  have hX : (⟨hermitianCoordinateSpectrum (diagonalHermitianCoordinates x.val),
      monotone_finiteIncreasingEigenvalues _⟩ : closedChamber n) = x :=
    Subtype.ext (hermitianCoordinateSpectrum_diagonal_closedChamber x)
  simpa only [hermitianBridgeObservationFamily,hX] using hLaw

theorem exists_compact_interval_dysonBridge_randomSource {n : ℕ} {s t a b : ℝ}
    (hs : 0 < s) (ht : 0 < t) (x y : closedChamber n)
    (hX : ∀ i,x.val i ∈ Icc a b) (hY : ∀ i,y.val i ∈ Icc a b) :
    ∃ (R : ProbabilityMeasure (closedChamber n)) (C : Set (closedChamber n)),IsCompact C ∧
      (∀ᵐ v ∂(R : Measure (closedChamber n)),v ∈ C) ∧
      (∀ᵐ v ∂(R : Measure (closedChamber n)),∀ i,v.val i ∈ Icc a b) ∧
      dysonSourceMixture (div_pos (mul_pos hs ht) (add_pos hs ht)) R =
        dysonBridgeMarginalLaw hs ht x y := by
  have hDiag : ∀ i,hermitianCoordinateSpectrum (diagonalHermitianCoordinates x.val) i ∈ Icc a b := by
    simpa only [hermitianCoordinateSpectrum_diagonal_closedChamber x] using hX
  obtain ⟨R,C,hC,hSupport,hInterval,hLaw⟩ :=
    exists_compact_interval_dysonSourceMixture_eq_bridgeObservation
      hs ht (diagonalHermitianCoordinates x.val) y hDiag hY
  refine ⟨R,C,hC,hSupport,hInterval,?_⟩
  have hStart : (⟨hermitianCoordinateSpectrum (diagonalHermitianCoordinates x.val),
      monotone_finiteIncreasingEigenvalues _⟩ : closedChamber n) = x :=
    Subtype.ext (hermitianCoordinateSpectrum_diagonal_closedChamber x)
  simpa only [hermitianBridgeObservationFamily,hStart] using hLaw

end
end AggarwalHuang

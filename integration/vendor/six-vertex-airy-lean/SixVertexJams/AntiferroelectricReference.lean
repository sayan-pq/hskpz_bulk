import AHMeasureCompat
import SixVertexJams.ReferenceJets

/-!
# The lattice transform of the antiferroelectric reference measure

The complex Laplace transform on the full reference strip is an absolutely
convergent series over the even lattice in (3.1).
-/

namespace SixVertexJams.Spectral.Reference

open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

noncomputable section

/-- Each even site has base mass two. It cancels the factor two in (3.1). -/
def latticeReferenceTerm (P : Parameters) (z : ℂ) (j : ℤ) : ℂ :=
  Complex.exp ((z + (alpha P : ℂ)) * evenSite j) / (Real.cosh (gamma P * evenSite j) : ℂ)

theorem two_mul_tiltedReferenceDensity_evenSite (P : Parameters) (z : ℂ) (j : ℤ) :
    2 * tiltedReferenceDensity P z (evenSite j) = latticeReferenceTerm P z j := by
  rw [tiltedReferenceDensity, referenceDensity, latticeReferenceTerm]
  push_cast
  rw [add_mul, Complex.exp_add, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem integrable_tiltedReferenceDensity_antiferroelectric_count (P : Parameters)
    (h : P.regime = .antiferroelectric) {z : ℂ}
    (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    Integrable (fun j => tiltedReferenceDensity P z (evenSite j)) (Measure.count : Measure ℤ) := by
  have hInt : Integrable (fun x : ℝ => Complex.exp (z * x)) (referenceMeasure P) := by
    simpa only [id_eq, pow_zero, one_mul] using
      integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet
        (mem_interior_integrableExpSet_referenceMeasure P hz) 0
  have hLift := (integrable_referenceMeasure_iff P _).mp hInt
  simp_rw [Complex.real_smul, mul_comm ((referenceDensity P _) : ℂ)] at hLift
  change Integrable (tiltedReferenceDensity P z) (baseMeasure P) at hLift
  rw [baseMeasure, if_pos h, integrable_smul_measure (by norm_num) (by simp)] at hLift
  have hm : Measurable (tiltedReferenceDensity P z) :=
    (by fun_prop : Measurable (fun x : ℝ => Complex.exp (z * x))).mul
      (Complex.continuous_ofReal.measurable.comp (measurable_referenceDensity P))
  exact (integrable_map_measure hm.aestronglyMeasurable measurable_evenSite.aemeasurable).mp hLift

theorem hasSum_latticeReferenceTerm (P : Parameters) (h : P.regime = .antiferroelectric)
    {z : ℂ} (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    HasSum (latticeReferenceTerm P z) (complexMGF id (referenceMeasure P) z) := by
  have hInt := integrable_tiltedReferenceDensity_antiferroelectric_count P h hz
  have hCount := (hInt.const_mul (2 : ℂ)).congr
    (.of_forall fun j => two_mul_tiltedReferenceDensity_evenSite P z j)
  have hSum : Summable (latticeReferenceTerm P z) := (integrable_count_iff.mp hCount).of_norm
  rw [complexMGF, integral_referenceMeasure, baseMeasure, if_pos h, integral_smul_measure]
  simp_rw [Complex.real_smul, id_eq, mul_comm ((referenceDensity P _) : ℂ)]
  change HasSum (latticeReferenceTerm P z)
    ((2 : ℝ≥0∞).toReal • ∫ x, tiltedReferenceDensity P z x ∂(Measure.count : Measure ℤ).map evenSite)
  have hm : Measurable (tiltedReferenceDensity P z) :=
    (by fun_prop : Measurable (fun x : ℝ => Complex.exp (z * x))).mul
      (Complex.continuous_ofReal.measurable.comp (measurable_referenceDensity P))
  rw [integral_map measurable_evenSite.aemeasurable hm.aestronglyMeasurable, integral_countable hInt]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, one_smul, Complex.real_smul, Complex.ofReal_ofNat]
  rw [← tsum_mul_left]
  simp_rw [two_mul_tiltedReferenceDensity_evenSite]
  exact hSum.hasSum

/-- The lattice-side Laplace sum in the antiferroelectric case of Lemma 3.2. -/
theorem complexMGF_referenceMeasure_eq_lattice (P : Parameters) (h : P.regime = .antiferroelectric)
    {z : ℂ} (hz : z.re ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    complexMGF id (referenceMeasure P) z = ∑' j : ℤ, latticeReferenceTerm P z j :=
  (hasSum_latticeReferenceTerm P h hz).tsum_eq.symm

end

end SixVertexJams.Spectral.Reference

module

public import HalfSpaceKPZ.Probability.WienerSplice
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # The Itô integral on square-summable adapted chaos coefficients -/

noncomputable section

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace HalfSpaceKPZ

/-- The coefficient of index `n` is an ordered deterministic function of
`n` earlier insertions and one final integration point. -/
abbrev AdaptedChaosTests := lp (fun n : ℕ ↦ OrderedWienerTests (n + 1)) 2

private theorem orthogonalFamily_orderedWienerIntegral_succ :
    OrthogonalFamily ℝ (fun n : ℕ ↦ OrderedWienerTests (n + 1))
      (fun n ↦ orderedWienerIntegral (n + 1)) :=
  fun _ _ h f g ↦ inner_orderedWienerIntegral_eq_zero (fun he ↦ h (Nat.succ.inj he)) f g

/-- Integrate a square-summable adapted chaos expansion by adjoining its final
noise insertion. Orthogonality gives the Itô isometry. -/
def adaptedChaosItoIntegral : AdaptedChaosTests →ₗᵢ[ℝ] Lp ℝ 2 whiteNoiseLaw :=
  orthogonalFamily_orderedWienerIntegral_succ.linearIsometry

theorem adaptedChaosItoIntegral_apply (f : AdaptedChaosTests) :
    adaptedChaosItoIntegral f = ∑' n, orderedWienerIntegral (n + 1) (f n) := by
  unfold adaptedChaosItoIntegral OrthogonalFamily.linearIsometry
  rfl

theorem hasSum_adaptedChaosItoIntegral (f : AdaptedChaosTests) :
    HasSum (fun n ↦ orderedWienerIntegral (n + 1) (f n)) (adaptedChaosItoIntegral f) := by
  rw [adaptedChaosItoIntegral_apply]
  exact (orthogonalFamily_orderedWienerIntegral_succ.summable_of_lp f).hasSum

theorem measurePreserving_finOne_const :
    MeasurePreserving (fun z : ℝ × ℝ ↦ (fun _ : Fin 1 ↦ z)) volume volume := by
  exact (volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ × ℝ)).symm
    (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ × ℝ))

/-- Order-one integration agrees with the linear white-noise integral. -/
theorem orderedWienerIntegral_one (f : OrderedWienerTests 1) :
    orderedWienerIntegral 1 f =
      whiteNoiseIntegral (Lp.compMeasurePreserving _ measurePreserving_finOne_const f.val) := by
  let E := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ _ measurePreserving_finOne_const
  let L := (orderedWienerIntegral 1).toContinuousLinearMap
  let R := whiteNoiseIntegral.toContinuousLinearMap.comp
    (E.toContinuousLinearMap.comp (OrderedWienerTests 1).subtypeL)
  have hLR : L = R := by
    apply orderedWienerTests_continuousLinearMap_ext
    intro F
    change orderedWienerIntegral 1 ⟨F.tensor, F.tensor_mem_orderedWienerTests⟩ =
      whiteNoiseIntegral (E F.tensor)
    have hF : E F.tensor = (F.2 0).val := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving F.tensor measurePreserving_finOne_const,
        measurePreserving_finOne_const.quasiMeasurePreserving.ae_eq_comp (coeFn_slabTensor F.2)] with z h₁ h₂
      rw [show E F.tensor z = _ from h₁]
      change F.tensor (fun _ ↦ z) = (F.2 0).val z
      rw [show F.tensor (fun _ ↦ z) = _ from h₂]
      exact Fin.prod_univ_one _
    rw [hF, orderedWienerIntegral_tensor]
    apply Lp.ext
    filter_upwards [coeFn_elementaryWienerL2 F.2 F.1.pairwiseDisjoint_slabs,
      coeFn_whiteNoiseIntegral (F.2 0).val] with ω h₁ h₂
    rw [show F.integral ω = _ from h₁, h₂, elementaryWiener, Fin.prod_univ_one]
  exact DFunLike.congr_fun hLR f

/-- On an adapted product with one final deterministic noise test, the
coefficient integral is the ordinary product of the past random variable with
the future white-noise increment. -/
theorem orderedIto_splice_one {n : ℕ} (r : ℝ)
    (F : OrderedWienerTestsWithin n (timesBefore r)) (G : OrderedWienerTestsWithin 1 (timesAfter r)) :
    ⇑(orderedWienerIntegral (n + 1) (orderedSplice r F G)) =ᵐ[whiteNoiseLaw] fun ω ↦
      (restrictedOrderedWienerIntegral (measurableSet_timesBefore r) F).val ω *
        whiteNoiseIntegral (Lp.compMeasurePreserving _ measurePreserving_finOne_const G.val) ω := by
  rw [orderedWienerIntegral_splice]
  have h := coeFn_independentNoiseProduct (disjoint_timesBefore_timesAfter r)
    (restrictedOrderedWienerIntegral (measurableSet_timesBefore r) F)
    (restrictedOrderedWienerIntegral (measurableSet_timesAfter r) G)
  have hG : (restrictedOrderedWienerIntegral (measurableSet_timesAfter r) G).val =
      whiteNoiseIntegral (Lp.compMeasurePreserving _ measurePreserving_finOne_const G.val) :=
    orderedWienerIntegral_one ⟨G.val, supportedL2_mono volume
      (orderedSimplexWithin_subset 1 (timesAfter r)) G.property⟩
  simpa only [hG] using h

end HalfSpaceKPZ

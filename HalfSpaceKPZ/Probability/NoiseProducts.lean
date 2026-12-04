module

public import HalfSpaceKPZ.Probability.WienerRestriction
public import HalfSpaceKPZ.Probability.L2Tensor

/-! # Products of functions of independent restrictions of white noise -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Set

namespace HalfSpaceKPZ

variable {A B : Set (ℝ × ℝ)}

theorem indepFun_noiseRestriction (hAB : Disjoint A B) :
    IndepFun (noiseRestriction A) (noiseRestriction B) whiteNoiseLaw := by
  let S : Bool → Set (ℝ × ℝ) := fun b ↦ if b then A else B
  have hS : Pairwise (fun i j ↦ Disjoint (S i) (S j)) := by
    intro i j hij
    cases i <;> cases j <;> simp_all [S, hAB.symm]
  exact (iIndepFun_whiteNoise_of_disjoint S hS).indepFun (i := true) (j := false) (by decide)

theorem measurePreserving_prod_noiseRestriction (hAB : Disjoint A B) :
    MeasurePreserving (fun ω ↦ (noiseRestriction A ω, noiseRestriction B ω)) whiteNoiseLaw
      ((restrictedNoiseLaw A).prod (restrictedNoiseLaw B)) :=
  ⟨(measurable_noiseRestriction A).prodMk (measurable_noiseRestriction B),
    (indepFun_noiseRestriction hAB).map_prod_eq_prod_map_map
      (measurable_noiseRestriction A).aemeasurable (measurable_noiseRestriction B).aemeasurable⟩

/-- The inverse of the isometric lift, on random variables which depend only on
one noise restriction. -/
def unliftRestrictedNoise (A : Set (ℝ × ℝ)) :
    restrictedNoiseL2 A ≃ₗᵢ[ℝ] Lp ℝ 2 (restrictedNoiseLaw A) :=
  (liftRestrictedNoise A).equivRange.symm

theorem liftRestrictedNoise_unlift (A : Set (ℝ × ℝ)) (X : restrictedNoiseL2 A) :
    liftRestrictedNoise A (unliftRestrictedNoise A X) = X.val := by
  exact congrArg Subtype.val ((liftRestrictedNoise A).equivRange.apply_symm_apply X)

/-- Pointwise multiplication is continuous into (L²) on two independent
subspaces of the noise. -/
def independentNoiseProduct (hAB : Disjoint A B) :
    restrictedNoiseL2 A →L[ℝ] restrictedNoiseL2 B →L[ℝ] Lp ℝ 2 whiteNoiseLaw :=
  let P := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ _
    (measurePreserving_prod_noiseRestriction hAB)).toContinuousLinearMap
  (ContinuousLinearMap.compL ℝ _ _ _ P).comp (l2TensorCLM.bilinearComp
    (unliftRestrictedNoise A).toContinuousLinearEquiv.toContinuousLinearMap
    (unliftRestrictedNoise B).toContinuousLinearEquiv.toContinuousLinearMap)

private theorem independentNoiseProduct_eq (hAB : Disjoint A B)
    (F : restrictedNoiseL2 A) (G : restrictedNoiseL2 B) :
    independentNoiseProduct hAB F G =
      Lp.compMeasurePreserving _ (measurePreserving_prod_noiseRestriction hAB)
        (l2Tensor (unliftRestrictedNoise A F) (unliftRestrictedNoise B G)) := by
  rw [independentNoiseProduct, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.bilinearComp_apply, l2TensorCLM_apply]
  rfl

theorem norm_independentNoiseProduct (hAB : Disjoint A B)
    (F : restrictedNoiseL2 A) (G : restrictedNoiseL2 B) :
    ‖independentNoiseProduct hAB F G‖ = ‖F‖ * ‖G‖ := by
  rw [independentNoiseProduct_eq, Lp.norm_compMeasurePreserving, norm_l2Tensor,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

theorem coeFn_independentNoiseProduct (hAB : Disjoint A B)
    (F : restrictedNoiseL2 A) (G : restrictedNoiseL2 B) :
    ⇑(independentNoiseProduct hAB F G) =ᵐ[whiteNoiseLaw] fun ω ↦ F.val ω * G.val ω := by
  let f := unliftRestrictedNoise A F
  let g := unliftRestrictedNoise B G
  have hF : ⇑F.val =ᵐ[whiteNoiseLaw] ⇑f ∘ noiseRestriction A := by
    rw [← liftRestrictedNoise_unlift A F]
    exact coeFn_liftRestrictedNoise A f
  have hG : ⇑G.val =ᵐ[whiteNoiseLaw] ⇑g ∘ noiseRestriction B := by
    rw [← liftRestrictedNoise_unlift B G]
    exact coeFn_liftRestrictedNoise B g
  rw [independentNoiseProduct_eq]
  filter_upwards [hF, hG, Lp.coeFn_compMeasurePreserving (l2Tensor f g)
    (measurePreserving_prod_noiseRestriction hAB),
    (measurePreserving_prod_noiseRestriction hAB).quasiMeasurePreserving.ae_eq_comp (coeFn_l2Tensor f g)]
    with ω hF hG hP hT
  exact hP.trans (hT.trans (congrArg₂ (· * ·) hF.symm hG.symm))

end HalfSpaceKPZ

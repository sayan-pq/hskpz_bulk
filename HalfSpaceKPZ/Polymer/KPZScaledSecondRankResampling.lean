module

public import HalfSpaceKPZ.Polymer.KPZRankedHardGibbsLimit
public import HalfSpaceKPZ.Probability.BrownianSoftTwoWallDisintegration
import HalfSpaceKPZ.Probability.ConditionedProductSections
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # Scalar second-rank Gibbs resampling conditional on the top path -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- Keep the two-line exterior and the whole compact top curve. -/
abbrev KPZScaledSecondRankExterior (a : ℝ) (T : ℝ≥0) :=
  OYSpatialTopBlockPrefixExterior 1 0 a T × C(Iic T,ℝ)

/-- The exact upper and lower neighbors and pinned second-rank endpoints. -/
@[expose] def kpzScaledSecondTwoWallParameters (a : ℝ) (T : ℝ≥0)
    (p : KPZScaledSecondRankExterior a T) : BrownianSoftCompactTwoWallData T :=
  let d := oySpatialPrefixParameters 1 0 a T p.1
  ((d.1.1 1,d.1.2 1),p.2,d.2)

theorem measurable_kpzScaledSecondTwoWallParameters (a : ℝ) (T : ℝ≥0) :
    Measurable (kpzScaledSecondTwoWallParameters a T) := by
  let P := oySpatialPrefixParameters 1 0 a T
  have m := (continuous_oySpatialPrefixParameters 1 0 a T).measurable.comp
    (measurable_fst : Measurable (Prod.fst : KPZScaledSecondRankExterior a T → _))
  exact (((measurable_pi_apply 1).comp m.fst.fst).prodMk ((measurable_pi_apply 1).comp m.fst.snd)).prodMk
    (measurable_snd.prodMk m.snd)

@[expose] def kpzScaledSecondRankExteriorReadout (a : ℝ) (T : ℝ≥0) (f : ℕ → C(ℝ,ℝ)) :
    KPZScaledSecondRankExterior a T :=
  (oySpatialTopBlockPrefixExterior 1 0 a T f,oySpatialTopBlockWindow 1 a T f 0)

theorem measurable_kpzScaledSecondRankExteriorReadout (a : ℝ) (T : ℝ≥0) :
    Measurable (kpzScaledSecondRankExteriorReadout a T) :=
  (continuous_oySpatialTopBlockPrefixExterior 1 0 a T).measurable.prodMk
    ((measurable_pi_apply 0).comp (continuous_oySpatialTopBlockWindow 1 a T).measurable)

/-- The scalar second-curve Gibbs kernel with the observed first and third walls. -/
def kpzScaledSecondRankSoftKernel (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0) :
    Kernel (KPZScaledSecondRankExterior a T) C(Iic T,ℝ) :=
  (brownianSoftCompactTwoWallKernel (Real.sqrt 2) hT (scaledPrefactorExponentialBridgeHamiltonian 2 c)).comap
    (kpzScaledSecondTwoWallParameters a T) (measurable_kpzScaledSecondTwoWallParameters a T)

theorem kpzScaledSecondRankSoftKernel_apply (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0)
    (p : KPZScaledSecondRankExterior a T) :
    kpzScaledSecondRankSoftKernel a hT c p =
      brownianSoftCompactTwoWallKernel (Real.sqrt 2) hT
        (scaledPrefactorExponentialBridgeHamiltonian 2 c) (kpzScaledSecondTwoWallParameters a T p) := by
  rw [kpzScaledSecondRankSoftKernel,Kernel.comap_apply]

instance (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0) :
    IsMarkovKernel (kpzScaledSecondRankSoftKernel a hT c) := by
  let _ := isMarkovKernel_brownianSoftCompactTwoWallKernel (Real.sqrt 2) hT
    (scaledPrefactorExponentialBridgeHamiltonian 2 c)
    (scaledPrefactorExponentialBridgeHamiltonian_nonneg (by norm_num) c)
  unfold kpzScaledSecondRankSoftKernel
  infer_instance

/-- The top-two soft Gibbs identity implies exact scalar conditional resampling
of rank two, given its exterior and the entire top path on the window. -/
theorem kpzScaledSecondRank_resampling_of_topTwo
    {μ : Measure (ℕ → C(ℝ,ℝ))} [IsProbabilityMeasure μ]
    (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0)
    (h : let E := oySpatialTopBlockPrefixExterior 1 0 a T
      μ.map (fun f ↦ (E f,oySpatialTopBlockWindow 1 a T f)) =
        (μ.map E).compProd (kpzScaledSoftPrefixKernel 1 0 a hT c)) :
    let E := kpzScaledSecondRankExteriorReadout a T
    μ.map (fun f ↦ (E f,oySpatialTopBlockWindow 1 a T f 1)) =
      (μ.map E).compProd (kpzScaledSecondRankSoftKernel a hT c) := by
  let E := oySpatialTopBlockPrefixExterior 1 0 a T
  let I := oySpatialTopBlockWindow 1 a T
  let Q (p : Fin 2 → C(Iic T,ℝ)) := (p 0,p 1)
  let F := kpzScaledSoftPrefixKernel 1 0 a hT c
  let G := F.map Q
  let K := kpzScaledSecondRankSoftKernel a hT c
  let d := oySpatialPrefixParameters 1 0 a T
  let H := scaledPrefactorExponentialBridgeHamiltonian 2 c
  have hH : ∀ x, 0 ≤ H x := scaledPrefactorExponentialBridgeHamiltonian_nonneg (by norm_num) c
  have mQ : Measurable Q := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  let _ : IsMarkovKernel G := Kernel.IsMarkovKernel.map _ mQ
  have hPoint (p : OYSpatialTopBlockPrefixExterior 1 0 a T) :
      G p = (G p).fst ⊗ₘ Kernel.sectR K p := by
    let J (u : C(Iic T,ℝ)) : BrownianSoftCompactTwoWallData T := (((d p).1.1 1,(d p).1.2 1),u,(d p).2)
    have mJ : Measurable J := measurable_const.prodMk (measurable_id.prodMk measurable_const)
    have hK : Kernel.sectR K p = (brownianSoftCompactTwoWallKernel (Real.sqrt 2) hT H).comap J mJ := by
      ext u : 1
      rw [Kernel.sectR_apply,Kernel.comap_apply,kpzScaledSecondRankSoftKernel_apply]
      rfl
    have hG : G p = (brownianSoftNearestLowerCompactKernel 1 (Real.sqrt 2) hT H (d p)).map Q := by
      unfold G F
      rw [Kernel.map_apply _ mQ,kpzScaledSoftPrefixKernel_apply]
    rw [hG,hK]
    exact brownianSoftTwoLineCompactLaw_bottom_conditional (Real.sqrt 2) hT H hH (d p)
  have hLaw : ((μ.map E) ⊗ₘ G).map MeasurableEquiv.prodAssoc.symm =
      (((μ.map E) ⊗ₘ G).map MeasurableEquiv.prodAssoc.symm).fst ⊗ₘ K :=
    compProd_assoc_of_ae_fiber_sections (μ.map E) G K (ae_of_all _ hPoint)
  let J (p : OYSpatialTopBlockPrefixExterior 1 0 a T × (Fin 2 → C(Iic T,ℝ))) :=
    ((p.1,p.2 0),p.2 1)
  have mE := (continuous_oySpatialTopBlockPrefixExterior 1 0 a T).measurable
  have mI := (continuous_oySpatialTopBlockWindow 1 a T).measurable
  have hJ : J = MeasurableEquiv.prodAssoc.symm ∘ Prod.map id Q := rfl
  have mJ : Measurable J := by
    rw [hJ]
    exact MeasurableEquiv.prodAssoc.symm.measurable.comp (measurable_id.prodMap mQ)
  have hMap : ((μ.map E) ⊗ₘ G).map MeasurableEquiv.prodAssoc.symm = μ.map
      (fun f ↦ (kpzScaledSecondRankExteriorReadout a T f,I f 1)) := by
    unfold G
    rw [Measure.compProd_map mQ,Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      (measurable_id.prodMap mQ),← hJ,← h]
    rw [Measure.map_map mJ (mE.prodMk mI)]
    rfl
  have hFst : (μ.map (fun f ↦ (kpzScaledSecondRankExteriorReadout a T f,I f 1))).fst =
      μ.map (kpzScaledSecondRankExteriorReadout a T) :=
    Measure.fst_map_prodMk (measurable_kpzScaledSecondRankExteriorReadout a T)
      ((measurable_pi_apply 1).comp mI)
  rw [hMap,hFst] at hLaw
  exact hLaw

end HalfSpaceKPZ.Polymer

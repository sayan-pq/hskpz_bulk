module

public import HalfSpaceKPZ.Polymer.KPZRankedHardGibbsLimit
public import HalfSpaceKPZ.Probability.BrownianSoftBottomDisintegration
import HalfSpaceKPZ.Probability.ConditionedProductSections
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # Exact scalar soft Gibbs resampling at any non-top rank -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- Keep the exterior of the first `m+2` curves and the entire upper `m+1`
paths on the window. The remaining curve has zero-based rank `m+1`. -/
abbrev KPZScaledBottomRankExterior (m k : ℕ) (a : ℝ) (T : ℝ≥0) :=
  OYSpatialTopBlockPrefixExterior (m+1) k a T × (Fin (m+1) → C(Iic T,ℝ))

@[expose] def kpzScaledBottomTwoWallParameters (m k : ℕ) (a : ℝ) (T : ℝ≥0)
    (p : KPZScaledBottomRankExterior m k a T) : BrownianSoftCompactTwoWallData T :=
  brownianSoftCompactBottomParameters m T (oySpatialPrefixParameters (m+1) k a T p.1) p.2

theorem measurable_kpzScaledBottomTwoWallParameters (m k : ℕ) (a : ℝ) (T : ℝ≥0) :
    Measurable (kpzScaledBottomTwoWallParameters m k a T) := by
  let E := KPZScaledBottomRankExterior m k a T
  have m := (continuous_oySpatialPrefixParameters (m+1) k a T).measurable.comp
    (measurable_fst : Measurable (Prod.fst : E → _))
  exact (((measurable_pi_apply _).comp m.fst.fst).prodMk ((measurable_pi_apply _).comp m.fst.snd)).prodMk
    (((measurable_pi_apply _).comp measurable_snd).prodMk m.snd)

@[expose] def kpzScaledBottomRankExteriorReadout (m k : ℕ) (a : ℝ) (T : ℝ≥0) (f : ℕ → C(ℝ,ℝ)) :
    KPZScaledBottomRankExterior m k a T :=
  (oySpatialTopBlockPrefixExterior (m+1) k a T f,Fin.init (oySpatialTopBlockWindow (m+1) a T f))

theorem measurable_kpzScaledBottomRankExteriorReadout (m k : ℕ) (a : ℝ) (T : ℝ≥0) :
    Measurable (kpzScaledBottomRankExteriorReadout m k a T) :=
  (continuous_oySpatialTopBlockPrefixExterior _ _ _ _).measurable.prodMk
    (Measurable.of_eval fun (i : Fin (m+1)) ↦ ((measurable_pi_apply i.castSucc).comp
      (continuous_oySpatialTopBlockWindow _ _ _).measurable))

/-- The scalar KPZ bridge kernel for the bottom of the chosen prefix. -/
def kpzScaledBottomRankSoftKernel (m k : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0) :
    Kernel (KPZScaledBottomRankExterior m k a T) C(Iic T,ℝ) :=
  (brownianSoftCompactTwoWallKernel (Real.sqrt 2) hT (scaledPrefactorExponentialBridgeHamiltonian 2 c)).comap
    (kpzScaledBottomTwoWallParameters m k a T) (measurable_kpzScaledBottomTwoWallParameters m k a T)

theorem kpzScaledBottomRankSoftKernel_apply (m k : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0)
    (p : KPZScaledBottomRankExterior m k a T) :
    kpzScaledBottomRankSoftKernel m k a hT c p = brownianSoftCompactTwoWallKernel (Real.sqrt 2) hT
      (scaledPrefactorExponentialBridgeHamiltonian 2 c) (kpzScaledBottomTwoWallParameters m k a T p) := by
  rw [kpzScaledBottomRankSoftKernel,Kernel.comap_apply]

instance instIsMarkovKernelKPZScaledBottomRankSoftKernel
    (m k : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0) :
    IsMarkovKernel (kpzScaledBottomRankSoftKernel m k a hT c) := by
  let _ := isMarkovKernel_brownianSoftCompactTwoWallKernel (Real.sqrt 2) hT
    (scaledPrefactorExponentialBridgeHamiltonian 2 c)
    (scaledPrefactorExponentialBridgeHamiltonian_nonneg (by norm_num) c)
  unfold kpzScaledBottomRankSoftKernel
  infer_instance

/-- A prefix soft Gibbs law gives the exact scalar two-wall redraw at its
bottom rank, conditional on the observed upper paths and the exterior. -/
theorem kpzScaledBottomRank_resampling_of_prefix {μ : Measure (ℕ → C(ℝ,ℝ))} [IsProbabilityMeasure μ]
    (m k : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0)
    (h : let E := oySpatialTopBlockPrefixExterior (m+1) k a T
      μ.map (fun f ↦ (E f,oySpatialTopBlockWindow (m+1) a T f)) =
        (μ.map E).compProd (kpzScaledSoftPrefixKernel (m+1) k a hT c)) :
    let E := kpzScaledBottomRankExteriorReadout m k a T
    μ.map (fun f ↦ (E f,oySpatialTopBlockWindow (m+1) a T f (Fin.last (m+1)))) =
      (μ.map E).compProd (kpzScaledBottomRankSoftKernel m k a hT c) := by
  let E := oySpatialTopBlockPrefixExterior (m+1) k a T
  let I := oySpatialTopBlockWindow (m+1) a T
  let Q (p : Fin (m+2) → C(Iic T,ℝ)) := (Fin.init p,p (Fin.last (m+1)))
  let F := kpzScaledSoftPrefixKernel (m+1) k a hT c
  let G := F.map Q
  let K := kpzScaledBottomRankSoftKernel m k a hT c
  let d := oySpatialPrefixParameters (m+1) k a T
  let H := scaledPrefactorExponentialBridgeHamiltonian 2 c
  have hH : ∀ x, 0 ≤ H x := scaledPrefactorExponentialBridgeHamiltonian_nonneg (by norm_num) c
  have mQ : Measurable Q :=
    (Measurable.of_eval fun (i : Fin (m+1)) ↦ measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply _)
  let _ : IsMarkovKernel G := Kernel.IsMarkovKernel.map _ mQ
  have hPoint (p : OYSpatialTopBlockPrefixExterior (m+1) k a T) :
      G p = (G p).fst ⊗ₘ Kernel.sectR K p := by
    let J := brownianSoftCompactBottomParameters m T (d p)
    have mJ := measurable_brownianSoftCompactBottomParameters m T (d p)
    have hK : Kernel.sectR K p = (brownianSoftCompactTwoWallKernel (Real.sqrt 2) hT H).comap J mJ := by
      ext u : 1
      rw [Kernel.sectR_apply,Kernel.comap_apply,kpzScaledBottomRankSoftKernel_apply]
      rfl
    have hG : G p = (brownianSoftNearestLowerCompactKernel (m+1) (Real.sqrt 2) hT H (d p)).map Q := by
      unfold G F
      rw [Kernel.map_apply _ mQ,kpzScaledSoftPrefixKernel_apply]
    rw [hG,hK]
    exact brownianSoftCompactLaw_bottom_conditional m (Real.sqrt 2) hT H hH (d p)
  have hLaw : ((μ.map E) ⊗ₘ G).map MeasurableEquiv.prodAssoc.symm =
      (((μ.map E) ⊗ₘ G).map MeasurableEquiv.prodAssoc.symm).fst ⊗ₘ K :=
    compProd_assoc_of_ae_fiber_sections (μ.map E) G K (ae_of_all _ hPoint)
  let J (p : OYSpatialTopBlockPrefixExterior (m+1) k a T × (Fin (m+2) → C(Iic T,ℝ))) :=
    ((p.1,Fin.init p.2),p.2 (Fin.last (m+1)))
  have mE := (continuous_oySpatialTopBlockPrefixExterior (m+1) k a T).measurable
  have mI := (continuous_oySpatialTopBlockWindow (m+1) a T).measurable
  have hJ : J = MeasurableEquiv.prodAssoc.symm ∘ Prod.map id Q := rfl
  have mJ : Measurable J := by
    rw [hJ]
    exact MeasurableEquiv.prodAssoc.symm.measurable.comp (measurable_id.prodMap mQ)
  have hMap : ((μ.map E) ⊗ₘ G).map MeasurableEquiv.prodAssoc.symm = μ.map
      (fun f ↦ (kpzScaledBottomRankExteriorReadout m k a T f,I f (Fin.last (m+1)))) := by
    unfold G
    rw [Measure.compProd_map mQ,Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      (measurable_id.prodMap mQ),← hJ,← h]
    rw [Measure.map_map mJ (mE.prodMk mI)]
    rfl
  have hFst : (μ.map (fun f ↦ (kpzScaledBottomRankExteriorReadout m k a T f,I f (Fin.last (m+1))))).fst =
      μ.map (kpzScaledBottomRankExteriorReadout m k a T) :=
    Measure.fst_map_prodMk (measurable_kpzScaledBottomRankExteriorReadout m k a T)
      ((measurable_pi_apply _).comp mI)
  rw [hMap,hFst] at hLaw
  exact hLaw

end HalfSpaceKPZ.Polymer

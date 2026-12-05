module

public import HalfSpaceKPZ.Polymer.HermiteTopBlockPhysicalReadout

/-! # Transporting the full physical Hermite window identity to the edge -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace
local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

/-- A physical whole-window OU conditional identity entails the
parabolic top-block conditional identity with the exact prefix exterior. -/
theorem map_hermitePhysicalPrefixParabolic_topBlockGibbs
    (m k n : ℕ) (hn : m+1+k ≤ n) (a : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (μ : Measure C(Fin (n+1) × ℝ,ℝ)) [IsFiniteMeasure μ]
    (hEnds : let A := hermiteEdgePhysicalLeft n a
      let S := hermiteEdgePhysicalDuration n T
      ∀ᵐ v ∂μ.map (finiteRankOutside (n+1) A S),
        StrictAnti (ouWindowEndpoints (n+1) A S v).1 ∧ StrictAnti (ouWindowEndpoints (n+1) A S v).2)
    (hOut : let A := hermiteEdgePhysicalLeft n a
      let S := hermiteEdgePhysicalDuration n T
      μ.map (fun f ↦ (finiteRankOutside (n+1) A S f,finiteRankWindow (n+1) A S f)) =
        (μ.map (finiteRankOutside (n+1) A S)) ⊗ₘ
          finiteRankOUWindowKernel (n+1) A (hermiteEdgePhysicalDuration_pos hT n)) :
    let ν := μ.map (hermitePhysicalPrefixParabolic (m+1+k) n hn)
    let E := finiteRankTopBlockExterior m k a T
    let I := finiteRankTopBlockWindow m k a T
    ν.map (fun f ↦ (E f,I f)) =
      (ν.map E) ⊗ₘ hermiteTopBlockPrefixBridgeKernel m k a T hT n := by
  intro ν E I
  let A := hermiteEdgePhysicalLeft n a
  let S := hermiteEdgePhysicalDuration n T
  let R₁ := finiteRankOutside (n+1) A S
  let R₂ := finiteRankWindow (n+1) A S
  let R (f : C(Fin (n+1) × ℝ,ℝ)) := (R₁ f,R₂ f)
  let outerLaw := μ.map R₁
  let K := finiteRankOUWindowKernel (n+1) A (hermiteEdgePhysicalDuration_pos hT n)
  let L := hermiteTopBlockPrefixBridgeKernel m k a T hT n
  let E' (q : FiniteRankOutside (n+1) A S × FiniteRankWindow (n+1) S) :=
    hermitePhysicalPrefixExterior m k n hn a T q.1 q.2
  let I' := hermitePhysicalTopBlockWindow m n (by omega) a T
  let G := hermitePhysicalPrefixParabolic (m+1+k) n hn
  have mR : Measurable R :=
    (measurable_finiteRankOutside _ _ _).prodMk (measurable_finiteRankWindow _ _ _)
  have mG : Measurable G := measurable_hermitePhysicalPrefixParabolic _ _ _
  have mE : Measurable E := (continuous_finiteRankTopBlockExterior m k a T).measurable
  have mI : Measurable I := (continuous_finiteRankTopBlockWindow m k a T).measurable
  have mE' : Measurable E' := measurable_hermitePhysicalPrefixExterior m k n hn a T
  have mI' : Measurable I' := measurable_hermitePhysicalTopBlockWindow m n (by omega) a T
  have hSec : ∀ᵐ v ∂outerLaw, (K v).map (fun w ↦ (E' (v,w),I' w)) = ((K v).map (fun w ↦ E' (v,w))) ⊗ₘ L := by
    have hEnds' : ∀ᵐ v ∂outerLaw,
        StrictAnti (ouWindowEndpoints (n+1) A S v).1 ∧ StrictAnti (ouWindowEndpoints (n+1) A S v).2 := hEnds
    filter_upwards [hEnds'] with v hv
    exact map_finiteRankOUWindowKernel_hermiteTopBlock m k n hn a hT v hv.1 hv.2
  have hh := map_compProd_eq_compProd_of_map_sections outerLaw K L E' I' mE' mI' hSec
  have hOut' : μ.map R = outerLaw ⊗ₘ K := hOut
  have hEE : E' ∘ R = E ∘ G := funext (hermitePhysicalPrefixExterior_readouts m k n hn a T)
  have hII : I' ∘ R₂ = I ∘ G := funext (hermitePhysicalTopBlockWindow_readouts m k n hn a T)
  have mPair : Measurable (fun q : FiniteRankOutside (n+1) A S × FiniteRankWindow (n+1) S ↦
      (E' q,I' q.2)) := mE'.prodMk (mI'.comp measurable_snd)
  rw [← hOut',Measure.map_map mPair mR,Measure.map_map mE' mR,hEE] at hh
  have hPair : (fun q : FiniteRankOutside (n+1) A S × FiniteRankWindow (n+1) S ↦ (E' q,I' q.2)) ∘ R =
      (fun f ↦ (E f,I f)) ∘ G := by
    funext f
    exact Prod.ext (congrFun hEE f) (congrFun hII f)
  rw [hPair] at hh
  change (μ.map G).map (fun f ↦ (E f,I f)) = ((μ.map G).map E) ⊗ₘ L
  rw [Measure.map_map (mE.prodMk mI) mG,Measure.map_map mE mG]
  exact hh

end HalfSpaceKPZ.Polymer

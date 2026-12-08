import AHPortCompat
import SixVertexJams.BrownianBridgeCutLaw
import SixVertexJams.BridgeNonintersection
import SixVertexJams.FiniteProductSplit

/-!
# Independence of the centered interior of a family of Brownian bridges
-/

namespace SixVertexJams.Dyson

open Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

open SixVertexJams.Brownian

abbrev ExteriorBridgeFamily (n : ℕ) := Fin n → UnitPath × UnitPath

def bridgeFamilyExterior {n : ℕ} (a b : UnitTime) (p : BridgeFamily n) : ExteriorBridgeFamily n :=
  fun i => bridgeCutExterior a b (p i)

def bridgeFamilyResidual {n : ℕ} (a b : UnitTime) (hab : a ≤ b) (p : BridgeFamily n) : BridgeFamily n :=
  fun i => bridgeCutResidual a b hab (p i)

def bridgeFamilyInterior {n : ℕ} (a b : UnitTime) (hab : a ≤ b) (p : BridgeFamily n) : BridgeFamily n :=
  fun i => bridgeCutPath a b hab (p i)

theorem continuous_bridgeFamilyExterior {n : ℕ} (a b : UnitTime) :
    Continuous (@bridgeFamilyExterior n a b) :=
  continuous_pi fun i => (continuous_bridgeCutExterior a b).comp (continuous_apply i)

theorem continuous_bridgeFamilyResidual {n : ℕ} (a b : UnitTime) (hab : a ≤ b) :
    Continuous (@bridgeFamilyResidual n a b hab) :=
  continuous_pi fun i => (continuous_bridgeCutResidual a b hab).comp (continuous_apply i)

theorem continuous_bridgeFamilyInterior {n : ℕ} (a b : UnitTime) (hab : a ≤ b) :
    Continuous (@bridgeFamilyInterior n a b hab) :=
  continuous_pi fun i => (continuous_bridgeCutPath a b hab).comp (continuous_apply i)

def scaledCenteredBridgeFamily (n : ℕ) (d : ℝ) : Measure (BridgeFamily n) :=
  Measure.pi (fun _ => brownianUnitBridgeMeasure.map (fun p : UnitPath => Real.sqrt d • p))

instance (n : ℕ) (d : ℝ) : IsProbabilityMeasure (scaledCenteredBridgeFamily n d) := by
  have hS : Measurable (fun p : UnitPath => Real.sqrt d • p) := by fun_prop
  haveI : IsProbabilityMeasure (brownianUnitBridgeMeasure.map (fun p : UnitPath => Real.sqrt d • p)) :=
    Measure.isProbabilityMeasure_map hS.aemeasurable
  unfold scaledCenteredBridgeFamily
  infer_instance

theorem independentUnitBridges_cut_law {n : ℕ} (x y : Fin n → ℝ) (a b : UnitTime) (hab : a ≤ b) :
    (independentUnitBridges x y).map (fun p => (bridgeFamilyExterior a b p, bridgeFamilyResidual a b hab p)) =
      ((independentUnitBridges x y).map (bridgeFamilyExterior a b)).prod
        (scaledCenteredBridgeFamily n ((b : ℝ) - a)) := by
  let μ (i : Fin n) := brownianUnitBridgeFromTo (x i) (y i)
  let O := bridgeCutExterior a b
  let R := bridgeCutResidual a b hab
  let C (p : UnitPath) := (O p, R p)
  let θ := brownianUnitBridgeMeasure.map (fun p : UnitPath => Real.sqrt ((b : ℝ) - a) • p)
  have hO : Measurable O := (continuous_bridgeCutExterior a b).measurable
  have hR : Measurable R := (continuous_bridgeCutResidual a b hab).measurable
  have hC : Measurable C := hO.prodMk hR
  have hS : Measurable (fun p : UnitPath => Real.sqrt ((b : ℝ) - a) • p) := by fun_prop
  letI (i : Fin n) : IsProbabilityMeasure (μ i) := by unfold μ; infer_instance
  letI (i : Fin n) : IsProbabilityMeasure ((μ i).map O) := Measure.isProbabilityMeasure_map hO.aemeasurable
  letI (i : Fin n) : IsProbabilityMeasure ((μ i).map C) := Measure.isProbabilityMeasure_map hC.aemeasurable
  letI : IsProbabilityMeasure θ := Measure.isProbabilityMeasure_map hS.aemeasurable
  let G (z : Fin n → (UnitPath × UnitPath) × UnitPath) :=
    ((fun i => (z i).1), fun i => (z i).2)
  let Cn (f : BridgeFamily n) (i : Fin n) := C (f i)
  have hG : Measurable G :=
    (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i))
  have hCn : Measurable Cn :=
    Measurable.of_eval fun i => hC.comp (measurable_pi_apply i)
  change (Measure.pi μ).map (G ∘ Cn) = ((Measure.pi μ).map (fun f i => O (f i))).prod _
  rw [← Measure.map_map hG hCn,
    Measure.pi_map_pi (f := fun _ : Fin n => O) (fun _ => hO.aemeasurable)]
  change ((Measure.pi μ).map (fun f i => C (f i))).map G = _
  rw [Measure.pi_map_pi (f := fun _ : Fin n => C) (fun _ => hC.aemeasurable)]
  have hCut (i : Fin n) : (μ i).map C = ((μ i).map O).prod θ :=
    brownianUnitBridgeFromTo_cut_law a b hab _ _
  simp only [hCut]
  exact map_pi_prod_split (fun i => (μ i).map O) (fun _ => θ)

def exteriorLeftEndpoint {n : ℕ} (o : ExteriorBridgeFamily n) (i : Fin n) : ℝ :=
  (o i).1 unitTimeOne

def exteriorRightEndpoint {n : ℕ} (o : ExteriorBridgeFamily n) (i : Fin n) : ℝ :=
  (o i).2 unitTimeZero

def reconstructBridgeInterior {n : ℕ} (o : ExteriorBridgeFamily n) (r : BridgeFamily n) : BridgeFamily n :=
  fun i => unitChord (exteriorLeftEndpoint o i) (exteriorRightEndpoint o i) + r i

theorem continuous_reconstructBridgeInterior {n : ℕ} :
    Continuous (fun p : ExteriorBridgeFamily n × BridgeFamily n => reconstructBridgeInterior p.1 p.2) := by
  apply continuous_pi
  intro i
  have hL : Continuous (fun p : ExteriorBridgeFamily n × BridgeFamily n => exteriorLeftEndpoint p.1 i) :=
    (continuous_eval_const (x := unitTimeOne)).comp (continuous_fst.comp ((continuous_apply i).comp continuous_fst))
  have hR : Continuous (fun p : ExteriorBridgeFamily n × BridgeFamily n => exteriorRightEndpoint p.1 i) :=
    (continuous_eval_const (x := unitTimeZero)).comp (continuous_snd.comp ((continuous_apply i).comp continuous_fst))
  exact (continuous_unitChord.comp (hL.prodMk hR)).add ((continuous_apply i).comp continuous_snd)

theorem bridgeFamilyInterior_eq_reconstruct {n : ℕ} (a b : UnitTime) (hab : a ≤ b) (p : BridgeFamily n) :
    bridgeFamilyInterior a b hab p =
      reconstructBridgeInterior (bridgeFamilyExterior a b p) (bridgeFamilyResidual a b hab p) := by
  funext i
  have hL : exteriorLeftEndpoint (bridgeFamilyExterior a b p) i = p i a := by
    change p i (bridgeCutTime unitTimeZero a _ unitTimeOne) = p i a
    exact congrArg (p i) (bridgeCutTime_one unitTimeZero a (show unitTimeZero ≤ a from a.2.1))
  have hR : exteriorRightEndpoint (bridgeFamilyExterior a b p) i = p i b := by
    change p i (bridgeCutTime b unitTimeOne _ unitTimeZero) = p i b
    exact congrArg (p i) (bridgeCutTime_zero b unitTimeOne (show b ≤ unitTimeOne from b.2.2))
  simp [reconstructBridgeInterior, bridgeFamilyResidual, bridgeCutResidual, hL, hR, bridgeFamilyInterior]

/-- Strict order on both exterior pieces. -/
def strictlyOrderedExterior (n : ℕ) : Set (ExteriorBridgeFamily n) :=
  {o | (fun i => (o i).1) ∈ strictlyOrderedBridges n ∧ (fun i => (o i).2) ∈ strictlyOrderedBridges n}

theorem isOpen_strictlyOrderedExterior (n : ℕ) : IsOpen (strictlyOrderedExterior n) :=
  ((isOpen_strictlyOrderedBridges n).preimage
    (continuous_pi fun i => continuous_fst.comp (continuous_apply i))).inter
      ((isOpen_strictlyOrderedBridges n).preimage
        (continuous_pi fun i => continuous_snd.comp (continuous_apply i)))

theorem exterior_endpoints_strict {n : ℕ} {o : ExteriorBridgeFamily n} (ho : o ∈ strictlyOrderedExterior n) :
    StrictMono (exteriorLeftEndpoint o) ∧ StrictMono (exteriorRightEndpoint o) :=
  ⟨ho.1 unitTimeOne, ho.2 unitTimeZero⟩

theorem exists_bridgeCutTime_eq (a b ss : UnitTime) (hab : a < b)
    (ha : a ≤ ss) (hb : ss ≤ b) : ∃ u, bridgeCutTime a b hab.le u = ss := by
  have hD : 0 < (b : ℝ) - a := sub_pos.mpr (show (a : ℝ) < (b : ℝ) from hab)
  let u : UnitTime := ⟨((ss : ℝ) - a) / ((b : ℝ) - a),
    div_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ (ss : ℝ) from ha)) hD.le,
    (div_le_one hD).mpr (sub_le_sub_right (show (ss : ℝ) ≤ (b : ℝ) from hb) _)⟩
  refine ⟨u, Subtype.ext ?_⟩
  rw [bridgeCutTime_coe]
  change (a : ℝ) + ((b : ℝ) - a) * (((ss : ℝ) - a) / ((b : ℝ) - a)) = ss
  field_simp
  ring

theorem strictlyOrderedBridges_iff_cut {n : ℕ} {p : BridgeFamily n} {a b : UnitTime}
    (hab : a < b) :
    p ∈ strictlyOrderedBridges n ↔
      bridgeFamilyExterior a b p ∈ strictlyOrderedExterior n ∧
        bridgeFamilyInterior a b hab.le p ∈ strictlyOrderedBridges n := by
  constructor
  · intro hp
    exact ⟨⟨fun t => hp (bridgeCutTime unitTimeZero a _ t),
      fun t => hp (bridgeCutTime b unitTimeOne _ t)⟩,
        fun t => hp (bridgeCutTime a b hab.le t)⟩
  · rintro ⟨hOut, hIn⟩ t
    by_cases hl : t < a
    · obtain ⟨s, hs⟩ := exists_bridgeCutTime_eq unitTimeZero a t
        (lt_of_le_of_lt t.property.1 hl) t.property.1 hl.le
      simpa only [bridgeFamilyExterior, bridgeCutExterior, bridgeCutPath, ContinuousMap.comp_apply, hs]
        using hOut.1 s
    · by_cases hr : b < t
      · obtain ⟨s, hs⟩ := exists_bridgeCutTime_eq b unitTimeOne t
          (lt_of_lt_of_le hr t.property.2) hr.le t.property.2
        simpa only [bridgeFamilyExterior, bridgeCutExterior, bridgeCutPath, ContinuousMap.comp_apply, hs]
          using hOut.2 s
      · obtain ⟨s, hs⟩ := exists_bridgeCutTime_eq a b t hab (le_of_not_gt hl) (le_of_not_gt hr)
        simpa only [bridgeFamilyInterior, bridgeCutPath, ContinuousMap.comp_apply, hs] using hIn s

end

end SixVertexJams.Dyson

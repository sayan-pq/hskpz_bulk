import AHPortCompat
import SixVertexJams.BridgeSnapshotTightness
import SixVertexJams.OrderedBridgeSandwich
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Uniqueness of coalescing bridge limits from comparison and observations
-/

namespace SixVertexJams.Dyson

open Set Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

open SixVertexJams.Brownian

/-- Pointwise order comparison for strictly ordered endpoints. -/
def BridgeEndpointComparison (n : ℕ) : Prop :=
  ∀ (x y u v : strictChamber n), x.val ≤ u.val → y.val ≤ v.val →
    ∃ ρ : ProbabilityMeasure (BridgeFamily n × BridgeFamily n),
      ρ.map Prod.fst = nonintersectingUnitBridgeLaw x y ∧
      ρ.map Prod.snd = nonintersectingUnitBridgeLaw u v ∧
      (∀ᵐ p ∂(ρ : Measure (BridgeFamily n × BridgeFamily n)), ∀ i t, p.1 i t ≤ p.2 i t)

def translateBridgeFamily {n : ℕ} (c : ℝ) (p : BridgeFamily n) : BridgeFamily n :=
  fun i => translateUnitPath c (p i)

theorem continuous_translateBridgeFamily_joint {n : ℕ} :
    Continuous (fun z : ℝ × BridgeFamily n => translateBridgeFamily z.1 z.2) := by
  apply continuous_pi
  intro i
  exact ((continuous_apply i).comp continuous_snd).add
    (ContinuousMap.continuous_const'.comp continuous_fst)

theorem continuous_translateBridgeFamily {n : ℕ} (c : ℝ) : Continuous (@translateBridgeFamily n c) :=
  continuous_translateBridgeFamily_joint.comp (continuous_const.prodMk continuous_id)

theorem translateBridgeFamily_zero {n : ℕ} : @translateBridgeFamily n 0 = id := by
  funext p i
  ext t
  change p i t + 0 = p i t
  exact add_zero _

def translateEndpoint {n : ℕ} (c : ℝ) (x : strictChamber n) : strictChamber n :=
  ⟨fun i => x.val i + c, fun _ _ h => add_lt_add_left (x.property h) c⟩

private theorem brownianUnitBridgeFromTo_map_translate (c x y : ℝ) :
    (brownianUnitBridgeFromTo x y).map (translateUnitPath c) = brownianUnitBridgeFromTo (x + c) (y + c) := by
  have hm : Measurable (fun f : UnitPath => f + unitChord x y) := measurable_id.add measurable_const
  unfold brownianUnitBridgeFromTo
  rw [Measure.map_map (continuous_translateUnitPath c).measurable hm]
  congr 1
  funext p
  ext t
  change p t + (x + (y - x) * (t : ℝ)) + c = p t + ((x + c) + ((y + c) - (x + c)) * (t : ℝ))
  ring

private theorem independentUnitBridges_map_translate {n : ℕ} (c : ℝ) (x y : Fin n → ℝ) :
    (independentUnitBridges x y).map (translateBridgeFamily c) =
      independentUnitBridges (fun i => x i + c) (fun i => y i + c) := by
  let ρ (i : Fin n) := brownianUnitBridgeFromTo (x i) (y i)
  letI (i : Fin n) : IsProbabilityMeasure ((ρ i).map (translateUnitPath c)) :=
    Measure.isProbabilityMeasure_map (continuous_translateUnitPath c).measurable.aemeasurable
  change (Measure.pi ρ).map (fun p i => translateUnitPath c (p i)) = _
  rw [Measure.pi_map_pi (f := fun _ : Fin n => translateUnitPath c)
    (fun _ => (continuous_translateUnitPath c).measurable.aemeasurable)]
  congr 1
  funext i
  exact brownianUnitBridgeFromTo_map_translate c _ _

theorem nonintersectingUnitBridgeLaw_map_translate {n : ℕ} (c : ℝ) (x y : strictChamber n) :
    (nonintersectingUnitBridgeLaw x y).map
      (translateBridgeFamily c) =
      nonintersectingUnitBridgeLaw (translateEndpoint c x) (translateEndpoint c y) := by
  apply Subtype.ext
  let T := @translateBridgeFamily n c
  let A := strictlyOrderedBridges n
  let μ := independentUnitBridges x.val y.val
  have hA := (isOpen_strictlyOrderedBridges n).measurableSet
  have hT : Measurable T := (continuous_translateBridgeFamily c).measurable
  have hPre : T ⁻¹' A = A := by
    ext p
    change (∀ (t : UnitTime) (i j : Fin n), i < j → p i t + c < p j t + c) ↔
      (∀ (t : UnitTime) (i j : Fin n), i < j → p i t < p j t)
    simp only [add_lt_add_iff_right]
  have hTμ := independentUnitBridges_map_translate c x.val y.val
  change (((μ A)⁻¹ • μ.restrict A).map T) =
    ((independentUnitBridges (translateEndpoint c x).val (translateEndpoint c y).val A)⁻¹ •
      (independentUnitBridges (translateEndpoint c x).val (translateEndpoint c y).val).restrict A)
  have he : μ.map T = independentUnitBridges (translateEndpoint c x).val (translateEndpoint c y).val := hTμ
  rw [← he, Measure.map_smul _ hT.aemeasurable, Measure.restrict_map hT hA, Measure.map_apply hT hA, hPre]

theorem tendsto_nonintersectingUnitBridgeLaw_translate_zero {n : ℕ}
    {xs ys : ℕ → strictChamber n} {μ : ProbabilityMeasure (BridgeFamily n)} {cs : ℕ → ℝ}
    (hμ : Tendsto (fun k => nonintersectingUnitBridgeLaw (xs k) (ys k)) atTop (𝓝 μ))
    (hc : Tendsto cs atTop (𝓝 0)) :
    Tendsto (fun k => nonintersectingUnitBridgeLaw (translateEndpoint (cs k) (xs k))
      (translateEndpoint (cs k) (ys k))) atTop (𝓝 μ) := by
  let ρ (k : ℕ) := (diracProba (cs k)).prod (nonintersectingUnitBridgeLaw (xs k) (ys k))
  let ρ₀ := (diracProba (0 : ℝ)).prod μ
  let F (z : ℝ × BridgeFamily n) := translateBridgeFamily z.1 z.2
  have hF : Continuous F := continuous_translateBridgeFamily_joint
  have hρ : Tendsto ρ atTop (𝓝 ρ₀) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      ((continuous_diracProba.tendsto _).comp hc |>.prodMk_nhds hμ)
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous ρ ρ₀ hρ hF
  have hMap (c : ℝ) (α : ProbabilityMeasure (BridgeFamily n)) :
      ((diracProba c).prod α).map F =
        α.map (translateBridgeFamily c) := by
    apply Subtype.ext
    change ((Measure.dirac c).prod (α : Measure (BridgeFamily n))).map F = _
    have hm : Measurable (Prod.mk c : BridgeFamily n → ℝ × BridgeFamily n) :=
      measurable_const.prodMk measurable_id
    rw [Measure.dirac_prod, Measure.map_map hF.measurable hm]
    rfl
  have h₀ : ρ₀.map F = μ := by
    rw [show ρ₀ = (diracProba (0 : ℝ)).prod μ from rfl, hMap]
    apply Subtype.ext
    change (μ : Measure (BridgeFamily n)).map (translateBridgeFamily 0) = _
    rw [translateBridgeFamily_zero, Measure.map_id]
    rfl
  rw [h₀] at h
  apply h.congr
  intro k
  exact (hMap (cs k) _).trans (nonintersectingUnitBridgeLaw_map_translate _ _ _)

theorem denseRange_rationalBridgeTimes : DenseRange (fun q : ℕ × ℕ => rationalBridgeTime q.1 q.2) := by
  intro t
  let j (m : ℕ) := ⌊(m : ℝ) * (t : ℝ)⌋₊
  have hj (m : ℕ) : j m ≤ m := by
    have h := (Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) t.property.1)).trans
      (mul_le_of_le_one_right (Nat.cast_nonneg m) t.property.2)
    exact_mod_cast h
  let q (m : ℕ) := rationalBridgeTime (j m) (m - j m)
  have hBound (m : ℕ) : dist (q m : ℝ) (t : ℝ) ≤ 2 / ((m + 2 : ℕ) : ℝ) := by
      have h₀ : (j m : ℝ) ≤ (m : ℝ) * (t : ℝ) :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) t.property.1)
      have h₁ : (m : ℝ) * (t : ℝ) < (j m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hN : 0 < ((m + 2 : ℕ) : ℝ) := by positivity
      change dist (((j m + 1 : ℕ) : ℝ) / ((j m + (m - j m) + 2 : ℕ) : ℝ)) (t : ℝ) ≤
        2 / ((m + 2 : ℕ) : ℝ)
      rw [Nat.add_sub_of_le (hj m), Real.dist_eq, div_sub' hN.ne', abs_div, abs_of_pos hN]
      apply div_le_div_of_nonneg_right _ hN.le
      rw [abs_le]
      push_cast
      constructor <;> nlinarith only [h₀, h₁, t.property.1, t.property.2]
  have hT : Tendsto q atTop (𝓝 t) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) hBound
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
  apply mem_closure_of_tendsto hT
  exact Eventually.of_forall fun m => ⟨(j m, m - j m), rfl⟩

theorem eq_of_orderedCoupling_same_rationalObservations {n : ℕ}
    {μ ν : ProbabilityMeasure (BridgeFamily n)}
    (ρ : ProbabilityMeasure (BridgeFamily n × BridgeFamily n))
    (hμ : ρ.map Prod.fst = μ)
    (hν : ρ.map Prod.snd = ν)
    (hO : ∀ᵐ p ∂(ρ : Measure (BridgeFamily n × BridgeFamily n)), ∀ i t, p.1 i t ≤ p.2 i t)
    (hObs : ∀ a b : ℕ,
      (μ : Measure (BridgeFamily n)).map (observeBridgeFamily (rationalBridgeTime a b)) =
      (ν : Measure (BridgeFamily n)).map (observeBridgeFamily (rationalBridgeTime a b))) :
    μ = ν := by
  have hP (i : Fin n) (q : ℕ × ℕ) : ∀ᵐ p ∂(ρ : Measure (BridgeFamily n × BridgeFamily n)),
      p.1 i (rationalBridgeTime q.1 q.2) = p.2 i (rationalBridgeTime q.1 q.2) := by
    let F := @observeBridgeFamily n (rationalBridgeTime q.1 q.2)
    let ev (z : Fin n → ℝ) := z i
    have hF := (continuous_observeBridgeFamily (n := n) (rationalBridgeTime q.1 q.2)).measurable
    have he : Measurable ev := measurable_pi_apply i
    have hu : Measurable ((ev ∘ F) ∘ (Prod.fst : BridgeFamily n × BridgeFamily n → BridgeFamily n)) :=
      (he.comp hF).comp measurable_fst
    have hv : Measurable ((ev ∘ F) ∘ (Prod.snd : BridgeFamily n × BridgeFamily n → BridgeFamily n)) :=
      (he.comp hF).comp measurable_snd
    have hLaw : (ρ : Measure (BridgeFamily n × BridgeFamily n)).map ((ev ∘ F) ∘ Prod.fst) =
        (ρ : Measure (BridgeFamily n × BridgeFamily n)).map ((ev ∘ F) ∘ Prod.snd) := by
      rw [← Measure.map_map (he.comp hF) measurable_fst, ← Measure.map_map (he.comp hF) measurable_snd]
      have hμ' := congrArg (fun m : ProbabilityMeasure (BridgeFamily n) => (m : Measure (BridgeFamily n))) hμ
      have hν' := congrArg (fun m : ProbabilityMeasure (BridgeFamily n) => (m : Measure (BridgeFamily n))) hν
      simp only [ProbabilityMeasure.toMeasure_map] at hμ' hν'
      rw [hμ', hν', ← Measure.map_map he hF, ← Measure.map_map he hF, hObs q.1 q.2]
    exact ae_eq_of_ordered_same_real_law hu hv hLaw
      (hO.mono fun p hp => hp i (rationalBridgeTime q.1 q.2))
  have hAll : ∀ᵐ p ∂(ρ : Measure (BridgeFamily n × BridgeFamily n)), ∀ (i : Fin n) (q : ℕ × ℕ),
      p.1 i (rationalBridgeTime q.1 q.2) = p.2 i (rationalBridgeTime q.1 q.2) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hP i)
  have hEq : (Prod.fst : BridgeFamily n × BridgeFamily n → BridgeFamily n) =ᵐ[
      (ρ : Measure (BridgeFamily n × BridgeFamily n))] Prod.snd := by
    filter_upwards [hAll] with p hp
    funext i
    apply ContinuousMap.ext
    intro t
    have hR : range (fun q : ℕ × ℕ => rationalBridgeTime q.1 q.2) ⊆
        {s | p.1 i s = p.2 i s} := by rintro _ ⟨q, rfl⟩; exact hp i q
    exact closure_minimal hR (isClosed_eq (p.1 i).continuous (p.2 i).continuous)
      (denseRange_rationalBridgeTimes t)
  apply Subtype.ext
  rw [← hμ, ← hν]
  change (ρ : Measure (BridgeFamily n × BridgeFamily n)).map Prod.fst =
    (ρ : Measure (BridgeFamily n × BridgeFamily n)).map Prod.snd
  exact Measure.map_congr hEq

end

end SixVertexJams.Dyson

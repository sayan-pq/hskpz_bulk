import SixVertexJams.BridgeLimitComparison
import SixVertexJams.UnitPathFamilyMeasureExt
import Mathlib.Data.Finset.Sort

/-! # Dense finite-dimensional observations determine a bridge law -/

namespace SixVertexJams.Dyson

open Set MeasureTheory Brownian

/-- A finite measure on a family of continuous paths is determined by its
finite-dimensional observation laws on a countable dense set of times. -/
theorem bridgeFamilyMeasure_eq_of_finset_observations {n : ℕ} {D : Set UnitTime}
    (hD : Dense D) [Countable D] {μ ν : Measure (BridgeFamily n)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (h : ∀ A : Finset D,
      μ.map (fun p (j : A) => observeBridgeFamily (j.val : UnitTime) p) =
      ν.map (fun p (j : A) => observeBridgeFamily (j.val : UnitTime) p)) : μ = ν := by
  let E (p : BridgeFamily n) (j : D) := observeBridgeFamily (j : UnitTime) p
  have hE : Continuous E := continuous_pi fun j => continuous_observeBridgeFamily (j : UnitTime)
  have hinj : Function.Injective E := by
    intro f g he
    funext i
    apply DFunLike.ext
    intro t
    have hc : IsClosed {s : UnitTime | f i s = g i s} := isClosed_eq (f i).continuous (g i).continuous
    have hEq : closure D ⊆ {s : UnitTime | f i s = g i s} :=
      closure_minimal (fun s hs => congrFun (congrFun he (⟨s, hs⟩ : D)) i) hc
    rw [hD.closure_eq] at hEq
    exact hEq (mem_univ t)
  have hEmb : MeasurableEmbedding E := hE.measurableEmbedding hinj
  let P (A : Finset D) : Measure (A → Fin n → ℝ) := (μ.map E).map A.restrict
  haveI (A : Finset D) : IsFiniteMeasure (P A) := by unfold P; infer_instance
  have hμ : IsProjectiveLimit (μ.map E) P := fun _ => rfl
  have hν : IsProjectiveLimit (ν.map E) P := by
    intro A
    have hA : Measurable (A.restrict : (D → Fin n → ℝ) → A → Fin n → ℝ) :=
      Measurable.of_eval (fun _ => measurable_pi_apply _)
    unfold P
    rw [Measure.map_map hA hEmb.measurable, Measure.map_map hA hEmb.measurable]
    exact (h A).symm
  have he := hμ.unique hν
  ext1 S _
  have hS : (μ.map E) (E '' S) = (ν.map E) (E '' S) :=
    congrArg (fun m : Measure (D → Fin n → ℝ) => m (E '' S)) he
  rw [hEmb.map_apply μ, hEmb.map_apply ν, hinj.preimage_image] at hS
  exact hS

/-- Finite-dimensional laws at strictly increasing interior mesh times
determine the path law by continuity. -/
theorem bridgeFamilyMeasure_eq_of_increasing_rational_observations {n : ℕ}
    {μ ν : Measure (BridgeFamily n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (m : ℕ) (q : Fin m → ℕ × ℕ),
      StrictMono (fun i => rationalBridgeTime (q i).1 (q i).2) →
      μ.map (fun p i => observeBridgeFamily (rationalBridgeTime (q i).1 (q i).2) p) =
      ν.map (fun p i => observeBridgeFamily (rationalBridgeTime (q i).1 (q i).2) p)) : μ = ν := by
  classical
  let u (q : ℕ × ℕ) := rationalBridgeTime q.1 q.2
  haveI : Countable (range u) := Set.countable_range u |>.to_subtype
  apply bridgeFamilyMeasure_eq_of_finset_observations (D := range u) denseRange_rationalBridgeTimes
  intro A
  let e : Fin A.card ≃o A := A.orderIsoOfFin rfl
  let q (i : Fin A.card) := Classical.choose (e i).val.property
  have hq (i : Fin A.card) : u (q i) = (e i).val.val :=
    Classical.choose_spec (e i).val.property
  have hmono : StrictMono (fun i => u (q i)) := by
    intro i j hij
    change u (q i) < u (q j)
    rw [hq, hq]
    exact e.strictMono hij
  let g (x : Fin A.card → Fin n → ℝ) (j : A) := x (e.symm j)
  have hg : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
  have hE : Measurable (fun p : BridgeFamily n => fun i : Fin A.card =>
      observeBridgeFamily (u (q i)) p) :=
    (continuous_pi fun i => continuous_observeBridgeFamily (u (q i))).measurable
  have hp : (fun (p : BridgeFamily n) (j : A) => observeBridgeFamily (j.val : UnitTime) p) =
      g ∘ (fun p i => observeBridgeFamily (u (q i)) p) := by
    funext p j
    dsimp [g]
    rw [hq, OrderIso.apply_symm_apply]
  rw [hp]
  rw [← Measure.map_map hg hE, ← Measure.map_map hg hE]
  exact congrArg (Measure.map g) (h A.card q hmono)

/-- Finite-dimensional determination using all interior mesh schedules. -/
theorem bridgeFamilyMeasure_eq_of_rational_observations {n : ℕ}
    {μ ν : Measure (BridgeFamily n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (m : ℕ) (q : Fin m → ℕ × ℕ),
      μ.map (fun p i => observeBridgeFamily (rationalBridgeTime (q i).1 (q i).2) p) =
      ν.map (fun p i => observeBridgeFamily (rationalBridgeTime (q i).1 (q i).2) p)) : μ = ν :=
  bridgeFamilyMeasure_eq_of_increasing_rational_observations (fun m q _ => h m q)

end SixVertexJams.Dyson

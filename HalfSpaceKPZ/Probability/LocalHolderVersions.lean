module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Bases
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! # Gluing continuous modifications over countable open covers -/

noncomputable section

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace HalfSpaceKPZ

/-- Pointwise almost-sure equality of continuous versions becomes equality
at all parameters on one event. -/
theorem ae_forall_eq_of_ae_continuous {D Ω : Type*} [TopologicalSpace D] [SeparableSpace D]
    [MeasurableSpace Ω] {μ : Measure Ω} {X Y : D → Ω → ℝ}
    (hX : ∀ᵐ ω ∂μ, Continuous (fun x ↦ X x ω))
    (hY : ∀ᵐ ω ∂μ, Continuous (fun x ↦ Y x ω))
    (he : ∀ x, X x =ᵐ[μ] Y x) : ∀ᵐ ω ∂μ, ∀ x, X x ω = Y x ω := by
  obtain ⟨Q,hQc,hQd⟩ := exists_countable_dense D
  let _ : Countable Q := hQc.to_subtype
  have heQ : ∀ᵐ ω ∂μ, ∀ x : Q, X x.val ω = Y x.val ω := ae_all_iff.mpr fun x ↦ he x.val
  filter_upwards [heQ,hX,hY] with ω hq hf hg
  have hOn : EqOn (fun x ↦ X x ω) (fun x ↦ Y x ω) Q := fun x hx ↦ hq ⟨x,hx⟩
  exact fun x ↦ hOn.closure hf hg (hQd x)

/-- A sample-continuous process with a.e.-measurable point evaluations has a
jointly measurable version agreeing at every point on a common event. -/
theorem exists_measurable_continuous_version {D Ω : Type*} [MetricSpace D]
    [SecondCountableTopology D] [MeasurableSpace D] [OpensMeasurableSpace D] [MeasurableSpace Ω]
    {μ : Measure Ω} (X : D → Ω → ℝ) (hX : ∀ x, AEMeasurable (X x) μ)
    (hC : ∀ᵐ ω ∂μ, Continuous (fun x ↦ X x ω)) :
    ∃ Y : D → Ω → ℝ, Measurable (Function.uncurry Y) ∧ (∀ ω, Continuous (fun x ↦ Y x ω)) ∧
      ∀ᵐ ω ∂μ, ∀ x, X x ω = Y x ω := by
  classical
  by_cases hD : Nonempty D
  swap
  · let _ : IsEmpty D := not_nonempty_iff.mp hD
    exact ⟨fun _ _ ↦ 0,measurable_const,fun _ ↦ continuous_const,ae_of_all _ fun _ x ↦ isEmptyElim x⟩
  let _ : Nonempty D := hD
  obtain ⟨u,hu⟩ := exists_dense_seq D
  let G (n : ℕ) := (hX (u n)).mk (X (u n))
  have hG (n : ℕ) : Measurable (G n) := (hX (u n)).measurable_mk
  let A := {ω | Continuous (fun x ↦ X x ω) ∧ ∀ n, X (u n) ω = G n ω}
  have hA : ∀ᵐ ω ∂μ, ω ∈ A := hC.and (ae_all_iff.mpr fun n ↦ (hX (u n)).ae_eq_mk)
  obtain ⟨B,hAB,hBM,hB₀⟩ := exists_measurable_superset_of_null (mem_ae_iff.mp hA)
  let Y (x : D) (ω : Ω) := if ω ∈ B then 0 else X x ω
  have hIn (ω : Ω) (h : ω ∉ B) : ω ∈ A := by
    by_contra hn
    exact h (hAB hn)
  have hYc (ω : Ω) : Continuous (fun x ↦ Y x ω) := by
    by_cases h : ω ∈ B
    · simpa only [Y, ite_eq_left h] using (continuous_const : Continuous (fun _ : D ↦ (0:ℝ)))
    · simpa only [Y, ite_eq_right h] using (hIn ω h).1
  have hYm (x : D) : Measurable (Y x) := by
    obtain ⟨s,hs,hlim⟩ := mem_closure_iff_seq_limit.mp (hu x)
    choose k hk using hs
    let Y₀ (n : ℕ) (ω : Ω) := if ω ∈ B then 0 else G (k n) ω
    apply measurable_of_tendsto_metrizable (f := Y₀) (fun n ↦ measurable_const.ite hBM (hG (k n)))
    rw [tendsto_pi_nhds]
    intro ω
    by_cases h : ω ∈ B
    · simpa only [Y₀,Y,ite_eq_left h] using tendsto_const_nhds (x := (0:ℝ))
    · have hc := ((hIn ω h).1.tendsto x).comp hlim
      change Tendsto (fun n ↦ X (s n) ω) atTop (𝓝 (X x ω)) at hc
      have he : (fun n ↦ X (s n) ω) = fun n ↦ G (k n) ω := by
        funext n
        rw [← hk n]
        exact (hIn ω h).2 (k n)
      simpa only [Function.comp_apply, he, Y₀,Y,ite_eq_right h] using hc
  refine ⟨Y,measurable_uncurry_of_continuous_of_measurable hYc hYm,hYc,?_⟩
  have hb' : ∀ᵐ ω ∂μ, ω ∈ Bᶜ := mem_ae_iff.mpr (by change μ (Bᶜ)ᶜ = 0; rwa [compl_compl])
  have hb : ∀ᵐ ω ∂μ, ω ∉ B := hb'
  exact hb.mono fun ω h x ↦ (ite_eq_right h).symm

/-- A real field with a Hölder bound for near pairs is continuous. -/
theorem continuous_of_near_holder {D : Type*} [PseudoMetricSpace D] (f : D → ℝ) {C α : ℝ}
    (hα : 0 < α) (h : ∀ x y, dist x y ≤ 1 → dist (f x) (f y) ≤ C * dist x y ^ α) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  have hdist : Tendsto (fun y ↦ dist y x) (𝓝 x) (𝓝 0) := by
    have h := ((continuous_id : Continuous (id : D → D)).dist (continuous_const (y := x))).continuousAt (x := x)
    change Tendsto (fun y ↦ dist y x) (𝓝 x) (𝓝 (dist x x)) at h
    simpa only [dist_self] using h
  have hpow : Tendsto (fun y ↦ C * dist y x ^ α) (𝓝 x) (𝓝 0) := by
    have hh := (((Real.continuous_rpow_const hα.le).continuousAt.tendsto).comp hdist).const_mul C
    change Tendsto (fun y ↦ C * dist y x ^ α) (𝓝 x) (𝓝 (C * (0:ℝ)^α)) at hh
    rwa [Real.zero_rpow hα.ne', mul_zero] at hh
  have hnear : ∀ᶠ y in 𝓝 x, dist y x ≤ 1 :=
    (hdist.eventually_lt_const zero_lt_one).mono fun _ hz ↦ hz.le
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
    (Eventually.of_forall fun _ ↦ dist_nonneg) (hnear.mono fun y hy ↦ h y x hy)

/-- Continuous modifications on a countable open cover agree on common
events by separability. The glued modification inherits every local Hölder
bound on the same event. -/
theorem exists_locally_holder_modification_of_open_cover
    {D Ω : Type*} [PseudoMetricSpace D] [SecondCountableTopology D] [MeasurableSpace Ω]
    {μ : Measure Ω} (X : D → Ω → ℝ) (U : ℕ → Set D) (hOpen : ∀ n, IsOpen (U n))
    (hCover : ∀ x, ∃ n, x ∈ U n) {α : ℝ} (hα : 0 < α)
    (hLocal : ∀ n, ∃ Y : U n → Ω → ℝ, (∀ x, X x.val =ᵐ[μ] Y x) ∧
      ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, dist x y ≤ 1 → dist (Y x ω) (Y y ω) ≤ C*dist x y^α) :
    ∃ Y : D → Ω → ℝ, (∀ x, X x =ᵐ[μ] Y x) ∧
      ∀ᵐ ω ∂μ, Continuous (fun x ↦ Y x ω) ∧ ∀ n, ∃ C : ℝ, 0 ≤ C ∧
        ∀ x y, x ∈ U n → y ∈ U n → dist x y ≤ 1 → dist (Y x ω) (Y y ω) ≤ C*dist x y^α := by
  choose F hF hHold using hLocal
  have hCont (n : ℕ) : ∀ᵐ ω ∂μ, Continuous (fun x ↦ F n x ω) :=
    (hHold n).mono fun ω ⟨_,_,h⟩ ↦ continuous_of_near_holder _ hα h
  have hEq (n m : ℕ) : ∀ᵐ ω ∂μ, ∀ x : (U n ∩ U m : Set D),
      F n ⟨x.val,x.property.1⟩ ω = F m ⟨x.val,x.property.2⟩ ω := by
    obtain ⟨Q,hQc,hQd⟩ := exists_countable_dense (U n ∩ U m : Set D)
    let _ : Countable Q := hQc.to_subtype
    have hcount : ∀ᵐ ω ∂μ, ∀ x : Q,
        F n ⟨x.val.val,x.val.property.1⟩ ω = F m ⟨x.val.val,x.val.property.2⟩ ω :=
      ae_all_iff.mpr fun x ↦ (hF n ⟨x.val.val,x.val.property.1⟩).symm.trans
        (hF m ⟨x.val.val,x.val.property.2⟩)
    filter_upwards [hcount,hCont n,hCont m] with ω hq hn hm
    have hOn : EqOn (fun x : (U n ∩ U m : Set D) ↦ F n ⟨x.val,x.property.1⟩ ω)
        (fun x ↦ F m ⟨x.val,x.property.2⟩ ω) Q := fun x hx ↦ hq ⟨x,hx⟩
    have hF₁ : Continuous (fun x : (U n ∩ U m : Set D) ↦ F n ⟨x.val,x.property.1⟩ ω) :=
      hn.comp (continuous_subtypeVal.subtype_mk _)
    have hF₂ : Continuous (fun x : (U n ∩ U m : Set D) ↦ F m ⟨x.val,x.property.2⟩ ω) :=
      hm.comp (continuous_subtypeVal.subtype_mk _)
    exact fun x ↦ hOn.closure hF₁ hF₂ (hQd x)
  let n (x : D) := (hCover x).choose
  let Y (x : D) := F (n x) ⟨x,(hCover x).choose_spec⟩
  refine ⟨Y,fun x ↦ hF (n x) ⟨x,(hCover x).choose_spec⟩,?_⟩
  have hAllEq : ∀ᵐ ω ∂μ, ∀ n m, ∀ x : (U n ∩ U m : Set D),
      F n ⟨x.val,x.property.1⟩ ω = F m ⟨x.val,x.property.2⟩ ω :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr (hEq n)
  filter_upwards [hAllEq,ae_all_iff.mpr hCont,ae_all_iff.mpr hHold] with ω heq hcont hhold
  have hEqual (n₀ : ℕ) (x : D) (hx : x ∈ U n₀) : Y x ω = F n₀ ⟨x,hx⟩ ω :=
    heq (n x) n₀ ⟨x,(hCover x).choose_spec,hx⟩
  refine ⟨?_,?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨n₀,hx⟩ := hCover x
    have hOn : ContinuousOn (fun y : D ↦ Y y ω) (U n₀) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (hcont n₀).congr fun y ↦ (hEqual n₀ y.val y.property).symm
    exact (hOn x hx).continuousAt ((hOpen n₀).mem_nhds hx)
  · intro n₀
    obtain ⟨C,hC,hh⟩ := hhold n₀
    refine ⟨C,hC,fun x y hx hy hxy ↦ ?_⟩
    rw [hEqual n₀ x hx, hEqual n₀ y hy]
    exact hh ⟨x,hx⟩ ⟨y,hy⟩ hxy

end HalfSpaceKPZ

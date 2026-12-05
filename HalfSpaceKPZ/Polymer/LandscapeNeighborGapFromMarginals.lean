module

public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! # Neighboring increment gaps follow from parabolic point tightness -/

noncomputable section
public section

open MeasureTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- A fixed source row has uniformly tight point values after removing
its deterministic unit-time parabola. -/
def UniformParabolicRowPointTails {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x : ℝ) (A : ℝ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ,
    μ {ω | M < |A y ω+(y-x)^2|} ≤ ε

/-- Spatially constant parabolically centered point marginals automatically
supply the required uniform tail bound. -/
theorem uniformParabolicRowPointTails_of_map_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (x : ℝ) (A : ℝ → Ω → ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hM : ∀ y, Measurable (fun ω ↦ A y ω+(y-x)^2))
    (hLaw : ∀ y, μ.map (fun ω ↦ A y ω+(y-x)^2) = ν) :
    UniformParabolicRowPointTails μ x A := by
  intro ε hε
  obtain ⟨K,hK,hν⟩ := exists_isCompact_closure_measure_compl_lt ν ε hε
  obtain ⟨M₀,hM₀⟩ := hK.isBounded.subset_closedBall (0:ℝ)
  let M := max M₀ 0
  refine ⟨M,le_max_right _ _,fun y ↦ ?_⟩
  have hSet : {v : ℝ | M < |v|} ⊆ Kᶜ := by
    intro v hv hKv
    have h := Metric.mem_closedBall.mp (hM₀ (subset_closure hKv))
    rw [Real.dist_eq,sub_zero] at h
    exact (not_lt_of_ge (h.trans (le_max_left _ _))) hv
  have hOpen : MeasurableSet {v : ℝ | M < |v|} := measurableSet_lt measurable_const continuous_abs.measurable
  calc
    _ = (μ.map (fun ω ↦ A y ω+(y-x)^2)) {v : ℝ | M < |v|} := (Measure.map_apply (hM y) hOpen).symm
    _ = _ := by rw [hLaw]
    _ ≤ ε := (measure_mono hSet).trans hν.le

/-- The deterministic parabolic gap dominates unless at least one of the
four centered heights is outside the chosen pointwise band. -/
theorem measure_parabolic_increment_gapFailure_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : ℝ → Ω → ℝ) (a b w y M δ : ℝ) (h : δ+4*M ≤ 2*(b-a)*(y-w)) :
    μ {ω | B y ω-B w ω < A y ω-A w ω+δ} ≤
      μ {ω | M < |A w ω+(w-a)^2|}+μ {ω | M < |A y ω+(y-a)^2|}+
        μ {ω | M < |B w ω+(w-b)^2|}+μ {ω | M < |B y ω+(y-b)^2|} := by
  let E₀ := {ω | M < |A w ω+(w-a)^2|}
  let E₁ := {ω | M < |A y ω+(y-a)^2|}
  let E₂ := {ω | M < |B w ω+(w-b)^2|}
  let E₃ := {ω | M < |B y ω+(y-b)^2|}
  have hSub : {ω | B y ω-B w ω < A y ω-A w ω+δ} ⊆ (E₀ ∪ E₁) ∪ E₂ ∪ E₃ := by
    intro ω hω
    by_contra hn
    simp only [E₀,E₁,E₂,E₃,mem_union,mem_ofPred_eq,not_or,not_lt] at hn
    obtain ⟨⟨⟨hAw,hAy⟩,hBw⟩,hBy⟩ := hn
    change B y ω-B w ω < A y ω-A w ω+δ at hω
    have hId : B y ω-B w ω-(A y ω-A w ω) =
        (B y ω+(y-b)^2)-(B w ω+(w-b)^2)-(A y ω+(y-a)^2)+(A w ω+(w-a)^2)+
          2*(b-a)*(y-w) := by ring
    linarith only [h,hId,hω,(abs_le.mp hAw).1,(abs_le.mp hAy).2,(abs_le.mp hBw).2,(abs_le.mp hBy).1]
  exact (measure_mono hSub).trans ((measure_union_le _ E₃).trans
    (add_le_add_left ((measure_union_le _ E₂).trans (add_le_add_left (measure_union_le E₀ E₁) _)) _))

/-- Earlier and later auxiliary targets give the two strict gap tests
with arbitrarily small failure probability. This argument uses only the
three parabolic point-tail bounds, so the joint coupling is arbitrary. -/
theorem exists_rational_neighbor_gaps_of_uniformParabolicRowPointTails
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A X B : ℝ → Ω → ℝ) {a x b : ℝ}
    (hax : a < x) (hxb : x < b) (hA : UniformParabolicRowPointTails μ a A)
    (hX : UniformParabolicRowPointTails μ x X) (hB : UniformParabolicRowPointTails μ b B)
    (y z δ : ℝ) (hδ : 0 < δ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ w v : ℚ, (w:ℝ) < y ∧ z < (v:ℝ) ∧
      μ {ω | X y ω-X w ω < A y ω-A w ω+δ ∨ B v ω-B z ω < X v ω-X z ω+δ} ≤
        8*ε := by
  obtain ⟨Mₐ,ha₀,ha⟩ := hA ε hε
  obtain ⟨Mₓ,hx₀,hx⟩ := hX ε hε
  obtain ⟨M_b,hb₀,hb⟩ := hB ε hε
  let M := max Mₐ (max Mₓ M_b)
  have hM : 0 ≤ M := ha₀.trans (le_max_left _ _)
  have hMono (C : ℝ → Ω → ℝ) (r u M' : ℝ) (hM' : M' ≤ M) :
      μ {ω | M < |C u ω+(u-r)^2|} ≤ μ {ω | M' < |C u ω+(u-r)^2|} := by
    apply measure_mono
    intro ω hω
    exact hM'.trans_lt hω
  have ha' (u : ℝ) : μ {ω | M < |A u ω+(u-a)^2|} ≤ ε :=
    (hMono A a u Mₐ (le_max_left _ _)).trans (ha u)
  have hx' (u : ℝ) : μ {ω | M < |X u ω+(u-x)^2|} ≤ ε :=
    (hMono X x u Mₓ ((le_max_left _ _).trans (le_max_right _ _))).trans (hx u)
  have hb' (u : ℝ) : μ {ω | M < |B u ω+(u-b)^2|} ≤ ε :=
    (hMono B b u M_b ((le_max_right _ _).trans (le_max_right _ _))).trans (hb u)
  let d := δ+4*M
  have hd : 0 < d := by unfold d; positivity
  have d₁ : 0 < 2*(x-a) := mul_pos (by norm_num) (sub_pos.mpr hax)
  have d₂ : 0 < 2*(b-x) := mul_pos (by norm_num) (sub_pos.mpr hxb)
  obtain ⟨w,hw⟩ := exists_rat_lt (y-d/(2*(x-a)))
  obtain ⟨v,hv⟩ := exists_rat_gt (z+d/(2*(b-x)))
  refine ⟨w,v,hw.trans (sub_lt_self _ (div_pos hd d₁)),(lt_add_of_pos_right _ (div_pos hd d₂)).trans hv,?_⟩
  have h₁ : δ+4*M ≤ 2*(x-a)*(y-(w:ℝ)) := by
    have hh : d/(2*(x-a)) < y-(w:ℝ) := by linarith only [hw]
    have hm := (div_lt_iff₀ d₁).mp hh
    simpa only [mul_comm (y-(w:ℝ))] using hm.le
  have h₂ : δ+4*M ≤ 2*(b-x)*((v:ℝ)-z) := by
    have hh : d/(2*(b-x)) < (v:ℝ)-z := by linarith only [hv]
    have hm := (div_lt_iff₀ d₂).mp hh
    simpa only [mul_comm ((v:ℝ)-z)] using hm.le
  let L := {ω | X y ω-X w ω < A y ω-A w ω+δ}
  let R := {ω | B v ω-B z ω < X v ω-X z ω+δ}
  have hL : μ L ≤ ε+ε+ε+ε := (measure_parabolic_increment_gapFailure_le μ A X a x w y M δ h₁).trans
    (add_le_add (add_le_add (add_le_add (ha' w) (ha' y)) (hx' w)) (hx' y))
  have hR : μ R ≤ ε+ε+ε+ε := (measure_parabolic_increment_gapFailure_le μ X B x b z v M δ h₂).trans
    (add_le_add (add_le_add (add_le_add (hx' z) (hx' v)) (hb' z)) (hb' v))
  change μ (L ∪ R) ≤ _
  refine (measure_union_le L R).trans ((add_le_add hL hR).trans_eq ?_)
  ring

end HalfSpaceKPZ.Polymer

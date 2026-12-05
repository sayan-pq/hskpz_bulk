module

public import HalfSpaceKPZ.Polymer.ArrayApproximation
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Distributional limits of the two polymer contributions -/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- A real distributional limit that is constant is a limit in probability. -/
theorem tendstoInMeasure_of_tendstoInDistribution_real_const {X : ℕ → Ω → ℝ} {c : ℝ}
    (h : TendstoInDistribution X atTop (fun _ : Ω' ↦ c) (fun _ ↦ μ) ν) :
    TendstoInMeasure μ X atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  let S : Set ℝ := {x | ε ≤ ‖x-c‖}
  have hS : IsClosed S := isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hh := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hS
  change (atTop.limsup fun N ↦ μ.map (X N) S) ≤ ν.map (fun _ ↦ c) S at hh
  have hzero : ν.map (fun _ ↦ c) S = 0 := by
    rw [Measure.map_apply measurable_const hS.measurableSet]
    simp only [S,preimage_ofPred_eq,sub_self,norm_zero,not_le_of_gt hε,ofPred_false,measure_empty]
  rw [hzero] at hh
  have hm N : μ.map (X N) S = μ {ω | ε ≤ ‖X N ω-c‖} :=
    Measure.map_apply_of_aemeasurable (h.forall_aemeasurable N) hS.measurableSet
  have hlim : Tendsto (fun N ↦ μ.map (X N) S) atTop (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le (show (0:ℝ≥0∞) ≤ _ from zero_le) hh
  simpa only [hm] using hlim

/-- Deterministic multipliers and shifts can vary in each row of a
real distributional limit. -/
theorem tendstoInDistribution_affine_deterministic {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    {a b : ℕ → ℝ} {a₀ b₀ : ℝ}
    (h : TendstoInDistribution X atTop Z (fun _ ↦ μ) ν)
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
    TendstoInDistribution (fun N ω ↦ X N ω*a N+b N) atTop (fun ω ↦ Z ω*a₀+b₀) (fun _ ↦ μ) ν := by
  have ha' : TendstoInMeasure μ (fun N _ ↦ a N) atTop (fun _ ↦ a₀) :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const) (Eventually.of_forall fun _ ↦ ha)
  have hmul := h.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun q : ℝ × ℝ ↦ q.1*q.2) (continuous_fst.mul continuous_snd) ha' (fun _ ↦ aemeasurable_const)
  exact tendstoInDistribution_add_deterministic hmul hb

/-- A deterministic vanishing bound on the error outside an event of
vanishing probability suffices to transfer a distributional limit. -/
theorem tendstoInDistribution_of_ae_close_off_event {X Y : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    {bad : ℕ → Set Ω} {δ : ℕ → ℝ}
    (h : TendstoInDistribution Y atTop Z (fun _ ↦ μ) ν) (mX : ∀ N, AEMeasurable (X N) μ)
    (hδ : Tendsto δ atTop (𝓝 0)) (hbad : Tendsto (fun N ↦ μ (bad N)) atTop (𝓝 0))
    (hclose : ∀ᶠ N in atTop, ∀ᵐ ω ∂μ, ω ∉ bad N → ‖X N ω-Y N ω‖ ≤ δ N) :
    TendstoInDistribution X atTop Z (fun _ ↦ μ) ν := by
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h ?_ mX
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hclose,hδ.eventually_lt_const hε] with N hn hN
  apply measure_mono_ae
  filter_upwards [hn] with ω hw
  simp only [Pi.sub_apply,Pi.zero_apply,sub_zero]
  intro hl
  by_contra hω
  exact (not_le_of_gt (hN.trans_le hl)) (hw hω)

omit [IsProbabilityMeasure μ] in
/-- If rescaled `A` and `B` concentrate at ordered constants, `A` exceeds
`B` with vanishing probability. -/
theorem tendsto_measure_lt_of_tendstoInMeasure_scaled {A B : ℕ → Ω → ℝ} {s : ℕ → ℝ}
    {a b : ℝ} (hab : a < b) (hs : ∀ᶠ N in atTop, 0 < s N)
    (hA : TendstoInMeasure μ (fun N ω ↦ A N ω/s N) atTop (fun _ ↦ a))
    (hB : TendstoInMeasure μ (fun N ω ↦ B N ω/s N) atTop (fun _ ↦ b)) :
    Tendsto (fun N ↦ μ {ω | B N ω < A N ω}) atTop (𝓝 0) := by
  let ε := (b-a)/2
  have hε : 0 < ε := div_pos (sub_pos.mpr hab) two_pos
  rw [tendstoInMeasure_iff_norm] at hA hB
  have hsum := (hA ε hε).add (hB ε hε)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hs] with N hN
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [mem_union,mem_ofPred_eq,Real.norm_eq_abs]
  by_contra! hbad
  obtain ⟨_,ha⟩ := abs_lt.mp hbad.1
  obtain ⟨hb,_⟩ := abs_lt.mp hbad.2
  have hlt := div_lt_div_of_pos_right (show B N ω < A N ω from hω) hN
  unfold ε at ha hb
  linarith

end HalfSpaceKPZ.Polymer

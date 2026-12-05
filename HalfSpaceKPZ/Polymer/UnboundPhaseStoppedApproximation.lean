module

public import HalfSpaceKPZ.Polymer.UnboundPhaseStoppedWindow
public import HalfSpaceKPZ.Probability.BrownianBridgeVariableSoftLaw

/-! # Deterministic partitions for the last-threshold stopping endpoint -/

public section

open Filter MeasureTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The exterior information of a deterministic window starting at zero. -/
@[expose, instance_reducible] def unboundWindowExterior (q : ℝ) : MeasurableSpace C(ℝ,ℝ) :=
  MeasurableSpace.comap (fun f : C(ℝ,ℝ) ↦ fun y : ↥((Ioo 0 q)ᶜ) ↦ f y) inferInstance

theorem unboundWindowExterior_antitone : Antitone unboundWindowExterior := by
  intro a b hab
  let ta (f : C(ℝ,ℝ)) (y : ↥((Ioo 0 a)ᶜ)) := f y
  let tb (f : C(ℝ,ℝ)) (y : ↥((Ioo 0 b)ᶜ)) := f y
  let project (f : ↥((Ioo 0 a)ᶜ) → ℝ) (y : ↥((Ioo 0 b)ᶜ)) :=
    f ⟨y.val,fun hy ↦ y.property ⟨hy.1,hy.2.trans_le hab⟩⟩
  have hm : Measurable project := Measurable.of_eval fun y ↦ measurable_pi_apply _
  have hEq : tb = project ∘ ta := rfl
  change MeasurableSpace.comap tb inferInstance ≤ MeasurableSpace.comap ta inferInstance
  rw [hEq,← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hm.comap_le

theorem unboundWindowExterior_le (q : ℝ) : unboundWindowExterior q ≤ (inferInstance : MeasurableSpace C(ℝ,ℝ)) := by
  have hm : Measurable (fun f : C(ℝ,ℝ) ↦ fun y : ↥((Ioo 0 q)ᶜ) ↦ f y) :=
    Measurable.of_eval fun y ↦ ContinuousMap.measurable_eval y.val
  exact hm.comap_le

/-- Spatial endpoints of a uniform deterministic grid starting at one. -/
@[expose] noncomputable def unboundStoppingGrid (n j : ℕ) : ℝ := 1+(j:ℝ)/((n:ℝ)+1)

/-- Round the stopping endpoint down so that the whole grid-bin event is
visible from the exterior of the rounded interval. -/
@[expose] noncomputable def unboundStoppingGridIndex (r K : ℝ) (n : ℕ) (f : C(ℝ,ℝ)) : ℕ :=
  ⌊(unboundWindowStoppingPoint r K f-1)*((n:ℝ)+1)⌋₊

theorem unboundStoppingGridIndex_eq_iff {r K : ℝ} (hr : 0 ≤ r) (n j : ℕ) (f : C(ℝ,ℝ)) :
    unboundStoppingGridIndex r K n f = j ↔
      unboundStoppingGrid n j ≤ unboundWindowStoppingPoint r K f ∧
        unboundWindowStoppingPoint r K f < unboundStoppingGrid n (j+1) := by
  let ℓ := unboundWindowStoppingPoint r K f
  have hℓ : 1 ≤ ℓ := (unboundWindowStoppingPoint_mem hr f).1.1
  have hN : 0 < (n:ℝ)+1 := by positivity
  unfold unboundStoppingGridIndex unboundStoppingGrid
  rw [Nat.floor_eq_iff (mul_nonneg (sub_nonneg.mpr hℓ) hN.le),Nat.cast_add,Nat.cast_one]
  change ((j:ℝ) ≤ (ℓ-1)*((n:ℝ)+1) ∧ (ℓ-1)*((n:ℝ)+1) < (j:ℝ)+1) ↔ _
  rw [← div_le_iff₀ hN,← lt_div_iff₀ hN]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith,by linarith⟩

/-- Each bin event is measurable in the exterior at its own left grid
point. -/
theorem measurableSet_unboundStoppingGridIndex {r K : ℝ} (hr : 0 ≤ r) (n j : ℕ) :
    @MeasurableSet C(ℝ,ℝ) (unboundWindowExterior (unboundStoppingGrid n j))
      {f | unboundStoppingGridIndex r K n f = j} := by
  have hSub : unboundStoppingGrid n j ≤ unboundStoppingGrid n (j+1) := by
    unfold unboundStoppingGrid
    gcongr
    omega
  have hEq : {f | unboundStoppingGridIndex r K n f = j} =
      {f | unboundStoppingGrid n j ≤ unboundWindowStoppingPoint r K f} \
        {f | unboundStoppingGrid n (j+1) ≤ unboundWindowStoppingPoint r K f} := by
    ext f
    simp only [mem_ofPred_eq,Set.mem_sdiff,not_le,unboundStoppingGridIndex_eq_iff hr]
  rw [hEq]
  exact (measurableSet_unboundWindowStoppingPoint_ge hr).diff
    ((unboundWindowExterior_antitone hSub) _ (measurableSet_unboundWindowStoppingPoint_ge hr))

theorem one_le_unboundStoppingGrid (n j : ℕ) : 1 ≤ unboundStoppingGrid n j := by
  unfold unboundStoppingGrid
  exact le_add_of_nonneg_right (by positivity)

theorem unboundStoppingGridIndex_le {r K : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) (n : ℕ) (f : C(ℝ,ℝ)) :
    unboundStoppingGridIndex r K n f ≤ n+1 := by
  have hℓ := (unboundWindowStoppingPoint_mem (K := K) hr f).1.2
  unfold unboundStoppingGridIndex
  apply Nat.floor_le_of_le
  rw [Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ 1*((n:ℝ)+1) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := one_mul _

theorem tendsto_unboundStoppingGrid {r K : ℝ} (hr : 0 ≤ r) (f : C(ℝ,ℝ)) :
    Tendsto (fun n ↦ unboundStoppingGrid n (unboundStoppingGridIndex r K n f)) atTop
      (𝓝 (unboundWindowStoppingPoint r K f)) := by
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (g := fun n : ℕ ↦ 1/((n:ℝ)+1)) (fun _ ↦ dist_nonneg) (fun n ↦ ?_) ?_)
  · let j := unboundStoppingGridIndex r K n f
    have hj := (unboundStoppingGridIndex_eq_iff hr n j f).mp rfl
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hj.1)]
    have hSucc : unboundStoppingGrid n (j+1) = unboundStoppingGrid n j+1/((n:ℝ)+1) := by
      simp only [unboundStoppingGrid,Nat.cast_add,Nat.cast_one,add_div]
      ring
    rw [hSucc] at hj
    linarith [hj.2]
  · simpa only [one_div,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))

end HalfSpaceKPZ.Polymer

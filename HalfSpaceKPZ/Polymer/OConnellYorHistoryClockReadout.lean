module

public import HalfSpaceKPZ.Polymer.OConnellYorHistoryLaw
public import HalfSpaceKPZ.Polymer.OConnellYorHistoryCutObservable

/-! # Measurable configuration readout on the actual history clock law -/

noncomputable section

public section

open Finset MeasureTheory Set
open scoped Classical

namespace HalfSpaceKPZ.Polymer

variable {m : ℕ} {a b : OYParticleConfiguration m}

private theorem measurable_historyClock_of_fibers {X : Type*} [MeasurableSpace X]
    {F : OYHistoryClock a b → X} (h : ∀ p : OYJumpHistory a b, Measurable (fun u ↦ F ⟨p,u⟩)) :
    Measurable F := by
  intro S hS
  exact MeasurableSpace.measurableSet_iInf.mpr fun p ↦ h p hS

private def clockCoordinate (p : OYJumpHistory a b) (i : Fin p.length) (x : OYHistoryClock a b) : ℝ :=
  if h : x.1 = p then (h ▸ x.2) i else 0

private theorem measurable_clockCoordinate (p : OYJumpHistory a b) (i : Fin p.length) :
    Measurable (clockCoordinate p i) := by
  apply measurable_historyClock_of_fibers
  intro q
  by_cases h : q = p
  · subst q
    simpa [clockCoordinate] using measurable_pi_apply i
  · simpa only [clockCoordinate,dite_eq_right h] using
      (measurable_const : Measurable (fun _ : Fin q.length → ℝ ↦ (0:ℝ)))

private theorem measurable_historyClock_tag (p : OYJumpHistory a b) :
    MeasurableSet {x : OYHistoryClock a b | x.1 = p} := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro q
  change MeasurableSet {u : Fin q.length → ℝ | q = p}
  by_cases h : q = p <;> simp [h]

/-- The configuration before the queried time is defined for every history
and measurable jointly in the clock and the queried time. -/
@[expose] def oyHistoryClockConfiguration (x : OYHistoryClock a b) (v : ℝ) : OYParticleConfiguration m :=
  x.1.configurationAt x.2 v

theorem measurable_oyHistoryClockConfiguration_level (i : Fin m) :
    Measurable (fun x : OYHistoryClock a b × ℝ ↦ (oyHistoryClockConfiguration x.1 x.2).level i) := by
  let N (p : OYJumpHistory a b) (x : OYHistoryClock a b × ℝ) : ℕ :=
    ∑ j : Fin p.length, if clockCoordinate p j x.1 < x.2 then 1 else 0
  let L (p : OYJumpHistory a b) (n : ℕ) := (p.states ⟨min n p.length,by omega⟩).level i
  have mN (p : OYJumpHistory a b) : Measurable (N p) :=
    Finset.measurable_sum _ fun j _ ↦ Measurable.ite
      (measurableSet_lt ((measurable_clockCoordinate p j).comp measurable_fst) measurable_snd)
      measurable_const measurable_const
  let F (p : OYJumpHistory a b) (x : OYHistoryClock a b × ℝ) : ℕ :=
    if x.1.1 = p then L p (N p x) else 0
  have mF (p : OYJumpHistory a b) : Measurable (F p) := Measurable.ite
    ((measurable_historyClock_tag p).preimage measurable_fst)
    ((measurable_of_countable (L p)).comp (mN p)) measurable_const
  have hEq (x : OYHistoryClock a b × ℝ) : (oyHistoryClockConfiguration x.1 x.2).level i = ∑ p, F p x := by
    obtain ⟨⟨p,u⟩,v⟩ := x
    rw [Finset.sum_eq_single p]
    · have hN : N p (⟨p,u⟩,v) = oyLeftJumpCount u v := by
        simp only [N,clockCoordinate]
        exact Finset.sum_boole (fun j : Fin p.length ↦ u j < v) univ
      simp only [F,ite_eq_left rfl,hN,L,oyHistoryClockConfiguration,OYJumpHistory.configurationAt,
        min_eq_left (OYJumpHistory.oyLeftJumpCount_le u v)]
    · intro q _ hq
      exact ite_eq_right hq.symm
    · simp
  simp_rw [hEq]
  exact Finset.measurable_sum _ fun p _ ↦ mF p

/-- Joint shared occupation for two independently sampled path families. -/
@[expose] def oyHistoryClockSharedOccupation (x : (OYHistoryClock a b × OYHistoryClock a b) × ℝ) : ℝ :=
  oyParticleCollisionMultiplicity (oyHistoryClockConfiguration x.1.1 x.2)
    (oyHistoryClockConfiguration x.1.2 x.2)

theorem measurable_oyHistoryClockSharedOccupation :
    Measurable (oyHistoryClockSharedOccupation (a := a) (b := b)) := by
  unfold oyHistoryClockSharedOccupation oyParticleCollisionMultiplicity
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  exact Measurable.ite (measurableSet_eq_fun
    ((measurable_oyHistoryClockConfiguration_level (a := a) (b := b) i).comp (measurable_fst.fst.prodMk measurable_snd))
    ((measurable_oyHistoryClockConfiguration_level (a := a) (b := b) j).comp (measurable_fst.snd.prodMk measurable_snd)))
    measurable_const measurable_const

theorem oyParticleCollisionMultiplicity_le (c d : OYParticleConfiguration m) :
    oyParticleCollisionMultiplicity c d ≤ (m:ℝ)^2 := by
  unfold oyParticleCollisionMultiplicity
  calc
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, (1:ℝ) := by
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by split <;> norm_num
    _ = _ := by simp [pow_two]

theorem oyHistoryClockSharedOccupation_nonneg_le (x : (OYHistoryClock a b × OYHistoryClock a b) × ℝ) :
    0 ≤ oyHistoryClockSharedOccupation x ∧ oyHistoryClockSharedOccupation x ≤ (m:ℝ)^2 :=
  ⟨oyParticleCollisionMultiplicity_nonneg _ _,oyParticleCollisionMultiplicity_le _ _⟩

/-- An arbitrary real observable of the countable configuration space has
a measurable readout at each deterministic cut. -/
theorem measurable_oyHistoryClockConfiguration_observable (v : ℝ) (w : OYParticleConfiguration m → ℝ) :
    Measurable (fun x : OYHistoryClock a b ↦ w (oyHistoryClockConfiguration x v)) := by
  let hInj : Function.Injective (fun c : OYParticleConfiguration m ↦ c.level) :=
    fun _ _ h ↦ OYParticleConfiguration.ext h
  let : Countable (OYParticleConfiguration m) := hInj.countable
  have hMeas (c : OYParticleConfiguration m) :
      MeasurableSet {x : OYHistoryClock a b | oyHistoryClockConfiguration x v = c} := by
    have hEq : {x : OYHistoryClock a b | oyHistoryClockConfiguration x v = c} =
        ⋂ i : Fin m, {x | (oyHistoryClockConfiguration x v).level i = c.level i} := by
      ext x
      simp only [Set.mem_ofPred_eq,Set.mem_iInter]
      exact ⟨fun h i ↦ congrArg (fun y : OYParticleConfiguration m ↦ y.level i) h,
        fun h ↦ OYParticleConfiguration.ext (funext h)⟩
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_eq_fun
      ((measurable_oyHistoryClockConfiguration_level i).comp (measurable_id.prodMk measurable_const)) measurable_const
  intro U _
  have hEq : (fun x : OYHistoryClock a b ↦ w (oyHistoryClockConfiguration x v)) ⁻¹' U =
      ⋃ c : {c : OYParticleConfiguration m // w c ∈ U}, {x | oyHistoryClockConfiguration x v = c.val} := by
    ext x
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨⟨_,hx⟩,rfl⟩,fun ⟨c,hc⟩ ↦ hc.symm ▸ c.property⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun c ↦ hMeas c.val

end HalfSpaceKPZ.Polymer

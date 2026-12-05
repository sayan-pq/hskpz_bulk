module

public import HalfSpaceKPZ.Polymer.KPZRankedShiftExterior
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! # A distant translated path can be read from the redraw exterior -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

private abbrev Paths := ℕ → C(ℝ,ℝ)

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

/-- Apply a common continuous change of the observation clock to all ranks. -/
@[expose] def kpzRankedReclock (U : C(ℝ,ℝ)) (f : ℕ → C(ℝ,ℝ)) (i : ℕ) : C(ℝ,ℝ) :=
  (f i).comp U

theorem continuous_kpzRankedReclock (U : C(ℝ,ℝ)) : Continuous (kpzRankedReclock U) :=
  continuous_pi fun i ↦ (ContinuousMap.continuous_precomp U).comp (continuous_apply i)

/-- Joint convergence of changing clock and path holds when the clocks
eventually agree with the identity on each fixed compact. -/
theorem tendsto_kpzRankedReclock_of_eventually_eqOn {ι : Type*} {l : Filter ι}
    {F : ι → ℕ → C(ℝ,ℝ)} {f : ℕ → C(ℝ,ℝ)} (hF : Tendsto F l (𝓝 f))
    {U : ι → C(ℝ,ℝ)} (hU : ∀ K : Set ℝ, IsCompact K → ∀ᶠ n in l, EqOn (U n) id K) :
    Tendsto (fun n ↦ kpzRankedReclock (U n) (F n)) l (𝓝 f) := by
  apply tendsto_pi_nhds.mpr
  intro i
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  have h := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    ((tendsto_pi_nhds.mp hF) i) K hK
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε, hU K hK] with n hn hu x hx
  change dist (f i x) (F n i (U n x)) < ε
  rw [hu hx]
  exact hn x hx

/-- A translated, reclocked ranked path is measurable from the exterior
when all the translated observation clocks stay in that exterior. -/
@[expose] def kpzExteriorReclockedPartner (m : ℕ) (a : ℝ) (T : ℝ≥0) (d : ℝ)
    (U : C(ℝ,ℝ)) (hU : ∀ x, U x+d ∈ OYSpatialOutsideTime a T)
    (e : OYSpatialTopBlockExterior m a T) (i : ℕ) : C(ℝ,ℝ) where
  toFun x := kpzExteriorEval m a T i ⟨U x+d,hU x⟩ e+(U x+d)^2-(U x)^2
  continuous_toFun := by
    have cQ : Continuous (fun x : ℝ ↦ (⟨U x+d,hU x⟩ : OYSpatialOutsideTime a T)) :=
      (U.continuous.add continuous_const).subtype_mk hU
    have cE : Continuous (fun x : OYSpatialOutsideTime a T ↦ kpzExteriorEval m a T i x e) := by
      unfold kpzExteriorEval
      split
      · exact (e.2 _).continuous
      · exact (e.1 _).1.continuous
    exact ((cE.comp cQ).add ((U.continuous.add continuous_const).pow 2)).sub (U.continuous.pow 2)

theorem measurable_kpzExteriorReclockedPartner (m : ℕ) (a : ℝ) (T : ℝ≥0) (d : ℝ)
    (U : C(ℝ,ℝ)) (hU : ∀ x, U x+d ∈ OYSpatialOutsideTime a T) :
    Measurable (kpzExteriorReclockedPartner m a T d U hU) := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  exact ((measurable_kpzExteriorEval m a T i ⟨U x+d,hU x⟩).add_const _).sub_const _

theorem kpzRankedReclock_parabolicShift_eq_exterior (m : ℕ) (a : ℝ) (T : ℝ≥0) (d : ℝ)
    (U : C(ℝ,ℝ)) (hU : ∀ x, U x+d ∈ OYSpatialOutsideTime a T) (f : ℕ → C(ℝ,ℝ)) :
    kpzRankedReclock U (kpzRankedParabolicShift d f) =
      kpzExteriorReclockedPartner m a T d U hU (oySpatialTopBlockExterior m a T f) := by
  funext i
  ext x
  change f i (U x+d)+(U x+d)^2-(U x)^2 =
    kpzExteriorEval m a T i ⟨U x+d,hU x⟩ (oySpatialTopBlockExterior m a T f)+(U x+d)^2-(U x)^2
  rw [kpzExteriorEval_exterior]

/-- For shifts tending either to the right or left, one can clamp the
partner to the appropriate exterior ray and leave every fixed compact
unchanged eventually. -/
theorem exists_kpzExteriorPartner_clocks (a : ℝ) (T : ℝ≥0) {d : ℕ → ℝ}
    (hd : Tendsto d atTop atTop ∨ Tendsto d atTop atBot) :
    ∃ U : ℕ → C(ℝ,ℝ), (∀ n x, U n x+d n ∈ OYSpatialOutsideTime a T) ∧
      ∀ K : Set ℝ, IsCompact K → ∀ᶠ n in atTop, EqOn (U n) id K := by
  rcases hd with h|h
  · let U (n : ℕ) : C(ℝ,ℝ) := ⟨fun x ↦ max x (a+(T:ℝ)-d n), continuous_id.max continuous_const⟩
    refine ⟨U,fun n x ↦ Or.inr ?_, ?_⟩
    · change a+(T:ℝ) ≤ max x (a+(T:ℝ)-d n)+d n
      linarith only [le_max_right x (a+(T:ℝ)-d n)]
    · intro K hK
      obtain ⟨L,hL⟩ := hK.bddBelow
      filter_upwards [h.eventually_ge_atTop (a+(T:ℝ)-L)] with n hn x hx
      exact max_eq_left (by linarith only [hn, hL hx])
  · let U (n : ℕ) : C(ℝ,ℝ) := ⟨fun x ↦ min x (a-d n), continuous_id.min continuous_const⟩
    refine ⟨U,fun n x ↦ Or.inl ?_, ?_⟩
    · change min x (a-d n)+d n ≤ a
      linarith only [min_le_right x (a-d n)]
    · intro K hK
      obtain ⟨L,hL⟩ := hK.bddAbove
      filter_upwards [h.eventually_le_atBot (a-L)] with n hn x hx
      exact min_eq_left (by linarith only [hn, hL hx])

end HalfSpaceKPZ.Polymer

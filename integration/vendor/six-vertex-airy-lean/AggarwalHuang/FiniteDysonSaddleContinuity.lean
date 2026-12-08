import AggarwalHuang.DysonSaddle

/-!
# Continuity of the right saddle and center in finite Dyson starting data
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

/-- The unique critical point to the right of all initial coordinates. -/
def finiteDysonRightSaddle {m : ℕ} {t : ℝ} (ht : 0 < t) (x : Fin (m+1) → ℝ) : ℝ :=
  (existsUnique_finiteDysonSaddle x ht).choose

theorem finiteDysonRightSaddle_spec {m : ℕ} {t : ℝ} (ht : 0 < t) (x : Fin (m+1) → ℝ) :
    (∀ i, x i < finiteDysonRightSaddle ht x) ∧
      finiteDysonReciprocalMoment x (finiteDysonRightSaddle ht x) 2 = criticalCount m/t :=
  (existsUnique_finiteDysonSaddle x ht).choose_spec.1

theorem finiteDysonRightSaddle_eq_of_spec {m : ℕ} {t : ℝ} (ht : 0 < t) (x : Fin (m+1) → ℝ)
    {b : ℝ} (h : (∀ i, x i < b) ∧ finiteDysonReciprocalMoment x b 2 = criticalCount m/t) :
    finiteDysonRightSaddle ht x = b := ((existsUnique_finiteDysonSaddle x ht).choose_spec.2 b h).symm

theorem continuousAt_finiteDysonReciprocalMoment_joint {m k : ℕ}
    {x : Fin (m+1) → ℝ} {b : ℝ} (h : ∀ i, x i < b) :
    ContinuousAt (fun p : (Fin (m+1) → ℝ) × ℝ => finiteDysonReciprocalMoment p.1 p.2 k) (x,b) := by
  unfold finiteDysonReciprocalMoment
  exact tendsto_finset_sum _ (fun i _ =>
    (((continuous_snd.sub ((continuous_apply i).comp continuous_fst)).pow k).continuousAt).inv₀
      (pow_ne_zero _ (sub_pos.mpr (h i)).ne'))

set_option maxHeartbeats 500000 in
theorem continuous_finiteDysonRightSaddle {m : ℕ} {t : ℝ} (ht : 0 < t) :
    Continuous (finiteDysonRightSaddle (m := m) ht) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let b := finiteDysonRightSaddle ht x
  have hb := finiteDysonRightSaddle_spec ht x
  obtain ⟨i,_,hMax⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  let δ := min (ε/2) ((b-x i)/2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr (hb.1 i)))
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hSep (j : Fin (m+1)) : x j < b-δ := by
    have hD := min_le_right (ε/2) ((b-x i)/2)
    have hJ := hMax j (Finset.mem_univ j)
    change δ ≤ (b-x i)/2 at hD
    linarith only [hD,hJ,hb.1 i]
  have hSep' (j : Fin (m+1)) : x j < b+δ := (hb.1 j).trans (lt_add_of_pos_right _ hδ)
  have hL : criticalCount m/t < finiteDysonReciprocalMoment x (b-δ) 2 := by
    rw [← hb.2]
    exact strictAntiOn_finiteDysonReciprocalMoment x (by decide : (2:ℕ) ≠ 0) hSep hb.1 (sub_lt_self _ hδ)
  have hU : finiteDysonReciprocalMoment x (b+δ) 2 < criticalCount m/t := by
    rw [← hb.2]
    exact strictAntiOn_finiteDysonReciprocalMoment x (by decide : (2:ℕ) ≠ 0) hb.1 hSep' (lt_add_of_pos_right _ hδ)
  have hMass (a : ℝ) (hA : ∀ i, x i < a) :
      ContinuousAt (fun y : Fin (m+1) → ℝ => finiteDysonReciprocalMoment y a 2) x := by
    exact ContinuousAt.comp_of_eq (f := fun y : Fin (m+1) → ℝ => (y,a))
      (continuousAt_finiteDysonReciprocalMoment_joint hA)
      ((continuous_id.prodMk continuous_const).continuousAt) rfl
  have hNL := (hMass (b-δ) hSep).eventually (Ioi_mem_nhds hL)
  have hNU := (hMass (b+δ) hSep').eventually (Iio_mem_nhds hU)
  have hS : ∀ᶠ y : Fin (m+1) → ℝ in 𝓝 x, ∀ j, y j < b-δ :=
    eventually_all.mpr fun j => (continuous_apply j).continuousAt.eventually (Iio_mem_nhds (hSep j))
  filter_upwards [hNL,hNU,hS] with y hYl hYu hYs
  let c := finiteDysonRightSaddle ht y
  have hc := finiteDysonRightSaddle_spec ht y
  have hLc : b-δ < c := by
    by_contra! h
    have hh := (strictAntiOn_finiteDysonReciprocalMoment y (by decide : (2:ℕ) ≠ 0)).antitoneOn
      hc.1 hYs h
    rw [hc.2] at hh
    exact hYl.not_ge hh
  have hUc : c < b+δ := by
    by_contra! h
    have hh := (strictAntiOn_finiteDysonReciprocalMoment y (by decide : (2:ℕ) ≠ 0)).antitoneOn
      (fun j => (hYs j).trans (by linarith only [hδ])) hc.1 h
    rw [hc.2] at hh
    exact hYu.not_ge hh
  change dist c b < ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [hLc,hUc,hδε]

/-- The right-edge coordinate associated with the finite saddle. -/
def finiteDysonRightCenter {m : ℕ} {t : ℝ} (ht : 0 < t) (x : Fin (m+1) → ℝ) : ℝ :=
  finiteDysonRightSaddle ht x + (t/criticalCount m)*finiteDysonReciprocalMoment x (finiteDysonRightSaddle ht x) 1

theorem continuous_finiteDysonRightCenter {m : ℕ} {t : ℝ} (ht : 0 < t) :
    Continuous (finiteDysonRightCenter (m := m) ht) := by
  apply (continuous_finiteDysonRightSaddle ht).add
  apply continuous_const.mul
  apply continuous_iff_continuousAt.mpr
  intro x
  exact ContinuousAt.comp_of_eq (f := fun y : Fin (m+1) → ℝ => (y,finiteDysonRightSaddle ht y))
    (continuousAt_finiteDysonReciprocalMoment_joint (finiteDysonRightSaddle_spec ht x).1)
    ((continuous_id.prodMk (continuous_finiteDysonRightSaddle ht)).continuousAt) rfl

end
end AggarwalHuang

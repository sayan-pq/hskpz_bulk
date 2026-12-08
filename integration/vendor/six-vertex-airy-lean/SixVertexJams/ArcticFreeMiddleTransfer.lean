import SixVertexJams.ArcticCollarTransfer

namespace SixVertexJams.WindowLowerTail

open Set Filter Spectral Probe Brownian LineEnsemble RowBridge
open scoped Topology

noncomputable section

/-- The uniform finite free-bridge estimate for an event in a middle window.
The endpoints lie in the arctic column frame and their heights are
confined to a fixed box, including data with small adjacent gaps. -/
def ArcticFreeMiddleBound (P : Parameters) (m : ℕ) (T : ℝ)
    (E : ℝ → ℝ → ℝ → Block m → Prop) : Prop :=
  ∀ {N d : ℕ → ℕ} {u : ℕ → ℝ} {v : ℝ} (_hN : Tendsto N atTop atTop)
    (_hu : ∀ i, 0 < u i) (_hv : 0 < v) (_hU : Tendsto u atTop (𝓝 v)) (_hd : ∀ i, 0 < d i)
    (l r A : ℕ → ℝ) (_hl : Tendsto l atTop (𝓝 (-T))) (_hr : Tendsto r atTop (𝓝 T))
    (_hDur : ∀ i, r i - l i = (d i : ℝ) / probeTimeScale P (N i) (u i))
    (_hA : ∀ i, A i = (N i + 1 : ℝ) * curveAbscissaAtTilt P (u i) +
      stepMean P.weights (u i) * (probeTimeScale P (N i) (u i) * l i) - 1),
  ∀ M > 0, ∀ ε > 0, ∃ ρ > 0, ∀ᶠ i in atTop,
    let Q := probeVerticalScale P (N i) (u i)
    let w := stepMean P.weights (u i)
    ∀ D : Data m (d i) (N i + 1), D.lower = Wall.absent _ → D.upper = Wall.absent _ →
      0 < RowBridge.partition P.weights 0 D →
      (∀ j : Fin (m + 1), |((D.start j).val - A i) / Q| ≤ M ∧
        |((D.finish j).val - A i - w * (d i : ℝ)) / Q| ≤ M) →
      (@eventProbability _ _ _ P.weights 0 D (fun y => E ρ (l i) (r i) (rescaledArray 0 (A i) w Q y))
        (Classical.decPred _)) ≤ ε

theorem tendsto_arcticGridTime_firstRowAfter (P : Parameters)
    {N : ℕ → ℕ} {u : ℕ → ℝ} {t : ℝ} (hu : ∀ i, 0 < u i)
    (hMesh : Tendsto (fun i => (probeTimeScale P (N i) (u i))⁻¹) atTop (𝓝 0))
    (ht : ∀ i, 0 ≤ arcticRowTime P (N i) (u i) t) :
    Tendsto (fun i => arcticGridTime P (N i) (u i) (firstRowAfter P (N i) (u i) t)) atTop (𝓝 t) := by
  have hU := (tendsto_const_nhds (x := t)).add hMesh
  rw [add_zero] at hU
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU
    (fun i => (arcticGridTime_firstRowAfter P (N i) (hu i) (ht i)).1.le)
    (fun i => (arcticGridTime_firstRowAfter P (N i) (hu i) (ht i)).2)

theorem tendsto_arcticGridTime_lastRowAtOrBefore (P : Parameters)
    {N : ℕ → ℕ} {u : ℕ → ℝ} {t : ℝ} (hu : ∀ i, 0 < u i)
    (hMesh : Tendsto (fun i => (probeTimeScale P (N i) (u i))⁻¹) atTop (𝓝 0))
    (ht : ∀ i, 0 ≤ arcticRowTime P (N i) (u i) t) :
    Tendsto (fun i => arcticGridTime P (N i) (u i) (lastRowAtOrBefore P (N i) (u i) t)) atTop (𝓝 t) := by
  have hL := (tendsto_const_nhds (x := t)).sub hMesh
  rw [sub_zero] at hL
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hL tendsto_const_nhds
    (fun i => (arcticGridTime_lastRowAtOrBefore P (N i) (hu i) (ht i)).1.le)
    (fun i => (arcticGridTime_lastRowAtOrBefore P (N i) (hu i) (ht i)).2)

set_option maxHeartbeats 2700000 in
/-- A rare free event on the middle interval is rare for the actual
arctic configuration on every strictly smaller physical interval. -/
theorem exists_eventually_arctic_event_bound_of_free_middle (P : Parameters) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) {u : ℕ → ℝ} (hu : ∀ i, 0 < u i)
    {v T S : ℝ} (hv : 0 < v) (hU : Tendsto u atTop (𝓝 v))
    (hT : 0 < T) (hST : S < T) {m : ℕ}
    (E : ℝ → ℝ → ℝ → Block m → Prop) (F : ℝ → Ensemble → Prop)
    (hF : ∀ ρ l r : ℝ, l ≤ -S → S ≤ r → l < r → ∀ L,
      F ρ L → E ρ l r (extractBlock l r 0 m L))
    (hFree : ArcticFreeMiddleBound P m T E) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ᶠ i in atTop,
      probabilityOnConfigurations P.weights (fun σ : Configuration (N i + 1) =>
        F ρ (arcticEnsemble P σ (u i))) ≤ ε := by
  have hWin := eventually_exists_arcticRoundedCollar P hN hv hU hT m
  have hUSet : ∀ᶠ i in atTop, u i ∈ Icc (v / 2) (2 * v) := hU (Icc_mem_nhds (by linarith) (by linarith))
  have hBox := hN.eventually (eventually_arcticRowTime_in_rank_range P (half_pos hv)
    (show v / 2 ≤ 2 * v by linarith) (show 0 ≤ 4 * T by positivity) 0)
  have hRows : ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ 4 * T → 0 ≤ arcticRowTime P (N i) (u i) t := by
    filter_upwards [hBox, hUSet] with i hi hui
    exact fun t ht => (hi (u i) hui t ht).1
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp (hWin.and hRows)
  let ns (i : ℕ) := N (i + i₀)
  let us (i : ℕ) := u (i + i₀)
  have hns : Tendsto ns atTop atTop := hN.comp (tendsto_add_atTop_nat i₀)
  have hus : ∀ i, 0 < us i := fun i => hu (i + i₀)
  have hUs : Tendsto us atTop (𝓝 v) := hU.comp (tendsto_add_atTop_nat i₀)
  have hW (i : ℕ) := (hi₀ (i + i₀) (by omega)).1
  choose d hd B J hJ using hW
  let a (i : ℕ) := arcticGridTime P (ns i) (us i) (B i).firstRow
  let b (i : ℕ) := arcticGridTime P (ns i) (us i) (B i).endRow
  let l (i : ℕ) := arcticGridTime P (ns i) (us i) ((B i).absRow (J i).left)
  let r (i : ℕ) := arcticGridTime P (ns i) (us i) ((B i).absRow (J i).right)
  let A (i : ℕ) := arcticBlockIntercept P (ns i) (us i) ((B i).absRow (J i).left)
  have hMesh := tendsto_inv_atTop_zero.comp (tendsto_probe_scales P ns hns us hv hUs).2.1
  have hRow (t : ℝ) (ht : |t| ≤ 4 * T) (i : ℕ) : 0 ≤ arcticRowTime P (ns i) (us i) t :=
    (hi₀ (i + i₀) (by omega)).2 t ht
  have hT1 : |T| ≤ 4 * T := by rw [abs_of_pos hT]; linarith only [hT]
  have hT4 : |4 * T| ≤ 4 * T := by rw [abs_of_pos (by positivity)]
  have ha : Tendsto a atTop (𝓝 (-(4 * T))) := by
    exact (tendsto_arcticGridTime_firstRowAfter P hus hMesh (hRow _ (by simpa only [abs_neg] using hT4))).congr
      fun i => congrArg (arcticGridTime P (ns i) (us i)) (hJ i).2.2.1.symm
  have hb : Tendsto b atTop (𝓝 (4 * T)) :=
    (tendsto_arcticGridTime_lastRowAtOrBefore P hus hMesh (hRow _ hT4)).congr
      fun i => congrArg (arcticGridTime P (ns i) (us i)) (hJ i).2.2.2.1.symm
  have hl : Tendsto l atTop (𝓝 (-T)) := by
    exact (tendsto_arcticGridTime_firstRowAfter P hus hMesh (hRow _ (by simpa only [abs_neg] using hT1))).congr
      fun i => congrArg (arcticGridTime P (ns i) (us i)) (hJ i).2.2.2.2.1.symm
  have hr : Tendsto r atTop (𝓝 T) :=
    (tendsto_arcticGridTime_lastRowAtOrBefore P hus hMesh (hRow _ hT1)).congr
      fun i => congrArg (arcticGridTime P (ns i) (us i)) (hJ i).2.2.2.2.2.1.symm
  have hJlen (i : ℕ) : 0 < (J i).middleLength := (hJ i).2.2.2.2.2.2
  have hDur (i : ℕ) : r i - l i = ((J i).middleLength : ℝ) / probeTimeScale P (ns i) (us i) :=
    arcticCollar_middle_times P (us i) (B i) (J i)
  have hGrid := eventually_arcticCollar_grid P hT hus hd B J ha hb hl hr
  have hA (i : ℕ) : A i = (ns i + 1 : ℝ) * curveAbscissaAtTilt P (us i) +
      stepMean P.weights (us i) * (probeTimeScale P (ns i) (us i) * l i) - 1 :=
    arcticBlockIntercept_grid P (ns i) (hus i) ((B i).absRow (J i).left)
  have hFree' := hFree hns hus hv hUs hJlen l r A hl hr hDur hA
  obtain ⟨ρ, hρ, hOut⟩ := exists_eventually_arcticCollar_event_bound P hns hus hv hUs
    (show -(4 * T) < 4 * T by linarith only [hT]) hd B J (fun i => (hJ i).1)
    (fun i => (hJ i).2.1) hJlen ha hb hGrid E hFree' hε
  have hLeft := hl.eventually_lt_const (show -T < -S by linarith only [hST])
  have hRight := hr.eventually_const_lt hST
  have hFinal : ∀ᶠ i in atTop, probabilityOnConfigurations P.weights (fun σ : Configuration (ns i + 1) =>
      F ρ (arcticEnsemble P σ (us i))) ≤ ε := by
    filter_upwards [hOut, hLeft, hRight] with i hi hil hir
    refine (probabilityOnConfigurations_mono P.weights (fun σ h => hF ρ (l i) (r i) hil.le hir.le ?_ _ h)).trans hi
    have h := hDur i
    have hd' : (0 : ℝ) < (J i).middleLength := by exact_mod_cast hJlen i
    apply sub_pos.mp
    rw [h]
    exact div_pos hd' (probeTimeScale_pos P (ns i) (hus i))
  refine ⟨ρ, hρ, ?_⟩
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp hFinal
  refine eventually_atTop.mpr ⟨j₀ + i₀, fun j hj => ?_⟩
  let G (k : ℕ) := probabilityOnConfigurations P.weights (fun σ : Configuration (N k + 1) =>
    F ρ (arcticEnsemble P σ (u k))) ≤ ε
  have h : G (j - i₀ + i₀) := hj₀ (j - i₀) (by omega)
  have he : j - i₀ + i₀ = j := by omega
  exact he ▸ h

end

end SixVertexJams.WindowLowerTail

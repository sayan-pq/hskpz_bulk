import SixVertexJams.CollarTubeGeometry
import SixVertexJams.AffineBridgeTube
import SixVertexJams.RowBridgeScalarLimit
import SixVertexJams.RowBridgeInteractionLimit
import SixVertexJams.FreeBridgeExtremalTails

namespace SixVertexJams.RowBridge.CollarCut

open Set Filter MeasureTheory Brownian Probe
open scoped Topology ENNReal

noncomputable section

def loweredEndpointTarget (M : ℝ) {m : ℕ} (j : Fin (m + 1)) : ℝ := -M - 2 - j.val

private theorem loweredEndpointTarget_le {m : ℕ} (M : ℝ) (j : Fin (m + 1)) :
    loweredEndpointTarget M (Fin.last m) ≤ loweredEndpointTarget M j := by
  have h : (j.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  unfold loweredEndpointTarget
  simp only [Fin.val_last]
  linarith only [h]

private theorem floor_of_loweredEndpoint_le {B : ℕ} (b : Fin B) {a R M x : ℝ}
    (hR : 0 < R) (hX : x ≤ -M - 2) (hLo : 0 ≤ a + R * x)
    (hb : -M ≤ ((b.val : ℝ) - a) / R) :
    ⌊a + R * x⌋₊ ≤ b.val := by
  have hc := (le_div_iff₀ hR).mp hb
  have hm := mul_le_mul_of_nonneg_left hX hR.le
  have h : a + R * x ≤ (b.val : ℝ) := by linarith only [hc, hm, hR]
  exact_mod_cast (Nat.floor_le hLo).trans h

private def loweredCollarData {m n B : ℕ} (D : Data m n B) (a v R M : ℝ) (hR : 0 < R)
    (hRoomStart : 0 ≤ a + R * loweredEndpointTarget M (Fin.last m))
    (hRoomFinish : 0 ≤ a + v * (n : ℝ) + R * loweredEndpointTarget M (Fin.last m))
    (hS : ∀ j, -M ≤ (((D.start j).val : ℝ) - a) / R)
    (hF : ∀ j, -M ≤ (((D.finish j).val : ℝ) - (a + v * (n : ℝ))) / R) : Data m n B where
  start := fun j => ⟨⌊a + R * loweredEndpointTarget M j⌋₊, by
    have hRoom := hRoomStart.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (loweredEndpointTarget_le M j) hR.le) a)
    have hX : loweredEndpointTarget M j ≤ -M - 2 := by
      unfold loweredEndpointTarget
      linarith only [Nat.cast_nonneg (α := ℝ) j.val]
    exact (floor_of_loweredEndpoint_le (D.start j) hR hX hRoom (hS j)).trans_lt (D.start j).isLt⟩
  finish := fun j => ⟨⌊a + v * (n : ℝ) + R * loweredEndpointTarget M j⌋₊, by
    have hRoom := hRoomFinish.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (loweredEndpointTarget_le M j) hR.le) (a + v * (n : ℝ)))
    have hX : loweredEndpointTarget M j ≤ -M - 2 := by
      unfold loweredEndpointTarget
      linarith only [Nat.cast_nonneg (α := ℝ) j.val]
    exact (floor_of_loweredEndpoint_le (D.finish j) hR hX hRoom (hF j)).trans_lt (D.finish j).isLt⟩
  lower := Wall.absent n
  upper := Wall.absent n

private theorem tendsto_rounded_endpoint {a R : ℕ → ℝ} {x : ℝ}
    (hR : ∀ i, 0 < R i) (hRtop : Tendsto R atTop atTop)
    (hLo : ∀ i, 0 ≤ a i + R i * x) :
    Tendsto (fun i => ((⌊a i + R i * x⌋₊ : ℕ) - a i) / R i) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hInv := tendsto_inv_atTop_zero.comp hRtop
  filter_upwards [hInv.eventually_lt_const hε] with i hi
  have hAbs := Nat.abs_floor_sub_le (hLo i)
  rw [Real.dist_eq]
  have he : (((⌊a i + R i * x⌋₊ : ℕ) : ℝ) - a i) / R i - x =
      (((⌊a i + R i * x⌋₊ : ℕ) : ℝ) - (a i + R i * x)) / R i := by
    field_simp [(hR i).ne']
    ring
  rw [he, abs_div, abs_of_pos (hR i)]
  exact (div_le_div_of_nonneg_right hAbs (hR i).le).trans_lt (by simpa only [one_div] using hi)

private theorem rescaledScalarLaw_ball_le_inCollarTube {n B : ℕ} (W : Weights) (o : ℤ)
    (D : Data 0 n B) (hD : 0 < partition W o D.withoutWalls) (hn : 0 < n)
    (a v R : ℝ) (f : UnitPath) :
    (rescaledScalarBridgeLaw W o D hD a v R : Measure UnitPath).real (Metric.ball f (1 / 8)) ≤
      (@eventProbability _ _ _ W o D.withoutWalls (inCollarTube o a v R (bridgeGrid n) f) (Classical.decPred _)) := by
  classical
  let ψ : Array 0 n B → UnitPath := rescaledColumnPath (n := n) a v R ∘ scalarColumns o
  let μ := probabilityMeasure W o D.withoutWalls hD
  change (μ.map ψ).real (Metric.ball f (1 / 8)) ≤ _
  rw [Measure.real, Measure.map_apply (measurable_of_countable _) Metric.isOpen_ball.measurableSet]
  change μ.real _ ≤ _
  rw [probabilityMeasure_real_apply]
  apply eventProbability_mono
  intro z hz t
  have ht := (ContinuousMap.dist_apply_le_dist (f := ψ z) (g := f) (bridgeGrid n t)).trans_lt (Metric.mem_ball.mp hz)
  rw [Real.dist_eq] at ht
  change |rescaledColumnPath a v R (scalarColumns o z) (bridgeGrid n t) - f (bridgeGrid n t)| < 1 / 8 at ht
  rw [rescaledColumnPath_grid hn] at ht
  exact ht.le

set_option maxHeartbeats 2300000 in
/-- The actual finite collar normalizers have a positive limiting lower
bound when the outer endpoints and wall stay in the prescribed height box. -/
theorem exists_eventually_collarAcceptance_lower_bound (W : Weights) (hW : W.admissible) (m : ℕ)
    {S : Set ℝ} (hS : IsCompact S) (hSpos : S ⊆ Ioi 0)
    (n B : ℕ → ℕ) (D : ∀ i, Data m (n i) (B i)) (J : ∀ i, CollarCut (n i))
    (a lam R : ℕ → ℝ) (M : ℝ)
    (hn : ∀ i, 0 < n i) (hN : Tendsto n atTop atTop)
    (hLam : ∀ i, 0 < lam i) (hLamS : ∀ᶠ i in atTop, lam i ∈ S)
    (hR : ∀ i, 0 < R i) (hRtop : Tendsto R atTop atTop) {c : ℝ} (hc : 0 < c)
    (hScale : Tendsto (fun i => probeBlockScale W (lam i) (n i) / R i) atTop (𝓝 c))
    (hDrift : Tendsto (fun i => stepMean W (lam i) / R i) atTop (𝓝 0))
    (hUpper : ∀ i, (D i).upper = Wall.absent (n i))
    (hOut : ∀ i, 0 < partition W 0 ((D i).collar (J i)))
    (hEndpointsStart : ∀ i j, -M ≤ ((((D i).start j).val : ℝ) - a i) / R i)
    (hEndpointsFinish : ∀ i j, -M ≤ ((((D i).finish j).val : ℝ) - (a i + stepMean W (lam i) * (n i : ℝ))) / R i)
    (hRoomStart : ∀ i, 0 ≤ a i + R i * loweredEndpointTarget M (Fin.last m))
    (hRoomFinish : ∀ i, 0 ≤ a i + stepMean W (lam i) * (n i : ℝ) + R i * loweredEndpointTarget M (Fin.last m))
    (hGrid : ∀ i (t : Fin (n i + 1)), (J i).left ≤ t → t ≤ (J i).right →
      (bridgeGrid (n i) t : ℝ) ∈ Icc (1 / 3) (2 / 3))
    (hWall : ∀ i (t : Fin (n i + 1)),
      rescaleColumn (a i) (stepMean W (lam i)) (R i) t ((D i).lower.height t) ≤ M) :
    ∃ κ > 0, ∀ᶠ i in atTop, κ ≤ partition W 0 (D i) / partition W 0 ((D i).collar (J i)) := by
  classical
  let v (i : ℕ) := stepMean W (lam i)
  let finishBase (i : ℕ) := a i + v i * (n i : ℝ)
  let F (i : ℕ) : Data m (n i) (B i) := loweredCollarData (D i) (a i) (v i) (R i) M
    (hR i) (hRoomStart i) (hRoomFinish i) (hEndpointsStart i) (hEndpointsFinish i)
  have hV (i : ℕ) : 0 < v i := by
    dsimp [v]
    rw [stepMean_eq_rowSlope]
    exact rowSlope_pos (pow_pos (div_pos W.c_pos W.b_pos) _) (hLam i)
  have hS' (i : ℕ) (j : Fin (m + 1)) : (F i).start j ≤ (D i).start j := by
    change ⌊a i + R i * loweredEndpointTarget M j⌋₊ ≤ ((D i).start j).val
    apply floor_of_loweredEndpoint_le ((D i).start j) (M := M) (hR i)
    · unfold loweredEndpointTarget
      linarith only [Nat.cast_nonneg (α := ℝ) j.val]
    · exact (hRoomStart i).trans (add_le_add_left
        (mul_le_mul_of_nonneg_left (loweredEndpointTarget_le M j) (hR i).le) _)
    · exact hEndpointsStart i j
  have hF' (i : ℕ) (j : Fin (m + 1)) : (F i).finish j ≤ (D i).finish j := by
    change ⌊finishBase i + R i * loweredEndpointTarget M j⌋₊ ≤ ((D i).finish j).val
    apply floor_of_loweredEndpoint_le ((D i).finish j) (M := M) (hR i)
    · unfold loweredEndpointTarget
      linarith only [Nat.cast_nonneg (α := ℝ) j.val]
    · exact (hRoomFinish i).trans (add_le_add_left
        (mul_le_mul_of_nonneg_left (loweredEndpointTarget_le M j) (hR i).le) _)
    · exact hEndpointsFinish i j
  have hEnd (i : ℕ) (j : Fin (m + 1)) : (F i).start j ≤ (F i).finish j := by
    change ⌊a i + R i * loweredEndpointTarget M j⌋₊ ≤
      ⌊a i + v i * (n i : ℝ) + R i * loweredEndpointTarget M j⌋₊
    apply Nat.floor_mono
    exact add_le_add_right (le_add_of_nonneg_right (mul_nonneg (hV i).le (Nat.cast_nonneg _))) _
  have hScalar (i : ℕ) (j : Fin (m + 1)) :
      0 < partition W 0 ((F i).rankBridge j) :=
    partition_withoutWalls_pos W 0 ((F i).rankBridge j) (hn i) (hEnd i j)
  let E (i : ℕ) (j : Fin (m + 1)) :=
    inCollarTube (B := B i) 0 (a i) (v i) (R i) (bridgeGrid (n i)) (collarTubeTarget M j)
  have hTube (j : Fin (m + 1)) : ∃ q > 0, ∀ᶠ i in atTop,
      q ≤ @eventProbability _ _ _ W 0 ((F i).rankBridge j) (E i j) (Classical.decPred _) := by
    let y := loweredEndpointTarget M j
    have hLo (i : ℕ) : 0 ≤ a i + R i * y :=
      (hRoomStart i).trans (add_le_add_left (mul_le_mul_of_nonneg_left (loweredEndpointTarget_le M j) (hR i).le) _)
    have hHi (i : ℕ) : 0 ≤ finishBase i + R i * y :=
      (hRoomFinish i).trans (add_le_add_left (mul_le_mul_of_nonneg_left (loweredEndpointTarget_le M j) (hR i).le) _)
    have hStart := tendsto_rounded_endpoint (a := a) (x := y) hR hRtop hLo
    have hFinish := tendsto_rounded_endpoint (a := finishBase) (x := y) hR hRtop hHi
    have hFinish' : Tendsto (fun i => ((column 0 ((F i).finish j) : ℝ) - a i - v i * (n i : ℝ)) / R i)
        atTop (𝓝 y) := by
      refine hFinish.congr fun i => ?_
      simp only [column, zero_add, Int.cast_natCast, F, loweredCollarData, finishBase, sub_add_eq_sub_sub, y]
    have hStart' : Tendsto (fun i => ((column 0 ((F i).start j) : ℝ) - a i) / R i) atTop (𝓝 y) := by
      refine hStart.congr fun i => ?_
      simp only [column, zero_add, Int.cast_natCast, F, loweredCollarData, y]
    have hLaw := tendsto_rescaledScalarBridgeLaw W hS hSpos n B (fun i => (F i).rankBridge j) (fun _ => 0)
      a lam R hn hN (fun i => hEnd i j) (fun i => hScalar i j) hLam hLamS hR hc hStart' hFinish' hScale
    have hPos := affineUnitBridgeMeasure_tube_pos hc y y (collarTubeTarget M j)
      (collarTubeTarget_zero M j) (collarTubeTarget_one M j) (by norm_num : 0 < (1 / 8 : ℝ) / 2)
    obtain ⟨q, hq, hqEv⟩ := exists_eventually_measure_ball_pos_of_tendsto hLaw tendsto_const_nhds
      (by norm_num : 0 < (1 / 8 : ℝ)) hPos
    let q₀ := min q 1
    have hq₀ : 0 < q₀ := lt_min hq zero_lt_one
    have hq₀top : q₀ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    refine ⟨q₀.toReal, ENNReal.toReal_pos hq₀.ne' hq₀top, ?_⟩
    filter_upwards [hqEv] with i hi
    let μ := rescaledScalarBridgeLaw W 0 ((F i).rankBridge j) (hScalar i j) (a i) (v i) (R i)
    haveI : IsProbabilityMeasure (μ : Measure UnitPath) := μ.prop
    have he := ENNReal.toReal_mono (measure_ne_top (μ : Measure UnitPath) _)
      ((min_le_left q 1).trans hi)
    exact he.trans (rescaledScalarLaw_ball_le_inCollarTube W 0 ((F i).rankBridge j)
      (hScalar i j) (hn i) (a i) (v i) (R i) (collarTubeTarget M j))
  choose q hq hQ using hTube
  let κ := ∏ j : Fin (m + 1), q j
  have hκ : 0 < κ := Finset.prod_pos fun j _ => hq j
  refine ⟨κ, hκ, ?_⟩
  have hSmall (j : Fin (m + 1)) : ∀ᶠ i in atTop, ∀ t : Fin (n i),
      collarTubeTarget M j (bridgeGrid (n i) t.succ) - collarTubeTarget M j (bridgeGrid (n i) t.castSucc) ≤ 1 / 8 := by
    obtain ⟨ρ, hρ, hCont⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (collarTubeTarget M j).continuous) (1 / 8) (by norm_num)
    filter_upwards [(tendsto_bridgeGrid_mesh hN).eventually_lt_const hρ] with i hi t
    have hx := hCont (show dist (bridgeGrid (n i) t.succ) (bridgeGrid (n i) t.castSucc) < ρ by
      rwa [bridgeGrid_adjacent_distance (hn i)])
    exact (le_abs_self _).trans (by simpa only [Real.dist_eq] using hx.le)
  have hTrend := hDrift.eventually_lt_const (by norm_num : (0 : ℝ) < 3 / 8)
  filter_upwards [eventually_all.mpr hQ, eventually_all.mpr hSmall, hTrend] with i hTube hStep hv
  have hTrend' : v i < R i * (3 / 8) := by
    simpa only [mul_comm] using (div_lt_iff₀ (hR i)).mp hv
  have hh := (J i).prod_collarTube_le_meanAcceptance W hW 0 (D i) (F i) (hUpper i)
    rfl rfl (hS' i) (hF' i) (hOut i) (hR i) hTrend' (bridgeGrid (n i)) (hGrid i) hStep (hWall i)
    (hScalar i) (fun j => (hq j).trans_le (hTube j))
  exact (Finset.prod_le_prod (fun j _ => (hq j).le) (fun j _ => hTube j)).trans hh

end

end SixVertexJams.RowBridge.CollarCut

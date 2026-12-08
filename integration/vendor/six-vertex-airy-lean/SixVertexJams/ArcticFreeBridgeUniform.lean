import SixVertexJams.ArcticFreeEventLimits

namespace SixVertexJams.WindowLowerTail

open Set Filter Spectral Probe Brownian LineEnsemble RowBridge MeasureTheory
open scoped Topology

noncomputable section

/-- Strict ordering on the open time interval, allowing colliding endpoints. -/
def InteriorBridgeOrder {m : ℕ} (L : Block m) : Prop :=
  ∀ t : UnitTime, 0 < (t : ℝ) → (t : ℝ) < 1 → StrictAnti (fun j : Fin (m + 1) => L j t)

/-- The weak limit assertion for standard deviation-normalized free bridges
with possibly colliding limiting endpoints. -/
def StandardFreeBridgeLimit (P : Parameters) (m : ℕ) : Prop :=
  ∀ {B d : ℕ → ℕ} {u : ℕ → ℝ} {v : ℝ}
    (_hu : ∀ i, 0 < u i) (_hv : 0 < v) (_hU : Tendsto u atTop (𝓝 v))
    (_hd : ∀ i, 0 < d i) (_hdTop : Tendsto d atTop atTop)
    (D : ∀ i, Data m (d i) (B i)) (hD : ∀ i, 0 < RowBridge.partition P.weights 0 (D i))
    (_hLower : ∀ i, (D i).lower = Wall.absent _) (_hUpper : ∀ i, (D i).upper = Wall.absent _)
    (a R : ℕ → ℝ) (_hR : ∀ i, 0 < R i) (_hRtop : Tendsto R atTop atTop)
    (_hScale : Tendsto (fun i => probeBlockScale P.weights (u i) (d i) / R i) atTop (𝓝 1))
    (_hDrift : Tendsto (fun i => stepMean P.weights (u i) / R i) atTop (𝓝 0))
    (_hCap : ∀ C > 0, ∀ᶠ i in atTop, ∀ j : Fin (m + 1),
      C * R i ≤ ((D i).start j).val ∧ ((D i).finish j).val + C * R i < (B i : ℝ))
    {x y : Fin (m + 1) → ℝ} (_hx : Antitone x) (_hy : Antitone y)
    (_hStart : ∀ j, Tendsto (fun i => (((D i).start j).val - a i) / R i) atTop (𝓝 (x j)))
    (_hFinish : ∀ j, Tendsto (fun i => (((D i).finish j).val - a i -
      stepMean P.weights (u i) * (d i : ℝ)) / R i) atTop (𝓝 (y j))),
    ∃ μ : ProbabilityMeasure (Block m),
      Tendsto (fun i => rescaledBridgeLaw P.weights 0 (D i) (hD i) (a i) (stepMean P.weights (u i)) (R i))
        atTop (𝓝 μ) ∧ ∀ᵐ L ∂(μ : Measure (Block m)), InteriorBridgeOrder L

theorem eventProbability_eq_real_rescaledBridgeLaw {m n B : ℕ} (W : Weights) (o : ℤ)
    (D : Data m n B) (hD : 0 < RowBridge.partition W o D) (a v R : ℝ)
    (G : Set (Block m)) (hG : MeasurableSet G) :
    (@eventProbability _ _ _ W o D (fun x => rescaledArray o a v R x ∈ G) (Classical.decPred _)) =
      (rescaledBridgeLaw W o D hD a v R : Measure (Block m)).real G := by
  classical
  change _ = ((RowBridge.probabilityMeasure W o D hD).map (rescaledArray o a v R)).real G
  rw [Measure.real, Measure.map_apply (measurable_of_countable _) hG]
  exact (RowBridge.probabilityMeasure_real_apply _ _ _ _ _).symm

theorem interiorBridgeOrder_scale {m : ℕ} {L : Block m} (hL : InteriorBridgeOrder L)
    {c : ℝ} (hc : 0 < c) : InteriorBridgeOrder (scaleBridgeBlock c L) := by
  intro t ht ht' j k hjk
  change c * L k t < c * L j t
  exact mul_lt_mul_of_pos_left (hL t ht ht' hjk) hc

theorem ae_interiorBridgeOrder_scale {m : ℕ} (μ : ProbabilityMeasure (Block m))
    (hμ : ∀ᵐ L ∂(μ : Measure (Block m)), InteriorBridgeOrder L) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ L ∂(μ.map (continuous_scaleBridgeBlock c).measurable.aemeasurable : Measure (Block m)),
      InteriorBridgeOrder L := by
  let e := (scaleBridgeBlockHomeomorph (m := m) c hc.ne').toMeasurableEquiv
  change ∀ᶠ L in ae ((μ : Measure (Block m)).map e), InteriorBridgeOrder L
  rw [← MeasurableEquiv.map_ae]
  exact hμ.mono fun L hL => interiorBridgeOrder_scale hL hc

set_option maxHeartbeats 3400000 in
/-- A standard-scale free-bridge weak limit yields uniform estimates for
actual middle data by compactness of the rescaled endpoint vectors. -/
theorem arcticFreeMiddleBound_of_standardFreeBridgeLimit (P : Parameters) {m : ℕ}
    {T : ℝ} (hT : 0 < T) (E : ℝ → ℝ → ℝ → Block m → Prop)
    (hE : ∀ ρ l r, MeasurableSet {L : Block m | E ρ l r L})
    (hLimit : StandardFreeBridgeLimit P m)
    (hEvent : ∀ {μs : ℕ → ProbabilityMeasure (Block m)} {μ : ProbabilityMeasure (Block m)},
      Tendsto μs atTop (𝓝 μ) → (∀ᵐ L ∂(μ : Measure (Block m)), InteriorBridgeOrder L) →
      ∀ {l r ρ : ℕ → ℝ}, Tendsto l atTop (𝓝 (-T)) → Tendsto r atTop (𝓝 T) →
      Tendsto ρ atTop (𝓝 0) →
      Tendsto (fun i => (μs i : Measure (Block m)).real {L | E (ρ i) (l i) (r i) L}) atTop (𝓝 0)) :
    ArcticFreeMiddleBound P m T E := by
  classical
  intro N d u v hN hu hv hU hd l r A hl hr hDur hA M hM ε hε
  let Q (i : ℕ) := probeVerticalScale P (N i) (u i)
  let w (i : ℕ) := stepMean P.weights (u i)
  let c := Real.sqrt (2 * (T - -T))
  let R (i : ℕ) := c * Q i
  have hc : 0 < c := Real.sqrt_pos.2 (mul_pos two_pos (by linarith only [hT]))
  have hQ (i : ℕ) : 0 < Q i := probeVerticalScale_pos P (N i) (hu i)
  have hR (i : ℕ) : 0 < R i := mul_pos hc (hQ i)
  let Box (i : ℕ) (D : Data m (d i) (N i + 1)) :=
    ∀ j : Fin (m + 1), |((D.start j).val - A i) / Q i| ≤ M ∧
      |((D.finish j).val - A i - w i * (d i : ℝ)) / Q i| ≤ M
  let Prob (i : ℕ) (ρ : ℝ) (D : Data m (d i) (N i + 1)) :=
    @eventProbability _ _ _ P.weights 0 D (fun y => E ρ (l i) (r i) (rescaledArray 0 (A i) (w i) (Q i) y))
      (Classical.decPred _)
  change ∃ ρ > 0, ∀ᶠ i in atTop, ∀ D : Data m (d i) (N i + 1),
    D.lower = Wall.absent _ → D.upper = Wall.absent _ → 0 < RowBridge.partition P.weights 0 D →
      Box i D → Prob i ρ D ≤ ε
  by_contra! hBad
  let ρ (j : ℕ) := 1 / (j + 1 : ℝ)
  have hPick (j : ℕ) : ∃ i ≥ j, ∃ D : Data m (d i) (N i + 1),
    D.lower = Wall.absent _ ∧ D.upper = Wall.absent _ ∧
    0 < RowBridge.partition P.weights 0 D ∧ Box i D ∧ ε < Prob i (ρ j) D := by
    have hNot := not_eventually.mp (hBad (ρ j) (by dsimp [ρ]; positivity))
    obtain ⟨i, hi, hi'⟩ := frequently_atTop.mp hNot j
    push_neg at hi'
    exact ⟨i, hi, hi'⟩
  choose f hf D hD using hPick
  have hfTop : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
  let x (i : ℕ) (j : Fin (m + 1)) := (((D i).start j).val - A (f i)) / R (f i)
  let y (i : ℕ) (j : Fin (m + 1)) := (((D i).finish j).val - A (f i) - w (f i) * (d (f i) : ℝ)) / R (f i)
  let K := {z : Fin (m + 1) → ℝ | ∀ j, z j ∈ Icc (-(M / c)) (M / c)}
  have hK : IsCompact K := isCompact_pi_infinite fun _ => isCompact_Icc
  have hBox (i : ℕ) : (x i, y i) ∈ K ×ˢ K := by
    constructor <;> intro j
    · obtain ⟨hj, _⟩ := (hD i).2.2.2.1 j
      change x i j ∈ Icc (-(M / c)) (M / c)
      apply abs_le.mp
      change |x i j| ≤ M / c
      have hh : x i j = (((D i).start j).val - A (f i)) / Q (f i) / c := by
        dsimp [x, R]; field_simp
      rw [hh, abs_div, abs_of_pos hc]
      exact div_le_div_of_nonneg_right hj hc.le
    · obtain ⟨_, hj⟩ := (hD i).2.2.2.1 j
      change y i j ∈ Icc (-(M / c)) (M / c)
      apply abs_le.mp
      change |y i j| ≤ M / c
      have hh : y i j = (((D i).finish j).val - A (f i) - w (f i) * (d (f i) : ℝ)) / Q (f i) / c := by
        dsimp [y, R]; field_simp
      rw [hh, abs_div, abs_of_pos hc]
      exact div_le_div_of_nonneg_right hj hc.le
  obtain ⟨z, hz, g, hg, hConv⟩ := (hK.prod hK).tendsto_subseq hBox
  have hgTop : Tendsto g atTop atTop := hg.tendsto_atTop
  let p (i : ℕ) := f (g i)
  have hpTop : Tendsto p atTop atTop := hfTop.comp hgTop
  have hS (j : Fin (m + 1)) : Tendsto (fun i => x (g i) j) atTop (𝓝 (z.1 j)) :=
    ((continuous_apply j).comp continuous_fst).continuousAt.tendsto.comp hConv
  have hF (j : Fin (m + 1)) : Tendsto (fun i => y (g i) j) atTop (𝓝 (z.2 j)) :=
    ((continuous_apply j).comp continuous_snd).continuousAt.tendsto.comp hConv
  have hx : Antitone z.1 := by
    intro j k hjk
    apply le_of_tendsto_of_tendsto' (hS k) (hS j)
    intro i
    exact div_le_div_of_nonneg_right (sub_le_sub_right
      (by exact_mod_cast (bridgeData_ordered_endpoints_of_partition_pos ((hD (g i)).2.2.1)).1 hjk) _)
      (hR (p i)).le
  have hy : Antitone z.2 := by
    intro j k hjk
    apply le_of_tendsto_of_tendsto' (hF k) (hF j)
    intro i
    exact div_le_div_of_nonneg_right (sub_le_sub_right (sub_le_sub_right
      (by exact_mod_cast (bridgeData_ordered_endpoints_of_partition_pos ((hD (g i)).2.2.1)).2.1 hjk) _) _)
      (hR (p i)).le
  have hQtop := (tendsto_probe_scales P N hN u hv hU).1
  have hDur' : Tendsto (fun i => (d i : ℝ) / probeTimeScale P (N i) (u i)) atTop (𝓝 (T - -T)) :=
    (hr.sub hl).congr hDur
  have hDtop := tendsto_arcticFreeBridge_latticeLength P hN hv hU hu (show 0 < T - -T by linarith only [hT]) hDur'
  have hScale : Tendsto (fun i => probeBlockScale P.weights (u i) (d i) / R i) atTop (𝓝 1) := by
    have he := (tendsto_probeBlockScale_div_probeVerticalScale P N d u u hu hu hv hU hU hDur').div_const c
    change Tendsto (fun i => probeBlockScale P.weights (u i) (d i) / Q i / c) atTop (𝓝 (c / c)) at he
    rw [div_self hc.ne'] at he
    exact he.congr fun i => by dsimp only [R]; rw [div_div, mul_comm (Q i)]
  have hRtop := hQtop.const_mul_atTop hc
  have hDrift : Tendsto (fun i => w i / R i) atTop (𝓝 0) := by
    have hw := (hasDerivAt_stepMean P.weights hv).continuousAt.tendsto.comp hU
    simpa only [div_eq_mul_inv, mul_zero] using hw.mul (tendsto_inv_atTop_zero.comp hRtop)
  have hCapacity (C : ℝ) (hC : 0 < C) : ∀ᶠ i in atTop, ∀ j : Fin (m + 1),
      C * R (p i) ≤ ((D (g i)).start j).val ∧
      ((D (g i)).finish j).val + C * R (p i) < (N (p i) + 1 : ℝ) := by
    have hh := eventually_arcticFreeBridge_capacity P (hN.comp hpTop) hv (hU.comp hpTop)
      (hl.comp hpTop) (hr.comp hpTop) (fun i => hDur (p i)) (fun i => hA (p i))
      (fun i => D (g i)) hM.le (fun i => (hD (g i)).2.2.2.1) (C * c) (mul_pos hC hc)
    simpa only [R, mul_assoc, Function.comp_apply] using hh
  obtain ⟨μ, hμ, hOrd⟩ := hLimit (fun i => hu (p i)) hv (hU.comp hpTop)
    (fun i => hd (p i)) (hDtop.comp hpTop) (fun i => D (g i))
    (fun i => (hD (g i)).2.2.1) (fun i => (hD (g i)).1) (fun i => (hD (g i)).2.1)
    (A ∘ p) (R ∘ p) (fun i => hR (p i)) (hRtop.comp hpTop) (hScale.comp hpTop) (hDrift.comp hpTop)
    (by simpa only [Nat.cast_add, Nat.cast_one, Function.comp_apply] using hCapacity) hx hy hS hF
  let ν := μ.map (continuous_scaleBridgeBlock c).measurable.aemeasurable
  have hActual : Tendsto (fun i => rescaledBridgeLaw P.weights 0 (D (g i)) (hD (g i)).2.2.1
    (A (p i)) (w (p i)) (Q (p i))) atTop (𝓝 ν) := by
    have hMapped := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ (continuous_scaleBridgeBlock c)
    exact hMapped.congr fun i => rescaledBridgeLaw_eq_scaled P.weights 0 (D (g i)) (hD (g i)).2.2.1
      (A (p i)) (w (p i)) (Q (p i)) c hc.ne' (hQ (p i)).ne'
  have hVan := hEvent hActual (ae_interiorBridgeOrder_scale μ hOrd hc) (hl.comp hpTop) (hr.comp hpTop)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hgTop)
  obtain ⟨i, hi⟩ := (hVan.eventually_lt_const hε).exists
  have hEq := eventProbability_eq_real_rescaledBridgeLaw P.weights 0 (D (g i)) (hD (g i)).2.2.1
    (A (p i)) (w (p i)) (Q (p i)) {L | E (ρ (g i)) (l (p i)) (r (p i)) L} (hE _ _ _)
  have hProb : ε < Prob (p i) (ρ (g i)) (D (g i)) := (hD (g i)).2.2.2.2
  exact (not_lt_of_ge (le_of_lt hi)) (hEq ▸ hProb)

end

end SixVertexJams.WindowLowerTail

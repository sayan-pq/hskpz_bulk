import SixVertexJams.BrownianBridgeEndpointTightness
import SixVertexJams.IteratedBridgeSandwich

/-!
# Removing the endpoint perturbations in the lattice bridge limit
-/

namespace SixVertexJams.RowBridge

open Set Filter MeasureTheory Brownian Probe LineEnsemble
open scoped Topology

noncomputable section

private def perturbStep (ε R : ℝ) : ℤ := (⌈ε * R⌉ : ℤ)

private theorem perturbStep_nonneg {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    0 ≤ perturbStep ε R := by
  have h := (Int.le_ceil (ε * R)).trans' (mul_nonneg hε.le hR.le)
  exact_mod_cast h

private theorem tendsto_perturbStep_div {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hPos : ∀ i, 0 < R i) (ε : ℝ) :
    Tendsto (fun i => (perturbStep ε (R i) : ℝ) / R i) atTop (𝓝 ε) := by
  have hDiv := tendsto_inv_atTop_zero.comp hR
  have hU := (tendsto_const_nhds (x := ε)).add hDiv
  rw [add_zero] at hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU ?_ ?_
  · intro i
    exact (le_div_iff₀ (hPos i)).mpr (Int.le_ceil _)
  · intro i
    apply (div_le_iff₀ (hPos i)).mpr
    change (perturbStep ε (R i) : ℝ) ≤ (ε + (R i)⁻¹) * R i
    rw [add_mul, inv_mul_cancel₀ (hPos i).ne']
    exact (Int.ceil_lt_add_one (ε * R i)).le

private def perturbedData {m n B : ℕ} (D : Data m n B) (q : Fin (m + 1) → ℤ) : Data m n B := by
  classical
  exact if h : EndpointTranslation D q then translateFreeEndpoints D q h else D

private theorem perturbedData_pos {m n B : ℕ} (W : Weights) (o : ℤ) {D : Data m n B}
    (hD : 0 < partition W o D) {q : Fin (m + 1) → ℤ} (hq : Antitone q) :
    0 < partition W o (perturbedData D q) := by
  unfold perturbedData
  split
  · exact partition_translateFreeEndpoints_pos W o hD q ‹_› hq
  · exact hD

private theorem perturbedData_lower {m n B : ℕ} {D : Data m n B}
    (hD : D.lower = Wall.absent n) (q : Fin (m + 1) → ℤ) :
    (perturbedData D q).lower = Wall.absent n := by
  unfold perturbedData
  split
  · rfl
  · exact hD

private theorem perturbedData_upper {m n B : ℕ} {D : Data m n B}
    (hD : D.upper = Wall.absent n) (q : Fin (m + 1) → ℤ) :
    (perturbedData D q).upper = Wall.absent n := by
  unfold perturbedData
  split
  · rfl
  · exact hD

private theorem sameData_ordered {m n B : ℕ} (D : Data m n B) : D.Ordered D :=
  ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ w h => ⟨w, h, le_rfl⟩,
    fun _ w h => ⟨w, h, le_rfl⟩, fun _ w h => ⟨w, h, le_rfl⟩, fun _ w h => ⟨w, h, le_rfl⟩⟩

private theorem perturbedData_orderedBelow {m n B : ℕ} {D : Data m n B}
    (hD : D.upper = Wall.absent n) {q : Fin (m + 1) → ℤ} (hq : ∀ j, q j ≤ 0) :
    (perturbedData D q).Ordered D := by
  unfold perturbedData
  split
  · exact translateFreeEndpoints_orderedBelow D q ‹_› hq hD
  · exact sameData_ordered D

private theorem perturbedData_orderedAbove {m n B : ℕ} {D : Data m n B}
    (hD : D.lower = Wall.absent n) {q : Fin (m + 1) → ℤ} (hq : ∀ j, 0 ≤ q j) :
    D.Ordered (perturbedData D q) := by
  unfold perturbedData
  split
  · exact translateFreeEndpoints_orderedAbove D q ‹_› hq hD
  · exact sameData_ordered D

private theorem eventually_EndpointTranslation {m : ℕ} {n B : ℕ → ℕ}
    (D : ∀ i, Data m (n i) (B i)) (R : ℕ → ℝ)
    (hR : Tendsto R atTop atTop) (hPos : ∀ i, 0 < R i)
    (hEnd : ∀ i j, (D i).start j ≤ (D i).finish j)
    (hCapacity : ∀ C > 0, ∀ᶠ i in atTop, ∀ j : Fin (m + 1),
      C * R i ≤ ((D i).start j).val ∧ ((D i).finish j).val + C * R i < B i)
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) {c : Fin (m + 1) → ℤ}
    (hc : ∀ j, |(c j : ℝ)| ≤ C) :
    ∀ᶠ i in atTop, EndpointTranslation (D i) (fun j => c j * perturbStep ε (R i)) := by
  have hCeil (i : ℕ) : (perturbStep ε (R i) : ℝ) < ε * R i + 1 := Int.ceil_lt_add_one _
  filter_upwards [hCapacity (C * (ε + 1)) (mul_pos hC (by linarith)), hR.eventually_ge_atTop 1] with i hi hRi
  have hBound (j : Fin (m + 1)) :
      |((c j * perturbStep ε (R i) : ℤ) : ℝ)| ≤ C * (ε + 1) * R i := by
    have hP : 0 ≤ (perturbStep ε (R i) : ℝ) := by exact_mod_cast perturbStep_nonneg hε (hPos i)
    rw [Int.cast_mul, abs_mul, abs_of_nonneg hP]
    have hD : (perturbStep ε (R i) : ℝ) ≤ (ε + 1) * R i := by
      linarith only [hCeil i, hRi]
    rw [mul_assoc]
    exact mul_le_mul (hc j) hD hP hC.le
  have hStart (j : Fin (m + 1)) :
      0 ≤ ((D i).start j).val + ((c j * perturbStep ε (R i) : ℤ) : ℝ) := by
    linarith only [(hi j).1, (abs_le.mp (hBound j)).1]
  have hFinish (j : Fin (m + 1)) :
      ((D i).finish j).val + ((c j * perturbStep ε (R i) : ℤ) : ℝ) < B i := by
    linarith only [(hi j).2, (abs_le.mp (hBound j)).2]
  have hOrd (j : Fin (m + 1)) : ((D i).start j).val ≤ (D i).finish j := hEnd i j
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · exact_mod_cast hStart j
  · exact_mod_cast (show ((D i).start j).val + ((c j * perturbStep ε (R i) : ℤ) : ℝ) < B i from
      lt_of_le_of_lt (add_le_add_right (by exact_mod_cast hOrd j) _) (hFinish j))
  · exact_mod_cast (show 0 ≤ ((D i).finish j).val + ((c j * perturbStep ε (R i) : ℤ) : ℝ) from
      le_trans (hStart j) (add_le_add_right (by exact_mod_cast hOrd j) _))
  · exact_mod_cast hFinish j

private theorem limit_perturbedEndpoint {m : ℕ} {n B : ℕ → ℕ}
    (D : ∀ i, Data m (n i) (B i)) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) (hPos : ∀ i, 0 < R i)
    (o : ℕ → ℤ) (b : ℕ → ℝ) (start : Bool) {x : Fin (m + 1) → ℝ}
    {ε : ℝ} (c : Fin (m + 1) → ℤ)
    (hValid : ∀ᶠ i in atTop, EndpointTranslation (D i) (fun j => c j * perturbStep ε (R i)))
    (hE : ∀ j, Tendsto (fun i =>
      ((column (o i) ((if start then (D i).start else (D i).finish) j) : ℝ) - b i) / R i)
      atTop (𝓝 (x j))) (j : Fin (m + 1)) :
    Tendsto (fun i => let U := perturbedData (D i) (fun j => c j * perturbStep ε (R i))
      ((column (o i) ((if start then U.start else U.finish) j) : ℝ) - b i) / R i)
      atTop (𝓝 (x j + (c j : ℝ) * ε)) := by
  have hStep := (tendsto_perturbStep_div hR hPos ε).const_mul (c j : ℝ)
  apply ((hE j).add hStep).congr'
  filter_upwards [hValid] with i hi
  have he : (column (o i)
      ((if start then (translateFreeEndpoints (D i) _ hi).start else
        (translateFreeEndpoints (D i) _ hi).finish) j)) =
      column (o i) ((if start then (D i).start else (D i).finish) j) + c j * perturbStep ε (R i) := by
    cases start
    · exact column_translateFreeEndpoints_finish _ _ _ _ _
    · exact column_translateFreeEndpoints_start _ _ _ _ _
  simp only [perturbedData, dif_pos hi, he, Int.cast_add, Int.cast_mul]
  rw [← mul_div_assoc, ← add_div]
  congr 1
  ring

private def raiseCoefficient {m : ℕ} (j : Fin (m + 1)) : ℤ :=
  (m : ℤ) + 1 - j.val

private def lowerCoefficient {m : ℕ} (j : Fin (m + 1)) : ℤ :=
  -((j.val : ℤ) + 1)

private theorem raiseCoefficient_nonneg {m : ℕ} (j : Fin (m + 1)) : 0 ≤ raiseCoefficient j := by
  unfold raiseCoefficient
  have h := j.isLt
  omega

private theorem lowerCoefficient_nonpos {m : ℕ} (j : Fin (m + 1)) : lowerCoefficient j ≤ 0 := by
  unfold lowerCoefficient
  omega

private theorem raiseCoefficient_anti (m : ℕ) : Antitone (@raiseCoefficient m) := by
  intro i j h
  have hh : i.val ≤ j.val := h
  unfold raiseCoefficient
  omega

private theorem lowerCoefficient_anti (m : ℕ) : Antitone (@lowerCoefficient m) := by
  intro i j h
  have hh : i.val ≤ j.val := h
  unfold lowerCoefficient
  omega

private theorem raiseCoefficient_abs_le {m : ℕ} (j : Fin (m + 1)) :
    |(raiseCoefficient j : ℝ)| ≤ (m : ℝ) + 1 := by
  rw [abs_of_nonneg (by exact_mod_cast raiseCoefficient_nonneg j), raiseCoefficient]
  push_cast
  exact sub_le_self _ (Nat.cast_nonneg _)

private theorem lowerCoefficient_abs_le {m : ℕ} (j : Fin (m + 1)) :
    |(lowerCoefficient j : ℝ)| ≤ (m : ℝ) + 1 := by
  rw [abs_of_nonpos (by exact_mod_cast lowerCoefficient_nonpos j), lowerCoefficient]
  push_cast
  have h : (j.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  linarith only [h]

set_option maxHeartbeats 3500000 in
/-- The lattice coalescing limit reduces to the weakly continuous extension
of the Brownian law, with explicit comparisons to translated endpoints. -/
theorem tendsto_rescaledFreeBridgeLaw_of_endpoint_approximation {m : ℕ}
    (W : Weights) (hW : W.admissible) {S : Set ℝ} (hS : IsCompact S) (hSpos : S ⊆ Ioi 0)
    (n B : ℕ → ℕ) (D : ∀ i, Data m (n i) (B i)) (o : ℕ → ℤ) (a lam R : ℕ → ℝ)
    (hn : ∀ i, 0 < n i) (hN : Tendsto n atTop atTop)
    (hD : ∀ i, 0 < partition W (o i) (D i))
    (hLam : ∀ i, 0 < lam i) (hLamS : ∀ᶠ i in atTop, lam i ∈ S) (hR : ∀ i, 0 < R i)
    (hRT : Tendsto R atTop atTop)
    {x y : Fin (m + 1) → ℝ} (hx : Antitone x) (hy : Antitone y)
    (hStart : ∀ j : Fin (m + 1), Tendsto
      (fun i => ((column (o i) ((D i).start j) : ℝ) - a i) / R i) atTop (𝓝 (x j)))
    (hFinish : ∀ j : Fin (m + 1), Tendsto
      (fun i => ((column (o i) ((D i).finish j) : ℝ) - a i - stepMean W (lam i) * (n i : ℝ)) / R i)
        atTop (𝓝 (y j)))
    (hScale : Tendsto (fun i => probeBlockScale W (lam i) (n i) / R i) atTop (𝓝 1))
    (hDrift : Tendsto (fun i => stepMean W (lam i) / R i) atTop (𝓝 0))
    (hLower : ∀ i, (D i).lower = Wall.absent (n i))
    (hUpper : ∀ i, (D i).upper = Wall.absent (n i))
    (hCapacity : ∀ C > 0, ∀ᶠ i in atTop, ∀ j : Fin (m + 1),
      C * R i ≤ ((D i).start j).val ∧ ((D i).finish j).val + C * R i < B i)
    (e : ℕ → ℝ) (he : ∀ k, 0 < e k) {μ : ProbabilityMeasure (Block m)}
    (hLo : Tendsto (fun k => freeBrownianBlockLaw (freeBridgeLower x (e k)) (freeBridgeLower y (e k))
      (strictAnti_freeBridgeLower hx (he k)) (strictAnti_freeBridgeLower hy (he k))) atTop (𝓝 μ))
    (hHi : Tendsto (fun k => freeBrownianBlockLaw (freeBridgeRaise x (e k)) (freeBridgeRaise y (e k))
      (strictAnti_freeBridgeRaise hx (he k)) (strictAnti_freeBridgeRaise hy (he k))) atTop (𝓝 μ)) :
    Tendsto (fun i => rescaledBridgeLaw W (o i) (D i) (hD i) (a i) (stepMean W (lam i)) (R i))
      atTop (𝓝 μ) := by
  let v (i : ℕ) := stepMean W (lam i)
  let q (c : Fin (m + 1) → ℤ) (k i : ℕ) (j : Fin (m + 1)) := c j * perturbStep (e k) (R i)
  have hq (c : Fin (m + 1) → ℤ) (hc : Antitone c) (k i : ℕ) : Antitone (q c k i) :=
    fun _ _ h => mul_le_mul_of_nonneg_right (hc h) (perturbStep_nonneg (he k) (hR i))
  let p (c : Fin (m + 1) → ℤ) (k i : ℕ) := perturbedData (D i) (q c k i)
  let hPart (c : Fin (m + 1) → ℤ) (hc : Antitone c) (k i : ℕ) :
      0 < partition W (o i) (p c k i) := perturbedData_pos W (o i) (hD i) (hq c hc k i)
  let ν (c : Fin (m + 1) → ℤ) (hc : Antitone c) (k i : ℕ) :=
    rescaledBridgeLaw W (o i) (p c k i) (hPart c hc k i) (a i) (v i) (R i)
  have hEnd (i : ℕ) (j : Fin (m + 1)) : (D i).start j ≤ (D i).finish j :=
    start_le_finish_of_partition_pos (hD i) j
  have hLim (c : Fin (m + 1) → ℤ) (hc : Antitone c) (hcBound : ∀ j, |(c j : ℝ)| ≤ (m : ℝ) + 1)
      (k : ℕ) (hs : StrictAnti (fun j => x j + (c j : ℝ) * e k))
      (hf : StrictAnti (fun j => y j + (c j : ℝ) * e k)) :
      Tendsto (ν c hc k) atTop (𝓝 (freeBrownianBlockLaw _ _ hs hf)) := by
    have hCap := eventually_EndpointTranslation D R hRT hR hEnd hCapacity
      (he k) (show 0 < (m : ℝ) + 1 by positivity) hcBound
    apply tendsto_rescaledFreeBridgeLaw W hW hS hSpos n B (p c k) o a lam R hn hN
      (fun i j => start_le_finish_of_partition_pos (hPart c hc k i) j) (hPart c hc k)
      hLam hLamS hR hs hf _ _ hScale hDrift
      (fun i => perturbedData_lower (hLower i) _) (fun i => perturbedData_upper (hUpper i) _)
    · exact limit_perturbedEndpoint D R hRT hR o a true c hCap hStart
    · intro j
      have hE (j : Fin (m + 1)) : Tendsto (fun i =>
          ((column (o i) ((D i).finish j) : ℝ) - (a i + v i * (n i : ℝ))) / R i)
          atTop (𝓝 (y j)) := by
        simpa only [← sub_sub] using hFinish j
      have h := limit_perturbedEndpoint D R hRT hR o (fun i => a i + v i * n i) false c hCap hE j
      simpa only [Bool.false_eq_true, if_false, ← sub_sub] using h
  have hBelow (k i : ℕ) : (p lowerCoefficient k i).Ordered (D i) :=
    perturbedData_orderedBelow (hUpper i) (fun j =>
      mul_nonpos_of_nonpos_of_nonneg (lowerCoefficient_nonpos j) (perturbStep_nonneg (he k) (hR i)))
  have hAbove (k i : ℕ) : (D i).Ordered (p raiseCoefficient k i) :=
    perturbedData_orderedAbove (hLower i) (fun j =>
      mul_nonneg (raiseCoefficient_nonneg j) (perturbStep_nonneg (he k) (hR i)))
  have hCouple (k i : ℕ) := exists_rescaledBridge_orderedCoupling (hn i) W hW (o i)
    (hBelow k i) (hAbove k i) (hPart lowerCoefficient (lowerCoefficient_anti m) k i)
    (hD i) (hPart raiseCoefficient (raiseCoefficient_anti m) k i) (a i) (v i) (hR i)
  choose κ hκ using hCouple
  apply tendsto_of_iterated_bridge_couplings _ _ _ κ
    (fun k => Eventually.of_forall fun i => (hκ k i).1)
    (fun k => Eventually.of_forall fun i => (hκ k i).2.2.1) _ _ hLo hHi
  · intro k
    have hs : (fun j => x j + (lowerCoefficient j : ℝ) * e k) = freeBridgeLower x (e k) := by
      funext j
      simp [lowerCoefficient, freeBridgeLower, sub_eq_add_neg]; ring
    have hf : (fun j => y j + (lowerCoefficient j : ℝ) * e k) = freeBridgeLower y (e k) := by
      funext j
      simp [lowerCoefficient, freeBridgeLower, sub_eq_add_neg]; ring
    have h := hLim lowerCoefficient (lowerCoefficient_anti m) lowerCoefficient_abs_le k
      (hs ▸ strictAnti_freeBridgeLower hx (he k)) (hf ▸ strictAnti_freeBridgeLower hy (he k))
    have hlaw : freeBrownianBlockLaw (fun j => x j + (lowerCoefficient j : ℝ) * e k)
        (fun j => y j + (lowerCoefficient j : ℝ) * e k)
        (hs ▸ strictAnti_freeBridgeLower hx (he k)) (hf ▸ strictAnti_freeBridgeLower hy (he k)) =
        freeBrownianBlockLaw (freeBridgeLower x (e k)) (freeBridgeLower y (e k))
          (strictAnti_freeBridgeLower hx (he k)) (strictAnti_freeBridgeLower hy (he k)) := by
      unfold freeBrownianBlockLaw
      rw [hs, hf]
    rw [hlaw] at h
    exact h.congr (fun i => (hκ k i).2.1.symm)
  · intro k
    have hs : (fun j => x j + (raiseCoefficient j : ℝ) * e k) = freeBridgeRaise x (e k) := by
      funext j
      simp [raiseCoefficient, freeBridgeRaise]
    have hf : (fun j => y j + (raiseCoefficient j : ℝ) * e k) = freeBridgeRaise y (e k) := by
      funext j
      simp [raiseCoefficient, freeBridgeRaise]
    have h := hLim raiseCoefficient (raiseCoefficient_anti m) raiseCoefficient_abs_le k
      (hs ▸ strictAnti_freeBridgeRaise hx (he k)) (hf ▸ strictAnti_freeBridgeRaise hy (he k))
    have hlaw : freeBrownianBlockLaw (fun j => x j + (raiseCoefficient j : ℝ) * e k)
        (fun j => y j + (raiseCoefficient j : ℝ) * e k)
        (hs ▸ strictAnti_freeBridgeRaise hx (he k)) (hf ▸ strictAnti_freeBridgeRaise hy (he k)) =
        freeBrownianBlockLaw (freeBridgeRaise x (e k)) (freeBridgeRaise y (e k))
          (strictAnti_freeBridgeRaise hx (he k)) (strictAnti_freeBridgeRaise hy (he k)) := by
      unfold freeBrownianBlockLaw
      rw [hs, hf]
    rw [hlaw] at h
    exact h.congr (fun i => (hκ k i).2.2.2.symm)

end

end SixVertexJams.RowBridge

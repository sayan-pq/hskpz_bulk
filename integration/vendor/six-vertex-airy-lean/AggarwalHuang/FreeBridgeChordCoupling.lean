import AggarwalHuang.UnitBridgeGapComparison
import SixVertexJams.BrownianBridgeReversal

/-!
# Zero-error right-endpoint chord coupling and time reversal for free bridges

Using the site-update coupling engine from `GaussianMeshOrderedSweep` together with
exact prefix-displacement bounds from `OneWallMidpoint`, we obtain the zero-error
right-endpoint perturbation coupling (Lemma 2.4(2) of [U] / Lemma `uvv`(2) of
Aggarwal–Huang) for `freeBrownianBlockLaw`, as well as time-reversal invariance
of `freeBrownianBlockLaw`.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

set_option maxHeartbeats 1200000

/-! ### Part 1: Exact top-displacement coupling for one-slice Gaussian midpoints -/

private theorem midpointDisplacementOrder_compose_exact {n : ℕ} {D E : ℝ}
    {x y z : Fin n → ℝ}
    (h₁ : midpointDisplacementOrder 0 0 0 D x y)
    (h₂ : midpointDisplacementOrder 0 0 0 E y z) :
    midpointDisplacementOrder 0 0 0 (D + E) x z :=
  ⟨fun _ _ hij => by linarith only [h₁.1 hij, h₂.1 hij],
   fun i => ⟨by linarith only [(h₁.2 i).1, (h₂.2 i).1], by linarith only [(h₁.2 i).2, (h₂.2 i).2]⟩⟩

private theorem finite_of_fst_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ξ : Measure (α × β)} {μ : Measure α} [IsFiniteMeasure μ] (h : ξ.fst = μ) :
    IsFiniteMeasure ξ := by
  constructor
  rw [← show ξ.fst univ = ξ univ by rw [Measure.fst_apply MeasurableSet.univ, preimage_univ], h]
  exact measure_lt_top _ _

/-- Exact displacement bound in the one-slice Gaussian midpoint coupling with no floor:
if `x (Fin.last m) ≤ y (Fin.last m)` and `endpointGap x j ≤ endpointGap y j` for all `j`,
then `(lowerMidpointLaw x v none, lowerMidpointLaw y v none)` admits a coupling with
`Antitone (z.2 - z.1)` and `0 ≤ z.2 i - z.1 i ≤ y 0 - x 0` almost surely. -/
theorem exists_lowerMidpoint_of_endpointGaps_exactDisplacementCoupling {m : ℕ}
    {x y : Fin (m + 1) → ℝ} (hx : StrictAnti x)
    {v : NNReal} (hv : v ≠ 0)
    (hLast : x (Fin.last m) ≤ y (Fin.last m))
    (hG : ∀ j, endpointGap x j ≤ endpointGap y j) :
    ∃ ξ : Measure ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)),
      ξ.fst = lowerMidpointLaw x v none ∧
      ξ.snd = lowerMidpointLaw y v none ∧
      ∀ᵐ z ∂ξ, Antitone (fun i => z.2 i - z.1 i) ∧
        ∀ i, 0 ≤ z.2 i - z.1 i ∧ z.2 i - z.1 i ≤ y 0 - x 0 := by
  let δ : ℝ := y (Fin.last m) - x (Fin.last m)
  have hδ : 0 ≤ δ := sub_nonneg.mpr hLast
  let y₀ : Fin (m + 1) → ℝ := fun i => y i - δ
  have hLast₀ : x (Fin.last m) = y₀ (Fin.last m) := by dsimp only [y₀, δ]; ring
  have hG₀ : ∀ j, endpointGap x j ≤ endpointGap y₀ j := fun j => by
    have hEq : endpointGap y₀ j = endpointGap y j := by simp [endpointGap, y₀]
    rw [hEq]
    exact hG j
  obtain ⟨z, hZ0, hZm, hZStep, hZmLe⟩ := exists_endpoint_prefix_chain hLast₀ hG₀
  have hAnti (n : ℕ) : StrictAnti (z n) := by
    apply Fin.strictAnti_iff_succ_lt.mpr
    intro i
    have hPos : 0 < endpointGap x i := sub_pos.mpr (hx (Fin.castSucc_lt_succ (i := i)))
    exact sub_pos.mp (hPos.trans_le (hZmLe n i).1)
  have hChain (n : ℕ) (hn : n ≤ m) :
      ∃ ξ : Measure ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)),
        ξ.fst = lowerMidpointLaw x v none ∧
        ξ.snd = lowerMidpointLaw (z n) v none ∧
        ∀ᵐ q ∂ξ, midpointDisplacementOrder 0 0 0 (z n 0 - x 0) q.1 q.2 := by
    induction n with
    | zero =>
      rw [hZ0, sub_self]
      let diag (u : Fin (m + 1) → ℝ) := (u, u)
      have hDiag : Measurable diag := measurable_id.prodMk measurable_id
      refine ⟨(lowerMidpointLaw x v none).map diag, ?_, ?_, ?_⟩
      · rw [Measure.fst, Measure.map_map measurable_fst hDiag]; exact Measure.map_id
      · rw [Measure.snd, Measure.map_map measurable_snd hDiag]; exact Measure.map_id
      · apply (ae_map_iff hDiag.aemeasurable (measurableSet_midpointDisplacementOrder 0 0 0 0)).mpr
        exact ae_of_all _ fun u => by simp [diag, midpointDisplacementOrder, Antitone]
    | succ n ih =>
      obtain ⟨ξ, hL, hR, hξ⟩ := ih (by omega)
      let j : Fin m := ⟨n, by omega⟩
      let E : ℝ := endpointGap y₀ j - endpointGap x j
      obtain ⟨ζ, hL', hR', hζ⟩ :=
        exists_lowerMidpoint_translatePrefix_displacementCoupling (z n) (hAnti n) hv none j
          (sub_nonneg.mpr (hG₀ j))
      have hZ : z (n + 1) = translateEndpointPrefix (z n) j E := hZStep j
      have hTopEq : z (n + 1) 0 - x 0 = (z n 0 - x 0) + E := by
        rw [hZ]
        change (if (0 : ℕ) ≤ j.val then z n 0 + E else z n 0) - x 0 = (z n 0 - x 0) + E
        rw [if_pos (Nat.zero_le _)]
        ring
      letI := lowerMidpointLaw_isProbability x hv none
      letI := lowerMidpointLaw_isProbability (z n) hv none
      letI : IsFiniteMeasure ξ := finite_of_fst_eq hL
      letI : IsFiniteMeasure ζ := finite_of_fst_eq hL'
      obtain ⟨π, hπ₁, hπ₂, hπ⟩ := exists_composed_coupling (hR.trans hL'.symm) hξ hζ
        (measurableSet_midpointDisplacementOrder 0 0 0 ((z n 0 - x 0) + E))
        (fun _ _ _ h₁ h₂ => midpointDisplacementOrder_compose_exact h₁ h₂)
      rw [← hTopEq] at hπ
      exact ⟨π, hπ₁.trans hL, hπ₂.trans (hR'.trans (congrArg (fun w => lowerMidpointLaw w v none) hZ).symm), hπ⟩
  obtain ⟨ξ₀, hL₀, hR₀, hOrd₀⟩ := hChain m le_rfl
  rw [hZm] at hR₀ hOrd₀
  -- Shift the second coordinate up by `δ` via `lowerMidpointLaw_map_add_const`.
  let S (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
      (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) := (p.1, fun i => p.2 i + δ)
  have hS : Measurable S :=
    measurable_fst.prodMk (Measurable.of_eval fun i => by fun_prop)
  have hShiftY : (fun i => y₀ i + δ) = y := by funext i; dsimp only [y₀]; ring
  refine ⟨ξ₀.map S, ?_, ?_, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst hS]
    exact hL₀
  · rw [Measure.snd, Measure.map_map measurable_snd hS]
    change ξ₀.map ((fun w i => w i + δ) ∘ Prod.snd) = _
    rw [← Measure.map_map (Measurable.of_eval fun i => (measurable_pi_apply i).add_const δ)
      measurable_snd, ← Measure.snd, hR₀, lowerMidpointLaw_map_add_const, hShiftY]
    rfl
  · have hClosed : IsClosed {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) |
        Antitone (fun i => p.2 i - p.1 i) ∧ ∀ i, 0 ≤ p.2 i - p.1 i ∧ p.2 i - p.1 i ≤ y 0 - x 0} := by
      have hEq : {p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) |
          Antitone (fun i => p.2 i - p.1 i) ∧ ∀ i, 0 ≤ p.2 i - p.1 i ∧ p.2 i - p.1 i ≤ y 0 - x 0} =
          (⋂ i : Fin (m + 1), ⋂ j : Fin (m + 1), ⋂ _ : i ≤ j,
            {p | p.2 j - p.1 j ≤ p.2 i - p.1 i}) ∩
          (⋂ i : Fin (m + 1), {p | 0 ≤ p.2 i - p.1 i} ∩ {p | p.2 i - p.1 i ≤ y 0 - x 0}) := by
        ext p; simp [Antitone]
      rw [hEq]
      exact (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)).inter
        (isClosed_iInter fun i =>
          (isClosed_le continuous_const (by fun_prop)).inter
          (isClosed_le (by fun_prop) continuous_const))
    apply (ae_map_iff hS.aemeasurable hClosed.measurableSet).mpr
    filter_upwards [hOrd₀] with p hp
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have h1 := hp.1 hij
      dsimp only [S]
      linarith only [h1]
    · have h1 := hp.2 i
      dsimp only [S, y₀] at h1 ⊢
      constructor <;> linarith only [h1.1, h1.2, hδ]

/-! ### Part 2: Finite Gaussian mesh right-chord coupling -/

/-- The finite-mesh right-chord comparison relation: at interior mesh site `j : Fin k`
(representing unit time `(j + 1) / (k + 1)`), the displacement `p.2 j - p.1 j` is antitone
in rank and bounded in `[0, ((j + 1) / (k + 1)) * d]`. -/
def gaussianMeshChordOrder {k n : ℕ} (d : ℝ) : Set (GaussianMesh k n × GaussianMesh k n) :=
  {p | ∀ j : Fin k,
    Antitone (fun i => p.2 j i - p.1 j i) ∧
    ∀ i : Fin (n + 1),
      0 ≤ p.2 j i - p.1 j i ∧
      p.2 j i - p.1 j i ≤ (((j.val : ℝ) + 1) / ((k : ℝ) + 1)) * d}

theorem isClosed_gaussianMeshChordOrder {k n : ℕ} (d : ℝ) :
    IsClosed (gaussianMeshChordOrder (k := k) (n := n) d) := by
  have hEq : gaussianMeshChordOrder (k := k) (n := n) d =
      ⋂ j : Fin k,
        (⋂ i : Fin (n + 1), ⋂ l : Fin (n + 1), ⋂ _ : i ≤ l,
          {p : GaussianMesh k n × GaussianMesh k n | p.2 j l - p.1 j l ≤ p.2 j i - p.1 j i}) ∩
        (⋂ i : Fin (n + 1),
          {p : GaussianMesh k n × GaussianMesh k n | 0 ≤ p.2 j i - p.1 j i} ∩
          {p : GaussianMesh k n × GaussianMesh k n |
            p.2 j i - p.1 j i ≤ (((j.val : ℝ) + 1) / ((k : ℝ) + 1)) * d}) := by
    ext p; simp [gaussianMeshChordOrder, Antitone]
  rw [hEq]
  exact isClosed_iInter fun j =>
    (isClosed_iInter fun i => isClosed_iInter fun l => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) (by fun_prop)).inter
    (isClosed_iInter fun i =>
      (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le (by fun_prop) continuous_const))

private theorem gaussianMeshChordSeed {k n : ℕ} (hk : 0 < k)
    (x y y' : Fin (n + 1) → ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ (ρ : ProbabilityMeasure (GaussianMesh k n × GaussianMesh k n)) (c₁ c₂ : ℝ≥0∞),
      c₁ ≠ ∞ ∧ c₂ ≠ ∞ ∧
      ρ.toMeasure.fst ≤ c₁ • oneWallBridgeMeshLaw x y (fun _ => none) ∧
      ρ.toMeasure.snd ≤ c₂ • oneWallBridgeMeshLaw x y' (fun _ => none) ∧
      ∀ᵐ p ∂ρ.toMeasure, p ∈ gaussianMeshChordOrder d := by
  let ε : ℝ := min (1 / 4) (d / (16 * ((k : ℝ) + 1) * ((n : ℝ) + 1)))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 4 := min_le_left _ _
  have hε2 : ε ≤ d / (16 * ((k : ℝ) + 1) * ((n : ℝ) + 1)) := min_le_right _ _
  let L : GaussianMesh k n := fun _ i => ((n : ℝ) + 1) - (i.val : ℝ)
  let R : GaussianMesh k n := fun j i =>
    L j i + (((j.val : ℝ) + 1) / ((k : ℝ) + 1)) * d * (3 / 4 - (i.val : ℝ) / (2 * ((n : ℝ) + 1)))
  let A : Set (GaussianMesh k n) := {z | ∀ j i, |z j i - L j i| < ε}
  let B : Set (GaussianMesh k n) := {z | ∀ j i, |z j i - R j i| < ε}
  have hOpenBall (center : GaussianMesh k n) : IsOpen {z : GaussianMesh k n | ∀ j i, |z j i - center j i| < ε} := by
    have hEq : {z : GaussianMesh k n | ∀ j i, |z j i - center j i| < ε} =
        ⋂ j : Fin k, ⋂ i : Fin (n + 1), {z : GaussianMesh k n | |z j i - center j i| < ε} := by
      ext z; simp
    rw [hEq]
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun i =>
      isOpen_lt (by fun_prop) continuous_const
  have hA : IsOpen A := hOpenBall L
  have hB : IsOpen B := hOpenBall R
  have hLA : L ∈ A := fun j i => by simpa [sub_self] using hε
  have hRB : R ∈ B := fun j i => by simpa [sub_self] using hε
  have hAs : A ⊆ gaussianMeshRegion (fun _ => none) := by
    intro z hz j
    refine ⟨Fin.strictAnti_iff_succ_lt.mpr fun i => ?_, by simp⟩
    have h1 := (abs_lt.mp (hz j i.castSucc)).1
    have h2 := (abs_lt.mp (hz j i.succ)).2
    dsimp only [L] at h1 h2
    simp only [Fin.coe_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at h1 h2
    linarith only [h1, h2, hε1]
  have hBs : B ⊆ gaussianMeshRegion (fun _ => none) := by
    intro z hz j
    refine ⟨Fin.strictAnti_iff_succ_lt.mpr fun i => ?_, by simp⟩
    have h1 := (abs_lt.mp (hz j i.castSucc)).1
    have h2 := (abs_lt.mp (hz j i.succ)).2
    have hStepPos : 0 ≤ (((j.val : ℝ) + 1) / ((k : ℝ) + 1)) * d / (2 * ((n : ℝ) + 1)) := by positivity
    have hRdiff : R j i.castSucc - R j i.succ =
        1 + (((j.val : ℝ) + 1) / ((k : ℝ) + 1)) * d / (2 * ((n : ℝ) + 1)) := by
      dsimp only [R, L]
      simp only [Fin.coe_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hn]
      ring
    linarith only [h1, h2, hε1, hStepPos, hRdiff]
  apply gaussianMeshCouplingSeed_of_open_rectangles hk x y x y' (fun _ => none) (fun _ => none)
    hA hB ⟨L, hLA⟩ ⟨R, hRB⟩ hAs hBs
  rintro ⟨u, v⟩ ⟨hu, hv⟩ j
  have hStepLb : 8 * ε ≤ (((j.val : ℝ) + 1) / ((k : ℝ) + 1)) * d / (2 * ((n : ℝ) + 1)) := by
    have hkPos : 0 < (k : ℝ) + 1 := by positivity
    have hnPos : 0 < (n : ℝ) + 1 := by positivity
    have hj1 : (1 : ℝ) ≤ (j.val : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) j.val]
    have h1 : d / (2 * ((k : ℝ) + 1) * ((n : ℝ) + 1)) ≤
        (((j.val : ℝ) + 1) / ((k : ℝ) + 1)) * d / (2 * ((n : ℝ) + 1)) := by
      have hEq : (((j.val : ℝ) + 1) / ((k : ℝ) + 1)) * d / (2 * ((n : ℝ) + 1)) =
          ((j.val : ℝ) + 1) * (d / (2 * ((k : ℝ) + 1) * ((n : ℝ) + 1))) := by
        field_simp [hkPos.ne', hnPos.ne']
      rw [hEq]
      exact le_mul_of_one_le_left (by positivity) hj1
    have h2 : 8 * ε ≤ d / (2 * ((k : ℝ) + 1) * ((n : ℝ) + 1)) := by
      have := mul_le_mul_of_nonneg_left hε2 (by norm_num : (0 : ℝ) ≤ 8)
      refine this.trans_eq ?_
      field_simp [hkPos.ne', hnPos.ne']
      ring
    exact h2.trans h1
  have hQuarterLb : 4 * ε ≤ (((j.val : ℝ) + 1) / ((k : ℝ) + 1)) * d / 4 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
    have h2 : (((j.val : ℝ) + 1) / ((k : ℝ) + 1)) * d / (2 * ((n : ℝ) + 1)) ≤
        (((j.val : ℝ) + 1) / ((k : ℝ) + 1)) * d / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hn1])
    linarith only [hStepLb, h2]
  constructor
  · apply Fin.antitone_iff_succ_le.mpr
    intro i
    have hu1 := (abs_lt.mp (hu j i.castSucc)).2
    have hu2 := (abs_lt.mp (hu j i.succ)).1
    have hv1 := (abs_lt.mp (hv j i.castSucc)).1
    have hv2 := (abs_lt.mp (hv j i.succ)).2
    have hDiff : (R j i.castSucc - L j i.castSucc) - (R j i.succ - L j i.succ) =
        (((j.val : ℝ) + 1) / ((k : ℝ) + 1)) * d / (2 * ((n : ℝ) + 1)) := by
      dsimp only [R]
      simp only [add_sub_cancel_left, Fin.coe_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hn]
      ring
    linarith only [hu1, hu2, hv1, hv2, hDiff, hStepLb, hε]
  · intro i
    have hu_i := abs_lt.mp (hu j i)
    have hv_i := abs_lt.mp (hv j i)
    have hiLt : (i.val : ℝ) / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1))]
      have hiLe : (i.val : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast i.isLt.le
      linarith only [hiLe]
    have hiNN : 0 ≤ (i.val : ℝ) / (2 * ((n : ℝ) + 1)) := by positivity
    have hRL : R j i - L j i =
        (((j.val : ℝ) + 1) / ((k : ℝ) + 1)) * d * (3 / 4 - (i.val : ℝ) / (2 * ((n : ℝ) + 1))) := by
      dsimp only [R]; ring
    have hCoeffNN : 0 ≤ (((j.val : ℝ) + 1) / ((k : ℝ) + 1)) * d := by positivity
    have hLo : (((j.val : ℝ) + 1) / ((k : ℝ) + 1)) * d / 4 ≤ R j i - L j i := by
      rw [hRL]; nlinarith only [hiLt, hCoeffNN]
    have hHi : R j i - L j i ≤ 3 / 4 * ((((j.val : ℝ) + 1) / ((k : ℝ) + 1)) * d) := by
      rw [hRL]; nlinarith only [hiNN, hCoeffNN]
    constructor <;> linarith only [hu_i.1, hu_i.2, hv_i.1, hv_i.2, hLo, hHi, hQuarterLb]

/-- Zero-error finite-mesh right-chord coupling: with identical left endpoints `x` and
ordered right endpoints `y, y'` (`y (last) ≤ y' (last)`, `endpointGap y ≤ endpointGap y'`,
`y' 0 - y 0 ≤ d`), there is a coupling of `oneWallBridgeMeshLaw x y none` and
`oneWallBridgeMeshLaw x y' none` supported on `gaussianMeshChordOrder d`. -/
theorem exists_gaussianMesh_rightChord_coupling {k n : ℕ} (hk : 0 < k)
    {x y y' : Fin (n + 1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) (hy' : StrictAnti y')
    (hLast : y (Fin.last n) ≤ y' (Fin.last n))
    (hGap : ∀ i, endpointGap y i ≤ endpointGap y' i)
    {d : ℝ} (hd : 0 ≤ d) (hTop : y' 0 - y 0 ≤ d) :
    ∃ ρ : ProbabilityMeasure (GaussianMesh k n × GaussianMesh k n),
      ρ.toMeasure.fst = oneWallBridgeMeshLaw x y (fun _ => none) ∧
      ρ.toMeasure.snd = oneWallBridgeMeshLaw x y' (fun _ => none) ∧
      ∀ᵐ p ∂ρ.toMeasure, p ∈ gaussianMeshChordOrder d := by
  rcases eq_or_lt_of_le hd with rfl | hdPos
  · -- When `d = 0`, `y' = y`, so the diagonal coupling suffices.
    have hyEq : y' = y := by
      have hAnti : Antitone (fun i => y' i - y i) := Fin.antitone_iff_succ_le.mpr fun i => by
        have h := hGap i; dsimp only [endpointGap] at h; linarith only [h]
      funext i
      have h1 : 0 ≤ y' i - y i := (sub_nonneg.mpr hLast).trans (hAnti (Fin.le_last i))
      have h2 : y' i - y i ≤ 0 := (hAnti (Fin.zero_le i)).trans hTop
      linarith only [h1, h2]
    subst y'
    let μ : ProbabilityMeasure (GaussianMesh k n) :=
      ⟨oneWallBridgeMeshLaw x y (fun _ => none), oneWallBridgeMeshLaw_isProbability hk x y _⟩
    let diag (z : GaussianMesh k n) := (z, z)
    have hDiag : Measurable diag := measurable_id.prodMk measurable_id
    refine ⟨μ.map diag, ?_, ?_, ?_⟩
    · rw [ProbabilityMeasure.toMeasure_map, Measure.fst, Measure.map_map measurable_fst hDiag]
      exact Measure.map_id
    · rw [ProbabilityMeasure.toMeasure_map, Measure.snd, Measure.map_map measurable_snd hDiag]
      exact Measure.map_id
    · rw [ProbabilityMeasure.toMeasure_map]
      apply (ae_map_iff hDiag.aemeasurable (isClosed_gaussianMeshChordOrder 0).measurableSet).mpr
      refine ae_of_all _ fun z j => ⟨fun _ _ _ => ?_, fun i => ?_⟩
      · simp only [diag, sub_self, le_rfl]
      · simp only [diag, sub_self, mul_zero, le_rfl, and_self]
  · refine exists_gaussianMeshCoupling_of_siteUpdates hk x y x y' (fun _ => none) (fun _ => none)
      (gaussianMeshChordOrder d) (isClosed_gaussianMeshChordOrder d)
      (gaussianMeshChordSeed hk x y y' hdPos) ?_
    intro j ρ hρ hρR
    refine exists_gaussianMesh_siteCoupling_of_pointwise x y x y' j (fun _ => none) (fun _ => none)
      (gaussianMeshChordOrder d) (isClosed_gaussianMeshChordOrder d) (fun p hp hA hB => ?_) ρ hρ hρR
    let m₁ := gaussianMeshMidpointMean x y j p.1
    let m₂ := gaussianMeshMidpointMean x y' j p.2
    have hM₁ : StrictAnti m₁ := fun a b hab => by
      have hSide (r : Fin (k + 2)) : StrictAnti (meshWithEndpoints x y p.1 r) := by
        cases r using Fin.lastCases with
        | last => simpa only [meshWithEndpoints_last] using hy
        | cast r =>
          cases r using Fin.cases with
          | zero =>
            simpa only [show (0 : Fin (k + 1)).castSucc = 0 from Fin.ext rfl, meshWithEndpoints_zero] using hx
          | succ r => simpa only [meshWithEndpoints_interior] using (hA r).1
      dsimp only [m₁, gaussianMeshMidpointMean]
      linarith only [hSide j.castSucc.castSucc hab, hSide j.succ.succ hab]
    have hM₂ : StrictAnti m₂ := fun a b hab => by
      have hSide (r : Fin (k + 2)) : StrictAnti (meshWithEndpoints x y' p.2 r) := by
        cases r using Fin.lastCases with
        | last => simpa only [meshWithEndpoints_last] using hy'
        | cast r =>
          cases r using Fin.cases with
          | zero =>
            simpa only [show (0 : Fin (k + 1)).castSucc = 0 from Fin.ext rfl, meshWithEndpoints_zero] using hx
          | succ r => simpa only [meshWithEndpoints_interior] using (hB r).1
      dsimp only [m₂, gaussianMeshMidpointMean]
      linarith only [hSide j.castSucc.castSucc hab, hSide j.succ.succ hab]
    -- Endpoint-extended chord relation at every index `r : Fin (k + 2)`.
    have hExt (r : Fin (k + 2)) :
        Antitone (fun i => meshWithEndpoints x y' p.2 r i - meshWithEndpoints x y p.1 r i) ∧
        ∀ i, 0 ≤ meshWithEndpoints x y' p.2 r i - meshWithEndpoints x y p.1 r i ∧
          meshWithEndpoints x y' p.2 r i - meshWithEndpoints x y p.1 r i ≤
            ((r.val : ℝ) / ((k : ℝ) + 1)) * d := by
      cases r using Fin.lastCases with
      | last =>
        simp only [meshWithEndpoints_last, Fin.val_last, Nat.cast_add, Nat.cast_one]
        have hkPos : (k : ℝ) + 1 ≠ 0 := by positivity
        rw [div_self hkPos, one_mul]
        have hAnti : Antitone (fun i => y' i - y i) := Fin.antitone_iff_succ_le.mpr fun i => by
          have h := hGap i; dsimp only [endpointGap] at h; linarith only [h]
        exact ⟨hAnti, fun i => ⟨(sub_nonneg.mpr hLast).trans (hAnti (Fin.le_last i)),
          (hAnti (Fin.zero_le i)).trans hTop⟩⟩
      | cast r =>
        cases r using Fin.cases with
        | zero =>
          simp only [show (0 : Fin (k + 1)).castSucc = 0 from Fin.ext rfl, meshWithEndpoints_zero,
            Fin.val_zero, Nat.cast_zero, zero_div, zero_mul, sub_self]
          exact ⟨fun _ _ _ => le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩
        | succ r =>
          simp only [meshWithEndpoints_interior, Fin.coe_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
          exact hp r
    have hL := hExt j.castSucc.castSucc
    have hR := hExt j.succ.succ
    have hLastM : m₁ (Fin.last n) ≤ m₂ (Fin.last n) := by
      have h1 := (hL.2 (Fin.last n)).1
      have h2 := (hR.2 (Fin.last n)).1
      dsimp only [m₁, m₂, gaussianMeshMidpointMean]
      linarith only [h1, h2]
    have hGapM : ∀ i : Fin n, endpointGap m₁ i ≤ endpointGap m₂ i := fun i => by
      have h1 := hL.1 (Fin.castSucc_le_succ i)
      have h2 := hR.1 (Fin.castSucc_le_succ i)
      dsimp only [endpointGap, m₁, m₂, gaussianMeshMidpointMean]
      linarith only [h1, h2]
    have hTopM : m₂ 0 - m₁ 0 ≤ (((j.val : ℝ) + 1) / ((k : ℝ) + 1)) * d := by
      have h1 := (hL.2 0).2
      have h2 := (hR.2 0).2
      simp only [Fin.coe_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at h1 h2
      dsimp only [m₁, m₂, gaussianMeshMidpointMean]
      have hAvg : (((j.val : ℝ) / ((k : ℝ) + 1)) * d +
          (((j.val : ℝ) + 1 + 1) / ((k : ℝ) + 1)) * d) / 2 =
          (((j.val : ℝ) + 1) / ((k : ℝ) + 1)) * d := by
        have hkPos : ((k : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hkPos]
        ring
      linarith only [h1, h2, hAvg]
    obtain ⟨ξ, hξ₁, hξ₂, hξOrd⟩ := exists_lowerMidpoint_of_endpointGaps_exactDisplacementCoupling
      hM₁ (gaussianMeshMidpointVariance_ne_zero k) hLastM hGapM
    have hprob : IsProbabilityMeasure ξ := by
      have h₁ := lowerMidpointLaw_isProbability m₁ (gaussianMeshMidpointVariance_ne_zero k) none
      exact ⟨by rw [← Measure.fst_univ, hξ₁]; exact h₁.measure_univ⟩
    let U₁ := Function.update p.1 j
    let U₂ := Function.update p.2 j
    have hU₁ : Measurable U₁ := ((continuous_gaussianMeshUpdate j).comp
      ((continuous_const (y := p.1)).prodMk continuous_id)).measurable
    have hU₂ : Measurable U₂ := ((continuous_gaussianMeshUpdate j).comp
      ((continuous_const (y := p.2)).prodMk continuous_id)).measurable
    let U (w : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) := (U₁ w.1, U₂ w.2)
    have hU : Measurable U := (hU₁.comp measurable_fst).prodMk (hU₂.comp measurable_snd)
    refine ⟨ProbabilityMeasure.map (⟨ξ, hprob⟩ : ProbabilityMeasure _) U, ?_, ?_, ?_⟩
    · change (ξ.map U).map Prod.fst = _
      rw [Measure.map_map measurable_fst hU, gaussianMeshOneSiteKernel_apply, ← hξ₁, Measure.fst,
        Measure.map_map hU₁ measurable_fst]
      rfl
    · change (ξ.map U).map Prod.snd = _
      rw [Measure.map_map measurable_snd hU, gaussianMeshOneSiteKernel_apply, ← hξ₂, Measure.snd,
        Measure.map_map hU₂ measurable_snd]
      rfl
    · change ∀ᵐ q ∂ξ.map U, q ∈ gaussianMeshChordOrder d
      apply (ae_map_iff hU.aemeasurable (isClosed_gaussianMeshChordOrder d).measurableSet).mpr
      filter_upwards [hξOrd] with w hw r
      by_cases hr : r = j
      · subst r
        simp only [U, U₁, U₂, Function.update_self]
        exact ⟨hw.1, fun i => ⟨(hw.2 i).1, (hw.2 i).2.trans hTopM⟩⟩
      · simp only [U, U₁, U₂, Function.update_of_ne hr]
        exact hp r

/-! ### Part 3: Continuum limit to `freeBrownianBlockLaw` (`\Cref{uvv}` Part 2) -/

private theorem freeBrownianBlockLaw_eq_cond_local {n : ℕ} {x y : Fin (n + 1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) :
    (freeBrownianBlockLaw x y hx hy).toMeasure = (independentUnitBridges x y)[|freeBlockOrdered n] := by
  let μ := independentUnitBridges x y
  let ρ : FiniteMeasure (Block n) := ⟨μ.restrict (freeBlockOrdered n), inferInstance⟩
  have hp := independentUnitBridges_freeBlockOrdered_pos hx hy
  have hρ0 : ρ ≠ 0 := by
    intro h
    have he := congrArg (fun w : FiniteMeasure (Block n) => w.toMeasure univ) h
    change μ.restrict (freeBlockOrdered n) univ = 0 at he
    rw [Measure.restrict_apply_univ] at he
    exact hp.ne' he
  change ρ.normalize.toMeasure = (μ[|freeBlockOrdered n])
  rw [ρ.toMeasure_normalize_eq_of_nonzero hρ0, ProbabilityTheory.cond]
  have hMass : (ρ.mass : ℝ≥0) = (μ (freeBlockOrdered n)).toNNReal := by
    rw [← Measure.restrict_apply_univ]; rfl
  ext S _
  rw [Measure.coe_nnreal_smul_apply, Measure.smul_apply, smul_eq_mul, hMass,
    ENNReal.coe_inv (ENNReal.toNNReal_ne_zero.mpr ⟨hp.ne', measure_ne_top _ _⟩),
    ENNReal.coe_toNNReal (measure_ne_top _ _)]
  rfl

private theorem unitBridgeAvoidanceEvent_none_local {n : ℕ} :
    unitBridgeAvoidanceEvent (n := n + 1) (pathFloor none) (fun _ => ⊤) = freeBlockOrdered n := by
  ext z
  simp only [unitBridgeAvoidanceEvent, mem_setOf_eq, mem_freeBlockOrdered, pathFloor, Option.map_none,
    Option.getD_none]
  constructor
  · intro h i t; exact (h t).1 _ _ (Fin.castSucc_lt_succ (i := i))
  · intro h t
    exact ⟨Fin.strictAnti_iff_succ_lt.mpr fun i => h i t, fun _ => ⟨EReal.bot_lt_coe _, EReal.coe_lt_top _⟩⟩

/-- Zero-error continuum right-endpoint chord coupling (`\Cref{uvv}` Part 2):
if `x, y, y'` are strictly decreasing with `y (last) ≤ y' (last)`, `endpointGap y ≤ endpointGap y'`,
and `y' 0 - y 0 ≤ d`, then there is a coupling `π` of `freeBrownianBlockLaw x y` and
`freeBrownianBlockLaw x y'` such that `π`-almost surely, `blockGapsLe p.1 p.2` AND
`0 ≤ p.2 i u - p.1 i u ≤ (u : ℝ) * d` for every rank `i` and unit time `u`. -/
theorem exists_freeBrownianBlock_rightChord_coupling {n : ℕ}
    {x y y' : Fin (n + 1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) (hy' : StrictAnti y')
    (hLast : y (Fin.last n) ≤ y' (Fin.last n))
    (hGap : ∀ i, endpointGap y i ≤ endpointGap y' i)
    {d : ℝ} (hd : 0 ≤ d) (hTop : y' 0 - y 0 ≤ d) :
    ∃ π : ProbabilityMeasure (Block n × Block n),
      π.toMeasure.fst = (freeBrownianBlockLaw x y hx hy).toMeasure ∧
      π.toMeasure.snd = (freeBrownianBlockLaw x y' hx hy').toMeasure ∧
      ∀ᵐ p ∂π.toMeasure, blockGapsLe p.1 p.2 ∧
        ∀ i : Fin (n + 1), ∀ u : UnitTime, 0 ≤ p.2 i u - p.1 i u ∧ p.2 i u - p.1 i u ≤ (u : ℝ) * d := by
  let μ := independentUnitBridges x y
  let ν := independentUnitBridges x y'
  have hP : 0 < μ (unitBridgeAvoidanceEvent (pathFloor none) (fun _ => ⊤)) := by
    rw [unitBridgeAvoidanceEvent_none_local]; exact independentUnitBridges_freeBlockOrdered_pos hx hy
  have hQ : 0 < ν (unitBridgeAvoidanceEvent (pathFloor none) (fun _ => ⊤)) := by
    rw [unitBridgeAvoidanceEvent_none_local]; exact independentUnitBridges_freeBlockOrdered_pos hx hy'
  obtain ⟨hAP, hAt⟩ := bridgeUniformCond_tendsto hx hy none (by simp) (by simp) hP
  obtain ⟨hBP, hBt⟩ := bridgeUniformCond_tendsto hx hy' none (by simp) (by simp) hQ
  let size (j : ℕ) := (2 : ℕ) ^ (j + 1)
  have hSizes : Tendsto size atTop atTop := tendsto_nat_two_pow.comp (tendsto_add_atTop_nat 1)
  -- Extended chord relation on `Fin (size j + 1) → Fin (n + 1) → ℝ`.
  let ExtRel (T : ℕ) : Set ((Fin (T + 1) → Fin (n + 1) → ℝ) × (Fin (T + 1) → Fin (n + 1) → ℝ)) :=
    {p | ∀ r : Fin (T + 1),
      Antitone (fun i => p.2 r i - p.1 r i) ∧
      ∀ i : Fin (n + 1),
        0 ≤ p.2 r i - p.1 r i ∧ p.2 r i - p.1 r i ≤ ((r.val : ℝ) / (T : ℝ)) * d}
  have hExtClosed (T : ℕ) : IsClosed (ExtRel T) := by
    let Y := Fin (T + 1) → Fin (n + 1) → ℝ
    have hEq : ExtRel T =
        ⋂ r : Fin (T + 1),
          (⋂ i : Fin (n + 1), ⋂ l : Fin (n + 1), ⋂ _ : i ≤ l,
            {p : Y × Y | p.2 r l - p.1 r l ≤ p.2 r i - p.1 r i}) ∩
          (⋂ i : Fin (n + 1),
            {p : Y × Y | 0 ≤ p.2 r i - p.1 r i} ∩ {p : Y × Y | p.2 r i - p.1 r i ≤ ((r.val : ℝ) / (T : ℝ)) * d}) := by
      ext p; simp only [ExtRel, Antitone, mem_iInter, mem_inter_iff, mem_setOf_eq, Y]
    rw [hEq]
    exact isClosed_iInter fun r =>
      (isClosed_iInter fun i => isClosed_iInter fun l => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_iInter fun i =>
        (isClosed_le continuous_const (by fun_prop)).inter
        (isClosed_le (by fun_prop) continuous_const))
  have hMesh (j : ℕ) :
      ∃ γ : ProbabilityMeasure (Block n × Block n),
        γ.toMeasure.fst = μ[|uniformBlockAllowed (size j) none] ∧
        γ.toMeasure.snd = ν[|uniformBlockAllowed (size j) none] ∧
        ∀ᵐ p ∂γ.toMeasure,
          (uniformBlockObservation (size j) p.1, uniformBlockObservation (size j) p.2) ∈ ExtRel (size j) := by
    let k := size j - 1
    have hPos : 1 < size j := by
      dsimp only [size]; rw [pow_succ]; have : 0 < (2 : ℕ) ^ j := pow_pos (by decide) j; omega
    have hk : 0 < k := by dsimp only [k]; omega
    have hSize : size j = k + 1 := by dsimp only [k]; omega
    obtain ⟨ξ, hξL, hξR, hξ⟩ := exists_gaussianMesh_rightChord_coupling (k := k) hk hx hy hy' hLast hGap hd hTop
    let F := meshWithEndpoints (m := k) x y
    let G := meshWithEndpoints (m := k) x y'
    let H := Prod.map F G
    have hF : Measurable F := measurable_meshWithEndpoints x y
    have hG : Measurable G := measurable_meshWithEndpoints x y'
    have hH : Measurable H := hF.prodMap hG
    let ξ' := ξ.map H
    have hA₀ := uniformBlockAllowed_law_unit hk hx hy none (by simp)
    have hB₀ := uniformBlockAllowed_law_unit hk hx hy' none (by simp)
    let obs := uniformBlockObservation (m := n) (k + 1)
    have hObs : Measurable obs := uniformBlockObservation_measurable _
    rw [hSize]
    have hA' : ξ'.toMeasure.fst = (μ[|uniformBlockAllowed (k + 1) none]).map obs := by
      rw [ProbabilityMeasure.toMeasure_map, Measure.fst, Measure.map_map measurable_fst hH]
      change ξ.toMeasure.map (F ∘ Prod.fst) = _
      rw [← Measure.map_map hF measurable_fst, ← Measure.fst, hξL]
      exact hA₀.symm
    have hB' : ξ'.toMeasure.snd = (ν[|uniformBlockAllowed (k + 1) none]).map obs := by
      rw [ProbabilityMeasure.toMeasure_map, Measure.snd, Measure.map_map measurable_snd hH]
      change ξ.toMeasure.map (G ∘ Prod.snd) = _
      rw [← Measure.map_map hG measurable_snd, ← Measure.snd, hξR]
      exact hB₀.symm
    have hξ' : ∀ᵐ p ∂ξ'.toMeasure, p ∈ ExtRel (k + 1) := by
      change ∀ᵐ p ∂ξ.toMeasure.map H, p ∈ ExtRel (k + 1)
      apply (ae_map_iff hH.aemeasurable (hExtClosed (k + 1)).measurableSet).mpr
      filter_upwards [hξ] with z hz r
      dsimp only [H, F, G, Prod.map]
      cases r using Fin.lastCases with
      | last =>
        simp only [meshWithEndpoints_last, Fin.val_last, Nat.cast_add, Nat.cast_one]
        have hkPos : (k : ℝ) + 1 ≠ 0 := by positivity
        rw [div_self hkPos, one_mul]
        have hAnti : Antitone (fun i => y' i - y i) := Fin.antitone_iff_succ_le.mpr fun i => by
          have h := hGap i; dsimp only [endpointGap] at h; linarith only [h]
        exact ⟨hAnti, fun i => ⟨(sub_nonneg.mpr hLast).trans (hAnti (Fin.le_last i)),
          (hAnti (Fin.zero_le i)).trans hTop⟩⟩
      | cast r =>
        cases r using Fin.cases with
        | zero =>
          simp only [show (0 : Fin (k + 1)).castSucc = 0 from Fin.ext rfl,
            meshWithEndpoints_zero, Fin.val_zero, Nat.cast_zero, zero_div, zero_mul, sub_self]
          exact ⟨fun _ _ _ => le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩
        | succ r =>
          simp only [meshWithEndpoints_interior, Fin.coe_castSucc, Fin.val_succ,
            Nat.cast_add, Nat.cast_one]
          exact hz r
    have hPosA : 0 < μ (uniformBlockAllowed (k + 1) none) := hSize ▸ hAP j
    have hPosB : 0 < ν (uniformBlockAllowed (k + 1) none) := hSize ▸ hBP j
    letI : IsProbabilityMeasure (μ[|uniformBlockAllowed (k + 1) none]) := cond_isProbabilityMeasure hPosA.ne'
    letI : IsProbabilityMeasure (ν[|uniformBlockAllowed (k + 1) none]) := cond_isProbabilityMeasure hPosB.ne'
    obtain ⟨γ, hγ₁, hγ₂, hγ⟩ := exists_lifted_observation_coupling hObs hObs hA' hB'
      (R := fun a b => (a, b) ∈ ExtRel (k + 1)) (hExtClosed (k + 1)).measurableSet hξ'
    have hγprob : IsProbabilityMeasure γ := ⟨by rw [← Measure.fst_univ, hγ₁, measure_univ]⟩
    exact ⟨⟨γ, hγprob⟩, hγ₁, hγ₂, hγ⟩
  choose γ hγ₁ hγ₂ hγ using hMesh
  let C (r : ℕ) : Set (Block n × Block n) :=
    {p | let t := dyadicEnumeratedTime r
      (∀ i : Fin n, p.1 i.castSucc t - p.1 i.succ t ≤ p.2 i.castSucc t - p.2 i.succ t) ∧
      ∀ i : Fin (n + 1), 0 ≤ p.2 i t - p.1 i t ∧ p.2 i t - p.1 i t ≤ (t : ℝ) * d}
  have hC (r : ℕ) : IsClosed (C r) := by
    have hEq : C r =
        (⋂ i : Fin n, {p : Block n × Block n |
          p.1 i.castSucc (dyadicEnumeratedTime r) - p.1 i.succ (dyadicEnumeratedTime r) ≤
          p.2 i.castSucc (dyadicEnumeratedTime r) - p.2 i.succ (dyadicEnumeratedTime r)}) ∩
        (⋂ i : Fin (n + 1),
          {p : Block n × Block n | 0 ≤ p.2 i (dyadicEnumeratedTime r) - p.1 i (dyadicEnumeratedTime r)} ∩
          {p : Block n × Block n |
            p.2 i (dyadicEnumeratedTime r) - p.1 i (dyadicEnumeratedTime r) ≤
              (dyadicEnumeratedTime r : ℝ) * d}) := by
      ext p; simp [C]
    rw [hEq]
    exact (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_iInter fun i =>
        (isClosed_le continuous_const (by fun_prop)).inter
        (isClosed_le (by fun_prop) continuous_const))
  have hLeft : Tendsto (fun j => (γ j).map Prod.fst) atTop
      (nhds (X := ProbabilityMeasure (Block n))
        ⟨μ[|unitBridgeAvoidanceEvent (pathFloor none) (fun _ => ⊤)], cond_isProbabilityMeasure hP.ne'⟩) :=
    hAt.congr fun j => Subtype.ext (hγ₁ j).symm
  have hRight : Tendsto (fun j => (γ j).map Prod.snd) atTop
      (nhds (X := ProbabilityMeasure (Block n))
        ⟨ν[|unitBridgeAvoidanceEvent (pathFloor none) (fun _ => ⊤)], cond_isProbabilityMeasure hQ.ne'⟩) :=
    hBt.congr fun j => Subtype.ext (hγ₂ j).symm
  have hEv (r : ℕ) : ∀ᶠ j in atTop, ∀ᵐ p ∂(γ j).toMeasure, p ∈ C r := by
    filter_upwards [hSizes.eventually_ge_atTop r] with j hj
    obtain ⟨F, _, hF⟩ := exists_uniformMeshTime_reindex (j + 1)
    filter_upwards [hγ j] with p hp
    let i : Fin (size j + 1) := ⟨r, Nat.lt_succ_of_le hj⟩
    have he : dyadicEnumeratedTime r = heatMeshTime (size j) (F i) := hF i
    dsimp only [C]
    rw [he]
    have hAtF := hp (F i)
    constructor
    · intro l
      have h := hAtF.1 (Fin.castSucc_le_succ l)
      dsimp only [uniformBlockObservation] at h
      linarith only [h]
    · intro l
      have h := hAtF.2 l
      dsimp only [uniformBlockObservation] at h
      exact h
  obtain ⟨π, hπ₁, hπ₂, hπ⟩ := exists_coupling_of_weak_marginals γ hLeft hRight C hC hEv
  refine ⟨π, ?_, ?_, ?_⟩
  · have h1 : π.toMeasure.fst = μ[|unitBridgeAvoidanceEvent (pathFloor none) (fun _ => ⊤)] :=
      congrArg Subtype.val hπ₁
    rw [h1, unitBridgeAvoidanceEvent_none_local, freeBrownianBlockLaw_eq_cond_local]
  · have h2 : π.toMeasure.snd = ν[|unitBridgeAvoidanceEvent (pathFloor none) (fun _ => ⊤)] :=
      congrArg Subtype.val hπ₂
    rw [h2, unitBridgeAvoidanceEvent_none_local, freeBrownianBlockLaw_eq_cond_local]
  · filter_upwards [ae_all_iff.mpr hπ] with p hp
    constructor
    · intro i j hij u
      have adj (r : Fin n) : p.1 r.castSucc u - p.1 r.succ u ≤ p.2 r.castSucc u - p.2 r.succ u :=
        denseRange_dyadicEnumeratedTime.induction_on u
          (isClosed_le ((p.1 r.castSucc).continuous.sub (p.1 r.succ).continuous)
            ((p.2 r.castSucc).continuous.sub (p.2 r.succ).continuous))
          (fun k => (hp k).1 r)
      have hAnti : Antitone (fun r : Fin (n + 1) => p.2 r u - p.1 r u) :=
        Fin.antitone_iff_succ_le.mpr fun r => by linarith only [adj r]
      linarith only [hAnti hij.le]
    · intro i u
      constructor
      · exact denseRange_dyadicEnumeratedTime.induction_on u
          (isClosed_le continuous_const ((p.2 i).continuous.sub (p.1 i).continuous))
          (fun k => ((hp k).2 i).1)
      · exact denseRange_dyadicEnumeratedTime.induction_on u
          (isClosed_le ((p.2 i).continuous.sub (p.1 i).continuous) (continuous_subtype_val.mul continuous_const))
          (fun k => ((hp k).2 i).2)

/-! ### Part 4: Time reversal of `freeBrownianBlockLaw` -/

/-- Reverse unit time simultaneously on every path of a block. -/
def reverseBlockTime {m : ℕ} (p : Block m) : Block m := fun i => reverseUnitPath (p i)

theorem continuous_reverseBlockTime (m : ℕ) : Continuous (reverseBlockTime (m := m)) :=
  continuous_pi fun i => continuous_reverseUnitPath.comp (continuous_apply i)

theorem reverseBlockTime_apply {m : ℕ} (p : Block m) (i : Fin (m + 1)) (u : UnitTime) :
    reverseBlockTime p i u = p i (reverseUnitTime u) := rfl

theorem independentUnitBridges_map_reverseBlockTime {m : ℕ} (x y : Fin (m + 1) → ℝ) :
    (independentUnitBridges x y).map reverseBlockTime = independentUnitBridges y x := by
  unfold independentUnitBridges reverseBlockTime
  have hm (i : Fin (m + 1)) :
      AEMeasurable reverseUnitPath (brownianUnitBridgeFromTo (x i) (y i)) :=
    continuous_reverseUnitPath.measurable.aemeasurable
  rw [Measure.pi_map_pi hm]
  congr 1
  funext i
  exact brownianUnitBridgeFromTo_reverse (x i) (y i)

theorem freeBrownianBlockLaw_map_reverseBlockTime {m : ℕ} {x y : Fin (m + 1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) :
    (freeBrownianBlockLaw x y hx hy : Measure (Block m)).map reverseBlockTime =
      freeBrownianBlockLaw y x hy hx := by
  have hPre : reverseBlockTime ⁻¹' freeBlockOrdered m = freeBlockOrdered m := by
    ext p
    simp only [mem_preimage, mem_freeBlockOrdered, reverseBlockTime_apply]
    constructor
    · intro h i t
      have h1 := h i (reverseUnitTime t)
      have hInv : reverseUnitTime (reverseUnitTime t) = t := by
        apply Subtype.ext; change 1 - (1 - (t : ℝ)) = (t : ℝ); ring
      rwa [hInv] at h1
    · intro h i t; exact h i (reverseUnitTime t)
  rw [freeBrownianBlockLaw_eq_cond_local, freeBrownianBlockLaw_eq_cond_local]
  conv_lhs => rw [← hPre]
  rw [measure_map_cond (continuous_reverseBlockTime m).measurable _
      (isOpen_freeBlockOrdered m).measurableSet,
    independentUnitBridges_map_reverseBlockTime]

end

end AggarwalHuang

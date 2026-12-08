import AHMeasureCompat
import AggarwalHuang.ContinuumAirySubintervalComparison
import AggarwalHuang.InverseHeightWeakToClassical
import AggarwalHuang.TallEdgeSection10Assembly
import AggarwalHuang.TallRectangleEdgeCentering

/-!
# Theorem 10.1 (`HasCenteredTallEdge`) — Unconditional Assembly

This module completes the unconditional proof of `HasCenteredTallEdge` (Theorem 10.1 of
Aggarwal–Huang) with zero `sorry` and zero custom axioms:
1. For strict-slope endpoint profiles `(strictSlopeProfile δ G₀, strictSlopeProfile δ H₀)`
   with `0 < δ ≤ (2/3) U / L^(1/2)`, combine:
   - `tallLimit_prop96_part1` (uniform two-sided `y^(-1/3)` bounds on `-∂_y G_inv` & `C²` PDE),
   - `tallLimit_prop96_part2` (uniform two-sided concavity & Lipschitz bound on `γ(t) = G_inv(t, 0)`),
   - `section9_parabolic_scaling_bounds` (interior `C³` PDE, `y^(1/3)` velocity/density scaling,
     and `C¹` edge derivative `γ'(t) = u(t, 0)`),
   - `centeredEdgeExpansion_of_section9_bounds` (Section 10 holomorphic characteristic expansion)
   to obtain uniform `(C(U), ε(U))` and `(a_δ, b_δ, c_δ) ∈ [-C, C]² × [C⁻¹, C]`.
2. Prove the exact spatial sandwich
   `invertedHeight (ν_δ t) y ≤ invertedHeight (ν t) y ≤ invertedHeight (ν_δ t) y + δ * M`
   for all `y ∈ [0, M)` (including `y = 0`) using `freeBridge_uniform_upperTail_transfer` and
   constant vertical shift invariance (`independentUnitBridges_map_chordShift`).
3. Send `δ_j → 0⁺`, extract a convergent subsequence `(a_{δ_j}, b_{δ_j}, c_{δ_j}) → (a, b, c)`
   by compactness, and conclude `hasCenteredTallEdge : HasCenteredTallEdge`.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal Topology Interval

noncomputable section

/-! ### Part 1: Elementary Calculus & Monotone Sandwich Helpers -/

/-- If `γ` is differentiable on `[t₁, t₂]` with derivative `u0` and satisfies two-sided
quadratic concavity `c_min * (b - s)(s - a) ≤ γ s - chord(a, b, s) ≤ c_max * (b - s)(s - a)`
on every subinterval `[a, b] ⊆ [t₁, t₂]`, then
`-2 * c_max * (b - a) ≤ u0 b - u0 a ≤ -2 * c_min * (b - a)`. -/
private lemma deriv_diff_bounds_of_twoSided_concavity {t₁ t₂ c_min c_max : ℝ} {γ u0 : ℝ → ℝ}
    (hDeriv : ∀ t ∈ Icc t₁ t₂, HasDerivAt γ (u0 t) t)
    (hConc : ∀ a b : ℝ, a ∈ Icc t₁ t₂ → b ∈ Icc t₁ t₂ → a < b → ∀ s ∈ Icc a b,
      c_min * (b - s) * (s - a) ≤ γ s - ((b - s) / (b - a) * γ a + (s - a) / (b - a) * γ b) ∧
      γ s - ((b - s) / (b - a) * γ a + (s - a) / (b - a) * γ b) ≤ c_max * (b - s) * (s - a)) :
    ∀ a ∈ Icc t₁ t₂, ∀ b ∈ Icc t₁ t₂, a ≤ b →
      -(2 * c_max) * (b - a) ≤ u0 b - u0 a ∧ u0 b - u0 a ≤ -(2 * c_min) * (b - a) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hLt
  · simp
  have hba : 0 < b - a := sub_pos.mpr hLt
  let sec := (γ b - γ a) / (b - a)
  -- Sequence `s_n = a + (b - a) / (n + 2) → a⁺`:
  have hAtA : c_min * (b - a) ≤ u0 a - sec ∧ u0 a - sec ≤ c_max * (b - a) := by
    let seq (j : ℕ) : ℝ := a + (b - a) / ((j : ℝ) + 2)
    have hDiv0 : Tendsto (fun j : ℕ => (b - a) / ((j : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_const_div_atTop_nhds_zero_nat (b - a)).comp (tendsto_add_atTop_nat 2)).congr fun j => by simp
    have hSeqLim : Tendsto seq atTop (𝓝[≠] a) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [add_zero] using tendsto_const_nhds.add hDiv0)
        (Eventually.of_forall fun j => ne_of_gt (by dsimp only [seq]; linarith only [div_pos hba (by positivity : (0 : ℝ) < (j : ℝ) + 2)]))
    have hSlopeLim : Tendsto (fun j => (γ (seq j) - γ a) / (seq j - a) - sec) atTop (𝓝 (u0 a - sec)) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp (hDeriv a ha)).comp hSeqLim
      exact (h1.congr fun j => by simp only [Function.comp_apply, slope_def_field]).sub tendsto_const_nhds
    have hBsubLim : Tendsto (fun j => b - seq j) atTop (𝓝 (b - a)) := by
      have hA : Tendsto seq atTop (𝓝 a) := by simpa only [add_zero] using tendsto_const_nhds.add hDiv0
      exact tendsto_const_nhds.sub hA
    have hBound (j : ℕ) :
        c_min * (b - seq j) ≤ (γ (seq j) - γ a) / (seq j - a) - sec ∧
        (γ (seq j) - γ a) / (seq j - a) - sec ≤ c_max * (b - seq j) := by
      have hStepPos : 0 < (b - a) / ((j : ℝ) + 2) := div_pos hba (by positivity)
      have hStepLt : (b - a) / ((j : ℝ) + 2) < b - a := by rw [div_lt_iff₀ (by positivity)]; nlinarith only [hba]
      have hIn : seq j ∈ Icc a b := ⟨by dsimp only [seq]; linarith only [hStepPos], by dsimp only [seq]; linarith only [hStepLt]⟩
      have hSaPos : 0 < seq j - a := by dsimp only [seq]; linarith only [hStepPos]
      have hC := hConc a b ha hb hLt (seq j) hIn
      have hId : (γ (seq j) - ((b - seq j) / (b - a) * γ a + (seq j - a) / (b - a) * γ b)) / (seq j - a) =
          (γ (seq j) - γ a) / (seq j - a) - sec := by
        dsimp only [sec]; field_simp [hba.ne', hSaPos.ne']; ring
      have hL := div_le_div_of_nonneg_right hC.1 hSaPos.le
      have hR := div_le_div_of_nonneg_right hC.2 hSaPos.le
      rw [mul_div_cancel_right₀ _ hSaPos.ne', hId] at hL hR
      exact ⟨hL, hR⟩
    exact ⟨le_of_tendsto_of_tendsto (hBsubLim.const_mul c_min) hSlopeLim (Eventually.of_forall fun j => (hBound j).1),
           le_of_tendsto_of_tendsto hSlopeLim (hBsubLim.const_mul c_max) (Eventually.of_forall fun j => (hBound j).2)⟩
  -- Sequence `s_n = b - (b - a) / (n + 2) → b⁻`:
  have hAtB : c_min * (b - a) ≤ sec - u0 b ∧ sec - u0 b ≤ c_max * (b - a) := by
    let seq (j : ℕ) : ℝ := b - (b - a) / ((j : ℝ) + 2)
    have hDiv0 : Tendsto (fun j : ℕ => (b - a) / ((j : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_const_div_atTop_nhds_zero_nat (b - a)).comp (tendsto_add_atTop_nat 2)).congr fun j => by simp
    have hSeqLim : Tendsto seq atTop (𝓝[≠] b) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [sub_zero] using tendsto_const_nhds.sub hDiv0)
        (Eventually.of_forall fun j => ne_of_lt (by dsimp only [seq]; linarith only [div_pos hba (by positivity : (0 : ℝ) < (j : ℝ) + 2)]))
    have hSlopeLim : Tendsto (fun j => sec - (γ (seq j) - γ b) / (seq j - b)) atTop (𝓝 (sec - u0 b)) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp (hDeriv b hb)).comp hSeqLim
      exact tendsto_const_nhds.sub (h1.congr fun j => by simp only [Function.comp_apply, slope_def_field])
    have hSubALim : Tendsto (fun j => seq j - a) atTop (𝓝 (b - a)) := by
      have hB : Tendsto seq atTop (𝓝 b) := by simpa only [sub_zero] using tendsto_const_nhds.sub hDiv0
      exact hB.sub tendsto_const_nhds
    have hBound (j : ℕ) :
        c_min * (seq j - a) ≤ sec - (γ (seq j) - γ b) / (seq j - b) ∧
        sec - (γ (seq j) - γ b) / (seq j - b) ≤ c_max * (seq j - a) := by
      have hStepPos : 0 < (b - a) / ((j : ℝ) + 2) := div_pos hba (by positivity)
      have hStepLt : (b - a) / ((j : ℝ) + 2) < b - a := by rw [div_lt_iff₀ (by positivity)]; nlinarith only [hba]
      have hIn : seq j ∈ Icc a b := ⟨by dsimp only [seq]; linarith only [hStepLt], by dsimp only [seq]; linarith only [hStepPos]⟩
      have hBsPos : 0 < b - seq j := by dsimp only [seq]; linarith only [hStepPos]
      have hSbNe : seq j - b ≠ 0 := by linarith only [hBsPos]
      have hC := hConc a b ha hb hLt (seq j) hIn
      have hId : (γ (seq j) - ((b - seq j) / (b - a) * γ a + (seq j - a) / (b - a) * γ b)) / (b - seq j) =
          sec - (γ (seq j) - γ b) / (seq j - b) := by
        dsimp only [sec]; field_simp [hba.ne', hBsPos.ne', hSbNe]; ring
      have hL := div_le_div_of_nonneg_right hC.1 hBsPos.le
      have hR := div_le_div_of_nonneg_right hC.2 hBsPos.le
      rw [mul_assoc c_min, mul_comm (b - seq j), ← mul_assoc, mul_div_cancel_right₀ _ hBsPos.ne', hId] at hL
      rw [mul_assoc c_max, mul_comm (b - seq j), ← mul_assoc, mul_div_cancel_right₀ _ hBsPos.ne', hId] at hR
      exact ⟨hL, hR⟩
    exact ⟨le_of_tendsto_of_tendsto (hSubALim.const_mul c_min) hSlopeLim (Eventually.of_forall fun j => (hBound j).1),
           le_of_tendsto_of_tendsto hSlopeLim (hSubALim.const_mul c_max) (Eventually.of_forall fun j => (hBound j).2)⟩
  exact ⟨by linarith only [hAtA.2, hAtB.2], by linarith only [hAtA.1, hAtB.1]⟩

/-- Constant vertical shift identity for `freeOrderedBridgeMeasure`:
adding `c` to every endpoint pushes `freeOrderedBridgeMeasure x y` forward by `unitBlockChordShift (unitChord c c)`. -/
private lemma freeOrderedBridgeMeasure_map_constShift {n : ℕ} (x y : Fin n → ℝ) (c : ℝ) :
    (freeOrderedBridgeMeasure x y).map (unitBlockChordShift (unitChord c c)) =
      freeOrderedBridgeMeasure (fun i => x i + c) (fun i => y i + c) := by
  let S := unitBlockChordShift (n := n) (unitChord c c)
  have hSM : Measurable S := (continuous_unitBlockChordShift _).measurable
  have hPreOrd : S ⁻¹' freeBridgeOrdered n = freeBridgeOrdered n := by
    ext p; simp only [mem_preimage, mem_freeBridgeOrdered, S, unitBlockChordShift,
      ContinuousMap.add_apply, add_lt_add_iff_right]
  have hMapInd : (independentUnitBridges x y).map S =
      independentUnitBridges (fun i => x i + c) (fun i => y i + c) :=
    independentUnitBridges_map_chordShift x y c c
  ext E hEM
  rw [Measure.map_apply hSM hEM, freeOrderedBridgeMeasure, freeOrderedBridgeMeasure,
    Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.restrict_apply (hSM hEM), Measure.restrict_apply hEM,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ,
    ← hMapInd, Measure.map_apply hSM (hEM.inter (measurableSet_freeBridgeOrdered n)),
    Measure.map_apply hSM (measurableSet_freeBridgeOrdered n), preimage_inter, hPreOrd]

/-- Pure spatial sandwich between a strict-slope limit `ν_δ` and the unperturbed limit `ν`:
for every time `t` where `z ↦ (ν_δ t).real (Ici z)` is continuous,
`(ν_δ t).real (Ici z) ≤ (ν t).real (Ici z) ≤ (ν_δ t).real (Ici (z - δ * M))` for all `z : ℝ`,
and consequently `invertedHeight (ν_δ t) y ≤ invertedHeight (ν t) y ≤ invertedHeight (ν_δ t) y + δ * M`
for every `y ∈ [0, M)` (including `y = 0`). -/
private lemma strictSlope_limit_spatial_sandwich {L δ : ℝ} {m : ℕ} {G₀ H₀ : ℝ → ℝ}
    {ν ν_δ : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hm : 1 ≤ m) (hLm : L ^ (3 / 2 : ℝ) = (m : ℝ))
    (hδPos : 0 < δ)
    (hG₀Anti : AntitoneOn G₀ (Icc 0 (L ^ (3 / 2 : ℝ))))
    (hH₀Anti : AntitoneOn H₀ (Icc 0 (L ^ (3 / 2 : ℝ))))
    (hLim : IsTallFixedBridgeLimit L G₀ H₀ ν)
    (hLimδ : IsTallFixedBridgeLimit L (strictSlopeProfile δ G₀) (strictSlopeProfile δ H₀) ν_δ)
    (t : UnitTime)
    (hContδ : Continuous (fun z => (ν_δ t).real (Ici z)))
    (hSuppδ : ∃ R > 0, (ν_δ t) (Icc (-R) R)ᶜ = 0) :
    let M := L ^ (3 / 2 : ℝ)
    (∀ z : ℝ, (ν_δ t).real (Ici z) ≤ (ν t).real (Ici z) ∧
      (ν t).real (Ici z) ≤ (ν_δ t).real (Ici (z - δ * M))) ∧
    (∀ y ∈ Ico 0 M,
      invertedHeight (ν_δ t) y ≤ invertedHeight (ν t) y ∧
      invertedHeight (ν t) y ≤ invertedHeight (ν_δ t) y + δ * M) := by
  intro M
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hM0 : 0 < M := Real.rpow_pos_of_pos hL0 _
  have hΔPos : 0 < δ * M := mul_pos hδPos hM0
  have hGδAnti : AntitoneOn (strictSlopeProfile δ G₀) (Icc 0 M) := fun r hr s hs hrs => by
    unfold strictSlopeProfile; have := hG₀Anti hr hs hrs; nlinarith only [this, hδPos, hrs]
  have hHδAnti : AntitoneOn (strictSlopeProfile δ H₀) (Icc 0 M) := fun r hr s hs hrs => by
    unfold strictSlopeProfile; have := hH₀Anti hr hs hrs; nlinarith only [this, hδPos, hrs]
  have hTailBounds : ∀ z : ℝ, (ν_δ t).real (Ici z) ≤ (ν t).real (Ici z) ∧
      (ν t).real (Ici z) ≤ (ν_δ t).real (Ici (z - δ * M)) := by
    intro z
    -- For every `η > 0`, show `(ν_δ t).real (Ici (z + 3 η)) - 3 η ≤ (ν t).real (Ici z)` and
    -- `(ν t).real (Ici z) ≤ (ν_δ t).real (Ici (z - δ * M - 3 η)) + 3 η`!
    have hEps (η : ℝ) (hη : 0 < η) :
        (ν_δ t).real (Ici (z + 3 * η)) - 3 * η ≤ (ν t).real (Ici z) ∧
        (ν t).real (Ici z) ≤ (ν_δ t).real (Ici (z - δ * M - 3 * η)) + 3 * η := by
      have hC0 := hLim.converges η hη (1 / 8) (by norm_num)
      have hCδ := hLimδ.converges η hη (1 / 8) (by norm_num)
      obtain ⟨k, hk0, hC0K, hCδK⟩ := ((eventually_gt_atTop (0 : ℕ)).and (hC0.and hCδ)).exists
      let n := m * k
      have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
      have hSqKPos : 0 < tallBridgeHeightScale k := tallBridgeHeightScale_pos hk0
      have hkn : k ≤ n := Nat.le_mul_of_pos_left k hm
      have hnEq : (n : ℝ) = M * (k : ℝ) := by simp only [n, Nat.cast_mul, M, hLm]
      have hMass : (n : ℝ) / (k : ℝ) = M := (div_eq_iff hkPos.ne').mpr hnEq
      obtain ⟨E₀, hE0M, hE0P, hE0Good⟩ := hC0K n hkn hnEq
      obtain ⟨E_δ, hEδM, hEδP, hEδGood⟩ := hCδK n hkn hnEq
      let x₀ := tallFixedBridgeEndpoint G₀ k n
      let y₀ := tallFixedBridgeEndpoint H₀ k n
      let x_δ := tallFixedBridgeEndpoint (strictSlopeProfile δ G₀) k n
      let y_δ := tallFixedBridgeEndpoint (strictSlopeProfile δ H₀) k n
      have hx0A : StrictAnti x₀ := fun _ _ h => mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hk0 hMass hG₀Anti h) hSqKPos
      have hy0A : StrictAnti y₀ := fun _ _ h => mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hk0 hMass hH₀Anti h) hSqKPos
      have hxδA : StrictAnti x_δ := fun _ _ h => mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hk0 hMass hGδAnti h) hSqKPos
      have hyδA : StrictAnti y_δ := fun _ _ h => mul_lt_mul_of_pos_left (strictAnti_tallRankReferenceSample hk0 hMass hHδAnti h) hSqKPos
      have hXSand (i : Fin n) : x_δ i ≤ x₀ i ∧ x₀ i ≤ x_δ i + tallBridgeHeightScale k * (δ * M) := by
        dsimp only [x_δ, x₀, tallFixedBridgeEndpoint, tallRankReferenceSample, strictSlopeProfile]
        have hMem := tallRectangleRank_mem (k := k) i; rw [hMass] at hMem
        exact ⟨mul_le_mul_of_nonneg_left (by nlinarith only [hMem.1, hδPos]) hSqKPos.le,
               by have h1 := mul_le_mul_of_nonneg_left (show G₀ (tallRectangleRank k i.val) - tallRectangleRank k i.val / (k : ℝ) ≤
                    G₀ (tallRectangleRank k i.val) - δ * tallRectangleRank k i.val - tallRectangleRank k i.val / (k : ℝ) + δ * M by
                    nlinarith only [hMem.2, hδPos]) hSqKPos.le
                  linarith only [h1]⟩
      have hYSand (i : Fin n) : y_δ i ≤ y₀ i ∧ y₀ i ≤ y_δ i + tallBridgeHeightScale k * (δ * M) := by
        dsimp only [y_δ, y₀, tallFixedBridgeEndpoint, tallRankReferenceSample, strictSlopeProfile]
        have hMem := tallRectangleRank_mem (k := k) i; rw [hMass] at hMem
        exact ⟨mul_le_mul_of_nonneg_left (by nlinarith only [hMem.1, hδPos]) hSqKPos.le,
               by have h1 := mul_le_mul_of_nonneg_left (show H₀ (tallRectangleRank k i.val) - tallRectangleRank k i.val / (k : ℝ) ≤
                    H₀ (tallRectangleRank k i.val) - δ * tallRectangleRank k i.val - tallRectangleRank k i.val / (k : ℝ) + δ * M by
                    nlinarith only [hMem.2, hδPos]) hSqKPos.le
                  linarith only [h1]⟩
      have hNuOrd (s : UnitTime) : Antitone (fun r => (ν s).real (Ici r)) := fun _ _ h => by
        haveI : IsFiniteMeasure (ν s) := ⟨by rw [hLim.total]; exact ENNReal.ofReal_lt_top⟩
        exact measureReal_mono (Ici_subset_Ici.mpr h) (measure_ne_top _ _)
      have hNuδOrd (s : UnitTime) : Antitone (fun r => (ν_δ s).real (Ici (r - δ * M))) := fun _ _ h => by
        haveI : IsFiniteMeasure (ν_δ s) := ⟨by rw [hLimδ.total]; exact ENNReal.ofReal_lt_top⟩
        exact measureReal_mono (Ici_subset_Ici.mpr (sub_le_sub_right h _)) (measure_ne_top _ _)
      constructor
      · -- Lower: transfer upper tail of `ν` from `(x₀, y₀)` down to `(x_δ, y_δ)` with `η_tr = 0`!
        let E₀' := E₀ ∩ freeBridgeOrdered n
        obtain ⟨G₁, hG1M, hG1Pr, hG1Bnd⟩ := freeBridge_uniform_upperTail_transfer (n := n)
          (a := x_δ) (b := y_δ) (a' := x₀) (b' := y₀) (η := (0 : ℝ)) (tail := fun s r => (ν s).real (Ici r))
          hk0 hSqKPos le_rfl hη.le (by linarith only [hη] : 0 + η < 2 * η)
          (fun i _ => by
            have hEq : shiftedBridgeRank ⌊(0 : ℝ) * (k : ℝ)⌋₊ i = i := Fin.ext (by simp [shiftedBridgeRank])
            rw [hEq, mul_zero, add_zero]; exact (hXSand i).1)
          (fun i _ => by
            have hEq : shiftedBridgeRank ⌊(0 : ℝ) * (k : ℝ)⌋₊ i = i := Fin.ext (by simp [shiftedBridgeRank])
            rw [hEq, mul_zero, add_zero]; exact (hYSand i).1)
          hNuOrd (fun _ _ => measureReal_nonneg) (E := E₀')
          (fun p hp => ⟨hp.2, fun s r => ((hE0Good p hp.1).2 s r).2⟩)
        let Q_δ := freeOrderedBridgeMeasure x_δ y_δ
        haveI : IsProbabilityMeasure Q_δ := freeOrderedBridgeMeasure_isProbability hxδA hyδA
        have hG1Comp : Q_δ.real (G₁ ∩ freeBridgeOrdered n)ᶜ ≤ 1 / 8 := by
          let μ₁ := (independentUnitBridges x_δ y_δ).restrict (freeBridgeOrdered n)
          let μ₂ := (independentUnitBridges x₀ y₀).restrict (freeBridgeOrdered n)
          have hP1 : 0 < μ₁.real univ := by
            rw [measureReal_restrict_apply_univ]
            exact ENNReal.toReal_pos (freeBridgeOrdered_mass_pos hxδA hyδA).ne' (measure_ne_top _ _)
          have hP2 : 0 < μ₂.real univ := by
            rw [measureReal_restrict_apply_univ]
            exact ENNReal.toReal_pos (freeBridgeOrdered_mass_pos hx0A hy0A).ne' (measure_ne_top _ _)
          have h1 : Q_δ.real (G₁ ∩ freeBridgeOrdered n)ᶜ ≤ (freeOrderedBridgeMeasure x₀ y₀).real E₀'ᶜ := by
            rw [freeOrderedBridgeMeasure_real_compl_ordered x_δ y_δ hG1M,
              freeOrderedBridgeMeasure_real_apply, freeOrderedBridgeMeasure_real_apply]
            refine (div_le_div_iff₀ hP1 hP2).mpr ?_
            dsimp only [μ₁, μ₂]
            linarith only [hG1Pr,
              show ((independentUnitBridges x_δ y_δ).restrict (freeBridgeOrdered n)).real univ *
                    ((independentUnitBridges x₀ y₀).restrict (freeBridgeOrdered n)).real E₀'ᶜ =
                  ((independentUnitBridges x₀ y₀).restrict (freeBridgeOrdered n)).real E₀'ᶜ *
                    ((independentUnitBridges x_δ y_δ).restrict (freeBridgeOrdered n)).real univ by ring]
          rw [freeOrderedBridgeMeasure_real_compl_ordered x₀ y₀ hE0M] at h1
          exact h1.trans hE0P
        have hNE : (E_δ ∩ (G₁ ∩ freeBridgeOrdered n)).Nonempty := by
          by_contra hEmp
          have hP : Q_δ.real (E_δ ∩ (G₁ ∩ freeBridgeOrdered n))ᶜ ≤ 1 / 4 := by
            rw [compl_inter]; exact (measureReal_union_le _ _).trans (by linarith only [hEδP, hG1Comp])
          rw [Set.not_nonempty_iff_eq_empty.mp hEmp, compl_empty, measureReal_univ_eq_one] at hP
          linarith only [hP]
        obtain ⟨p, hpδ, hp1⟩ := hNE
        have hL1 := ((hEδGood p hpδ).2 t (z + 2 * η)).1
        have hU1 := hG1Bnd p hp1 t (z + 2 * η)
        rw [show z + 2 * η + η = z + 3 * η by ring] at hL1
        rw [show z + 2 * η - 2 * η = z by ring] at hU1
        linarith only [hL1, hU1]
      · -- Upper: shift `(x_δ, y_δ)` by `+ √k * (δ * M)` so `x₀ ≤ x_δ⁺, y₀ ≤ y_δ⁺` with `η_tr = 0`!
        let sh := tallBridgeHeightScale k * (δ * M)
        let x_p : Fin n → ℝ := fun i => x_δ i + sh
        let y_p : Fin n → ℝ := fun i => y_δ i + sh
        have hxpA : StrictAnti x_p := fun _ _ h => add_lt_add_left (hxδA h) sh
        have hypA : StrictAnti y_p := fun _ _ h => add_lt_add_left (hyδA h) sh
        let S_inv := unitBlockChordShift (n := n) (unitChord (-sh) (-sh))
        let E_p : Set (BridgeFamily n) := S_inv ⁻¹' E_δ ∩ freeBridgeOrdered n
        have hEpM : MeasurableSet (S_inv ⁻¹' E_δ) := hEδM.preimage (continuous_unitBlockChordShift _).measurable
        have hEpProb : (freeOrderedBridgeMeasure x_p y_p).real E_pᶜ ≤ 1 / 8 := by
          rw [freeOrderedBridgeMeasure_real_compl_ordered x_p y_p hEpM,
            ← freeOrderedBridgeMeasure_map_constShift x_δ y_δ sh,
            measureReal_def, Measure.map_apply (continuous_unitBlockChordShift _).measurable hEpM.compl]
          have hPre : unitBlockChordShift (unitChord sh sh) ⁻¹' (S_inv ⁻¹' E_δ)ᶜ = E_δᶜ := by
            ext p; simp only [mem_preimage, mem_compl_iff]
            have hCancel : S_inv (unitBlockChordShift (unitChord sh sh) p) = p := by
              funext i; ext u
              simp only [S_inv, unitBlockChordShift, ContinuousMap.add_apply, unitChord_apply]; ring
            rw [hCancel]
          rw [hPre, ← measureReal_def]; exact hEδP
        have hEpGood : ∀ p ∈ E_p, p ∈ freeBridgeOrdered n ∧ ∀ s r,
            tallEmpiricalTail k (fun i => p i s / tallBridgeHeightScale k) r ≤
              (ν_δ s).real (Ici (r - η - δ * M)) + η := by
          intro p hp
          refine ⟨hp.2, fun s r => ?_⟩
          have hG := ((hEδGood (S_inv p) hp.1).2 s (r - δ * M)).2
          have hEmpEq : tallEmpiricalTail k (fun i => S_inv p i s / tallBridgeHeightScale k) (r - δ * M) =
              tallEmpiricalTail k (fun i => p i s / tallBridgeHeightScale k) r := by
            have hIff : ∀ i : Fin n, r - δ * M ≤ S_inv p i s / tallBridgeHeightScale k ↔
                r ≤ p i s / tallBridgeHeightScale k := fun i => by
              simp only [S_inv, unitBlockChordShift, ContinuousMap.add_apply, unitChord_apply]
              have hCh : -sh + (-sh - -sh) * (s : ℝ) = -sh := by ring
              have hSh : (-sh) / tallBridgeHeightScale k = -(δ * M) := by dsimp only [sh]; field_simp [hSqKPos.ne']
              rw [hCh, add_div, hSh]
              constructor <;> intro h <;> linarith only [h]
            classical
            unfold tallEmpiricalTail; congr 3
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hIff i
          rw [hEmpEq, show r - δ * M - η = r - η - δ * M by ring] at hG
          exact hG
        obtain ⟨G₂, hG2M, hG2Pr, hG2Bnd⟩ := freeBridge_uniform_upperTail_transfer (n := n)
          (a := x₀) (b := y₀) (a' := x_p) (b' := y_p) (η := (0 : ℝ))
          (tail := fun s r => (ν_δ s).real (Ici (r - δ * M)))
          hk0 hSqKPos le_rfl hη.le (by linarith only [hη] : 0 + η < 2 * η)
          (fun i _ => by
            have hEq : shiftedBridgeRank ⌊(0 : ℝ) * (k : ℝ)⌋₊ i = i := Fin.ext (by simp [shiftedBridgeRank])
            rw [hEq, mul_zero, add_zero]; exact (hXSand i).2)
          (fun i _ => by
            have hEq : shiftedBridgeRank ⌊(0 : ℝ) * (k : ℝ)⌋₊ i = i := Fin.ext (by simp [shiftedBridgeRank])
            rw [hEq, mul_zero, add_zero]; exact (hYSand i).2)
          hNuδOrd (fun _ _ => measureReal_nonneg) (E := E_p) hEpGood
        let Q₀ := freeOrderedBridgeMeasure x₀ y₀
        haveI : IsProbabilityMeasure Q₀ := freeOrderedBridgeMeasure_isProbability hx0A hy0A
        have hG2Comp : Q₀.real (G₂ ∩ freeBridgeOrdered n)ᶜ ≤ 1 / 8 := by
          let μ₁ := (independentUnitBridges x₀ y₀).restrict (freeBridgeOrdered n)
          let μ₂ := (independentUnitBridges x_p y_p).restrict (freeBridgeOrdered n)
          have hP1 : 0 < μ₁.real univ := by
            rw [measureReal_restrict_apply_univ]
            exact ENNReal.toReal_pos (freeBridgeOrdered_mass_pos hx0A hy0A).ne' (measure_ne_top _ _)
          have hP2 : 0 < μ₂.real univ := by
            rw [measureReal_restrict_apply_univ]
            exact ENNReal.toReal_pos (freeBridgeOrdered_mass_pos hxpA hypA).ne' (measure_ne_top _ _)
          have h1 : Q₀.real (G₂ ∩ freeBridgeOrdered n)ᶜ ≤ (freeOrderedBridgeMeasure x_p y_p).real E_pᶜ := by
            rw [freeOrderedBridgeMeasure_real_compl_ordered x₀ y₀ hG2M,
              freeOrderedBridgeMeasure_real_apply, freeOrderedBridgeMeasure_real_apply]
            refine (div_le_div_iff₀ hP1 hP2).mpr ?_
            dsimp only [μ₁, μ₂]
            linarith only [hG2Pr,
              show ((independentUnitBridges x₀ y₀).restrict (freeBridgeOrdered n)).real univ *
                    ((independentUnitBridges x_p y_p).restrict (freeBridgeOrdered n)).real E_pᶜ =
                  ((independentUnitBridges x_p y_p).restrict (freeBridgeOrdered n)).real E_pᶜ *
                    ((independentUnitBridges x₀ y₀).restrict (freeBridgeOrdered n)).real univ by ring]
          exact h1.trans hEpProb
        have hNE : (E₀ ∩ (G₂ ∩ freeBridgeOrdered n)).Nonempty := by
          by_contra hEmp
          have hP : Q₀.real (E₀ ∩ (G₂ ∩ freeBridgeOrdered n))ᶜ ≤ 1 / 4 := by
            rw [compl_inter]; exact (measureReal_union_le _ _).trans (by linarith only [hE0P, hG2Comp])
          rw [Set.not_nonempty_iff_eq_empty.mp hEmp, compl_empty, measureReal_univ_eq_one] at hP
          linarith only [hP]
        obtain ⟨p, hp0, hp2⟩ := hNE
        have hL1 := ((hE0Good p hp0).2 t (z - η)).1
        have hU1 := hG2Bnd p hp2 t (z - η)
        rw [sub_add_cancel] at hL1
        rw [show z - η - 2 * η - δ * M = z - δ * M - 3 * η by ring] at hU1
        linarith only [hL1, hU1]
    -- Send `η = 1 / (j + 1) → 0⁺` using continuity of `z ↦ (ν_δ t).real (Ici z)`!
    let seq (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
    have hSeq0 : Tendsto seq atTop (𝓝 0) :=
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun j => by simp [seq]
    constructor
    · have hLimL : Tendsto (fun j => (ν_δ t).real (Ici (z + 3 * seq j)) - 3 * seq j) atTop
          (𝓝 ((ν_δ t).real (Ici z))) := by
        have hArg : Tendsto (fun j => z + 3 * seq j) atTop (𝓝 z) := by
          simpa only [mul_zero, add_zero] using (tendsto_const_nhds (x := z)).add (hSeq0.const_mul 3)
        have h1 := (hContδ.continuousAt (x := z)).tendsto.comp hArg
        simpa only [mul_zero, sub_zero, Function.comp_def] using! h1.sub (hSeq0.const_mul 3)
      exact le_of_tendsto hLimL (Eventually.of_forall fun j => (hEps (seq j) (by positivity)).1)
    · have hLimR : Tendsto (fun j => (ν_δ t).real (Ici (z - δ * M - 3 * seq j)) + 3 * seq j) atTop
          (𝓝 ((ν_δ t).real (Ici (z - δ * M)))) := by
        have hArg : Tendsto (fun j => z - δ * M - 3 * seq j) atTop (𝓝 (z - δ * M)) := by
          simpa only [mul_zero, sub_zero] using (tendsto_const_nhds (x := z - δ * M)).sub (hSeq0.const_mul 3)
        have h1 := (hContδ.continuousAt (x := z - δ * M)).tendsto.comp hArg
        simpa only [mul_zero, add_zero, Function.comp_def] using! h1.add (hSeq0.const_mul 3)
      exact ge_of_tendsto hLimR (Eventually.of_forall fun j => (hEps (seq j) (by positivity)).2)
  refine ⟨hTailBounds, fun y hy => ?_⟩
  obtain ⟨R_s, hRsPos, hSuppRs⟩ := hSuppδ
  haveI : IsFiniteMeasure (ν_δ t) := ⟨by rw [hLimδ.total]; exact ENNReal.ofReal_lt_top⟩
  haveI : IsFiniteMeasure (ν t) := ⟨by rw [hLim.total]; exact ENNReal.ofReal_lt_top⟩
  have hRealδ : (ν_δ t).real univ = M := by rw [measureReal_def, hLimδ.total, ENNReal.toReal_ofReal hM0.le]
  have hReal0 : (ν t).real univ = M := by rw [measureReal_def, hLim.total, ENNReal.toReal_ofReal hM0.le]
  have hZeroδ : (ν_δ t).real (Ici (R_s + 1)) = 0 := by
    have hZ : (ν_δ t) (Ici (R_s + 1)) = 0 :=
      measure_mono_null (t := (Icc (-R_s) R_s)ᶜ)
        (fun w (hw : R_s + 1 ≤ w) (hIn : w ∈ Icc (-R_s) R_s) => by linarith only [hw, hIn.2]) hSuppRs
    rw [measureReal_def, hZ, ENNReal.toReal_zero]
  have hZero0 : (ν t).real (Ici (R_s + 1 + δ * M)) = 0 := by
    have h1 := (hTailBounds (R_s + 1 + δ * M)).2
    rw [add_sub_cancel_right, hZeroδ] at h1
    exact le_antisymm h1 measureReal_nonneg
  rcases eq_or_lt_of_le hy.1 with rfl | hyPos
  · -- Case `y = 0`: compare `sInf {x | tail = 0}`!
    have hNEδ : {x : ℝ | (ν_δ t).real (Ici x) = 0}.Nonempty := ⟨R_s + 1, hZeroδ⟩
    have hNE0 : {x : ℝ | (ν t).real (Ici x) = 0}.Nonempty := ⟨R_s + 1 + δ * M, hZero0⟩
    have hExistsPos : ∃ z₀ : ℝ, 0 < (ν_δ t).real (Ici z₀) := by
      have h := (ENNReal.tendsto_toReal (measure_ne_top (ν_δ t) univ)).comp (tendsto_measure_Ici_atBot (ν_δ t))
      have hM0' : 0 < ((ν_δ t) univ).toReal := by rw [← measureReal_def, hRealδ]; exact hM0
      exact (h.eventually_const_lt hM0').exists
    obtain ⟨z₀, hz0Pos⟩ := hExistsPos
    have hBddδ : BddBelow {x : ℝ | (ν_δ t).real (Ici x) = 0} := ⟨z₀, fun w hw => by
      change (ν_δ t).real (Ici w) = 0 at hw
      by_contra! hLt
      have hLe := measureReal_mono (μ := ν_δ t) (Ici_subset_Ici.mpr hLt.le) (measure_ne_top _ _)
      linarith only [hLe, hw, hz0Pos]⟩
    have hBdd0 : BddBelow {x : ℝ | (ν t).real (Ici x) = 0} := ⟨z₀, fun w hw => by
      change (ν t).real (Ici w) = 0 at hw
      by_contra! hLt
      have hLe := measureReal_mono (μ := ν t) (Ici_subset_Ici.mpr hLt.le) (measure_ne_top _ _)
      have h1 := (hTailBounds z₀).1
      linarith only [hLe, hw, hz0Pos, h1]⟩
    have hEqδ : invertedHeight (ν_δ t) 0 = sInf {x : ℝ | (ν_δ t).real (Ici x) = 0} := by unfold invertedHeight; exact if_pos rfl
    have hEq0 : invertedHeight (ν t) 0 = sInf {x : ℝ | (ν t).real (Ici x) = 0} := by unfold invertedHeight; exact if_pos rfl
    rw [hEqδ, hEq0]
    constructor
    · exact csInf_le_csInf hBddδ hNE0 fun w hw => le_antisymm ((hTailBounds w).1.trans_eq hw) measureReal_nonneg
    · rw [← sub_le_iff_le_add]
      refine le_csInf hNEδ fun w hw => ?_
      have hMem : w + δ * M ∈ {x : ℝ | (ν t).real (Ici x) = 0} := by
        change (ν_δ t).real (Ici w) = 0 at hw
        change (ν t).real (Ici (w + δ * M)) = 0
        have h1 := (hTailBounds (w + δ * M)).2; rw [add_sub_cancel_right, hw] at h1
        exact le_antisymm h1 measureReal_nonneg
      linarith only [csInf_le hBdd0 hMem]
  · -- Case `y ∈ Ioo 0 M`: compare `sSup {x | y ≤ tail}`!
    have hNEδ := (upperTailQuantile_levels_of_compact_support hSuppRs hyPos (hRealδ ▸ hy.2.le)).1
    have hBddδ := (upperTailQuantile_levels_of_compact_support hSuppRs hyPos (hRealδ ▸ hy.2.le)).2
    have hNE0 : {x : ℝ | y ≤ (ν t).real (Ici x)}.Nonempty :=
      let ⟨w, hw⟩ := hNEδ; ⟨w, hw.trans (hTailBounds w).1⟩
    have hBdd0 : BddAbove {x : ℝ | y ≤ (ν t).real (Ici x)} := ⟨R_s + 1 + δ * M, fun w hw => by
      change y ≤ (ν t).real (Ici w) at hw
      by_contra! hGt
      have hLe := measureReal_mono (μ := ν t) (Ici_subset_Ici.mpr hGt.le) (measure_ne_top _ _)
      linarith only [hLe, hw, hZero0, hyPos]⟩
    rw [invertedHeight_of_pos _ hyPos, invertedHeight_of_pos _ hyPos]
    constructor
    · exact csSup_le_csSup hBdd0 hNEδ fun w hw => hw.trans (hTailBounds w).1
    · refine csSup_le hNE0 fun w hw => ?_
      have hMem : w - δ * M ∈ {x : ℝ | y ≤ (ν_δ t).real (Ici x)} := hw.trans (hTailBounds w).2
      change w ≤ sSup {x : ℝ | y ≤ (ν_δ t).real (Ici x)} + δ * M
      linarith only [le_csSup hBddδ hMem]

/-! ### Part 2: Unconditional Proof of `HasCenteredTallEdge` (Theorem 10.1) -/

set_option maxHeartbeats 1200000 in
/-- **Theorem 10.1 (`hasCenteredTallEdge`)**: Unconditional proof of `HasCenteredTallEdge`. -/
theorem hasCenteredTallEdge : HasCenteredTallEdge := by
  intro U hU
  let B : ℝ := 2 * U
  have hB : 10 ≤ B := by dsimp only [B]; linarith only [hU]
  have hB20 : 20 ≤ B := by dsimp only [B]; linarith only [hU]
  have hB0 : 0 < B := by linarith only [hB]
  have hBinv : 3 * B⁻¹ ≤ 3 / 20 := by
    have h1 : B⁻¹ ≤ 1 / 20 := by rw [inv_le_comm₀ hB0 (by norm_num)]; linarith only [hB20]
    linarith only [h1]
  -- Extract uniform constants from Prop 9.4, Prop 9.6 Part 1, Prop 9.6 Part 2!
  obtain ⟨R_B, hRB2, hDensUp⟩ := tallLimit_density_upper_bound hB
  obtain ⟨c_lo, hcLoPos, hcLoLe, hProp1⟩ := tallLimit_prop96_part1 hB
  obtain ⟨C₁, hC1Gt, hProp2⟩ := tallLimit_prop96_part2 hB
  have hC1Pos : 0 < C₁ := by linarith only [hC1Gt]
  -- Extract uniform Section 9 parabolic scaling constants on `[t₁, t₂] = [3/8, 5/8]`, `Δ_pad = 1/8`, `Y₀ = 1`!
  let Δ : ℝ := 1 / 8
  let t₁ : ℝ := 1 / 2 - Δ
  let t₂ : ℝ := 1 / 2 + Δ
  let Y₀ : ℝ := 1
  obtain ⟨M_tt, M_ty, M_f, M_γ, _, hMtyNN, hMfNN, hMγNN, hSec9⟩ :=
    section9_parabolic_scaling_bounds (t₁ := t₁) (t₂ := t₂) (Δ_pad := Δ) (Y₀ := Y₀)
      (c_lo := c_lo) (c_hi := 20 * B / 3) (M_G := 4 * B ^ 2)
      (by dsimp only [t₁, t₂, Δ]; norm_num) (by dsimp only [Δ]; norm_num) (by dsimp only [Y₀]; norm_num)
      hcLoPos hcLoLe (by positivity)
  -- Extract uniform Section 10 expansion constants `(C_exp, ε)`!
  let B₀ : ℝ := 2 * C₁⁻¹
  let B₁ : ℝ := 2 * C₁
  have hB0Pos : 0 < B₀ := by dsimp only [B₀]; positivity
  have hB0Le1 : B₀ ≤ B₁ := by
    dsimp only [B₀, B₁]
    have h1 : C₁⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC1Gt.le
    linarith only [h1, hC1Gt]
  have hcHiInvPos : 0 < (20 * B / 3)⁻¹ := by positivity
  have hcInvLe : (20 * B / 3)⁻¹ ≤ c_lo⁻¹ := (inv_le_inv₀ (by positivity) hcLoPos).mpr hcLoLe
  obtain ⟨C_exp, hCexpGt, ε, hεIoo, hSec10⟩ :=
    centeredEdgeExpansion_of_section9_bounds (Δ := Δ) (Y₀ := Y₀) (B₀ := B₀) (B₁ := B₁)
      (c_lo := (20 * B / 3)⁻¹) (c_hi := c_lo⁻¹) (M_ty := M_ty) (M_f := M_f) (M_γ := M_γ)
      (by dsimp only [Δ]; norm_num) (by dsimp only [Δ]; norm_num) (by dsimp only [Y₀]; norm_num)
      hB0Pos hB0Le1 hcHiInvPos hcInvLe hMtyNN hMfNN hMγNN
  let C_final : ℝ := max C_exp (2 * B ^ 4)
  have hCfinalGt : 1 < C_final := hCexpGt.trans_le (le_max_left _ _)
  refine ⟨C_final, hCfinalGt, ε, hεIoo, ?_⟩
  intro L hL m hm hLm G₀ H₀ hG₀ hH₀ hG₀0 hH₀0 ν hLim
  have hL2B : 2 * B ^ 4 ≤ L := (le_max_right C_exp (2 * B ^ 4)).trans hL
  have hL1 : 1 ≤ L := hCfinalGt.le.trans hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  let M : ℝ := L ^ (3 / 2 : ℝ)
  have hM0 : 0 < M := Real.rpow_pos_of_pos hL0 _
  have hB5Ge2 : (2 : ℝ) < B ^ 5 := by
    have hB2 : 100 ≤ B ^ 2 := by nlinarith only [hB]
    have hB4 : 10000 ≤ B ^ 4 := by nlinarith only [hB2]
    nlinarith only [hB, hB4]
  -- Step 1: For every `j : ℕ`, build the strict-slope perturbation `δ_j → 0⁺` and extract
  -- `(a_j, b_j, c_j)` in the compact box `[-C_exp, C_exp]² × [C_exp⁻¹, C_exp]` together with the
  -- exact spatial sandwich `invertedHeight (ν_j t) y ≤ invertedHeight (ν t) y ≤ invertedHeight (ν_j t) y + δ_j * M`!
  have hU0 : 0 < U := by linarith only [hU]
  let δ_seq (j : ℕ) : ℝ := ((2 / 3 : ℝ) * U / L ^ (1 / 2 : ℝ)) / ((j : ℝ) + 1)
  have hδPos (j : ℕ) : 0 < δ_seq j := by
    dsimp only [δ_seq]
    positivity
  have hδLe (j : ℕ) : δ_seq j ≤ (2 / 3 : ℝ) * (B / 2) / L ^ (1 / 2 : ℝ) := by
    dsimp only [δ_seq]
    rw [show B / 2 = U by dsimp only [B]; ring]
    exact div_le_self (by positivity)
      (by linarith only [Nat.cast_nonneg (α := ℝ) j])
  have hStepJ (j : ℕ) :
      ∃ (ν_j : UnitTime → Measure ℝ) (a_j b_j c_j : ℝ),
        a_j ∈ Icc (-C_exp) C_exp ∧ b_j ∈ Icc (-C_exp) C_exp ∧ c_j ∈ Icc C_exp⁻¹ C_exp ∧
        (∀ τ ∈ Icc (-ε) ε,
          let tU := projIcc 0 1 zero_le_one (1 / 2 + τ)
          (∃ z : ℝ, (ν tU).real (Ici z) = 0) ∧
          ∀ y ∈ Icc 0 ε,
            |invertedHeight (ν tU) y - normalizedAiryProfile a_j b_j c_j τ y| ≤
              C_exp * (|τ| ^ 3 + |τ| * y ^ (2 / 3 : ℝ) + y) + δ_seq j * M) := by
    let δ := δ_seq j
    have hGProf := strictSlopeProfile_tallRectangleEndpointProfile hL1 (by linarith only [hU] : 0 < U)
      (hδPos j) (by rw [show U = B / 2 by dsimp only [B]; ring]; exact hδLe j) hG₀ hG₀0
    have hHProf := strictSlopeProfile_tallRectangleEndpointProfile hL1 (by linarith only [hU] : 0 < U)
      (hδPos j) (by rw [show U = B / 2 by dsimp only [B]; ring]; exact hδLe j) hH₀ hH₀0
    rw [show 2 * U = B from rfl] at hGProf hHProf
    obtain ⟨ν_j, hLim_j⟩ := hasTallFixedBridgeLimits L hL1 B hB0.le
      (strictSlopeProfile δ G₀) (strictSlopeProfile δ H₀) hGProf.1 hHProf.1
    have hG₀' : TallRectangleEndpointProfile L (B / 2) G₀ := by rwa [show B / 2 = U by dsimp only [B]; ring]
    have hH₀' : TallRectangleEndpointProfile L (B / 2) H₀ := by rwa [show B / 2 = U by dsimp only [B]; ring]
    have hP1 := hProp1 hL2B hm hLm (hδPos j) (hδLe j) hG₀' hH₀' hG₀0 hH₀0 hLim_j
    have hP2 := hProp2 hL2B hm hLm (hδPos j) (hδLe j) hG₀' hH₀' hG₀0 hH₀0 hLim_j
    have hUp_j := tallLimit_coarse_upper_bound hL1 hB hm hLm hGProf.1 hHProf.1 hGProf.2 hHProf.2 hLim_j
    have hLow_j := tallLimit_coarse_lower_bound hL1 hB hm hLm hGProf.1 hHProf.1 hGProf.2 hHProf.2 hLim_j
    let G_inv : ℝ × ℝ → ℝ := fun p => invertedHeight (ν_j (clampUnitTime p.1)) p.2
    let Ω_edge : Set (ℝ × ℝ) := Ioo (3 * B⁻¹) (1 - 3 * B⁻¹) ×ˢ Ioo 0 (B ^ 5)
    -- Verify `ContinuousOn G_inv (Ioo (t₁ - Δ) (t₂ + Δ) ×ˢ Icc 0 Y₀)`!
    have hSubEdge : Ioo (t₁ - Δ) (t₂ + Δ) ×ˢ Ioo 0 (2 * Y₀) ⊆ Ω_edge := fun p hp =>
      ⟨⟨by dsimp only [t₁, Δ] at hp; linarith only [hp.1.1, hBinv],
        by dsimp only [t₂, Δ] at hp; linarith only [hp.1.2, hBinv]⟩,
       ⟨hp.2.1, by dsimp only [Y₀] at hp; linarith only [hp.2.2, hB5Ge2]⟩⟩
    have hGCont : ContinuousOn G_inv (Ioo (t₁ - Δ) (t₂ + Δ) ×ˢ Icc 0 Y₀) := by
      intro ⟨s₀, y₀⟩ hp₀
      rcases eq_or_lt_of_le hp₀.2.1 with hy0Eq | hy0Pos
      · -- At `(s₀, 0)`, use `|G_inv(s, y) - G_inv(s, 0)| ≤ 10 B y^(2/3)` + Lipschitz of `γ`!
        subst hy0Eq
        rw [Metric.continuousWithinAt_iff]
        intro η hη
        let L_γ : ℝ := 40 * B ^ 2 + C₁
        have hLγPos : 0 < L_γ := by dsimp only [L_γ]; positivity
        let r_s : ℝ := min (min (s₀ - (3 * B⁻¹)) ((1 - 3 * B⁻¹) - s₀)) (η / (2 * L_γ))
        have hs0In : s₀ ∈ Ioo (3 * B⁻¹) (1 - 3 * B⁻¹) :=
          ⟨by dsimp only [t₁, Δ] at hp₀; linarith only [hp₀.1.1, hBinv],
           by dsimp only [t₂, Δ] at hp₀; linarith only [hp₀.1.2, hBinv]⟩
        have hrsPos : 0 < r_s := lt_min (lt_min (sub_pos.mpr hs0In.1) (sub_pos.mpr hs0In.2)) (by positivity)
        let r_y : ℝ := (η / (20 * B)) ^ (3 / 2 : ℝ)
        have hryPos : 0 < r_y := Real.rpow_pos_of_pos (by positivity) _
        refine ⟨min r_s r_y, lt_min hrsPos hryPos, fun ⟨s, y⟩ hp hDist => ?_⟩
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero] at hDist
        have hsDist : |s - s₀| < r_s := (le_max_left _ _).trans_lt (hDist.trans_le (min_le_left _ _))
        have hyDist : |y| < r_y := (le_max_right _ _).trans_lt (hDist.trans_le (min_le_right _ _))
        have hsIn : s ∈ Icc (3 * B⁻¹) (1 - 3 * B⁻¹) :=
          ⟨by dsimp only [t₁, Δ] at hp; linarith only [hp.1.1, hBinv],
           by dsimp only [t₂, Δ] at hp; linarith only [hp.1.2, hBinv]⟩
        have hLip := hP2.2 s hsIn s₀ (Ioo_subset_Icc_self hs0In)
        have hVert := hP1.1 s hsIn 0 y le_rfl hp.2.1 (hp.2.2.trans (by dsimp only [Y₀]; linarith only [hB5Ge2]))
        rw [Real.zero_rpow (by norm_num), sub_zero] at hVert
        have hVertAbs : |G_inv (s, y) - G_inv (s, 0)| ≤ 10 * B * y ^ (2 / 3 : ℝ) :=
          abs_le.mpr ⟨by dsimp only [G_inv]; linarith only [hVert.2], by
            have hNN : 0 ≤ (3 / 2 : ℝ) * c_lo * y ^ (2 / 3 : ℝ) := mul_nonneg (by positivity) (Real.rpow_nonneg hp.2.1 _)
            have hNN2 : 0 ≤ 10 * B * y ^ (2 / 3 : ℝ) := mul_nonneg (by positivity) (Real.rpow_nonneg hp.2.1 _)
            dsimp only [G_inv]; linarith only [hVert.1, hNN, hNN2]⟩
        have hYpow : 10 * B * y ^ (2 / 3 : ℝ) < η / 2 := by
          have hyLt : y < r_y := by rwa [abs_of_nonneg hp.2.1] at hyDist
          have hP := Real.rpow_lt_rpow hp.2.1 hyLt (by norm_num : (0 : ℝ) < 2 / 3)
          dsimp only [r_y] at hP
          rw [← Real.rpow_mul (by positivity), show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one] at hP
          have h1 := mul_lt_mul_of_pos_left hP (by positivity : (0 : ℝ) < 10 * B)
          have hEq : 10 * B * (η / (20 * B)) = η / 2 := by field_simp [hB0.ne']; ring
          linarith only [h1, hEq]
        have hSlt : L_γ * |s - s₀| < η / 2 := by
          have h1 : |s - s₀| < η / (2 * L_γ) := hsDist.trans_le (min_le_right _ _)
          have h2 := mul_lt_mul_of_pos_left h1 hLγPos
          have hEq : L_γ * (η / (2 * L_γ)) = η / 2 := by field_simp [hLγPos.ne']
          linarith only [h2, hEq]
        rw [Real.dist_eq]
        have hTri : |G_inv (s, y) - G_inv (s₀, 0)| ≤ |G_inv (s, y) - G_inv (s, 0)| + |G_inv (s, 0) - G_inv (s₀, 0)| := by
          simpa only [sub_add_sub_cancel] using abs_add_le (G_inv (s, y) - G_inv (s, 0)) (G_inv (s, 0) - G_inv (s₀, 0))
        linarith only [hTri, hVertAbs, hYpow, hLip, hSlt]
      · -- At `y₀ > 0`, `(s₀, y₀) ∈ Ω_edge` where `G_inv` is `C²`!
        have hInΩ : (s₀, y₀) ∈ Ω_edge := hSubEdge ⟨hp₀.1, ⟨hy0Pos, by dsimp only [Y₀] at hp₀ ⊢; linarith only [hp₀.2.2]⟩⟩
        exact (hP1.2.1.continuousOn.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hInΩ)).continuousWithinAt
    -- Apply `section9_parabolic_scaling_bounds`!
    obtain ⟨u, ρ, hUopen, hBoxIn, hCD3, hGyNeg, hPDE3, huCont, hρCont, huEq, hρEq, hρZero,
      hComplexBnd, hγDeriv, hγuBnd, hScaling, _⟩ :=
      hSec9 (isOpen_Ioo.prod isOpen_Ioo) hSubEdge hP1.2.1 hP1.2.2.1 hGCont
        (fun s hs y hy => by
          have hIn : (s, y) ∈ Ω_edge := hSubEdge ⟨hs, hy⟩
          exact hP1.2.2.2 s hIn.1 y hIn.2)
        (fun s _ => by
          have h0 := hLow_j.1 (clampUnitTime s)
          have h4 := hUp_j.1 (clampUnitTime s) 0 ⟨le_rfl, hM0.le⟩
          rw [zero_div, Real.zero_rpow (by norm_num), sub_zero] at h4
          exact abs_le.mpr ⟨by linarith only [h0, pow_pos hB0 2], h4⟩)
    -- Verify two-sided derivative concavity on `[t₁, t₂]` using `deriv_diff_bounds_of_twoSided_concavity`!
    have ht12Sub : Icc t₁ t₂ ⊆ Icc (3 * B⁻¹) (1 - 3 * B⁻¹) := fun s hs =>
      ⟨by dsimp only [t₁, Δ] at hs; linarith only [hs.1, hBinv],
       by dsimp only [t₂, Δ] at hs; linarith only [hs.2, hBinv]⟩
    have huConc := deriv_diff_bounds_of_twoSided_concavity (t₁ := t₁) (t₂ := t₂)
      (c_min := C₁⁻¹) (c_max := C₁) (γ := fun s => G_inv (s, 0)) (u0 := fun s => u (s, 0))
      hγDeriv (fun a b ha hb hab s hs => hP2.1 a b (ht12Sub ha) (ht12Sub hb) hab s hs)
    -- Verify the 4-clause measure link for `ν_j` on `t ∈ Icc t₁ t₂`!
    have hSuppJ : ∀ s : UnitTime, (ν_j s) (Icc (-(max (2 * B * L) (4 * B ^ 2))) (max (2 * B * L) (4 * B ^ 2)))ᶜ = 0 := by
      intro s
      refine measure_mono_null (t := (Icc (-(2 * B * L)) (4 * B ^ 2))ᶜ) ?_ (hUp_j.2 s)
      intro x hx hIn
      exact hx ⟨by linarith only [le_max_left (2 * B * L) (4 * B ^ 2), hIn.1],
        by linarith only [le_max_right (2 * B * L) (4 * B ^ 2), hIn.2]⟩
    have hTailContAll (s : ℝ) (hs : s ∈ Icc (3 * B⁻¹) (1 - 3 * B⁻¹)) :
        Continuous (fun z => (ν_j (clampUnitTime s)).real (Ici z)) := by
      let tU := clampUnitTime s
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [hs.1, inv_pos.mpr hB0], by linarith only [hs.2, inv_pos.mpr hB0]⟩
      have htUVal : (tU : ℝ) = s := clampUnitTime_eq hs01
      have hLip := (hDensUp hL1 hm hLm hGProf.1 hHProf.1 hGProf.2 hHProf.2 hLim_j tU
        (by rw [htUVal]; linarith only [hs.1, inv_pos.mpr hB0])
        (by rw [htUVal]; linarith only [hs.2, inv_pos.mpr hB0])).1
      haveI : IsFiniteMeasure (ν_j tU) := ⟨by rw [hLim_j.total]; exact ENNReal.ofReal_lt_top⟩
      rw [Metric.continuous_iff]; intro z₀ ε₀ hε₀
      let L_loc := R_B * (max 1 (-(z₀ - 1))) ^ (3 / 4 : ℝ) + 1
      have hLlocPos : 0 < L_loc := by dsimp only [L_loc]; positivity
      refine ⟨min 1 (ε₀ / L_loc), lt_min zero_lt_one (div_pos hε₀ hLlocPos), fun z hz => ?_⟩
      rw [Real.dist_eq] at hz ⊢
      have hz1 : |z - z₀| < 1 := hz.trans_le (min_le_left _ _)
      have hz2 : |z - z₀| < ε₀ / L_loc := hz.trans_le (min_le_right _ _)
      rcases le_total z z₀ with hle | hle
      · have hNN : 0 ≤ (ν_j tU).real (Ici z) - (ν_j tU).real (Ici z₀) :=
          sub_nonneg.mpr (measureReal_mono (Ici_subset_Ici.mpr hle) (measure_ne_top _ _))
        rw [abs_of_nonneg hNN]
        have hB1 := hLip z z₀ hle
        have hPowLe := Real.rpow_le_rpow (by positivity)
          (max_le_max_left (1 : ℝ) (by linarith only [(abs_lt.mp hz1).1] : -z ≤ -(z₀ - 1))) (by norm_num : (0 : ℝ) ≤ 3 / 4)
        have h1' : R_B * (max 1 (-z)) ^ (3 / 4 : ℝ) * (z₀ - z) ≤ L_loc * |z - z₀| := by
          rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
          have hRM := mul_le_mul_of_nonneg_left hPowLe (by linarith only [hRB2] : (0 : ℝ) ≤ R_B)
          exact mul_le_mul_of_nonneg_right (by dsimp only [L_loc]; linarith only [hRM]) (sub_nonneg.mpr hle)
        have h2' : L_loc * |z - z₀| < ε₀ := (lt_div_iff₀' hLlocPos).mp hz2
        linarith only [hB1, h1', h2']
      · have hNP : (ν_j tU).real (Ici z) - (ν_j tU).real (Ici z₀) ≤ 0 :=
          sub_nonpos.mpr (measureReal_mono (Ici_subset_Ici.mpr hle) (measure_ne_top _ _))
        rw [abs_of_nonpos hNP, neg_sub]
        have hB1 := hLip z₀ z hle
        have hPowLe := Real.rpow_le_rpow (by positivity)
          (max_le_max_left (1 : ℝ) (by linarith : -z₀ ≤ -(z₀ - 1))) (by norm_num : (0 : ℝ) ≤ 3 / 4)
        have h1' : R_B * (max 1 (-z₀)) ^ (3 / 4 : ℝ) * (z - z₀) ≤ L_loc * |z - z₀| := by
          rw [abs_of_nonneg (sub_nonneg.mpr hle)]
          have hRM := mul_le_mul_of_nonneg_left hPowLe (by linarith only [hRB2] : (0 : ℝ) ≤ R_B)
          exact mul_le_mul_of_nonneg_right (by dsimp only [L_loc]; linarith only [hRM]) (sub_nonneg.mpr hle)
        have h2' : L_loc * |z - z₀| < ε₀ := (lt_div_iff₀' hLlocPos).mp hz2
        linarith only [hB1, h1', h2']
    have hNuLink : ∀ s ∈ Icc t₁ t₂,
        let tU := projIcc 0 1 zero_le_one s
        Continuous (fun z => (ν_j tU).real (Ici z)) ∧
        (∀ z > G_inv (s, 0), (ν_j tU).real (Ici z) = 0) ∧
        (∀ y ∈ Icc 0 Y₀, G_inv (s, y) = invertedHeight (ν_j tU) y) ∧
        (∀ y ∈ Icc 0 Y₀, (ν_j tU).real (Ici (G_inv (s, y))) = y) := by
      intro s hs tU
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨by dsimp only [t₁, Δ] at hs; linarith only [hs.1], by dsimp only [t₂, Δ] at hs; linarith only [hs.2]⟩
      have htEq : tU = clampUnitTime s := Subtype.ext (by
        dsimp only [tU]; rw [clampUnitTime_eq hs01, Set.projIcc_of_mem zero_le_one hs01])
      rw [htEq]
      have hCont := hTailContAll s (ht12Sub hs)
      haveI : IsFiniteMeasure (ν_j (clampUnitTime s)) := ⟨by rw [hLim_j.total]; exact ENNReal.ofReal_lt_top⟩
      have hRealUniv : (ν_j (clampUnitTime s)).real univ = M := by
        rw [measureReal_def, hLim_j.total, ENNReal.toReal_ofReal hM0.le]
      have hZeroAbove : ∀ z > G_inv (s, 0), (ν_j (clampUnitTime s)).real (Ici z) = 0 := by
        intro z hz
        have hNE0 : {x : ℝ | (ν_j (clampUnitTime s)).real (Ici x) = 0}.Nonempty := by
          refine ⟨max (2 * B * L) (4 * B ^ 2) + 1, ?_⟩
          have hZ : (ν_j (clampUnitTime s)) (Ici (max (2 * B * L) (4 * B ^ 2) + 1)) = 0 :=
            measure_mono_null (t := (Icc (-(max (2 * B * L) (4 * B ^ 2))) (max (2 * B * L) (4 * B ^ 2)))ᶜ)
              (fun w (hw : _ ≤ w) (hIn : w ∈ Icc _ _) => by linarith only [hw, hIn.2]) (hSuppJ (clampUnitTime s))
          show (ν_j (clampUnitTime s)).real (Ici _) = 0; rw [measureReal_def, hZ, ENNReal.toReal_zero]
        have hInfEq : G_inv (s, 0) = sInf {x : ℝ | (ν_j (clampUnitTime s)).real (Ici x) = 0} := by
          dsimp only [G_inv]; unfold invertedHeight; exact if_pos rfl
        rw [hInfEq] at hz
        obtain ⟨w, hw, hwz⟩ := exists_lt_of_csInf_lt hNE0 hz
        change (ν_j (clampUnitTime s)).real (Ici w) = 0 at hw
        exact le_antisymm ((measureReal_mono (Ici_subset_Ici.mpr hwz.le) (measure_ne_top _ _)).trans_eq hw) measureReal_nonneg
      refine ⟨hCont, hZeroAbove, fun _ _ => rfl, fun y hy => ?_⟩
      rcases eq_or_lt_of_le hy.1 with rfl | hyPos
      · have hLimZ : Tendsto (fun k : ℕ => (ν_j (clampUnitTime s)).real (Ici (G_inv (s, 0) + 1 / ((k : ℝ) + 1))))
            atTop (𝓝 ((ν_j (clampUnitTime s)).real (Ici (G_inv (s, 0))))) :=
          hCont.continuousAt.tendsto.comp (by
            have hDiv0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
              ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun j => by simp
            simpa only [add_zero] using tendsto_const_nhds.add hDiv0)
        exact tendsto_nhds_unique hLimZ (tendsto_const_nhds.congr fun k =>
          (hZeroAbove _ (by linarith only [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])).symm)
      · have hyM : y ≤ M := hy.2.trans (by dsimp only [Y₀]; linarith only [Real.one_le_rpow hL1 (by norm_num : (0 : ℝ) ≤ 3 / 2)])
        have hNE := (upperTailQuantile_levels_of_compact_support (hSuppJ (clampUnitTime s)) hyPos (hRealUniv ▸ hyM)).1
        have hBdd := (upperTailQuantile_levels_of_compact_support (hSuppJ (clampUnitTime s)) hyPos (hRealUniv ▸ hyM)).2
        dsimp only [G_inv]; rw [invertedHeight_of_pos _ hyPos]
        have hGe : y ≤ (ν_j (clampUnitTime s)).real (Ici (sSup {x : ℝ | y ≤ (ν_j (clampUnitTime s)).real (Ici x)})) :=
          (isClosed_le continuous_const hCont).csSup_mem hNE hBdd
        have hLe : (ν_j (clampUnitTime s)).real (Ici (sSup {x : ℝ | y ≤ (ν_j (clampUnitTime s)).real (Ici x)})) ≤ y := by
          have hLimT : Tendsto (fun k : ℕ => (ν_j (clampUnitTime s)).real
              (Ici (sSup {x : ℝ | y ≤ (ν_j (clampUnitTime s)).real (Ici x)} + 1 / ((k : ℝ) + 1))))
              atTop (𝓝 ((ν_j (clampUnitTime s)).real (Ici (sSup {x : ℝ | y ≤ (ν_j (clampUnitTime s)).real (Ici x)})))) :=
            hCont.continuousAt.tendsto.comp (by
              have hDiv0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
                ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun j => by simp
              simpa only [add_zero] using tendsto_const_nhds.add hDiv0)
          refine le_of_tendsto hLimT (Eventually.of_forall fun k => ?_)
          by_contra! hGt
          have hMem := le_csSup hBdd hGt.le
          linarith only [hMem, show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
        exact le_antisymm hLe hGe
    -- Apply `centeredEdgeExpansion_of_section9_bounds` to `ν_j`!
    have hHalfIn : (1 / 2 : ℝ) ∈ Icc t₁ t₂ := ⟨by dsimp only [t₁, Δ]; norm_num, by dsimp only [t₂, Δ]; norm_num⟩
    have hGContBox : ContinuousOn G_inv (Icc t₁ t₂ ×ˢ Icc 0 Y₀) :=
      hGCont.mono (prod_mono (fun s hs => ⟨by dsimp only [t₁, Δ] at hs ⊢; linarith only [hs.1],
        by dsimp only [t₂, Δ] at hs ⊢; linarith only [hs.2]⟩) Subset.rfl)
    obtain ⟨a_j, ha_j, b_j, hb_j, c_j, hc_j, hExp_j⟩ :=
      hSec10 ν_j _ G_inv u ρ hUopen hBoxIn hCD3 hGyNeg hPDE3 hGContBox huCont hρCont huEq hρEq hρZero
        (fun p hp => by simpa only [Complex.ofReal_mul] using hComplexBnd p hp)
        hγDeriv huConc (hγuBnd (1 / 2) hHalfIn).1 (hγuBnd (1 / 2) hHalfIn).2 hScaling hNuLink
    -- Transfer from `ν_j` to `ν` via `strictSlope_limit_spatial_sandwich`!
    refine ⟨ν_j, a_j, b_j, c_j, ha_j, hb_j, hc_j, fun τ hτ => ?_⟩
    let tU := projIcc 0 1 zero_le_one (1 / 2 + τ)
    have hτIn : 1 / 2 + τ ∈ Icc (3 * B⁻¹) (1 - 3 * B⁻¹) :=
      ⟨by linarith only [hτ.1, hεIoo.2, hBinv], by linarith only [hτ.2, hεIoo.2, hBinv]⟩
    have hτ01 : 1 / 2 + τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [hτ.1, hεIoo.2], by linarith only [hτ.2, hεIoo.2]⟩
    have htEq : tU = clampUnitTime (1 / 2 + τ) := Subtype.ext (by
      dsimp only [tU]; rw [clampUnitTime_eq hτ01, Set.projIcc_of_mem zero_le_one hτ01])
    have hSand := strictSlope_limit_spatial_sandwich hL1 hm hLm (hδPos j) hG₀.2.1 hH₀.2.1 hLim hLim_j tU
      (htEq ▸ hTailContAll (1 / 2 + τ) hτIn) ⟨max (2 * B * L) (4 * B ^ 2), by positivity, hSuppJ tU⟩
    obtain ⟨⟨z_j, hz_j⟩, hTay_j⟩ := hExp_j τ hτ
    refine ⟨⟨z_j + δ * M, ?_⟩, fun y hy => ?_⟩
    · have h1 := (hSand.1 (z_j + δ * M)).2
      rw [add_sub_cancel_right, hz_j] at h1
      exact le_antisymm h1 measureReal_nonneg
    · have hyM : y < M := hy.2.trans_lt (hεIoo.2.trans_le
        (by linarith only [Real.one_le_rpow hL1 (by norm_num : (0 : ℝ) ≤ 3 / 2)]))
      have hInv := hSand.2 y ⟨hy.1, hyM⟩
      have hT := hTay_j y hy
      have hδM : 0 < δ * M := mul_pos (hδPos j) hM0
      have hDiff : |invertedHeight (ν tU) y - invertedHeight (ν_j tU) y| ≤ δ * M :=
        abs_le.mpr ⟨by linarith only [hInv.1, hδM], by linarith only [hInv.2]⟩
      have hTri : |invertedHeight (ν tU) y - normalizedAiryProfile a_j b_j c_j τ y| ≤
          |invertedHeight (ν tU) y - invertedHeight (ν_j tU) y| +
            |invertedHeight (ν_j tU) y - normalizedAiryProfile a_j b_j c_j τ y| := by
        simpa only [sub_add_sub_cancel] using abs_add_le
          (invertedHeight (ν tU) y - invertedHeight (ν_j tU) y)
          (invertedHeight (ν_j tU) y - normalizedAiryProfile a_j b_j c_j τ y)
      linarith only [hTri, hDiff, hT]
  -- Step 2: Choose sequences `(a_j, b_j, c_j)` and extract a convergent subsequence by compactness!
  choose ν_seq a_seq b_seq c_seq ha_seq hb_seq hc_seq hExp_seq using hStepJ
  let K_box : Set (ℝ × ℝ × ℝ) := Icc (-C_exp) C_exp ×ˢ (Icc (-C_exp) C_exp ×ˢ Icc C_exp⁻¹ C_exp)
  have hKcomp : IsCompact K_box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨⟨a, b, c⟩, hMemK, φ, hφMono, hφLim⟩ :=
    hKcomp.tendsto_subseq (x := fun j => (a_seq j, b_seq j, c_seq j))
      fun j => ⟨ha_seq j, hb_seq j, hc_seq j⟩
  have haLim : Tendsto (a_seq ∘ φ) atTop (𝓝 a) := continuous_fst.continuousAt.tendsto.comp hφLim
  have hbLim : Tendsto (b_seq ∘ φ) atTop (𝓝 b) := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hφLim
  have hcLim : Tendsto (c_seq ∘ φ) atTop (𝓝 c) := (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hφLim
  have hCexpLe : C_exp ≤ C_final := le_max_left _ _
  have haMem : a ∈ Icc (-C_final) C_final := ⟨by linarith only [hMemK.1.1, hCexpLe], hMemK.1.2.trans hCexpLe⟩
  have hbMem : b ∈ Icc (-C_final) C_final := ⟨by linarith only [hMemK.2.1.1, hCexpLe], hMemK.2.1.2.trans hCexpLe⟩
  have hcMem : c ∈ Icc C_final⁻¹ C_final :=
    ⟨((inv_le_inv₀ (by linarith only [hCfinalGt]) (by linarith only [hCexpGt])).mpr hCexpLe).trans hMemK.2.2.1,
     hMemK.2.2.2.trans hCexpLe⟩
  have hcPos : 0 < c := (inv_pos.mpr (by linarith only [hCexpGt])).trans_le hMemK.2.2.1
  refine ⟨a, haMem, b, hbMem, c, hcMem, fun τ hτ => ?_⟩
  refine ⟨(hExp_seq 0 τ hτ).1, fun y hy => ?_⟩
  -- Pass `j → ∞` along `φ j` using continuity of `normalizedAiryProfile` in `(a, b, c)` and `δ_seq (φ j) → 0`!
  have hδLim0 : Tendsto (fun j => δ_seq (φ j) * M) atTop (𝓝 0) := by
    have h1 : Tendsto δ_seq atTop (𝓝 0) :=
      ((tendsto_const_div_atTop_nhds_zero_nat ((2 / 3 : ℝ) * U / L ^ (1 / 2 : ℝ))).comp
        (tendsto_add_atTop_nat 1)).congr fun j => by simp [δ_seq]
    simpa only [zero_mul, Function.comp_def] using! (h1.comp hφMono.tendsto_atTop).mul_const M
  have hProfLim : Tendsto (fun j => normalizedAiryProfile (a_seq (φ j)) (b_seq (φ j)) (c_seq (φ j)) τ y)
      atTop (𝓝 (normalizedAiryProfile a b c τ y)) := by
    unfold normalizedAiryProfile
    have h1 : Tendsto (fun j => a_seq (φ j) + b_seq (φ j) * τ - c_seq (φ j) * τ ^ 2) atTop
        (𝓝 (a + b * τ - c * τ ^ 2)) :=
      (haLim.add (hbLim.mul_const τ)).sub (hcLim.mul_const (τ ^ 2))
    have h2 : Tendsto (fun j => (3 * Real.pi / (4 * Real.sqrt (c_seq (φ j)))) ^ (2 / 3 : ℝ) * y ^ (2 / 3 : ℝ))
        atTop (𝓝 ((3 * Real.pi / (4 * Real.sqrt c)) ^ (2 / 3 : ℝ) * y ^ (2 / 3 : ℝ))) := by
      have hSq : Tendsto (fun j => Real.sqrt (c_seq (φ j))) atTop (𝓝 (Real.sqrt c)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hcLim
      have hDiv : Tendsto (fun j => 3 * Real.pi / (4 * Real.sqrt (c_seq (φ j)))) atTop
          (𝓝 (3 * Real.pi / (4 * Real.sqrt c))) :=
        tendsto_const_nhds.div (hSq.const_mul 4) (by positivity)
      exact ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).continuousAt.tendsto.comp hDiv).mul_const _
    exact h1.sub h2
  have hLhsLim : Tendsto (fun j => |invertedHeight (ν (projIcc 0 1 zero_le_one (1 / 2 + τ))) y -
      normalizedAiryProfile (a_seq (φ j)) (b_seq (φ j)) (c_seq (φ j)) τ y|) atTop
      (𝓝 |invertedHeight (ν (projIcc 0 1 zero_le_one (1 / 2 + τ))) y - normalizedAiryProfile a b c τ y|) :=
    (tendsto_const_nhds.sub hProfLim).abs
  have hRhsLim : Tendsto (fun j => C_exp * (|τ| ^ 3 + |τ| * y ^ (2 / 3 : ℝ) + y) + δ_seq (φ j) * M) atTop
      (𝓝 (C_exp * (|τ| ^ 3 + |τ| * y ^ (2 / 3 : ℝ) + y))) := by
    simpa only [add_zero] using tendsto_const_nhds.add hδLim0
  have hLimLe := le_of_tendsto_of_tendsto hLhsLim hRhsLim
    (Eventually.of_forall fun j => (hExp_seq (φ j) τ hτ).2 y hy)
  exact hLimLe.trans (mul_le_mul_of_nonneg_right hCexpLe
    (add_nonneg (add_nonneg (pow_nonneg (abs_nonneg τ) 3)
      (mul_nonneg (abs_nonneg τ) (Real.rpow_nonneg hy.1 _))) hy.1))

end

end AggarwalHuang

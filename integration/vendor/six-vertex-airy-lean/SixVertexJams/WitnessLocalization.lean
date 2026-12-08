import SixVertexJams.WitnessWindowConsequence
import SixVertexJams.TangentRateEndpoints
import SixVertexJams.ParabolicEnvelope

namespace SixVertexJams.WindowLowerTail

open Set Spectral

noncomputable section

/-- The rescaled vertical distance from the point of tangency. -/
def witnessScaledTime (N : ℕ) (y Q r : ℝ) : ℝ :=
  (r - (N : ℝ) * y) / Q ^ 2

/-- The configuration height above the tangent in cube-root units. The
probe index `j` labels the edge at completed row `j.val + 1`. -/
def witnessScaledHeight (P : Parameters) {n : ℕ} (σ : Configuration (n + 1))
    (y Q : ℝ) (j : Fin (n + 1)) : ℝ :=
  ((Probe.exitPosition σ j : ℝ) - graphTangentOnLattice P (n + 1) y j.val) / Q

theorem witnessScaledHeight_le_of_arcticEnvelope (P : Parameters) {n : ℕ} {u : ℝ}
    (hu : 0 < u) (σ : Configuration (n + 1)) (κ : ℝ) (j : Fin (n + 1)) :
    let Q := (n + 1 : ℝ) ^ (1 / 3 : ℝ)
    witnessScaledHeight P σ (curveHeightAtTilt P u) Q j ≤ Probe.arcticEnvelopeHeight P u κ σ -
      κ * witnessScaledTime (n + 1) (curveHeightAtTilt P u) Q j.val ^ 2 := by
  intro Q
  have hN : 0 < (n + 1 : ℝ) := by positivity
  have hQ : 0 < Q := Real.rpow_pos_of_pos hN _
  have hQ3 : Q ^ 3 = (n + 1 : ℝ) := by
    dsimp only [Q]
    rw [← Real.rpow_mul_natCast hN.le]
    norm_num
  let z := (j.val : ℝ) - (n + 1 : ℝ) * curveHeightAtTilt P u
  have hScale : (z / Q ^ 2) ^ 2 * Q = z ^ 2 / (n + 1 : ℝ) := by
    rw [← hQ3]
    field_simp [hQ.ne']
  have hT : Probe.discreteArcticTangent P n u j.val =
      graphTangentOnLattice P (n + 1) (curveHeightAtTilt P u) j.val := by
    rw [Probe.discreteArcticTangent_eq_graph P n hu, graphTangentOnLattice]
    push_cast
    rfl
  have h := Probe.arcticEnvelopeHeight_bounds P u κ σ j
  rw [hT] at h
  unfold witnessScaledHeight witnessScaledTime
  push_cast
  apply (div_le_iff₀ hQ).mpr
  change (Probe.exitPosition σ j : ℝ) -
      graphTangentOnLattice P (n + 1) (curveHeightAtTilt P u) j.val ≤
    (Probe.arcticEnvelopeHeight P u κ σ - κ * (z / Q ^ 2) ^ 2) * Q
  rw [sub_mul, mul_assoc κ, hScale]
  change (Probe.exitPosition σ j : ℝ) ≤
    graphTangentOnLattice P (n + 1) (curveHeightAtTilt P u) j.val +
      Q * Probe.arcticEnvelopeHeight P u κ σ - κ * z ^ 2 / (n + 1 : ℝ) at h
  rw [mul_div_assoc] at h
  nlinarith only [h]

/-- The deterministic parabolic localization in Proposition 5.4. -/
theorem localized_candidate_bounds {b M t X U : ℝ}
    (hb : 0 < b) (hM : 0 ≤ M) (hX : X ≤ M / 64 - b * t ^ 2)
    (hU : -U ≤ 3 * M / 32 + b * t ^ 2 / 2) (hAnchor : -M / 8 ≤ X - U) :
    |t| ≤ Real.sqrt M / Real.sqrt b ∧ -(3 * M / 4) ≤ X := by
  have hbt : b * t ^ 2 ≤ M := by linarith only [hM, hX, hU, hAnchor]
  refine ⟨?_, by linarith only [hbt, hU, hAnchor, hM]⟩
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hb)).mpr
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [mul_pow, sq_abs, Real.sq_sqrt hb.le, Real.sq_sqrt hM]
  rwa [mul_comm]

/-- Rescaled parabolic bounds and a non-negligible anchored maximum yield an
actual witness row of the domain-wall configuration. -/
theorem not_arcticWitnessFailure_of_bounds (P : Parameters)
    {n : ℕ} (σ : Configuration (n + 1)) {y M Q b : ℝ}
    (hM : 1 ≤ M) (hQ : 1 ≤ Q) (hb : 0 < b)
    (hSlope : deriv (arcticGraph P) y ≤ M * Q / 4)
    (U : Fin (n + 1) → ℝ)
    (hX : ∀ j : Fin (n + 1), witnessScaledHeight P σ y Q j ≤
      M / 64 - b * witnessScaledTime (n + 1) y Q j.val ^ 2)
    (hU : ∀ j : Fin (n + 1), -U j ≤
      3 * M / 32 + b * witnessScaledTime (n + 1) y Q j.val ^ 2 / 2)
    (hAnchor : ∃ j : Fin (n + 1), -M / 8 ≤ witnessScaledHeight P σ y Q j - U j) :
    ¬arcticWitnessFailure P y (1 + 1 / Real.sqrt b) M Q σ := by
  intro hFail
  obtain ⟨j, hj⟩ := hAnchor
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hQ2 : 0 < Q ^ 2 := by positivity
  have hN : 0 < n + 1 := Nat.succ_pos n
  obtain ⟨hTime, hHeight⟩ := localized_candidate_bounds hb hM0 (hX j) (hU j) hj
  unfold witnessScaledTime at hTime
  rw [abs_div, abs_of_pos hQ2] at hTime
  have hTime' := (div_le_iff₀ hQ2).mp hTime
  let r := j.val + 1
  have hDist : |(r : ℝ) - ((n + 1 : ℕ) : ℝ) * y| ≤
      (1 + 1 / Real.sqrt b) * Real.sqrt M * Q ^ 2 := by
    have hOne : 1 ≤ Real.sqrt M * Q ^ 2 := by
      exact one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hM) (one_le_pow₀ hQ)
    change |((j.val + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * y| ≤ _
    push_cast
    calc
      _ = |((j.val : ℝ) - (n + 1 : ℝ) * y) + 1| := by congr 1; ring
      _ ≤ |(j.val : ℝ) - (n + 1 : ℝ) * y| + 1 :=
        by simpa only [abs_one] using abs_add_le ((j.val : ℝ) - (n + 1 : ℝ) * y) (1 : ℝ)
      _ ≤ (Real.sqrt M / Real.sqrt b) * Q ^ 2 + Real.sqrt M * Q ^ 2 := by
        exact add_le_add (by exact_mod_cast hTime') hOne
      _ = _ := by ring
  have hr : r ∈ windowRows (n + 1) (((n + 1 : ℕ) : ℝ) * y)
      ((1 + 1 / Real.sqrt b) * Real.sqrt M * Q ^ 2) :=
    mem_windowRows.mpr ⟨⟨Nat.succ_pos _, j.isLt⟩, hDist⟩
  have hNo := hFail r hr
  rw [show outerPosition σ r = Probe.exitPosition σ j from outerPosition_eq_exitPosition σ j] at hNo
  have hHeight' := (le_div_iff₀ hQ0).mp hHeight
  change -(3 * M / 4) * Q ≤
    (Probe.exitPosition σ j : ℝ) - graphTangentOnLattice P (n + 1) y j.val at hHeight'
  rw [graphTangentOnLattice_affine P hN] at hHeight' hNo
  dsimp only [r] at hNo
  push_cast at hNo hHeight'
  nlinarith only [hNo, hHeight', hSlope]

/-- Failure events decrease when the window widens and its witness threshold
drops. -/
theorem arcticWitnessFailure_antitone {N : ℕ} (P : Parameters) (y A Q : ℝ)
    (hA : 0 ≤ A) (hQ : 0 ≤ Q) {m M : ℝ} (hm : m ≤ M) (σ : Configuration N) :
    arcticWitnessFailure P y A M Q σ → arcticWitnessFailure P y A m Q σ := by
  intro hFail r hr
  obtain ⟨hRow, hRadius⟩ := mem_windowRows.mp hr
  have hr' : r ∈ windowRows N ((N : ℝ) * y) (A * Real.sqrt M * Q ^ 2) := by
    apply mem_windowRows.mpr
    refine ⟨hRow, hRadius.trans ?_⟩
    gcongr
  have h := hFail r hr'
  linarith only [h, mul_le_mul_of_nonneg_right hm hQ]

/-- Once the witness threshold is below the whole physical range, the
ceiling of the center row provides a witness. -/
theorem not_arcticWitnessFailure_of_large (P : Parameters) {N : ℕ} (hN : 0 < N)
    {y A M Q β : ℝ} (hy : y ∈ arcticHeightRange P) (hβ : 0 ≤ β)
    (hSlope : deriv (arcticGraph P) y ≤ β) (hA : 1 ≤ A) (hM : 1 ≤ M) (hQ : 1 ≤ Q)
    (hCube : Q ^ 3 = N) (hLarge : (1 + β) * Q ^ 2 < M)
    (σ : Configuration N) : ¬arcticWitnessFailure P y A M Q σ := by
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hy0 : 0 < y := hy.1
  have hy1 : y < 1 := by
    have hh : y < 1 - lowerEndpointAbscissa P := hy.2
    linarith only [hh, (lowerEndpointAbscissa_pos_lt_one P).1]
  let r := ⌈(N : ℝ) * y⌉₊
  have hRow : 1 ≤ r ∧ r ≤ N := ⟨Nat.one_le_ceil_iff.mpr (mul_pos hNR hy0),
    Nat.ceil_le.mpr (by nlinarith only [mul_lt_mul_of_pos_left hy1 hNR])⟩
  have hCeil₁ : (N : ℝ) * y ≤ r := Nat.le_ceil _
  have hCeil₂ : (r : ℝ) < (N : ℝ) * y + 1 := Nat.ceil_lt_add_one (by positivity)
  have hRadius : 1 ≤ A * Real.sqrt M * Q ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA (Real.one_le_sqrt.mpr hM))
      (one_le_pow₀ hQ)
  have hr : r ∈ windowRows N ((N : ℝ) * y) (A * Real.sqrt M * Q ^ 2) := by
    refine mem_windowRows.mpr ⟨hRow, ?_⟩
    apply le_trans _ hRadius
    rw [abs_of_nonneg (sub_nonneg.mpr hCeil₁)]
    linarith
  have hPos : (1 : ℝ) ≤ (outerPosition σ r : ℝ) := by
    exact_mod_cast one_le_outerPosition σ ⟨hRow.1, hRow.2⟩
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  have hCap : ((1 + β) * (N : ℝ)) < M * Q := by
    have h := mul_lt_mul_of_pos_right hLarge hQpos
    rwa [mul_assoc, ← pow_succ Q 2, hCube] at h
  have hG := mul_lt_mul_of_pos_left (Probe.arcticGraph_lt_one P hy) hNR
  have hSl : deriv (arcticGraph P) y * ((r : ℝ) - (N : ℝ) * y) ≤ β := by
    have h₀ : 0 ≤ (r : ℝ) - (N : ℝ) * y := sub_nonneg.mpr hCeil₁
    have h₁ : (r : ℝ) - (N : ℝ) * y ≤ 1 := by linarith
    calc
      _ ≤ β * ((r : ℝ) - (N : ℝ) * y) := mul_le_mul_of_nonneg_right hSlope h₀
      _ ≤ β * 1 := mul_le_mul_of_nonneg_left h₁ hβ
      _ = _ := mul_one _
  intro hFail
  have h := hFail r hr
  rw [graphTangentOnLattice_affine P hN] at h
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hBeta := mul_le_mul_of_nonneg_left hN₁ hβ
  nlinarith only [h, hCap, hG, hSl, hPos, hBeta]

/-- Extend the witness-window estimate from the mesoscopic range to every
deviation parameter of Proposition 5.4. -/
theorem exists_arcticWitnessFailure_tail_of_middle (P : Parameters) (I : Set ℝ)
    {A β M₀ e C c : ℝ}
    (hI : I ⊆ arcticHeightRange P) (hSlope : ∀ y ∈ I, deriv (arcticGraph P) y ≤ β)
    (hA : 1 ≤ A) (hβ : 0 ≤ β) (hM₀ : 1 ≤ M₀) (he : 0 < e) (hC : 0 < C) (hc : 0 < c)
    (hMiddle : ∀ (N : ℕ) (y M Q : ℝ), 0 < N → y ∈ I → 1 ≤ Q → Q ^ 3 = N →
      M₀ ≤ M → M ≤ e * Q ^ 2 →
      probabilityOnConfigurations P.weights (arcticWitnessFailure P (N := N) y A M Q) ≤
        C * Real.exp (-c * (M * Real.sqrt M))) :
    ∃ C' > 0, ∃ c' > 0, ∀ (N : ℕ) (y M Q : ℝ), 0 < N → y ∈ I → 1 ≤ Q → Q ^ 3 = N →
      1 ≤ M → probabilityOnConfigurations P.weights (arcticWitnessFailure P (N := N) y A M Q) ≤
        C' * Real.exp (-c' * (M * Real.sqrt M)) := by
  let f := min 1 (e / (1 + β))
  have hf : 0 < f := lt_min zero_lt_one (by positivity)
  have hf₁ : f ≤ 1 := min_le_left _ _
  have hf₂ : f * (1 + β) ≤ e := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let L := M₀ / f
  have hL : 0 < L := by positivity
  let c' := c * f * Real.sqrt f
  have hc' : 0 < c' := by positivity
  let C' := max C (Real.exp (c' * (L * Real.sqrt L)))
  have hC' : 0 < C' := hC.trans_le (le_max_left _ _)
  refine ⟨C', hC', c', hc', ?_⟩
  intro N y M Q hN hy hQ hCube hM
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ
  by_cases hSmall : M < L
  · refine (probabilityOnConfigurations_le_one _ _).trans ?_
    have hL' : M * Real.sqrt M ≤ L * Real.sqrt L :=
      mul_le_mul hSmall.le (Real.sqrt_le_sqrt hSmall.le) (Real.sqrt_nonneg _) hL.le
    calc
      1 ≤ Real.exp (c' * (L * Real.sqrt L) + -c' * (M * Real.sqrt M)) :=
        Real.one_le_exp (by linarith only [mul_le_mul_of_nonneg_left hL' hc'.le])
      _ = Real.exp (c' * (L * Real.sqrt L)) * Real.exp (-c' * (M * Real.sqrt M)) :=
        Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
  by_cases hLarge : (1 + β) * Q ^ 2 < M
  · rw [probabilityOnConfigurations_eq_zero _ _
      (not_arcticWitnessFailure_of_large P hN (hI hy) hβ (hSlope y hy) hA hM hQ hCube hLarge)]
    positivity
  let m := f * M
  have hLow : M₀ ≤ m := by
    exact (by simpa [L, m, mul_comm] using (div_le_iff₀ hf).mp (le_of_not_gt hSmall))
  have hHi : m ≤ e * Q ^ 2 := calc
    _ ≤ f * ((1 + β) * Q ^ 2) := mul_le_mul_of_nonneg_left (le_of_not_gt hLarge) hf.le
    _ = (f * (1 + β)) * Q ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hf₂ (sq_nonneg Q)
  have hm : m ≤ M := by
    simpa [m] using mul_le_mul_of_nonneg_right hf₁ hM0
  refine (probabilityOnConfigurations_mono _ (arcticWitnessFailure_antitone P y A Q
    (zero_le_one.trans hA) hQ0 hm)).trans ((hMiddle N y m Q hN hy hQ hCube hLow hHi).trans ?_)
  have hEq : -c * (m * Real.sqrt m) = -c' * (M * Real.sqrt M) := by
    dsimp only [m, c']
    rw [Real.sqrt_mul hf.le]
    ring
  rw [hEq]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)

end

end SixVertexJams.WindowLowerTail

import SixVertexJams.GeometricLPPScale
import SixVertexJams.ProbeEnvelope
import SixVertexJams.GeometricLPPGrid

/-! # Parabolic concentration of geometric boundary sums -/

namespace SixVertexJams.GeometricLPP

open Set MeasureTheory Filter Probe ProbabilityTheory Finset
open scoped ENNReal Topology

noncomputable section

def centeredGeometricBoundary {n : ℕ} (m : ℝ) (x : Fin n → ℕ) (k : ℕ) : ℝ :=
  (gridBoundary x k : ℝ) - (k : ℝ) * m

theorem centeredGeometricBoundary_eq_finiteCenteredSteps (W : Weights) (hW : W.c = W.b)
    {lam : ℝ} (hLam : 0 < lam) {n : ℕ} (x : Fin n → ℕ) {k : ℕ} (hk : k ≤ n) :
    centeredGeometricBoundary (geometricBoundaryMean (Real.exp (-lam))) x k =
      centeredPrefix (finiteCenteredSteps W (fun _ : Fin n => lam)
        (fun (i : Fin n) (y : Fin n → ℕ) => y i)) k x := by
  unfold centeredPrefix centeredGeometricBoundary gridBoundary
  push_cast
  rw [← stepMean_eq_geometricBoundaryMean W hW hLam]
  have hEq (j : ℕ) (hj : j ∈ range k) :
      finiteCenteredSteps W (fun _ : Fin n => lam) (fun i => fun y : Fin n → ℕ => y i) j x =
        (finiteIncrement x j : ℝ) - stepMean W lam := by
    have H : j < n := (mem_range.mp hj).trans_le hk
    simp only [finiteCenteredSteps, zeroPadded, dif_pos H, finiteIncrement]
  rw [sum_congr rfl hEq, sum_sub_distrib]
  simp

def boundaryExteriorEvent {n : ℕ} (m b Q M : ℝ) : Set (Fin n → ℕ) :=
  {x | ∃ k ≤ n, M < |centeredGeometricBoundary m x k|/Q - b * ((k:ℝ)/Q^2)^2}

/-- The centered geometric boundary walk has a compact-uniform exponential
bound on deviations above each positive parabolic barrier. -/
theorem exists_boundaryExterior_upper (W : Weights) (hW : W.c = W.b) {K : Set ℝ}
    (hK : IsCompact K) (hPos : K ⊆ Ioi 0) {b : ℝ} (hb : 0 < b) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (lam : ℝ), lam ∈ K → ∀ (n : ℕ) (Q M : ℝ),
      1 ≤ Q → 1 ≤ M →
      geometricVectorLaw n (ENNReal.ofReal (Real.exp (-lam)))
        (boundaryExteriorEvent (geometricBoundaryMean (Real.exp (-lam))) b Q M) ≤
          ENNReal.ofReal (C * Real.exp (-c*M)) := by
  obtain ⟨A, hA, z₀, hz₀, hBounds⟩ := exists_stepCenteredLogMGF_bound_compact W hK hPos
  let r := min (1 / (4 * A)) (z₀/2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  let c := r * min (1/2) (min (b^2/2) b)
  have hc : 0 < c := mul_pos hr (lt_min (by norm_num) (lt_min (by positivity) hb))
  let C := 2 + 2 * (1 - Real.exp (-c))⁻¹
  have hC : 0 < C := by
    have h1 : 0 < 1 - Real.exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
    dsimp only [C]
    positivity
  refine ⟨C, c, hC, hc, ?_⟩
  intro lam hLam n Q M hQ hM
  let α := Fin n → ℕ
  let p := ENNReal.ofReal (Real.exp (-lam))
  let μ := geometricVectorLaw n p
  let Xi (i : Fin n) (x : α) := x i
  let F := finiteCenteredSteps W (fun _ : Fin n => lam) Xi
  let S := centeredPrefix F
  have hp : p < 1 := ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (hPos hLam)))
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_geometricVectorLaw n hp
  letI : IsProbabilityMeasure (geometricLaw p) := isProbabilityMeasure_geometricLaw hp
  have hInd : iIndepFun Xi μ :=
    iIndepFun_pi (X := fun _ : Fin n => (id : ℕ → ℕ)) (fun _ => aemeasurable_id)
  have hIdent (i : Fin n) : IdentDistrib (Xi i) id μ (stepPMF W (hPos hLam)).toMeasure := by
    refine ⟨(measurable_of_countable _).aemeasurable, aemeasurable_id, ?_⟩
    rw [Measure.map_id, ← geometricLaw_eq_probe W hW (hPos hLam)]
    exact (measurePreserving_eval (fun _ : Fin n => geometricLaw p) i).map_eq
  have hBoth := finiteCenteredSteps_mgf_bound W hPos hA.le hBounds
    (fun _ : Fin n => lam) (fun _ => hLam) Xi (inferInstance : IsProbabilityMeasure μ) hIdent
  have hF := iIndepFun_finiteCenteredSteps W (fun _ : Fin n => lam) Xi hInd
  have hMeas := measurable_finiteCenteredSteps W (fun _ : Fin n => lam) Xi (fun _ => measurable_of_countable _)
  have hMax (d : ℕ) (hd : 0 < d) (u : ℝ) (hu : 0 < u) :
      μ.real {x | ∃ k ≤ d, u ≤ |S k x|} ≤ 2 * Real.exp (-r * min (u^2/(d:ℝ)) u) := by
    have h := measure_max_centeredPrefix_abs_ge_le_bernstein F hF hMeas (d-1) hA hz₀ hu.le
      (fun j z hz => (hBoth j z hz).1) (fun j z hz => (hBoth j z hz).2)
    have he : d - 1 + 1 = d := Nat.sub_add_cancel hd
    have hden : ((d-1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast he
    rw [hden] at h
    refine (measureReal_mono (μ := μ) ?_).trans h
    rintro x ⟨k, hk, hx⟩
    have hk₀ : 0 < k := by
      by_contra! hk₀
      have hzero : k = 0 := Nat.eq_zero_of_le_zero hk₀
      simp [hzero, S, centeredPrefix, hu.not_ge] at hx
    exact ⟨k-1, Nat.sub_le_sub_right hk _, by rw [Nat.sub_add_cancel hk₀]; exact hx⟩
  have h := measure_parabolicDeviation_le_of_bernstein (μ := μ) S n hb hQ hM hr hMax
  dsimp only at h
  have hEvent : boundaryExteriorEvent (geometricBoundaryMean (Real.exp (-lam))) b Q M =
      parabolicDeviationEvent S n b Q M := by
    ext x
    change (∃ k ≤ n, M < |centeredGeometricBoundary _ x k| / Q - b*((k:ℝ)/Q^2)^2) ↔
      (∃ k ≤ n, M < |S k x|/Q - b*(k:ℝ)^2/Q^4)
    have hrw (k : ℕ) (hk : k ≤ n) :
        centeredGeometricBoundary (geometricBoundaryMean (Real.exp (-lam))) x k = S k x :=
      centeredGeometricBoundary_eq_finiteCenteredSteps W hW (hPos hLam) x hk
    have hq (k : ℕ) : b*((k:ℝ)/Q^2)^2 = b*(k:ℝ)^2/Q^4 := by
      field_simp [ne_of_gt (zero_lt_one.trans_le hQ)]
    simp only [hq]
    exact exists_congr fun k => and_congr_right fun hk => by rw [hrw k hk]
  rw [hEvent]
  change μ _ ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  apply ENNReal.ofReal_le_ofReal
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.exp_le_exp.mpr
  have hMin : M ≤ min (M * Real.sqrt M) (M * Q) := by
    have hM₀ : 0 ≤ M := zero_le_one.trans hM
    exact le_min (le_mul_of_one_le_right hM₀ (Real.one_le_sqrt.mpr hM)) (le_mul_of_one_le_right hM₀ hQ)
  exact mul_le_mul_of_nonpos_left hMin (neg_nonpos.mpr hc.le)

/-- At the characteristic scale a drift of size at most D / Q
can be absorbed into any positive parabolic barrier. -/
theorem boundary_drift_absorb {n k : ℕ} (x : Fin n → ℕ) {m m' D b Q : ℝ}
    (hQ : 0 < Q) (hb : 0 < b)
    (hD : |m' - m| * Q ≤ D) :
    centeredGeometricBoundary m x k / Q ≤
      |centeredGeometricBoundary m' x k|/Q + b*((k:ℝ)/Q^2)^2 + D^2/(4*b) := by
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hT : 0 ≤ (k:ℝ)/Q^2 := by positivity
  have hTerm : ((k:ℝ)/Q)*(m'-m) ≤ D*((k:ℝ)/Q^2) := by
    calc
      _ = ((k:ℝ)/Q^2)*(Q*(m'-m)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        rw [mul_comm Q]
        exact (mul_le_mul_of_nonneg_right (le_abs_self _) hQ.le).trans hD) hT
      _ = _ := mul_comm _ _
  have hSquare : D*((k:ℝ)/Q^2) ≤ b*((k:ℝ)/Q^2)^2 + D^2/(4*b) := by
    let u := (k:ℝ)/Q^2
    change D*u ≤ b*u^2 + D^2/(4*b)
    have hpos : 0 < 4*b := by positivity
    have hE : b*u^2 + D^2/(4*b) = (4*b^2*u^2+D^2)/(4*b) := by field_simp
    rw [hE, le_div_iff₀ hpos]
    nlinarith only [sq_nonneg (2*b*u-D)]
  have hEq : centeredGeometricBoundary m x k / Q =
      centeredGeometricBoundary m' x k / Q + ((k:ℝ)/Q)*(m'-m) := by
    unfold centeredGeometricBoundary
    ring
  rw [hEq]
  exact (add_le_add (div_le_div_of_nonneg_right (le_abs_self _) hQ.le) (hTerm.trans hSquare)).trans_eq
    (by ring)

end

end SixVertexJams.GeometricLPP

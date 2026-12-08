import AggarwalHuang.CriticalDysonComparison

/-!
# The critical upper gap bound reduced to Dyson edge universality
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

/-- The portion of Lemma 4.27 used by the upper comparison, for the
specific measure (19.7). The bound is uniform in the starting vector. -/
def HasSquareRootDysonUpperLimit (A : ProbabilityMeasure Ensemble) : Prop :=
  ∀ ε ∈ Ioo (0:ℝ) 1, ∀ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) →
    ∀ (k : ℕ) (r : Fin k → ℝ), ∀ q > 0, ∀ᶠ m in atTop, ∀ hk : k ≤ m,
      ∀ X : closedChamber (m+1), HasSquareRootDysonEmpirical (η m) X.val →
        dysonMotionMeasure (ε*criticalCount m) X
          (dysonGapObservation (criticalDysonScale ε/criticalTimeScale m) hk ⁻¹' Ici r) ≤
        airyGapLaw A k (Ici r)+ENNReal.ofReal q

private theorem criticalCount_tendsto : Tendsto criticalCount atTop atTop := by
  unfold criticalCount
  simpa [Function.comp_def] using
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)

private theorem eventual_criticalSmoothingError_le {ε : ℝ} (hε : ε ∈ Ioo (0:ℝ) (1/2))
    (t : ℝ) :
    ∀ᶠ m in atTop,
      let s := t-ε*criticalTimeScale m
      let u := criticalUnitTime s (criticalRight m) t
      t < criticalRight m ∧ criticalCount m^5*(u:ℝ) ≤ (criticalCount m)⁻¹ := by
  have hRight : Tendsto criticalRight atTop atTop :=
    (tendsto_pow_atTop (by decide : (20:ℕ) ≠ 0)).comp criticalCount_tendsto
  filter_upwards [hRight.eventually_gt_atTop (2*|t|)] with m hB
  intro s u
  let N := criticalCount m
  let R := criticalRight m
  have hN := criticalCount_pos m
  have hN₁ : 1 ≤ N := by unfold N criticalCount; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hPos := mul_pos hε.1 (criticalTimeScale_pos m)
  have hT : criticalTimeScale m ≤ N := by
    rw [criticalTimeScale,← Real.rpow_one N]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num)
  have hst : s < t := by dsimp only [s]; linarith
  have ht : t < R := by dsimp only [R]; linarith [le_abs_self t,abs_nonneg t]
  have hDen : R/2 ≤ R-s := by dsimp only [s,R]; linarith [le_abs_self t]
  have hR : 0 < R := pow_pos hN _
  have hNum : t-s ≤ N/2 := by
    change t-(t-ε*criticalTimeScale m) ≤ N/2
    have h := mul_le_mul_of_nonneg_right hε.2.le (criticalTimeScale_pos m).le
    linarith
  have hU : (u:ℝ) ≤ N/R := by
    rw [show (u:ℝ) = (t-s)/(R-s) from
      criticalUnitTime_coe_of_mem (hst.trans ht) ⟨hst.le,ht.le⟩]
    calc
      _ ≤ (N/2)/(R/2) := div_le_div₀ (by positivity) hNum (by positivity) hDen
      _ = _ := by ring
  refine ⟨ht,?_⟩
  calc
    _ ≤ N^5*(N/R) := mul_le_mul_of_nonneg_left hU (by positivity)
    _ = N^6/R := by ring
    _ ≤ N⁻¹ := by
      rw [div_le_iff₀ hR, ← div_eq_inv_mul,le_div_iff₀ hN]
      change N^6*N ≤ N^20
      rw [← pow_succ]
      exact pow_le_pow_right₀ hN₁ (by decide)

/-- Proposition 19.3 follows from the square-root case of Lemma 4.27.
The finite bridge comparison, the profile condition and both limits
are checked in the preceding theorems. -/
theorem criticalGapTail_limsup_le_of_squareRootDysonLimit
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hDyson : HasSquareRootDysonUpperLimit A)
    {δ : ℕ → ℝ} (hδ : ∀ m, δ m ∈ Ioo (0:ℝ) (1/4)) (hδ₀ : Tendsto δ atTop (𝓝 0))
    {L : ℕ → Ensemble} (hGeometry : ∀ᶠ m in atTop, HasCriticalBridgeGeometry m (δ m) (L m))
    (t : ℝ) {k : ℕ} (r : Fin k → ℝ) :
    limsup (fun m => criticalGapTail m (δ m) t (L m) r) atTop ≤ airyGapLaw A k (Ici r) := by
  apply criticalGapTail_limsup_le_of_dysonSections hA hδ hδ₀ hGeometry t r
  intro ε hε
  let σ := criticalDysonScale ε
  let r' := fun j : Fin k => (σ/Real.sqrt 2)*r j-ε
  let η (m : ℕ) := max (2*δ m)
    (2*((3/(2*dysonSquareRootCutoff))*(2*δ m)+1/criticalCount m))
  have hInv : Tendsto (fun m => (criticalCount m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp criticalCount_tendsto
  have hη : Tendsto η atTop (𝓝 0) := by
    have hL := hδ₀.const_mul 2
    have hR := (((hL.const_mul (3/(2*dysonSquareRootCutoff)))).add hInv).const_mul 2
    simpa [η,one_div] using hL.max hR
  have hErr₁ : ∀ᶠ m in atTop, (criticalCount m)⁻¹ ≤ ε/2 :=
    (hInv.eventually_lt_const (show 0 < ε/2 from half_pos hε.1)).mono fun _ h => h.le
  have hErr₂ : ∀ᶠ m in atTop, (2*σ)/criticalCount m^2 ≤ ε := by
    have hL : Tendsto (fun m => (2*σ)/criticalCount m^2) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv,inv_pow] using (hInv.pow 2).const_mul (2*σ)
    exact (hL.eventually_lt_const hε.1).mono fun _ h => h.le
  have hε' : ε ∈ Ioo (0:ℝ) 1 := ⟨hε.1,hε.2.trans (by norm_num)⟩
  filter_upwards [hGeometry, eventually_criticalDysonCut hε hδ t,
    eventual_criticalSmoothingError_le hε t, hErr₁,hErr₂,
    hDyson ε hε' η hη k r' (ε/2) (half_pos hε.1)]
      with m hG hWin hSmooth hErr hThresh hAsym
  intro hk a b s c v o ho hRight hProfile μ I hP
  have hst : s < t := by
    change t-ε*criticalTimeScale m < t
    exact sub_lt_self _ (mul_pos hε.1 (criticalTimeScale_pos m))
  have hST : t-s = ε*criticalTimeScale m := by change t-(t-ε*criticalTimeScale m) = _; ring
  obtain ⟨X,hX,hCut⟩ := criticalCut_gapTail_le_dyson hk hε.1 hG
    hWin.2.1.1 hst hSmooth.1 hST r o ho hRight hP
  have hEmp : HasSquareRootDysonEmpirical (η m) X.val := by
    rw [hX]
    exact hasSquareRootDysonEmpirical_of_criticalData hProfile
  have hAc := hAsym hk X hEmp
  have hIncl : Ici (fun j : Fin k => (σ/Real.sqrt 2)*r j-2*σ/criticalCount m^2) ⊆ Ici r' := by
    apply Ici_subset_Ici.mpr
    intro j
    dsimp only [r']
    linarith only [hThresh]
  have hBound := (measure_mono (μ := dysonMotionMeasure (ε*criticalCount m) X)
    (preimage_mono (f := dysonGapObservation (criticalDysonScale ε/criticalTimeScale m) hk)
      hIncl)).trans hAc
  have hTotal := add_le_add hBound (ENNReal.ofReal_le_ofReal (hSmooth.2.trans hErr))
  rw [add_assoc, ← ENNReal.ofReal_add (half_pos hε.1).le (half_pos hε.1).le,
    show ε/2+ε/2 = ε by ring] at hTotal
  exact hCut.trans hTotal

/-- The lower bound of Proposition 19.2 in the critical windows used
by the characterization. -/
def HasCriticalGapLowerLimit (A : ProbabilityMeasure Ensemble) : Prop :=
  ∀ (δ : ℕ → ℝ), Antitone δ → (∀ m, δ m ∈ Ioo (0:ℝ) (1/4)) →
    Tendsto δ atTop (𝓝 0) →
    (∀ m ≥ 2^(20:ℕ), criticalCount m^(-(1/10:ℝ)) ≤ δ m) →
    ∀ L : ℕ → Ensemble, (∀ᶠ m in atTop, HasCriticalBridgeGeometry m (δ m) (L m)) →
    ∀ (t : ℝ) (k : ℕ) (r : Fin k → ℝ),
      airyGapLaw A k (Ici r) ≤ liminf (fun m => criticalGapTail m (δ m) t (L m) r) atTop

theorem hasCriticalAiryGapLimit_of_lower_and_dyson
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hLower : HasCriticalGapLowerLimit A) (hDyson : HasSquareRootDysonUpperLimit A) :
    HasCriticalAiryGapLimit A := by
  intro δ hAnti hδ hδ₀ hδMin L hG t k r
  exact tendsto_of_le_liminf_of_limsup_le (hLower δ hAnti hδ hδ₀ hδMin L hG t k r)
    (criticalGapTail_limsup_le_of_squareRootDysonLimit hA hDyson hδ hδ₀ hG t r)


end

end AggarwalHuang

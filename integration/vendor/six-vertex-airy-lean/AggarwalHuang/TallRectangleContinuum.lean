import AggarwalHuang.TallRectangleQuantiles

/-!
# Reduction of Proposition 16.1 to coupling and the continuum edge

The quantitative assumption below is the output of the coupling,
uniform convergence, and continuum expansion used in Section 16.3.
The conversion to the single-rank profile follows from the checked
quantile and GAP comparison.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

def tallRectangleComparisonCount (L : ℝ) (k : ℕ) : ℕ :=
  ⌈L^((2:ℝ)^(-(4000:ℤ)))*(k:ℝ)⌉₊

def tallRectangleCouplingError (L : ℝ) : ℝ :=
  L ^ (-tallRectangleChi)

def HasTallRectangleContinuumProfiles (μ : Measure Ensemble) : Prop :=
  ∀ B ≥ 1, ∀ R ≥ 1, ∃ ε > 0, ∃ C > 1,
    ∀ θ ∈ Ioo (0:ℝ) (1/2), θ ≤ ε →
    ∀ ϖ ∈ Ioo (0:ℝ) (1/2), ∀ L ≥ C+θ^(-((2:ℝ)^6000)),
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, k ≤ N → (N:ℝ) = L^(3/2:ℝ)*(k:ℝ) →
      μ (boundaryTallRectangleEvent N k 4 B L ∩
        onScaleGapEvent N (onScaleInterval k 4) R)ᶜ ≤ ENNReal.ofReal ϖ →
      ∃ E : Set Ensemble, MeasurableSet E ∧ μ Eᶜ ≤ ENNReal.ofReal (2*ϖ) ∧
        ∀ X ∈ E, ∃ (G : ℝ → ℝ → ℝ) (a b c : ℝ), c ∈ Icc C⁻¹ C ∧
          (∀ τ ∈ Icc (-ε) ε, ∀ y ∈ Icc 0 ε,
            |G (1/2+τ) y - normalizedAiryProfile a b c τ y| ≤
              C * (|τ|^3 + |τ| * y^(2/3:ℝ) + y)) ∧
          TallRectangleQuantileBounds X (fun t y => 2*G ((t+2)/4) y)
            k (tallRectangleComparisonCount L k) θ (tallRectangleCouplingError L)

set_option maxRecDepth 3000 in
set_option linter.constructorNameAsVariable false in
private theorem comparisonCount_bounds {k N : ℕ} {L : ℝ} (hL : 1 ≤ L)
    (hN : (N:ℝ) = L^(3/2:ℝ)*(k:ℝ)) :
    k ≤ tallRectangleComparisonCount L k ∧ tallRectangleComparisonCount L k ≤ N := by
  have hD : 0 < (2:ℝ)^(-(4000:ℤ)) := by positivity
  have hD' : (2:ℝ)^(-(4000:ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have h₁ : 1 ≤ L^((2:ℝ)^(-(4000:ℤ))) := Real.one_le_rpow hL hD.le
  have h₂ : L^((2:ℝ)^(-(4000:ℤ))) ≤ L^(3/2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (hD'.trans (by norm_num))
  unfold tallRectangleComparisonCount
  constructor
  · exact Nat.cast_le.mp ((by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) k) :
      (k:ℝ) ≤ L^((2:ℝ)^(-(4000:ℤ)))*(k:ℝ)).trans (Nat.le_ceil _))
  · apply Nat.ceil_le.mpr
    rw [hN]
    exact mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg k)

theorem tallRectangle_error_le {θ L : ℝ} (hθ : θ ∈ Ioo (0:ℝ) (1/2))
    (hL : θ^(-((2:ℝ)^6000)) ≤ L) : tallRectangleCouplingError L ≤ θ^4 := by
  have hχ : 0 < tallRectangleChi := by unfold tallRectangleChi; positivity
  have hE : ((2:ℝ)^6000)*tallRectangleChi = (2:ℝ)^1000 := by
    unfold tallRectangleChi
    rw [← zpow_natCast,← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    norm_num only [show ((6000:ℕ):ℤ) + -(5000:ℤ) = (1000:ℕ) by decide,zpow_natCast]
    rfl
  unfold tallRectangleCouplingError
  calc
    _ ≤ (θ^(-((2:ℝ)^6000))) ^ (-tallRectangleChi) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hθ.1 _) hL (neg_nonpos.mpr hχ.le)
    _ = θ^((2:ℝ)^1000:ℝ) := by rw [← Real.rpow_mul hθ.1.le,neg_mul_neg,hE]
    _ ≤ θ^4 := by
      rw [← Real.rpow_natCast θ 4]
      refine Real.rpow_le_rpow_of_exponent_ge hθ.1 (hθ.2.le.trans (by norm_num)) ?_
      exact (by norm_num : (4:ℝ) ≤ (2:ℝ)^2).trans
        (pow_le_pow_right₀ (by norm_num) (by norm_num : (2:ℕ) ≤ 1000))

theorem eventually_tallRectangle_log {L θ : ℝ} (hL : 1 ≤ L) (hθ : 0 < θ) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, k ≤ N → (N:ℝ) = L^(3/2:ℝ)*(k:ℝ) →
      (Real.log (N:ℝ))^25 ≤ θ^4*onScaleTime k^2 := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hT := (isLittleO_log_rpow_rpow_atTop (s := 2/3) 25
    (by norm_num : (0:ℝ)<2/3)).bound (show 0 < θ^4/L by positivity)
  obtain ⟨K,hK⟩ := eventually_atTop.mp hT
  filter_upwards [eventually_ge_atTop ⌈max K 1⌉₊] with k hk N hkN hN
  have hRealN : max K 1 ≤ (N:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk.trans hkN)
  have hLog := hK (N:ℝ) ((le_max_left _ _).trans hRealN)
  have hN1 : 1 ≤ (N:ℝ) := (le_max_right _ _).trans hRealN
  have hPow : (N:ℝ)^(2/3:ℝ) = L*onScaleTime k^2 := by
    rw [hN,Real.mul_rpow (by positivity) (Nat.cast_nonneg k), ← Real.rpow_mul hL0.le,
      onScaleTime_sq, show (3/2:ℝ)*(2/3)=1 by norm_num, Real.rpow_one]
  change ‖Real.log (N:ℝ) ^ (25:ℝ)‖ ≤ (θ^4/L)*‖(N:ℝ)^(2/3:ℝ)‖ at hLog
  rw [show (25:ℝ)=((25:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hN1) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _),hPow] at hLog
  convert hLog using 1
  field_simp

private theorem localAiryDepth_le_of_curvature {c C : ℝ} (hC : 0 < C)
    (hc : C⁻¹ ≤ c) : localAiryDepth c ≤ localAiryDepth C⁻¹ := by
  have hCp : 0 < C⁻¹ := inv_pos.mpr hC
  have hs : 4 * Real.sqrt C⁻¹ ≤ 4 * Real.sqrt c :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc) (by norm_num)
  unfold localAiryDepth
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hs

set_option maxHeartbeats 1300000 in
/-- Proposition 16.1 follows from its two-sided continuum comparison and
the local continuum expansion. The output uses exactly the original
rank, time, and `θ^3 k^{2/3}` error scales. -/
theorem hasTallRectangleAiryProfiles_of_continuum {μ : Measure Ensemble}
    (hContinuum : HasTallRectangleContinuumProfiles μ) :
    HasTallRectangleAiryProfiles μ := by
  intro B hB R hR
  obtain ⟨ε,hε,C,hC,hContinuum⟩ := hContinuum B hB R hR
  let D := max (8*C) (max ε⁻¹ (6*C+(R+3)+localAiryDepth (8*C)⁻¹))
  have hDC : 8*C ≤ D := le_max_left _ _
  have hD : 1 < D := by linarith
  have hD0 : 0 < D := by linarith
  have hC0 : 0 < C := by linarith
  have hDR : 6*C+(R+3)+localAiryDepth (8*C)⁻¹ ≤ D :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hDε : ε⁻¹ ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨D,hD,?_⟩
  intro θ hθ hθD ϖ hϖ L hL
  have hL1 : 1 ≤ L := by linarith only [hL,hD,Real.rpow_pos_of_pos hθ.1 (-((2:ℝ)^6000))]
  have hθE : θ ≤ ε :=
    hθD.le.trans (by simpa only [inv_inv] using
      (inv_le_inv₀ hD0 (inv_pos.mpr hε)).mpr hDε)
  have hDL : C+θ^(-((2:ℝ)^6000)) ≤ L := by linarith
  have hErr : tallRectangleCouplingError L ≤ θ^4 := tallRectangle_error_le hθ (by linarith)
  filter_upwards [hContinuum θ hθ hθE ϖ hϖ L hDL, eventually_tallRectangle_log hL1 hθ.1,
    eventually_gt_atTop (0:ℕ)] with k hK hLog hk N hkN hEq hBTR
  obtain ⟨E,hE,hEP,hEgood⟩ := hK N hkN hEq hBTR
  let F := onScaleGapEvent N (onScaleInterval k 4) R
  have hF : μ Fᶜ ≤ ENNReal.ofReal ϖ :=
    (measure_mono (compl_subset_compl.mpr inter_subset_right)).trans hBTR
  refine ⟨E ∩ F,hE.inter (measurableSet_onScaleGapEvent _ _ _),?_,?_⟩
  · rw [compl_inter]
    refine (measure_union_le _ _).trans ((add_le_add hEP hF).trans ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num) hϖ.1.le) hϖ.1.le]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
  rintro X ⟨hX,hGap⟩
  obtain ⟨G,a,b,c,hc,hExp,hQuant⟩ := hEgood X hX
  have hc0 : 0 < c := (inv_pos.mpr hC0).trans_le hc.1
  have hc8 : (8*C)⁻¹ ≤ c/8 := by
    rw [mul_inv]
    linarith only [hc.1]
  have hcD : c/8 ∈ Icc D⁻¹ D :=
    ⟨((inv_le_inv₀ hD0 (by positivity)).mpr hDC).trans hc8, by linarith only [hc.2,hDC,hC0]⟩
  have hCD := localAiryDepth_le_of_curvature (show 0 < 8*C by positivity) hc8
  have hCounts := comparisonCount_bounds hL1 hEq
  refine ⟨2*a,b/2,c/8,hcD,fun i t ht => ?_⟩
  have hBound := localAiryProfile_of_quantileBounds hk hCounts.2 hCounts.1 hθ hErr
    (zero_le_one.trans hR) (normalizedAiryProfile_local_bound hc0 hC0.le hθ hθE hExp)
    hQuant hGap (hLog N hkN hEq) i t ht
  exact hBound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      ((add_le_add_right hCD _).trans hDR) (pow_nonneg hθ.1.le 3))
    (sq_nonneg _))

end

end AggarwalHuang

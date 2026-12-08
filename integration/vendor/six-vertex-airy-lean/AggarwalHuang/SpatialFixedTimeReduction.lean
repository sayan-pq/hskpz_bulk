import AggarwalHuang.SpatialRegularityReduction

/-!
# The last step of the fixed-time spatial profile estimate

The no-wall comparison gives a nearby row and Proposition 11.2
sandwiches that row by shifted smooth quantiles.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams Brownian LineEnsemble
open scoped ENNReal Topology

noncomputable section

def HasSpatialQuantileApproximation {m : ℕ} (B w e δ : ℝ) (x : Fin (m+1) → ℝ) : Prop :=
  ∃ (y : Fin (m+1) → ℝ) (γ : ℝ → ℝ),
    ContDiffOn ℝ (50 : ℕ∞) γ (Ioo (1/3:ℝ) 3) ∧
    (∀ k : ℕ, k ≤ 50 → ∀ z ∈ Icc (1:ℝ) 2,
      |iteratedDeriv k (fun r => γ r - γ 1) z| ≤ B) ∧
    (∀ z ∈ Icc (1/2:ℝ) (5/2), |deriv γ z| ≤ B) ∧
    (∀ i, |x i-y i| ≤ δ) ∧
    (∀ i, γ (1+((i.val:ℝ)+1)/((m:ℝ)+1)+w)-e ≤ y i) ∧
    (∀ i, y i ≤ γ (1+((i.val:ℝ)+1)/((m:ℝ)+1)-w)+e)

def HasFixedTimeSpatialQuantileEstimates (μ : Measure Ensemble) : Prop :=
  ∀ A > 1, ∃ Q : ℕ, 3 ≤ Q ∧ ∃ c > 0, ∃ C > 1, ∃ H : ℝ, ∃ D : ℝ, ∀ᶠ m : ℕ in atTop,
    let n := m+1
    let T := A*onScaleTime n
    let U := spatialProfileTopControl n (Q:ℝ)⁻¹ c C
    let w := (H*Real.log (n:ℝ))^6/(n:ℝ)
    let e := D/(n:ℝ)^2
    ∀ t : UnitTime,
      μ (U ∩ {L : Ensemble |
        ¬ HasSpatialQuantileApproximation C w e e (spatialProfileRow (extractBlock (-T) T n m L) t)}) ≤
        ENNReal.ofReal (C*(n:ℝ)^(-(200:ℝ)))

theorem eventually_spatialRankShift_small (H : ℝ) :
    ∀ᶠ m : ℕ in atTop,
      (H*Real.log ((m:ℝ)+1))^6/((m:ℝ)+1) ≤ 1/2 := by
  let c := (2*(1+H^6))⁻¹
  have hc : 0 < c := by dsimp only [c]; positivity
  have hN : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hLog := hN.eventually ((isLittleO_log_rpow_rpow_atTop (s := 1) 6 zero_lt_one).bound hc)
  filter_upwards [hLog] with m hm
  let n := (m:ℝ)+1
  have hn : 0 < n := by dsimp only [n]; positivity
  have hn₁ : 1 ≤ n := le_add_of_nonneg_left (Nat.cast_nonneg _)
  change ‖Real.log n^(6:ℝ)‖ ≤ c*‖n^(1:ℝ)‖ at hm
  rw [Real.rpow_one,show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hn₁) _),Real.norm_of_nonneg hn.le] at hm
  change (H*Real.log n)^6/n ≤ 1/2
  rw [mul_pow]
  apply (div_le_iff₀ hn).mpr
  have hh : H^6*c ≤ 1/2 := by
    dsimp only [c]
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ (show 0 < 2*(1+H^6) by positivity)).mpr (by linarith only)
  exact (mul_le_mul_of_nonneg_left hm (Even.pow_nonneg (by decide : Even 6) H)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hh hn.le)

theorem hasFixedTimeSpatialRegularityEstimates_of_quantileEstimates {μ : Measure Ensemble}
    (h : HasFixedTimeSpatialQuantileEstimates μ) : HasFixedTimeSpatialRegularityEstimates μ := by
  intro A hA
  obtain ⟨Q,hQ,c,hc,C,hC,H,D,hGood⟩ := h A hA
  refine ⟨Q,hQ,c,hc,C,hC,?_⟩
  filter_upwards [hGood,eventually_spatialRankShift_small H,
    eventually_rankBracket_error_le_spatialTolerance C H (2*D)] with m hm hw hErr
  intro n T U t
  let w := (H*Real.log (n:ℝ))^6/(n:ℝ)
  let e := D/(n:ℝ)^2
  let x (L : Ensemble) := spatialProfileRow (extractBlock (-T) T n m L) t
  have hw₀ : 0 ≤ w := by dsimp only [w]; positivity
  have hw₁ : w ≤ 1/2 := by
    simpa only [w,n,Nat.cast_add,Nat.cast_one] using hw
  have hBound : C*w+e+e ≤ spatialProfileTolerance n/2 := by
    convert hErr using 1
    simp only [w,e,n,Nat.cast_add,Nat.cast_one]
    ring
  refine (measure_mono (show U ∩ x ⁻¹' (spatialProfileEvent m C (spatialProfileTolerance n/2))ᶜ ⊆
    U ∩ {L | ¬HasSpatialQuantileApproximation C w e e (x L)} from ?_)).trans (hm t)
  intro L hL
  refine ⟨hL.1,?_⟩
  rintro ⟨y,γ,hγ,hDeriv,hFirst,hxy,hLeft,hRight⟩
  have hProfile := spatialProfileEvent_of_bracketed_quantiles hγ hDeriv hFirst
    hw₀ hw₁ hxy hLeft hRight
  exact hL.2 (spatialProfileEvent_mono (zero_lt_one.trans hC).le le_rfl hBound hProfile)

theorem hasSpatialRegularityEstimates_of_quantileEstimates {μ : Measure Ensemble}
    (hScale : HasOnScaleEstimates μ) (hQuantile : HasFixedTimeSpatialQuantileEstimates μ) :
    HasSpatialRegularityEstimates μ :=
  hasSpatialRegularityEstimates_of_fixedTime hScale
    (hasFixedTimeSpatialRegularityEstimates_of_quantileEstimates hQuantile)

end

end AggarwalHuang

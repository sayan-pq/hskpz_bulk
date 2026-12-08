import AggarwalHuang.DysonBridgeFixedTimeGaps
import AggarwalHuang.NoWallGapMesh

/-!
# The midpoint time range of Corollary 4.30
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal Topology

noncomputable section

/-- The small-width instance of the one-time Dyson gap estimate used
in the proof of Corollary 4.30. -/
def HasSmallSupportDysonGapBounds : Prop :=
  ∃ ρ > (0:ℝ), ∃ R > (1:ℝ), ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ x : closedChamber n, (∀ i, |x.val i| ≤ ρ*onScaleTime n^2) →
      dysonMotionMeasure (onScaleTime n) x
        (spectralGapFailure n R ((Real.log (n:ℝ))^20)) ≤
        ENNReal.ofReal (c⁻¹*Real.exp (-c*(Real.log (n:ℝ))^2))

/-- The fixed-time conclusion needed before the mesh argument in
Section 21.3. The upper tail is the failure of the gap bound. -/
def HasLongBridgeFixedTimeGapBounds : Prop :=
  ∀ A > (1:ℝ), ∀ B > (1:ℝ), ∃ c > (0:ℝ), ∃ C₁ > (1:ℝ), ∃ C₂ > (1:ℝ),
    ∀ᶠ n : ℕ in atTop, ∀ T ∈ Icc C₁ (A*C₁),
      ∀ x y : closedChamber n, (∀ i, |x.val i| ≤ B*onScaleTime n^2) →
        (∀ i, |y.val i| ≤ B*onScaleTime n^2) →
        ∀ u : UnitTime, (u:ℝ) ∈ Icc (1/4:ℝ) (3/4) →
          dysonBridgeMarginalMeasure ((u:ℝ)*(T*onScaleTime n))
            ((1-(u:ℝ))*(T*onScaleTime n)) x y
            (spectralGapFailure n C₂ ((Real.log (n:ℝ))^24)) ≤
              ENNReal.ofReal (c⁻¹*Real.exp (-c*(Real.log (n:ℝ))^2))

private theorem hermitianCoordinateSpectrum_diagonal {n : ℕ} (x : closedChamber n) :
    hermitianCoordinateSpectrum (diagonalHermitianCoordinates x.val) = x.val := by
  symm
  change x.val = finiteIncreasingEigenvalues (hermitianOfCoordinates (diagonalHermitianCoordinates x.val))
  refine finiteIncreasingEigenvalues_eq_of_prod_eq _ x.val x.property ?_
  rw [hermitianOfCoordinates_diagonal,Matrix.charpoly_diagonal]

theorem spectralGapFailure_mono_threshold {n : ℕ} {R R' η η' : ℝ}
    (hR : R ≤ R') (hη : η ≤ η') :
    spectralGapFailure n R' η' ⊆ spectralGapFailure n R η := by
  intro z hz
  obtain ⟨i,j,hij,hj,hz⟩ := hz
  refine ⟨i,j,hij,hj,?_⟩
  have hRank : onScaleRankHeight i ≤ onScaleRankHeight j := by
    change ((i.val:ℝ)+1)^(2/3:ℝ) ≤ ((j.val:ℝ)+1)^(2/3:ℝ)
    exact Real.rpow_le_rpow (by positivity)
      (add_le_add_left (Nat.cast_le.mpr (Fin.le_def.mp hij.le)) _) (by norm_num)
  have hRank' : 0 ≤ onScaleInverseRank i :=
    Real.rpow_nonneg (by positivity) _
  exact (add_le_add (mul_le_mul_of_nonneg_right hR (sub_nonneg.mpr hRank))
    (mul_le_mul_of_nonneg_right hη hRank')).trans_lt hz

set_option maxHeartbeats 850000 in
theorem hasLongBridgeFixedTimeGapBounds_of_smallSupportDyson
    (h : HasSmallSupportDysonGapBounds) : HasLongBridgeFixedTimeGapBounds := by
  obtain ⟨ρ,hρ,R,hR,c,hc,hD⟩ := h
  intro A hA B hB
  let M := 4*(B+1)/ρ
  let C₁ := 2+M^2
  let b := Real.sqrt (A*C₁)
  let C₂ := R*(1+b)+1
  have hC₁ : 1 < C₁ := by dsimp only [C₁]; nlinarith [sq_nonneg M]
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hC₂ : 1 < C₂ := by
    dsimp only [C₂]
    linarith [mul_pos (zero_lt_one.trans hR) (by linarith : 0 < 1+b)]
  refine ⟨c,hc,C₁,hC₁,C₂,hC₂,?_⟩
  have hLog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hD,eventually_ge_atTop (1:ℕ),hLog.eventually_ge_atTop (max 1 b)] with n hn hn' hLogn
  intro T hT x y hx hy u hu
  let τ := onScaleTime n
  let l := T*τ
  let σ := Real.sqrt (T*(u:ℝ)*(1-(u:ℝ)))
  let s := (u:ℝ)*l
  let t := (1-(u:ℝ))*l
  let r := τ^2
  let X := diagonalHermitianCoordinates x.val
  let q := ENNReal.ofReal (c⁻¹*Real.exp (-c*(Real.log (n:ℝ))^2))
  have hTpos : 0 < T := (zero_lt_one.trans hC₁).trans_le hT.1
  have hτ : 0 < τ := onScaleTime_pos (zero_lt_one.trans_le hn')
  have hL : 0 < l := mul_pos hTpos hτ
  have hu₀ : 0 < (u:ℝ) := (by norm_num : (0:ℝ)<1/4).trans_le hu.1
  have hu₁ : 0 < 1-(u:ℝ) := sub_pos.mpr (hu.2.trans_lt (by norm_num))
  have hs : 0 < s := mul_pos hu₀ hL
  have ht : 0 < t := mul_pos hu₁ hL
  have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos (mul_pos hTpos hu₀) hu₁)
  have hσ₂ : σ^2 = T*(u:ℝ)*(1-(u:ℝ)) :=
    Real.sq_sqrt (mul_nonneg (mul_nonneg hTpos.le hu₀.le) hu₁.le)
  have hVar : s*t/(s+t) = σ^2*τ := by
    rw [hσ₂,show s+t = l by dsimp only [s,t]; ring]
    dsimp only [s,t]
    field_simp [hL.ne']
    rfl
  have hmin : M/4 ≤ σ := by
    have hM : 0 ≤ M := div_nonneg (by linarith) hρ.le
    have hMT : M^2 ≤ T := (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)).trans hT.1
    have hv : (1/16:ℝ) ≤ (u:ℝ)*(1-(u:ℝ)) := by
      have h := mul_le_mul hu.1 (show 1/4 ≤ 1-(u:ℝ) by linarith [hu.2])
        (by norm_num) hu₀.le
      norm_num at h
      exact h
    apply (sq_le_sq₀ (div_nonneg hM (by norm_num)) hσ.le).mp
    rw [hσ₂]
    have h := mul_le_mul hMT hv (by norm_num) hTpos.le
    nlinarith only [h]
  have hmax : σ ≤ b := by
    apply Real.sqrt_le_sqrt
    have hv : (u:ℝ)*(1-(u:ℝ)) ≤ 1 := by
      simpa only [mul_one] using
        mul_le_mul u.property.2 (show 1-(u:ℝ) ≤ 1 by linarith [hu₀.le]) hu₁.le zero_le_one
    rw [mul_assoc]
    exact (mul_le_of_le_one_right hTpos.le hv).trans hT.2
  have hWidth : (B*r+r)/σ ≤ ρ*r := by
    apply (div_le_iff₀ hσ).mpr
    have h₀ := mul_le_mul_of_nonneg_right hmin hρ.le
    have hM : M/4*ρ = B+1 := by
      dsimp only [M]
      field_simp [hρ.ne']
    rw [hM] at h₀
    have h₁ := mul_le_mul_of_nonneg_right h₀ (sq_nonneg τ)
    change _ ≤ ρ*τ^2*σ
    dsimp only [r]
    nlinarith only [h₁]
  have hX : ∀ i, |hermitianCoordinateSpectrum X i| ≤ B*r := by
    dsimp only [X,r,τ]
    rw [hermitianCoordinateSpectrum_diagonal]
    exact hx
  have hXD : (⟨hermitianCoordinateSpectrum X,monotone_finiteIncreasingEigenvalues _⟩ : closedChamber n) = x :=
    Subtype.ext (hermitianCoordinateSpectrum_diagonal x)
  have hDyson (a : closedChamber n) (ha : ∀ i, |a.val i| ≤ (B*r+r)/σ) :
      dysonMotionMeasure τ a (spectralGapFailure n R ((Real.log (n:ℝ))^20)) ≤ q :=
    hn a (fun i => (ha i).trans hWidth)
  have hMain := dysonBridgeMarginal_spectralGap_le_of_boundedSupport hs ht hτ hσ hVar
    (mul_nonneg (zero_lt_one.trans hB).le (sq_nonneg τ)) (sq_pos_of_pos hτ)
    X y hX hy q hDyson
  rw [hXD] at hMain
  change dysonBridgeMarginalMeasure s t x y (spectralGapFailure n C₂ ((Real.log (n:ℝ))^24)) ≤ q
  apply le_trans (measure_mono (spectralGapFailure_mono_threshold ?_ ?_)) hMain
  · dsimp only [C₂]
    have h := mul_le_mul_of_nonneg_right hmax (zero_lt_one.trans hR).le
    nlinarith only [h,hR]
  · let l := Real.log (n:ℝ)
    have h₁ : 1 ≤ l := (le_max_left _ _).trans hLogn
    have h₂ : σ ≤ l := hmax.trans ((le_max_right _ _).trans hLogn)
    have h₃ : l ≤ l^4 := by
      rw [pow_succ' l 3]
      exact le_mul_of_one_le_right (zero_le_one.trans h₁) (one_le_pow₀ h₁)
    change σ*l^20 ≤ l^24
    rw [show l^24 = l^4*l^20 by rw [← pow_add]]
    exact mul_le_mul_of_nonneg_right (h₂.trans h₃) (pow_nonneg (zero_le_one.trans h₁) _)

end

end AggarwalHuang

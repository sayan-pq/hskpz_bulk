import AggarwalHuang.CriticalSpatialProfiles
import AggarwalHuang.ThreePointEstimate
import AggarwalHuang.MediumScaleArithmetic

/-!
# Section 16.1: the local Airy profile implies the global law

The top curve determines the curvature by comparing the approximating
quadratic at zero and the two endpoints. Continuity of the rank-depth
coefficient then transfers the estimate to the reference Airy profile.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

/-- The rank-depth coefficient in (16.2). -/
def localAiryDepth (c : ℝ) : ℝ :=
  (3 * Real.pi / (4 * Real.sqrt c)) ^ (2 / 3 : ℝ)

theorem localAiryDepth_nonneg {c : ℝ} : 0 ≤ localAiryDepth c := by
  unfold localAiryDepth
  positivity

theorem continuousAt_localAiryDepth {c : ℝ} (hc : 0 < c) :
    ContinuousAt localAiryDepth c := by
  have hs : 4 * Real.sqrt c ≠ 0 := mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr hc)
  have hf : ContinuousAt (fun z : ℝ => 3 * Real.pi / (4 * Real.sqrt z)) c :=
    continuousAt_const.div ((continuous_const.mul Real.continuous_sqrt).continuousAt) hs
  exact hf.rpow_const (Or.inr (by norm_num))

theorem localAiryDepth_reference : localAiryDepth (1 / Real.sqrt 2) = airyRankConstant := by
  have hpow : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    norm_num
  unfold localAiryDepth airyRankConstant
  rw [hpow, Real.sqrt_eq_rpow (1 / Real.sqrt 2), Real.sqrt_eq_rpow 2,
    one_div, ← Real.rpow_neg_eq_inv_rpow,
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), mul_comm]
  norm_num

/-- The profile in (16.2), written at physical time `t`. -/
def localAiryProfile (k : ℕ) (a b c : ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  a * onScaleTime k ^ 2 + b * onScaleTime k * t - c * t ^ 2 -
    localAiryDepth c * ((i:ℝ)+1) ^ (2/3:ℝ)

theorem localAiryProfile_dilated (k : ℕ) (a b c : ℝ) (i : ℕ) (t : ℝ) :
    localAiryProfile k a b c i (t * onScaleTime k) =
      (k:ℝ) ^ (2/3:ℝ) * (a + b*t - c*t^2) -
        localAiryDepth c * ((i:ℝ)+1) ^ (2/3:ℝ) := by
  rw [← onScaleTime_sq]
  unfold localAiryProfile
  ring

/-- A measurable good event supporting the pathwise conclusion of Proposition 16.1.
The coefficients in that proposition give the pointwise witnesses on this event. -/
def LocalAiryProfileGood (μ : Measure Ensemble) (C θ ϖ : ℝ) (k : ℕ) : Prop :=
  ∃ E : Set Ensemble, MeasurableSet E ∧ μ Eᶜ ≤ ENNReal.ofReal (3*ϖ) ∧
    ∀ L ∈ E, ∃ a b c : ℝ, c ∈ Icc C⁻¹ C ∧
      ∀ i : Fin ⌊θ^3*(k:ℝ)⌋₊, ∀ t ∈ onScaleInterval k θ,
        |L i.val t - localAiryProfile k a b c i.val t| ≤ C*θ^3*onScaleTime k^2

/-- The eventual profile estimate obtained by combining Proposition 15.1
with Proposition 16.1. The constant controlling curvature and the error
is independent of the small window parameter. -/
def HasLocalAiryProfiles (μ : Measure Ensemble) : Prop :=
  ∃ C > 1, ∀ θ ∈ Ioo (0:ℝ) (1/2), θ < C⁻¹ →
    ∀ ϖ ∈ Ioo (0:ℝ) (1/2), ∀ᶠ k : ℕ in atTop, LocalAiryProfileGood μ C θ ϖ k

private theorem tendsto_onScaleTime : Tendsto onScaleTime atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop

private theorem onScaleTime_cube_mul (p n : ℕ) :
    onScaleTime (p^3*n) = (p:ℝ) * onScaleTime n := by
  unfold onScaleTime
  push_cast
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  norm_num

private theorem localAiryDepth_le {C c : ℝ} (hC : 1 < C) (hc : c ∈ Icc C⁻¹ C) :
    localAiryDepth c ≤ localAiryDepth C⁻¹ := by
  have hp : 0 < C⁻¹ := inv_pos.mpr (by linarith)
  have hs : 4 * Real.sqrt C⁻¹ ≤ 4 * Real.sqrt c := by gcongr; exact hc.1
  unfold localAiryDepth
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num : (0:ℝ) ≤ 2/3)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hs

private theorem curvature_close_of_quadratic {u v c r e : ℝ}
    (h : ∀ t ∈ Icc (-r) r, |u + v*t - (c - 1 / Real.sqrt 2)*t^2| ≤ e)
    (hr : 0 < r) : |c - 1 / Real.sqrt 2| * r^2 ≤ 2*e := by
  have hLeft := abs_le.mp (h (-r) ⟨le_rfl, by linarith⟩)
  have h₀ := abs_le.mp (h 0 ⟨by linarith, hr.le⟩)
  have hRight := abs_le.mp (h r ⟨by linarith, le_rfl⟩)
  rw [← abs_of_nonneg (sq_nonneg r), ← abs_mul]
  exact abs_le.mpr ⟨by nlinarith only [hLeft.2,h₀.1,hRight.2],
    by nlinarith only [hLeft.1,h₀.2,hRight.1]⟩

private theorem rankPower_le {i n : ℕ} {B : ℝ} (hB : 0 ≤ B) (hi : i < ⌊B*(n:ℝ)⌋₊) :
    ((i:ℝ)+1) ^ (2/3:ℝ) ≤ B ^ (2/3:ℝ) * onScaleTime n ^ 2 := by
  have hR : (i:ℝ)+1 ≤ B*(n:ℝ) := by
    have hi' : ((i+1:ℕ):ℝ) ≤ (⌊B*(n:ℝ)⌋₊:ℝ) := by exact_mod_cast hi
    push_cast at hi'
    exact hi'.trans (Nat.floor_le (by positivity))
  rw [onScaleTime_sq, ← Real.mul_rpow hB (by positivity)]
  exact Real.rpow_le_rpow (by positivity) hR (by norm_num)

set_option maxHeartbeats 2000000 in
/-- Theorem 3.11 from the eventual local profiles and the top-curve estimate. -/
theorem hasGlobalLawEstimates_of_localAiryProfiles {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hG : HasBrownianGibbs 1 μ) (hD : HasParabolicDecay μ)
    (hLocal : HasLocalAiryProfiles μ) : HasGlobalLawEstimates μ := by
  obtain ⟨C,hC,hLocal⟩ := hLocal
  intro B hB δ hδ
  let ϖ := min (δ/4) (1/4)
  have hϖ : ϖ ∈ Ioo (0:ℝ) (1/2) :=
    ⟨lt_min (by positivity) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hϖδ : 4*ϖ ≤ δ := by linarith only [min_le_left (δ/4) (1/4)]
  have hB0 : 0 < B := by linarith
  let H := B ^ (2/3:ℝ)
  have hH : 0 < H := Real.rpow_pos_of_pos hB0 _
  obtain ⟨τ,hτ,hCont⟩ := (Metric.continuousAt_iff.mp
    (continuousAt_localAiryDepth (by positivity : 0 < 1 / Real.sqrt 2)))
    (δ/(2*H)) (by positivity)
  let e := min (δ/10) (τ*B^2/12)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have heδ : 4*e + δ/2 ≤ δ := by linarith only [min_le_left (δ/10) (τ*B^2/12), hδ]
  have heτ : 6*e/B^2 < τ := by
    apply (div_lt_iff₀ (sq_pos_of_pos hB0)).mpr
    linarith only [min_le_right (δ/10) (τ*B^2/12), (show 0 < τ*B^2 from by positivity)]
  obtain ⟨p,hp⟩ := exists_nat_gt (max (max (2*B) (B*C)) (C*B^3/e))
  have hpB : 2*B < (p:ℝ) := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hp
  have hpC : B*C < (p:ℝ) := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hp
  have hpE : C*B^3/e < (p:ℝ) := (le_max_right _ _).trans_lt hp
  have hp0 : 0 < (p:ℝ) := by linarith
  let θ := B / p
  have hθ : θ ∈ Ioo (0:ℝ) (1/2) :=
    ⟨by positivity, (div_lt_iff₀ hp0).mpr (by linarith)⟩
  have hθC : θ < C⁻¹ := by
    apply (div_lt_iff₀ hp0).mpr
    rw [← div_eq_inv_mul]
    exact (lt_div_iff₀ (by linarith : 0 < C)).mpr hpC
  have hθE : C*θ*B^2 ≤ e := by
    have hpE' := (div_lt_iff₀ he).mp hpE
    dsimp [θ]
    field_simp
    nlinarith only [hpE']
  have hnScale : Tendsto (fun n : ℕ => p^3*n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun m => ⟨m, fun n hmn =>
      hmn.trans (Nat.le_mul_of_pos_left n (pow_pos (by exact_mod_cast hp0) 3))⟩
  have hLocal' := hnScale.eventually (hLocal θ hθ hθC ϖ hϖ)
  have hTop := eventually_topEvent_compl_le_of_gibbs hG hD (B := B) he hϖ.1
  have hDepth := ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_onScaleTime).eventually_ge_atTop
    (localAiryDepth C⁻¹ / e)
  filter_upwards [hLocal', hTop, hDepth, eventually_ge_atTop (1:ℕ)] with n hLoc hTop hDepth hn
  let k := p^3*n
  let r := onScaleTime n
  have hr : 0 < r := onScaleTime_pos (by omega)
  have hKr : onScaleTime k = (p:ℝ)*r := onScaleTime_cube_mul p n
  have hWindow : onScaleInterval k θ = onScaleInterval n B := by
    have hw : θ * onScaleTime k = B*r := by rw [hKr]; dsimp [θ]; field_simp
    unfold onScaleInterval
    rw [hw]
    congr 1
    linarith only [hw]
  have hCount : θ^3*(k:ℝ) = B^3*(n:ℝ) := by
    unfold θ k
    push_cast
    field_simp
  have hCountMono : ⌊B*(n:ℝ)⌋₊ ≤ ⌊θ^3*(k:ℝ)⌋₊ := by
    rw [hCount]
    apply Nat.floor_mono
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hB, mul_nonneg (sub_nonneg.mpr hB.le) (sq_nonneg B), sq_nonneg (B-1)]) (Nat.cast_nonneg n)
  have hCountPos : 0 < ⌊B*(n:ℝ)⌋₊ := by
    have hN1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    exact Nat.le_floor (by simpa using one_le_mul_of_one_le_of_one_le hB.le hN1)
  have hError : C*θ^3*onScaleTime k^2 ≤ e*r^2 := by
    rw [hKr]
    have hh : θ*(p:ℝ) = B := by dsimp [θ]; field_simp
    calc
      C*θ^3*((p:ℝ)*r)^2 = (C*θ*(θ*(p:ℝ))^2)*r^2 := by ring
      _ ≤ e*r^2 := by rw [hh]; exact mul_le_mul_of_nonneg_right hθE (sq_nonneg r)
  obtain ⟨E,_,hE,hProfile⟩ := hLoc
  have hGood : E ∩ topEvent (e*r^2) (onScaleInterval n B) ⊆ globalLawEvent n δ B := by
    rintro L ⟨hL,hLT⟩
    obtain ⟨a,b,c,hc,hP⟩ := hProfile L hL
    have hD' : localAiryDepth c ≤ e*r^2 := by
      have hx := (div_le_iff₀ he).mp hDepth
      exact (localAiryDepth_le hC hc).trans (by simpa [r, mul_comm] using hx)
    have hTop' (t : ℝ) (ht : t ∈ onScaleInterval n B) :
        |L 0 t + t^2 / Real.sqrt 2| ≤ e*r^2 := by
      simpa [parabolicResidual] using mem_topEvent.mp hLT t ht
    let Q (t : ℝ) := a*onScaleTime k^2 + b*onScaleTime k*t - (c - 1 / Real.sqrt 2)*t^2
    have hQ (t : ℝ) (ht : t ∈ onScaleInterval n B) : |Q t| ≤ 3*e*r^2 := by
      have pp := hP ⟨0,hCountPos.trans_le hCountMono⟩ t (hWindow.symm ▸ ht)
      change |L 0 t - localAiryProfile k a b c 0 t| ≤ _ at pp
      have hh := pp.trans hError
      simp only [localAiryProfile, Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at hh
      let y := L 0 t + t^2 / Real.sqrt 2
      let z := L 0 t - (a*onScaleTime k^2 + b*onScaleTime k*t - c*t^2 - localAiryDepth c)
      have hId : Q t = y - z + localAiryDepth c := by
        dsimp [Q,y,z]
        ring
      rw [hId]
      calc
        _ ≤ |y-z| + |localAiryDepth c| := abs_add_le _ _
        _ ≤ (e*r^2 + e*r^2) + e*r^2 := by
          rw [abs_of_nonneg localAiryDepth_nonneg]
          exact add_le_add ((abs_sub _ _).trans (add_le_add (hTop' t ht) hh)) hD'
        _ = _ := by ring
    have hCurv := curvature_close_of_quadratic (u := a*onScaleTime k^2)
      (v := b*onScaleTime k) (c := c) (r := B*r) (e := 3*e*r^2)
      (by simpa [Q, onScaleInterval, neg_mul] using hQ) (mul_pos hB0 hr)
    have hCurv' : |c - 1 / Real.sqrt 2| ≤ 6*e/B^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hB0)).mpr
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
      calc
        |c - 1 / Real.sqrt 2| * B^2 * r^2 = |c - 1 / Real.sqrt 2| * (B*r)^2 := by ring
        _ ≤ 2*(3*e*r^2) := hCurv
        _ = 6*e*r^2 := by ring
    have hCoeff := hCont (by rw [Real.dist_eq]; exact hCurv'.trans_lt heτ : dist c (1 / Real.sqrt 2) < τ)
    rw [Real.dist_eq, localAiryDepth_reference] at hCoeff
    intro i t ht
    have hp' := (hP ⟨i.val,i.isLt.trans_le hCountMono⟩ t (hWindow.symm ▸ ht)).trans hError
    have hRank := rankPower_le hB0.le i.isLt
    change ((i.val:ℝ)+1)^(2/3:ℝ) ≤ H*r^2 at hRank
    have hRank0 : 0 ≤ ((i.val:ℝ)+1)^(2/3:ℝ) := by positivity
    have hCoeffRank : |(localAiryDepth c - airyRankConstant)*((i.val:ℝ)+1)^(2/3:ℝ)|
        ≤ δ/2*r^2 := by
      rw [abs_mul, abs_of_nonneg hRank0]
      calc
        _ ≤ (δ/(2*H))*(H*r^2) := mul_le_mul hCoeff.le hRank hRank0 (by positivity)
        _ = δ/2*r^2 := by field_simp
    have hId : L i.val t - airyReferenceHeight i.val t =
        (L i.val t - localAiryProfile k a b c i.val t) +
        Q t - (localAiryDepth c - airyRankConstant)*((i.val:ℝ)+1)^(2/3:ℝ) := by
      unfold localAiryProfile Q airyReferenceHeight airyRankConstant
      ring
    rw [hId]
    calc
      _ ≤ |(L i.val t - localAiryProfile k a b c i.val t) + Q t| +
          |(localAiryDepth c - airyRankConstant)*((i.val:ℝ)+1)^(2/3:ℝ)| := abs_sub _ _
      _ ≤ (e*r^2 + 3*e*r^2) + δ/2*r^2 :=
        add_le_add ((abs_add_le _ _).trans (add_le_add hp' (hQ t ht))) hCoeffRank
      _ ≤ δ*r^2 := by
        nlinarith only [mul_le_mul_of_nonneg_right heδ (sq_nonneg r)]
  calc
    μ (globalLawEvent n δ B)ᶜ ≤ μ (E ∩ topEvent (e*r^2) (onScaleInterval n B))ᶜ :=
      measure_mono (compl_subset_compl.mpr hGood)
    _ ≤ μ Eᶜ + μ (topEvent (e*r^2) (onScaleInterval n B))ᶜ := by
      rw [compl_inter]
      exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (3*ϖ) + ENNReal.ofReal ϖ := add_le_add hE hTop
    _ ≤ ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_add (by positivity) hϖ.1.le]
      exact ENNReal.ofReal_le_ofReal (by linarith only [hϖδ])

end

end AggarwalHuang

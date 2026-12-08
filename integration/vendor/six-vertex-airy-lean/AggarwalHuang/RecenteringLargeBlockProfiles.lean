import AggarwalHuang.RecenteringAirySandwichRigidity

/-!
# Deterministic rank and curvature estimates for Lemma 20.2
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

noncomputable section

/-- The rank-shift increment of the Airy classical locations.
These bounds follow from the difference-of-cubes factorization. -/
theorem twoThirdsPower_increment {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (2 / 3 : ℝ) * (y - x) * y ^ (-(1 / 3 : ℝ)) ≤
      y ^ (2 / 3 : ℝ) - x ^ (2 / 3 : ℝ) ∧
    y ^ (2 / 3 : ℝ) - x ^ (2 / 3 : ℝ) ≤ (y - x) * x ^ (-(1 / 3 : ℝ)) := by
  let a := y ^ (1 / 3 : ℝ)
  let b := x ^ (1 / 3 : ℝ)
  have hy := hx.trans_le hxy
  have ha : 0 < a := Real.rpow_pos_of_pos hy _
  have hb : 0 < b := Real.rpow_pos_of_pos hx _
  have hba : b ≤ a := Real.rpow_le_rpow hx.le hxy (by norm_num)
  have hPow (s : ℝ) (hs : 0 ≤ s) (k : ℕ) :
      (s ^ (1 / 3 : ℝ)) ^ k = s ^ ((1 / 3 : ℝ) * k) := by
    rw [Real.rpow_mul hs, Real.rpow_natCast]
  have hA3 : a ^ 3 = y := by unfold a; rw [hPow y hy.le]; norm_num
  have hB3 : b ^ 3 = x := by unfold b; rw [hPow x hx.le]; norm_num
  have hA2 : a ^ 2 = y ^ (2 / 3 : ℝ) := by unfold a; rw [hPow y hy.le]; norm_num
  have hB2 : b ^ 2 = x ^ (2 / 3 : ℝ) := by unfold b; rw [hPow x hx.le]; norm_num
  rw [Real.rpow_neg hy.le, Real.rpow_neg hx.le]
  change _ * (y - x) * a⁻¹ ≤ _ ∧ _ ≤ (y - x) * b⁻¹
  rw [← hA2, ← hB2, ← hA3, ← hB3, ← div_eq_mul_inv, ← div_eq_mul_inv]
  constructor
  · apply (div_le_iff₀ ha).mpr
    have h := mul_nonneg (sq_nonneg (a-b)) (by linarith : 0 ≤ a + 2*b)
    nlinarith only [h]
  · apply (le_div_iff₀ hb).mpr
    have h := mul_nonneg (sub_nonneg.mpr hba) (sq_nonneg a)
    nlinarith only [h]

/-- Uniform lower bound for the rank shift in (20.19). -/
theorem twoThirdsPower_increment_rank {x s : ℝ} (hx : 1 ≤ x) (hs : 1 ≤ s) :
    (1 / 2 : ℝ) * s ^ (2 / 3 : ℝ) * x ^ (-(1 / 3 : ℝ)) ≤
      (x + s) ^ (2 / 3 : ℝ) - x ^ (2 / 3 : ℝ) := by
  have hx0 := zero_lt_one.trans_le hx
  have hs0 := zero_lt_one.trans_le hs
  have hxy : x ≤ x + s := le_add_of_nonneg_right hs0.le
  have hBase : x + s ≤ (2 * s) * x := by
    have h1 := mul_nonneg (sub_nonneg.mpr hx) hs0.le
    have h2 := mul_nonneg (sub_nonneg.mpr hs) hx0.le
    nlinarith only [h1,h2]
  have hDec := Real.rpow_le_rpow_of_nonpos (hx0.trans_le hxy) hBase
    (by norm_num : -(1 / 3 : ℝ) ≤ 0)
  rw [Real.mul_rpow (by positivity) hx0.le, Real.mul_rpow (by norm_num) hs0.le] at hDec
  have hConst : (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have hs' := Real.rpow_le_rpow (show (0 : ℝ) ≤ (3 / 4) ^ (3 : ℕ) by positivity)
      (show ((3 / 4 : ℝ) ^ (3 : ℕ)) ≤ (2 : ℝ)⁻¹ by norm_num)
      (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 4), ← Real.rpow_neg_one,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hs'
    norm_num at hs' ⊢
    exact hs'
  have hmul := mul_le_mul_of_nonneg_right hConst
    (mul_nonneg (Real.rpow_nonneg hs0.le (-(1 / 3 : ℝ))) (Real.rpow_nonneg hx0.le (-(1 / 3 : ℝ))))
  have hNew : (3 / 4 : ℝ) * (s ^ (-(1 / 3 : ℝ)) * x ^ (-(1 / 3 : ℝ))) ≤
      (x+s) ^ (-(1 / 3 : ℝ)) :=
    (hmul.trans_eq (by ring)).trans hDec
  have h := mul_le_mul_of_nonneg_left hNew (show 0 ≤ (2 / 3 : ℝ) * s by positivity)
  have hEq : (2 / 3 : ℝ) * s * ((3 / 4 : ℝ) * (s ^ (-(1 / 3 : ℝ)) * x ^ (-(1 / 3 : ℝ)))) =
      (1 / 2 : ℝ) * s ^ (2 / 3 : ℝ) * x ^ (-(1 / 3 : ℝ)) := by
    have he : s * s ^ (-(1 / 3 : ℝ)) = s ^ (2 / 3 : ℝ) := by
      nth_rw 1 [← Real.rpow_one s]
      rw [← Real.rpow_add hs0]
      norm_num
    calc
      _ = (1 / 2 : ℝ) * (s * s ^ (-(1 / 3 : ℝ))) * x ^ (-(1 / 3 : ℝ)) := by ring
      _ = _ := by rw [he]
  rw [hEq] at h
  exact h.trans (by simpa only [add_sub_cancel_left] using (twoThirdsPower_increment hx0 hxy).1)

/-- The depth change on moving a rank by at most the index displacement. -/
theorem twoThirdsPower_rank_displacement {x s : ℝ} (hx : 0 < x) (hs : 0 ≤ s) :
    (x+s) ^ (2 / 3 : ℝ) - x ^ (2 / 3 : ℝ) ≤ s * x ^ (-(1 / 3 : ℝ)) := by
  simpa only [add_sub_cancel_left] using
    (twoThirdsPower_increment hx (le_add_of_nonneg_right hs)).2

/-- The shift in the line index used in (20.15). -/
def prop20DepthIndexShift (n : ℕ) : ℕ := ⌊prop20Size n ^ (1 / 50 : ℝ)⌋₊

/-- The small curvature change in (20.14), for the large block's floor. -/
def prop20DepthCurvaturePerturbation (n : ℕ) : ℝ := (prop20Size n)⁻¹

/-- The common height translation in (20.15). -/
def prop20DepthVerticalShift (n : ℕ) : ℝ := (prop20Size n) ^ (-(1 / 4 : ℝ))

theorem eventually_prop20DepthIndexShift_ge (h : ℝ) :
    ∀ᶠ n in atTop, h ≤ (prop20DepthIndexShift n : ℝ) := by
  have hLim := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 50)).comp tendsto_prop20Size
  filter_upwards [hLim.eventually_ge_atTop (h + 1)] with n hn
  have hf := Nat.lt_floor_add_one (prop20Size n ^ (1 / 50 : ℝ))
  change h + 1 ≤ prop20Size n ^ (1 / 50 : ℝ) at hn
  unfold prop20DepthIndexShift
  linarith only [hn, hf]

theorem eventually_prop20DepthIndexShift_le_smallRank :
    ∀ᶠ n in atTop, (prop20DepthIndexShift n : ℝ) ≤ (prop20SmallRank n : ℝ) / 2 := by
  have hLim := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6 - 1 / 50)).comp tendsto_prop20Size
  filter_upwards [hLim.eventually_ge_atTop 2] with n hn
  let x := prop20Size n
  have hx : 0 < x := by unfold x prop20Size; positivity
  have h := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hx.le (1 / 50 : ℝ))
  change 2 * x ^ (1 / 50 : ℝ) ≤ x ^ ((1 / 6 : ℝ) - 1 / 50) * x ^ (1 / 50 : ℝ) at h
  rw [← Real.rpow_add hx, sub_add_cancel] at h
  unfold prop20DepthIndexShift
  have hf := Nat.floor_le (Real.rpow_nonneg hx.le (1 / 50 : ℝ))
  linarith only [h, hf, (prop20SmallRank_bounds n).1]


theorem airyRankConstant_pos : 0 < airyRankConstant := by
  unfold airyRankConstant
  positivity

private theorem eventually_prop20DepthLog_bound :
    ∀ᶠ n in atTop, 2 * (Real.log (prop20Size n)) ^ (3 : ℕ) ≤
      airyRankConstant / 2 * (prop20DepthIndexShift n : ℝ) ^ (2 / 3 : ℝ) := by
  have hR : 0 < airyRankConstant / 8 := div_pos airyRankConstant_pos (by norm_num)
  have h := (isLittleO_log_rpow_rpow_atTop (s := 1 / 75) 3 (by norm_num)).bound hR
  have hAt := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 50)).comp tendsto_prop20Size
  filter_upwards [tendsto_prop20Size.eventually h, hAt.eventually_ge_atTop 2] with n hl hn
  let x := prop20Size n
  let y := x ^ (1 / 50 : ℝ)
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hy : 2 ≤ y := hn
  have hFloor : y ≤ 2 * (prop20DepthIndexShift n : ℝ) := by
    have hf := Nat.lt_floor_add_one y
    unfold prop20DepthIndexShift
    change y ≤ 2 * (⌊y⌋₊ : ℝ)
    linarith only [hf, hy]
  have hPow := Real.rpow_le_rpow (show 0 ≤ y by linarith) hFloor
    (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hs : 0 ≤ (prop20DepthIndexShift n : ℝ) := Nat.cast_nonneg _
  rw [Real.mul_rpow (by norm_num) hs] at hPow
  have hyPow : y ^ (2 / 3 : ℝ) = x ^ (1 / 75 : ℝ) := by
    unfold y
    rw [← Real.rpow_mul hxp.le]
    norm_num
  have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (2 / 3 : ℝ) ≤ 1)
  rw [hyPow] at hPow
  have hPow' := hPow.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hs _))
  change ‖Real.log x ^ (3 : ℝ)‖ ≤ airyRankConstant / 8 * ‖x ^ (1 / 75 : ℝ)‖ at hl
  rw [show Real.log x ^ (3 : ℝ) = Real.log x ^ (3 : ℕ) by
      rw [← Real.rpow_natCast (Real.log x) 3]; norm_num,
    Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hx) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hxp.le _)] at hl
  have hh := mul_le_mul_of_nonneg_left hPow' (show 0 ≤ airyRankConstant / 8 by positivity)
  linarith only [hl, hh]

private theorem depth_curvature_bound {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1 / 2) :
    1 - 4*d ≤ (1-d)^3 ∧ (1+d)^3 ≤ 1 + 5*d := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hd') (sq_nonneg d)
  have h₂ : d^2 ≤ d/2 := by nlinarith only [mul_nonneg hd (sub_nonneg.mpr hd')]
  constructor <;> nlinarith only [hd, h₁, h₂, sq_nonneg d]

private theorem eventually_prop20DepthHeight_absorbs :
    ∀ᶠ n in atTop, 5 * prop20DepthCurvaturePerturbation n * prop20Radius n ^ 2 / Real.sqrt 2 ≤
      prop20DepthVerticalShift n := by
  have h := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 12 by norm_num)).comp tendsto_prop20Size
  filter_upwards [h.eventually_ge_atTop (5 / Real.sqrt 2)] with n hn
  let x := prop20Size n
  have hx : 0 < x := by unfold x prop20Size; positivity
  change 5 / Real.sqrt 2 ≤ x ^ (1 / 12 : ℝ) at hn
  have he : x⁻¹ * (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ) = x ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
    norm_num
  change 5 * x⁻¹ * (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ) / Real.sqrt 2 ≤ x ^ (-(1 / 4 : ℝ))
  rw [mul_assoc, he]
  have hMul := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hx.le (-(1 / 3 : ℝ)))
  rw [← Real.rpow_add hx, show (1 / 12 : ℝ) + -(1 / 3) = -(1 / 4) by norm_num] at hMul
  calc
    _ = 5 / Real.sqrt 2 * x ^ (-(1 / 3 : ℝ)) := by ring
    _ ≤ _ := hMul

/-- The endpoint profiles in (20.19) are ordered for the lower and upper
comparison rank shifts. The same estimate covers all prescribed ranks. -/
theorem eventually_prop20Depth_endpoint_order :
    ∀ᶠ n in atTop, ∀ (i : ℕ) (t z lo hi : ℝ), t^2 ≤ prop20Radius n^2 →
      let s := prop20DepthIndexShift n
      let d := prop20DepthCurvaturePerturbation n
      let c := prop20DepthVerticalShift n
      (|z - airyReferenceHeight i t| ≤ prop20SandwichEndpointError n i →
        |lo - (curvedAiryReferenceHeight (1-d) (i+s) t - c)| ≤ prop20SandwichEndpointError n (i+s) →
        lo ≤ z) ∧
      (|z - airyReferenceHeight (i+s) t| ≤ prop20SandwichEndpointError n (i+s) →
        |hi - (curvedAiryReferenceHeight (1+d) i t + c)| ≤ prop20SandwichEndpointError n i →
        z ≤ hi) := by
  filter_upwards [eventually_prop20DepthIndexShift_ge 1, eventually_prop20DepthLog_bound,
    eventually_prop20DepthHeight_absorbs, tendsto_prop20Size.eventually_ge_atTop 2]
    with n hn hLog hHeight hx i t z lo hi ht
  let s := prop20DepthIndexShift n
  let d := prop20DepthCurvaturePerturbation n
  let c := prop20DepthVerticalShift n
  let j : ℝ := (i : ℝ) + 1
  let J : ℝ := j + (s : ℝ)
  let R := airyRankConstant
  have hx0 : 0 < prop20Size n := by linarith
  have hd : 0 ≤ d := inv_nonneg.mpr hx0.le
  have hd' : d ≤ 1 / 2 := by
    unfold d prop20DepthCurvaturePerturbation
    rw [← one_div]
    exact (div_le_iff₀ hx0).mpr (by linarith)
  have hs : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
  have hj : 1 ≤ j := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hjp : 0 < j := zero_lt_one.trans_le hj
  have hJ : j ≤ J := le_add_of_nonneg_right hs
  have hRank := mul_le_mul_of_nonneg_left (twoThirdsPower_increment_rank hj hn)
    airyRankConstant_nonneg
  have hBound := mul_le_mul_of_nonneg_right hLog (Real.rpow_nonneg hjp.le (-(1 / 3 : ℝ)))
  have hE₁ : prop20SandwichEndpointError n (i+s) ≤ prop20SandwichEndpointError n i := by
    have h := Real.rpow_le_rpow_of_nonpos hjp hJ (by norm_num : -(1 / 3 : ℝ) ≤ 0)
    have hJ' : ((i + s : ℕ) : ℝ) + 1 = J := by push_cast; unfold J j; ring
    unfold prop20SandwichEndpointError
    rw [hJ']
    exact mul_le_mul_of_nonneg_left h (pow_nonneg (Real.log_nonneg (by linarith)) _)
  have hRanks : 2 * prop20SandwichEndpointError n i ≤ R * (J ^ (2 / 3 : ℝ) - j ^ (2 / 3 : ℝ)) := by
    change _ ≤ R * (J ^ (2 / 3 : ℝ) - j ^ (2 / 3 : ℝ)) at hRank
    change 2 * ((Real.log (prop20Size n)) ^ (3 : ℕ) * j ^ (-(1 / 3 : ℝ))) ≤ _
    calc
      _ = (2 * (Real.log (prop20Size n)) ^ (3 : ℕ)) * j ^ (-(1 / 3 : ℝ)) := by ring
      _ ≤ _ := hBound
      _ = airyRankConstant * ((1 / 2 : ℝ) * (prop20DepthIndexShift n : ℝ) ^
          (2 / 3 : ℝ) * j ^ (-(1 / 3 : ℝ))) := by ring
      _ ≤ _ := hRank
  have ht' : 0 ≤ t^2 := sq_nonneg t
  have hHz : (5 : ℝ) * d * t^2 / Real.sqrt 2 ≤ c :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (mul_nonneg (by norm_num) hd))
      (Real.sqrt_nonneg _)).trans hHeight
  have hHz' : (4 : ℝ) * d * t^2 / Real.sqrt 2 ≤ c := by
    apply le_trans _ hHz
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    nlinarith only [mul_nonneg hd ht']
  have hCurvL := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (depth_curvature_bound hd hd').1 ht') (Real.sqrt_nonneg 2)
  have hCurvU := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (depth_curvature_bound hd hd').2 ht') (Real.sqrt_nonneg 2)
  have hInvL : 1 ≤ (1-d)⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ (by linarith : 0 < 1-d)).mpr (by linarith)
  have hInvU : (1+d)⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_iff₀ (by linarith : 0 < 1+d)).mpr (by linarith)
  have hDepthL := mul_le_mul_of_nonneg_right hInvL
    (mul_nonneg airyRankConstant_nonneg (Real.rpow_nonneg (hjp.le.trans hJ) (2 / 3 : ℝ)))
  have hDepthU := mul_le_mul_of_nonneg_right hInvU
    (mul_nonneg airyRankConstant_nonneg (Real.rpow_nonneg hjp.le (2 / 3 : ℝ)))
  have hJ' : ((i + s : ℕ) : ℝ) + 1 = J := by push_cast; unfold J j; ring
  dsimp only
  constructor
  · intro hz hlo
    have hz' := (abs_le.mp hz).1
    have hlo' := (abs_le.mp hlo).2
    unfold airyReferenceHeight at hz'
    unfold curvedAiryReferenceHeight at hlo'
    rw [hJ'] at hlo'
    simp only [one_mul] at hDepthL
    have hC : (1 - 4*d) * t^2 / Real.sqrt 2 = t^2 / Real.sqrt 2 - 4*d*t^2/Real.sqrt 2 := by ring
    rw [hC] at hCurvL
    have hX : R * (J ^ (2 / 3 : ℝ) - j ^ (2 / 3 : ℝ)) =
        R * J ^ (2 / 3 : ℝ) - R * j ^ (2 / 3 : ℝ) := by ring
    rw [hX] at hRanks
    have hz'' : -(t^2 / Real.sqrt 2) - R * j ^ (2 / 3 : ℝ) - z ≤ prop20SandwichEndpointError n i := by
      unfold R airyRankConstant
      unfold j
      linarith only [hz']
    linarith only [hz'', hlo', hCurvL, hDepthL, hHz', hRanks, hE₁]
  · intro hz hhi
    have hz' := (abs_le.mp hz).2
    have hhi' := (abs_le.mp hhi).1
    unfold airyReferenceHeight at hz'
    unfold curvedAiryReferenceHeight at hhi'
    rw [hJ'] at hz'
    simp only [one_mul] at hDepthU
    have hC : (1 + 5*d) * t^2 / Real.sqrt 2 = t^2 / Real.sqrt 2 + 5*d*t^2/Real.sqrt 2 := by ring
    rw [hC] at hCurvU
    have hX : R * (J ^ (2 / 3 : ℝ) - j ^ (2 / 3 : ℝ)) =
        R * J ^ (2 / 3 : ℝ) - R * j ^ (2 / 3 : ℝ) := by ring
    rw [hX] at hRanks
    have hz'' : z - (-(t^2 / Real.sqrt 2) - R * J ^ (2 / 3 : ℝ)) ≤
        prop20SandwichEndpointError n (i+s) := by
      unfold R airyRankConstant
      linarith only [hz']
    linarith only [hz'', hhi', hCurvU, hDepthU, hHz, hRanks, hE₁]


private theorem eventually_prop20Depth_rank9_dominates :
    ∀ᶠ n in atTop, prop20Size n ^ (8 : ℕ) +
      6 * prop20Radius n ^ 2 / Real.sqrt 2 + 2 * (Real.log (prop20Size n)) ^ (3 : ℕ) ≤
      airyRankConstant / 2 * prop20Size n ^ (9 : ℕ) := by
  have hL := (isLittleO_log_rpow_rpow_atTop (s := 8) 3 (by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
  have h := tendsto_prop20Size.eventually_ge_atTop ((3 + 6 / Real.sqrt 2) / (airyRankConstant / 2))
  filter_upwards [tendsto_prop20Size.eventually hL, h] with n hLog hn
  let x := prop20Size n
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hpx : 0 < x := zero_lt_one.trans_le hx
  change ‖Real.log x ^ (3 : ℝ)‖ ≤ 1 * ‖x ^ (8 : ℝ)‖ at hLog
  rw [show Real.log x ^ (3 : ℝ) = Real.log x ^ (3 : ℕ) by
    rw [← Real.rpow_natCast (Real.log x) 3]; norm_num,
    show x ^ (8 : ℝ) = x ^ (8 : ℕ) by rw [← Real.rpow_natCast x 8]; norm_num,
    Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hx) _),
    Real.norm_of_nonneg (pow_nonneg hpx.le _), one_mul] at hLog
  have hT : prop20Radius n ^ 2 ≤ x ^ (8 : ℕ) := by
    change (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ) ≤ _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpx.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hT' := mul_le_mul_of_nonneg_left hT (show 0 ≤ 6 / Real.sqrt 2 by positivity)
  have hC : 3 + 6 / Real.sqrt 2 ≤ (airyRankConstant / 2) * x := by
    have hR := (div_le_iff₀ (show 0 < airyRankConstant / 2 by exact div_pos airyRankConstant_pos (by norm_num))).mp hn
    exact hR.trans_eq (mul_comm _ _)
  have hC' := mul_le_mul_of_nonneg_right hC (pow_nonneg hpx.le 8)
  have hE : (airyRankConstant / 2 * x) * x ^ (8 : ℕ) =
      airyRankConstant / 2 * x ^ (9 : ℕ) := by ring
  rw [hE] at hC'
  have h1 : (6 / Real.sqrt 2) * (prop20Radius n)^2 = 6 * (prop20Radius n)^2 / Real.sqrt 2 := by ring
  have h2 : (3 + 6 / Real.sqrt 2) * x ^ (8 : ℕ) =
      3 * x ^ (8 : ℕ) + (6 / Real.sqrt 2) * x ^ (8 : ℕ) := by ring
  rw [h1] at hT'
  rw [h2] at hC'
  linarith only [hLog, hT', hC']

set_option maxHeartbeats 950000 in
/-- Bottom wall ordering in (20.19). The perturbation in the Airy rank
depth is at least of order n^9 and absorbs the given n^8 floor error. -/
theorem eventually_prop20Depth_floor_order :
    ∀ᶠ n in atTop, ∀ (t z lo hi endpoint : ℝ), t^2 ≤ prop20Radius n^2 →
      let m := prop20Bottom n
      let s := prop20DepthIndexShift n
      let d := prop20DepthCurvaturePerturbation n
      let c := prop20DepthVerticalShift n
      |endpoint - airyReferenceHeight m (-prop20Radius n)| ≤ prop20SandwichEndpointError n m →
      |z - endpoint| ≤ prop20FloorTolerance n →
      |lo - (curvedAiryReferenceHeight (1-d) (m+1+s) t - c)| ≤ prop20SandwichEndpointError n (m+1+s) →
      |hi - (curvedAiryReferenceHeight (1+d) (m+1-s) t + c)| ≤ prop20SandwichEndpointError n (m+1-s) →
      lo ≤ z ∧ z ≤ hi := by
  filter_upwards [tendsto_prop20Size.eventually_ge_atTop 2, eventually_prop20Depth_rank9_dominates,
    eventually_prop20DepthIndexShift_ge 1] with n hn hDom hS t z lo hi y ht
  dsimp only
  intro hy hz hLow hHigh
  let x := prop20Size n
  let m := prop20Bottom n
  let s := prop20DepthIndexShift n
  let d := prop20DepthCurvaturePerturbation n
  let c := prop20DepthVerticalShift n
  let T := prop20Radius n
  let R := airyRankConstant
  let D := R * x ^ (10 : ℕ)
  have hx : 0 < x := by unfold x; linarith
  have hd : 0 ≤ d := inv_nonneg.mpr hx.le
  have hdp : 0 < 1-d := by
    change 0 < 1 - x⁻¹
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by unfold x; linarith))
  have hd' : d ≤ 1 / 2 := by
    change x⁻¹ ≤ 1 / 2
    rw [← one_div]
    exact (div_le_iff₀ hx).mpr (by unfold x; linarith)
  have hdp' : 0 < 1+d := by linarith
  have hs : 1 ≤ s := by unfold s; exact_mod_cast hS
  have hM : m + 1 = (n+1)^15 := by
    unfold m prop20Bottom
    exact Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
  have hRank : (m : ℝ) + 1 = x ^ (15 : ℕ) := by
    change (m : ℝ) + 1 = ((n : ℝ) + 1) ^ (15 : ℕ)
    exact_mod_cast hM
  have hRankDepth : R * ((m : ℝ) + 1) ^ (2 / 3 : ℝ) = D := by
    dsimp only [D]
    rw [hRank, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  have hD : 0 ≤ D := mul_nonneg airyRankConstant_nonneg (pow_nonneg hx.le _)
  have hRate : (d/2) * D = R / 2 * x ^ (9 : ℕ) := by
    change (x⁻¹/2)*(R*x^10) = R/2*x^9
    field_simp [hx.ne']
  have hE (i : ℕ) : prop20SandwichEndpointError n i ≤ (Real.log x) ^ (3 : ℕ) := by
    unfold prop20SandwichEndpointError
    apply mul_le_of_le_one_right (pow_nonneg (Real.log_nonneg (by linarith only [hn])) _)
    rw [Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg i)) (by norm_num))
  have hloinv : 1 + d ≤ (1-d)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hdp).mpr
    nlinarith only [sq_nonneg d]
  have hhiinv : (1+d)⁻¹ ≤ 1 - d/2 := by
    rw [← one_div]
    apply (div_le_iff₀ hdp').mpr
    have hprod := mul_nonneg hd (sub_nonneg.mpr hd')
    nlinarith only [hprod,hd]
  have hloPow : R * ((m + 1 + s : ℕ) + 1 : ℝ) ^ (2 / 3 : ℝ) ≥ D := by
    rw [← hRankDepth]
    apply mul_le_mul_of_nonneg_left _ airyRankConstant_nonneg
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    apply add_le_add_left _ 1
    exact_mod_cast (show m ≤ m + 1 + s by omega)
  have hhiPow : R * ((m + 1 - s : ℕ) + 1 : ℝ) ^ (2 / 3 : ℝ) ≤ D := by
    rw [← hRankDepth]
    apply mul_le_mul_of_nonneg_left _ airyRankConstant_nonneg
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    apply add_le_add_left _ 1
    exact_mod_cast (show m + 1 - s ≤ m by omega)
  have hDepthLow : (1+d) * D ≤ (1-d)⁻¹ * (R * ((m + 1 + s : ℕ) + 1 : ℝ) ^ (2 / 3 : ℝ)) :=
    mul_le_mul hloinv hloPow hD (inv_nonneg.mpr hdp.le)
  have hDepthHigh : (1+d)⁻¹ * (R * ((m + 1 - s : ℕ) + 1 : ℝ) ^ (2 / 3 : ℝ)) ≤ (1-d/2) * D :=
    mul_le_mul hhiinv hhiPow (mul_nonneg airyRankConstant_nonneg (Real.rpow_nonneg (by positivity) _))
      (by linarith)
  have hCurv : (1+d)^3 * t^2 / Real.sqrt 2 ≤ 5 * T^2 / Real.sqrt 2 := by
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg 2)
    have ha : (1+d)^3 ≤ 5 := ((depth_curvature_bound hd hd').2).trans (by linarith)
    exact mul_le_mul ha ht (sq_nonneg _) (by norm_num)
  have hCurvLow : 0 ≤ (1-d)^3 * t^2 / Real.sqrt 2 :=
    div_nonneg (mul_nonneg (pow_nonneg hdp.le _) (sq_nonneg _)) (Real.sqrt_nonneg 2)
  have hc : 0 ≤ c := Real.rpow_nonneg hx.le _
  have hTT : 0 ≤ T^2 / Real.sqrt 2 := div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have hHalf : 0 ≤ (d/2)*D := mul_nonneg (by positivity) hD
  have hDom' : x ^ (8 : ℕ) + 6 * T ^ 2 / Real.sqrt 2 + 2 * Real.log x ^ (3 : ℕ) ≤ (d/2)*D := by
    rw [hRate]
    exact hDom
  have hy' := abs_le.mp hy
  have hz' := abs_le.mp hz
  have hlo := (abs_le.mp hLow).2
  have hhi := (abs_le.mp hHigh).1
  rw [airyReferenceHeight_neg] at hy'
  have hyLo : -(T^2 / Real.sqrt 2) - D - prop20SandwichEndpointError n m ≤ y := by
    have h' := hy'.1
    change -prop20SandwichEndpointError n m ≤ y - airyReferenceHeight m T at h'
    rw [← curvedAiryReferenceHeight_one] at h'
    simp only [curvedAiryReferenceHeight, one_pow, one_mul, inv_one] at h'
    change -_ ≤ y - (-(T^2/Real.sqrt 2) - R*((m:ℝ)+1)^(2/3:ℝ)) at h'
    rw [hRankDepth] at h'
    linarith only [h']
  have hyHi : y ≤ -(T^2 / Real.sqrt 2) - D + prop20SandwichEndpointError n m := by
    have h' := hy'.2
    change y - airyReferenceHeight m T ≤ prop20SandwichEndpointError n m at h'
    rw [← curvedAiryReferenceHeight_one] at h'
    simp only [curvedAiryReferenceHeight, one_pow, one_mul, inv_one] at h'
    change y - (-(T^2/Real.sqrt 2) - R*((m:ℝ)+1)^(2/3:ℝ)) ≤ _ at h'
    rw [hRankDepth] at h'
    linarith only [h']
  have hZL : -(x ^ (8 : ℕ)) ≤ z-y := hz'.1
  have hZH : z-y ≤ x ^ (8 : ℕ) := hz'.2
  change lo - (-( (1-d)^3*t^2/Real.sqrt 2) -
    (1-d)⁻¹*(R*((m+1+s : ℕ)+1:ℝ)^(2/3:ℝ)) - c) ≤ prop20SandwichEndpointError n (m+1+s) at hlo
  change -prop20SandwichEndpointError n (m+1-s) ≤ hi - (-( (1+d)^3*t^2/Real.sqrt 2) -
    (1+d)⁻¹*(R*((m+1-s : ℕ)+1:ℝ)^(2/3:ℝ)) + c) at hhi
  have hDL : (1+d)*D = D + 2*((d/2)*D) := by ring
  have hDH : (1-d/2)*D = D - (d/2)*D := by ring
  have hT6 : 6*T^2/Real.sqrt 2 = 5*T^2/Real.sqrt 2 + T^2/Real.sqrt 2 := by ring
  rw [hDL] at hDepthLow
  rw [hDH] at hDepthHigh
  rw [hT6] at hDom'
  have hFive : 5*T^2/Real.sqrt 2 = 5 * (T^2/Real.sqrt 2) := by ring
  rw [hFive] at hCurv hDom'
  have heM := hE m
  have heL := hE (m+1+s)
  have heU := hE (m+1-s)
  exact ⟨by linarith only [hlo, hyLo, hZL, hCurvLow, hDepthLow, hDom', heM, heL, hTT, hc, hHalf],
    by linarith only [hhi, hyHi, hZH, hCurv, hDepthHigh, hDom', heM, heU, hTT, hc]⟩


theorem eventually_prop20Depth_parameters :
    ∀ᶠ n in atTop,
      1 ≤ prop20DepthIndexShift n ∧
      prop20DepthIndexShift n ≤ prop20SmallBottom n + 1 ∧
      prop20SmallBottom n + 1 ≤ prop20Bottom n ∧
      (prop20Bottom n + 2 + prop20DepthIndexShift n : ℕ) ≤ 3 * (n+1)^15 := by
  filter_upwards [eventually_prop20DepthIndexShift_ge 1, eventually_prop20DepthIndexShift_le_smallRank,
    eventually_prop20SmallBottom_lt, eventually_prop20_smallRank_ge 2] with n hS hS' hK hR
  have hS₁ : 1 ≤ prop20DepthIndexShift n := by exact_mod_cast hS
  have hS₂ : 2 * prop20DepthIndexShift n ≤ prop20SmallRank n := by
    have h' : (2 : ℝ) * (prop20DepthIndexShift n : ℝ) ≤ (prop20SmallRank n : ℝ) := by linarith only [hS']
    exact_mod_cast h'
  have hM : prop20Bottom n + 1 = (n+1)^15 := by
    unfold prop20Bottom
    exact Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
  have h1 : prop20DepthIndexShift n ≤ prop20SmallBottom n + 1 := by
    unfold prop20SmallBottom
    omega
  omega

private theorem eventually_prop20Depth_scaled_error :
    ∀ᶠ n in atTop,
      let x := prop20Size n
      let K := (prop20SmallRank n : ℝ)
      let a := (prop20DepthIndexShift n : ℝ)
      let D := prop20DepthCurvaturePerturbation n
      let c := prop20DepthVerticalShift n
      let T := prop20Radius n
      5*D*T^2 / Real.sqrt 2 +
        airyRankConstant*(2*D*(3*x^(1/9 : ℝ)) +
          a * (2*K^(-(1/3 : ℝ)))) + c +
        (Real.log x)^3 * (2*K^(-(1/3 : ℝ))) ≤ prop20SmallFloorError n := by
  let C := 5 / Real.sqrt 2 + 8*airyRankConstant + 2
  have hX : Tendsto (fun n => prop20Size n^(1/180 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_prop20Size
  have hLog := (isLittleO_log_rpow_rpow_atTop (s := 1/50) 3 (by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hX.eventually_ge_atTop (2*(C+1)), tendsto_prop20Size.eventually hLog] with n hBig hL
  dsimp only
  let x := prop20Size n
  let K := (prop20SmallRank n : ℝ)
  let a := (prop20DepthIndexShift n : ℝ)
  let D := prop20DepthCurvaturePerturbation n
  let c := prop20DepthVerticalShift n
  let T := prop20Radius n
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hD : D = x ^ (-(1 : ℝ)) := (Real.rpow_neg_one x).symm
  have hT : T^2 = x^(2/3 : ℝ) := by
    change (x^(1/3:ℝ)) ^ (2:ℕ) = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    norm_num
  have hA : a ≤ x^(1/50 : ℝ) := Nat.floor_le (Real.rpow_nonneg hp.le _)
  have hAn : 0 ≤ a := Nat.cast_nonneg _
  have hK := (prop20SmallRank_bounds n)
  have hKp : 0 < K := (Real.rpow_pos_of_pos hp _).trans_le hK.1
  have hKlow : K ^ (-(1/3 : ℝ)) ≤ x^(-(1/18 : ℝ)) := by
    rw [show -(1/18:ℝ) = (1/6)*(-(1/3)) by norm_num, Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hp _) hK.1 (by norm_num)
  have hTarget : (1/2:ℝ)*x^(-(1/180:ℝ)) ≤ prop20SmallFloorError n := by
    have h := Real.rpow_le_rpow_of_nonpos hKp hK.2 (by norm_num : -(1/30:ℝ) ≤ 0)
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hp.le _), ← Real.rpow_mul hp.le] at h
    have ht : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1/30 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    unfold prop20SmallFloorError
    refine (mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hp.le _)).trans ?_
    convert h using 2; norm_num
  change ‖Real.log x ^ (3 : ℝ)‖ ≤ (1 : ℝ) * ‖x^(1/50:ℝ)‖ at hL
  rw [show Real.log x ^ (3 : ℝ) = Real.log x ^ (3 : ℕ) by rw [← Real.rpow_natCast (Real.log x) 3]; norm_num,
    Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hx) _), Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),
    one_mul] at hL
  let p := x ^ (-(1/90 : ℝ))
  have hPow (a : ℝ) (ha : a ≤ -(1/90 : ℝ)) : x^a ≤ p :=
    Real.rpow_le_rpow_of_exponent_le hx ha
  have hPN : 0 ≤ p := Real.rpow_nonneg hp.le _
  have hdt : D*T^2 ≤ p := by
    rw [hD, hT, ← Real.rpow_add hp]
    exact hPow _ (by norm_num)
  have hdP : D*x^(1/9:ℝ) ≤ p := by
    rw [hD, ← Real.rpow_add hp]
    exact hPow _ (by norm_num)
  have hAK : a*K^(-(1/3 : ℝ)) ≤ p := by
    calc
      _ ≤ x^(1/50:ℝ)*x^(-(1/18:ℝ)) :=
        mul_le_mul hA hKlow (Real.rpow_nonneg hKp.le _) (Real.rpow_nonneg hp.le _)
      _ = x^((1/50:ℝ)-(1/18)) := by rw [sub_eq_add_neg, Real.rpow_add hp]
      _ ≤ p := hPow _ (by norm_num)
  have hLK : (Real.log x)^3 * (K^(-(1/3 : ℝ))) ≤ p := by
    calc
      _ ≤ x^(1/50:ℝ)*x^(-(1/18:ℝ)) :=
        mul_le_mul hL hKlow (Real.rpow_nonneg hKp.le _) (Real.rpow_nonneg hp.le _)
      _ = x^((1/50:ℝ)-(1/18)) := by rw [sub_eq_add_neg, Real.rpow_add hp]
      _ ≤ p := hPow _ (by norm_num)
  have hc : c ≤ p := hPow _ (by norm_num)
  have hTimes := mul_le_mul_of_nonneg_left hdt (show 0 ≤ 5 / Real.sqrt 2 by positivity)
  have hRank := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hdP (by norm_num : (0:ℝ)≤6))
    (mul_le_mul_of_nonneg_left hAK (by norm_num : (0:ℝ)≤2))) airyRankConstant_nonneg
  have hLg := mul_le_mul_of_nonneg_left hLK (by norm_num : (0:ℝ)≤2)
  have hTotal : 5*D*T^2 / Real.sqrt 2 +
        airyRankConstant*(2*D*(3*x^(1/9 : ℝ)) +
          a * (2*K^(-(1/3 : ℝ)))) + c +
        (Real.log x)^3 * (2*K^(-(1/3 : ℝ))) ≤ (C+1)*p := by
    unfold C
    convert add_le_add (add_le_add (add_le_add hTimes hRank) hc) hLg using 1 <;> ring
  have hCX : (C+1)*p ≤ (1/2:ℝ)*x^(-(1/180:ℝ)) := by
    have hBig₂ : C+1 ≤ (1/2:ℝ)*x^(1/180 : ℝ) := by
      change 2*(C+1) ≤ x^(1/180:ℝ) at hBig
      linarith only [hBig]
    have h := mul_le_mul_of_nonneg_right hBig₂ hPN
    unfold p at h
    rw [mul_assoc, ← Real.rpow_add hp, show (1/180:ℝ) + -(1/90) = -(1/180) by norm_num] at h
    exact h
  exact hTotal.trans (hCX.trans hTarget)


def prop20DepthScale (lower : Bool) (n : ℕ) : ℝ :=
  if lower then 1 - prop20DepthCurvaturePerturbation n else 1 + prop20DepthCurvaturePerturbation n

def prop20DepthShift (lower : Bool) (n : ℕ) : ℝ :=
  if lower then -prop20DepthVerticalShift n else prop20DepthVerticalShift n

def prop20DepthComparisonRank (lower : Bool) (n : ℕ) : ℕ :=
  if lower then prop20SmallBottom n + 1 + prop20DepthIndexShift n
  else prop20SmallBottom n + 1 - prop20DepthIndexShift n

private theorem depth_perturbation_bounds {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/2) (lower : Bool) :
    let q := if lower then 1-d else 1+d
    q ∈ Icc (1/2 : ℝ) 2 ∧ |q^3-1| ≤ 5*d ∧ |q⁻¹-1| ≤ 2*d := by
  have hL : (1-d)^3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hU : 1 ≤ (1+d)^3 := one_le_pow₀ (by linarith)
  have hInvL : (1-d)⁻¹ - 1 ≤ 2*d := by
    suffices (1-d)⁻¹ ≤ 1+2*d by linarith
    rw [← one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1-d)).mpr
    have h := mul_nonneg hd (sub_nonneg.mpr hd')
    nlinarith only [h]
  have hInvU : 1 - (1+d)⁻¹ ≤ 2*d := by
    suffices 1-2*d ≤ (1+d)⁻¹ by linarith
    rw [← one_div]
    apply (le_div_iff₀ (by linarith : 0 < 1+d)).mpr
    nlinarith only [hd,sq_nonneg d]
  have hL' : 1 ≤ (1-d)⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ (by linarith : 0 < 1-d)).mpr (by linarith)
  have hU' : (1+d)⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_iff₀ (by linarith : 0 < 1+d)).mpr (by linarith)
  obtain ⟨ha,hb⟩ := depth_curvature_bound hd hd'
  cases lower
  · simp only [Bool.false_eq_true, if_false]
    rw [abs_of_nonneg (sub_nonneg.mpr hU), abs_of_nonpos (sub_nonpos.mpr hU')]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · simp only [if_true]
    rw [abs_of_nonpos (sub_nonpos.mpr hL), abs_of_nonneg (sub_nonneg.mpr hL')]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, hInvL⟩

theorem eventually_prop20DepthScale_mem :
    ∀ᶠ n in atTop, ∀ lower : Bool, prop20DepthScale lower n ∈ Icc (1/2 : ℝ) 2 := by
  filter_upwards [tendsto_prop20Size.eventually_ge_atTop 2] with n hn lower
  have hd : 0 ≤ prop20DepthCurvaturePerturbation n := inv_nonneg.mpr (by linarith)
  have hd' : prop20DepthCurvaturePerturbation n ≤ 1/2 := by
    unfold prop20DepthCurvaturePerturbation
    rw [← one_div]
    exact (div_le_iff₀ (by linarith : 0 < prop20Size n)).mpr (by linarith)
  exact (depth_perturbation_bounds hd hd' lower).1

/-- Each shifted reference path at the comparison rank stays within
Lemma 20.2's tolerance after including the Airy path error. -/
theorem eventually_prop20Depth_target_profile :
    ∀ᶠ n in atTop, ∀ lower : Bool, ∀ t ∈ Icc (-prop20Radius n) (prop20Radius n), ∀ z : ℝ,
      |z - (curvedAiryReferenceHeight (prop20DepthScale lower n)
        (prop20DepthComparisonRank lower n) t + prop20DepthShift lower n)| ≤
        prop20SandwichEndpointError n (prop20DepthComparisonRank lower n) →
      |z - airyReferenceHeight (prop20SmallBottom n+1) t| ≤ prop20SmallFloorError n := by
  filter_upwards [eventually_prop20Depth_scaled_error, eventually_prop20Depth_parameters,
    eventually_prop20DepthIndexShift_le_smallRank, eventually_prop20_smallRank_ge 2,
    tendsto_prop20Size.eventually_ge_atTop 2] with n hMargin hParameters hsK hSmall hn lower t ht z hz
  let x := prop20Size n
  let T := prop20Radius n
  let k := prop20SmallBottom n + 1
  let i := prop20DepthComparisonRank lower n
  let s := prop20DepthIndexShift n
  let K : ℝ := prop20SmallRank n
  let J : ℝ := (i : ℝ) + 1
  let d := prop20DepthCurvaturePerturbation n
  let q := prop20DepthScale lower n
  let c := prop20DepthVerticalShift n
  let R := airyRankConstant
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hd : 0 ≤ d := inv_nonneg.mpr hxp.le
  have hd' : d ≤ 1/2 := by
    change x⁻¹ ≤ 1/2
    rw [← one_div]
    exact (div_le_iff₀ hxp).mpr (by linarith)
  have hKb := prop20SmallRank_bounds n
  have hK : 0 < K := (Real.rpow_pos_of_pos hxp _).trans_le hKb.1
  have hRank : (k:ℝ)+1 = K := by
    have h : k+1 = prop20SmallRank n := by unfold k prop20SmallBottom; omega
    change (k : ℝ) + 1 = (prop20SmallRank n : ℝ)
    exact_mod_cast h
  have hJ : J = if lower then K + (s:ℝ) else K - (s:ℝ) := by
    cases lower
    · have h : (i:ℝ) = (k:ℝ) - (s:ℝ) := by
        change ((k-s:ℕ):ℝ) = _
        rw [Nat.cast_sub hParameters.2.1]
      change (i:ℝ)+1 = K - (s:ℝ)
      linarith only [h,hRank]
    · have hi : (i:ℝ) = (k:ℝ)+(s:ℝ) := by
        change ((k+s:ℕ):ℝ) = _
        exact Nat.cast_add k s
      change (i:ℝ)+1 = K + (s:ℝ)
      linarith only [hi,hRank]
  have hs0 : (0:ℝ) ≤ s := Nat.cast_nonneg _
  have hJK : K/2 ≤ J ∧ J ≤ 2*K := by
    change (s : ℝ) ≤ K/2 at hsK
    rw [hJ]
    cases lower <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      constructor <;> linarith only [hs0, hsK, hK]
  have hJp : 0 < J := by linarith only [hJK.1,hK]
  have hLowPow : J ^ (-(1/3:ℝ)) ≤ 2*K^(-(1/3:ℝ)) := by
    have h := Real.rpow_le_rpow_of_nonpos (half_pos hK) hJK.1 (by norm_num : -(1/3:ℝ) ≤ 0)
    rw [show K/2 = 2⁻¹*K by ring, Real.mul_rpow (by norm_num) hK.le] at h
    have hConst : (2⁻¹ : ℝ)^(-(1/3:ℝ)) ≤ 2 := by
      rw [← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (-1:ℝ)*(-(1/3)) ≤ 1)
    exact h.trans (mul_le_mul_of_nonneg_right hConst (Real.rpow_nonneg hK.le _))
  have hRankPow : J^(2/3:ℝ) ≤ 3*x^(1/9:ℝ) := by
    have hJ' : J ≤ 4*x^(1/6:ℝ) := hJK.2.trans (by linarith only [hKb.2])
    have h := Real.rpow_le_rpow hJp.le hJ' (by norm_num : (0:ℝ) ≤ 2/3)
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hxp.le _), ← Real.rpow_mul hxp.le] at h
    norm_num at h
    have h4 : (4:ℝ)^(2/3:ℝ) ≤ 3 := by
      have h' := Real.rpow_le_rpow (show (0:ℝ) ≤ (4:ℝ)^2 by norm_num)
        (show (4:ℝ)^2 ≤ (3:ℝ)^3 by norm_num) (show (0:ℝ) ≤ 1/3 by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 4),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3)] at h'
      norm_num at h'
      exact h'
    exact h.trans (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hxp.le _))
  have hDis : |J^(2/3:ℝ) - K^(2/3:ℝ)| ≤ (s:ℝ)*(2*K^(-(1/3:ℝ))) := by
    cases lower
    · have hJ' : K = J + (s:ℝ) := by
        change J = K-(s:ℝ) at hJ
        linarith only [hJ]
      have hLe : J ≤ K := by linarith only [hJ',hs0]
      rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow hJp.le hLe (by norm_num)))]
      have hh := twoThirdsPower_rank_displacement hJp hs0
      rw [← hJ'] at hh
      have hMul := mul_le_mul_of_nonneg_left hLowPow hs0
      linarith only [hh,hMul]
    · change J = K+(s:ℝ) at hJ
      have hLe : K ≤ J := by linarith only [hJ,hs0]
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hK.le hLe (by norm_num))), hJ]
      exact (twoThirdsPower_rank_displacement hK hs0).trans
        (mul_le_mul_of_nonneg_left (by nlinarith only [Real.rpow_nonneg hK.le (-(1/3:ℝ))]) hs0)
  have hError : prop20SandwichEndpointError n i ≤
        (Real.log x)^3*(2*K^(-(1/3:ℝ))) :=
    mul_le_mul_of_nonneg_left hLowPow (pow_nonneg (Real.log_nonneg hx) _)
  obtain ⟨_, hCurv, hInv⟩ := depth_perturbation_bounds hd hd' lower
  have hCurv' : |(q^3-1)*t^2/Real.sqrt 2| ≤ 5*d*T^2/Real.sqrt 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_nonneg (Real.sqrt_nonneg _)]
    have hAbs := abs_le.mpr ht
    have ht2 : t^2 ≤ T^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) hAbs 2
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg 2)
    exact mul_le_mul hCurv ht2 (sq_nonneg _) (mul_nonneg (by norm_num) hd)
  have hInv' : |(q⁻¹-1)*J^(2/3:ℝ)| ≤ 2*d*(3*x^(1/9:ℝ)) := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hJp.le _)]
    exact mul_le_mul hInv hRankPow (Real.rpow_nonneg hJp.le _) (mul_nonneg (by norm_num) hd)
  have hC : |prop20DepthShift lower n| = c := by
    have hc : 0 ≤ c := Real.rpow_nonneg hxp.le _
    cases lower <;> simp [prop20DepthShift, c, abs_of_nonneg hc]
  have hExpansion : (curvedAiryReferenceHeight q i t + prop20DepthShift lower n) -
        airyReferenceHeight k t =
      -((q^3-1)*t^2/Real.sqrt 2) -
      R*((q⁻¹-1)*J^(2/3:ℝ) + (J^(2/3:ℝ) - K^(2/3:ℝ))) + prop20DepthShift lower n := by
    rw [← curvedAiryReferenceHeight_one k]
    unfold curvedAiryReferenceHeight
    rw [hRank]
    change _ = -((q^3-1)*t^2/Real.sqrt 2) -
      airyRankConstant*((q⁻¹-1)*J^(2/3:ℝ) + (J^(2/3:ℝ) - K^(2/3:ℝ))) + _
    simp only [one_pow, one_mul, inv_one, J]
    ring
  have hProfile : |(curvedAiryReferenceHeight q i t + prop20DepthShift lower n) -
        airyReferenceHeight k t| ≤
      5*d*T^2/Real.sqrt 2 + R*(2*d*(3*x^(1/9:ℝ)) + (s:ℝ)*(2*K^(-(1/3:ℝ)))) + c := by
    rw [hExpansion]
    apply (abs_add_le _ _).trans
    rw [hC, sub_eq_add_neg]
    have h : |R*((q⁻¹-1)*J^(2/3:ℝ) + (J^(2/3:ℝ) - K^(2/3:ℝ)))| ≤
        R*(2*d*(3*x^(1/9:ℝ)) + (s:ℝ)*(2*K^(-(1/3:ℝ)))) := by
      rw [abs_mul, abs_of_nonneg airyRankConstant_nonneg]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hInv' hDis)) airyRankConstant_nonneg
    have hr := (abs_add_le (-((q^3-1)*t^2/Real.sqrt 2))
      (-(R*((q⁻¹-1)*J^(2/3:ℝ) + (J^(2/3:ℝ) - K^(2/3:ℝ)))))).trans
        (by simpa only [abs_neg] using add_le_add hCurv' h)
    exact add_le_add_left hr c
  have hSplit : z - airyReferenceHeight k t =
      (z - (curvedAiryReferenceHeight q i t + prop20DepthShift lower n)) +
      ((curvedAiryReferenceHeight q i t + prop20DepthShift lower n) - airyReferenceHeight k t) := by ring
  change |z - airyReferenceHeight k t| ≤ _
  rw [hSplit]
  have hh := (abs_add_le _ _).trans (add_le_add (hz.trans hError) hProfile)
  exact hh.trans ((by convert hMargin using 1; ring) :
    _ ≤ prop20SmallFloorError n)

end

end AggarwalHuang

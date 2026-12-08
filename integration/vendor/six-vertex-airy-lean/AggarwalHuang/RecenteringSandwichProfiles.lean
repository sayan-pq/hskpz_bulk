import AggarwalHuang.RecenteringBridgeSqueeze
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Ordering the comparison profiles in Section 20.3

The difference of endpoint curvatures supplies a growing positive
margin. On the full interval its sign suffices because a vanishing
vertical translation dominates the rank and rigidity errors.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped Topology

noncomputable section

def airyRankConstant : ℝ :=
  (2 : ℝ) ^ (-(7 / 6 : ℝ)) * (3 * Real.pi) ^ (2 / 3 : ℝ)

theorem airyRankConstant_nonneg : 0 ≤ airyRankConstant := by
  unfold airyRankConstant
  positivity

def curvedAiryReferenceHeight (q : ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  -(q ^ 3 * t ^ 2 / Real.sqrt 2) -
    q⁻¹ * (airyRankConstant * ((i : ℝ) + 1) ^ (2 / 3 : ℝ))

@[simp] theorem curvedAiryReferenceHeight_one (i : ℕ) (t : ℝ) :
    curvedAiryReferenceHeight 1 i t = airyReferenceHeight i t := by
  simp [curvedAiryReferenceHeight, airyReferenceHeight, airyRankConstant]

private theorem referenceHeight_errors {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) (i : ℕ) (t : ℝ) :
    let j := (i : ℝ) + 1
    let d := δ * t ^ 2 / Real.sqrt 2 - 2 * δ * (airyRankConstant * j ^ (2 / 3 : ℝ))
    curvedAiryReferenceHeight (1 + δ) i t ≤ airyReferenceHeight i t - d ∧
    airyReferenceHeight i t + d ≤ curvedAiryReferenceHeight (1 - δ) i t := by
  intro j d
  let R := airyRankConstant * j ^ (2 / 3 : ℝ)
  have hR : 0 ≤ R := mul_nonneg airyRankConstant_nonneg (Real.rpow_nonneg (by positivity) _)
  have hs : 0 < Real.sqrt 2 := by positivity
  have hQp : 0 < 1 + δ := by linarith
  have hQm : 0 < 1 - δ := by linarith
  have hUp : 1 + δ ≤ (1 + δ)^3 := by
    nlinarith only [hδ, sq_nonneg δ, mul_nonneg hδ (sq_nonneg δ)]
  have hDown : (1 - δ)^3 ≤ 1 - δ := by
    nlinarith only [hδ, hδ', sq_nonneg δ, mul_nonneg (sub_nonneg.mpr hδ') (sq_nonneg δ)]
  have hInvLo : 1 - 2 * δ ≤ (1 + δ)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hQp).mpr
    nlinarith only [hδ, sq_nonneg δ]
  have hInvHi : (1 - δ)⁻¹ ≤ 1 + 2 * δ := by
    rw [← one_div]
    apply (div_le_iff₀ hQm).mpr
    have h := mul_nonneg hδ (sub_nonneg.mpr hδ')
    nlinarith only [h]
  have hCplus := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hUp (sq_nonneg t)) hs.le
  have hCminus := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDown (sq_nonneg t)) hs.le
  have hPplus := mul_le_mul_of_nonneg_right hInvLo hR
  have hPminus := mul_le_mul_of_nonneg_right hInvHi hR
  rw [← curvedAiryReferenceHeight_one]
  change -( (1 + δ)^3 * t^2 / Real.sqrt 2) - (1 + δ)⁻¹ * R ≤
      -(1^3 * t^2 / Real.sqrt 2) - 1⁻¹ * R - d ∧
    -(1^3 * t^2 / Real.sqrt 2) - 1⁻¹ * R + d ≤
      -((1 - δ)^3 * t^2 / Real.sqrt 2) - (1 - δ)⁻¹ * R
  have hd : d = δ * t ^ 2 / Real.sqrt 2 - 2 * δ * R := rfl
  rw [hd]
  constructor <;> (simp only [one_pow, one_mul, inv_one] at *; ring_nf at *; linarith)

theorem compare_heights_from_profile_errors {i : ℕ} {t δ c lo z hi e eL eU : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (hZ : |z - airyReferenceHeight i t| ≤ e)
    (hL : |lo - (curvedAiryReferenceHeight (1 + δ) i t - c)| ≤ eL)
    (hU : |hi - (curvedAiryReferenceHeight (1 - δ) i t + c)| ≤ eU)
    (hB : e + max eL eU + 2 * δ * (airyRankConstant * ((i : ℝ) + 1) ^ (2 / 3 : ℝ)) ≤
      δ * t ^ 2 / Real.sqrt 2 + c) :
    lo ≤ z ∧ z ≤ hi := by
  have hh := referenceHeight_errors hδ hδ' i t
  dsimp only at hh
  have hz := abs_le.mp hZ
  have hl := (abs_le.mp hL).2
  have hu := (abs_le.mp hU).1
  exact ⟨by linarith only [hh.1, hz.1, hl, hB, le_max_left eL eU],
    by linarith only [hh.2, hz.2, hu, hB, le_max_right eL eU]⟩

def prop20Size (n : ℕ) : ℝ := (n : ℝ) + 1

theorem tendsto_prop20Size : Tendsto prop20Size atTop atTop :=
  tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop

/-- The paper's floor rank in the small resampling, counted from one. -/
def prop20SmallRank (n : ℕ) : ℕ := ⌈prop20Size n ^ (1 / 6 : ℝ)⌉₊

/-- The zero-based last index of the small resampling above the floor. -/
def prop20SmallBottom (n : ℕ) : ℕ := prop20SmallRank n - 2

def prop20CurvaturePerturbation (n : ℕ) : ℝ := prop20Size n ^ (-(1 / 4 : ℝ))

/-- This translation tends to zero more slowly than the stated
small-rank error of Lemma 20.2. -/
def prop20SandwichShift (n : ℕ) : ℝ := prop20Size n ^ (-(1 / 360 : ℝ))

theorem tendsto_prop20CurvaturePerturbation :
    Tendsto prop20CurvaturePerturbation atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_prop20Size

theorem tendsto_prop20SandwichShift : Tendsto prop20SandwichShift atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 360)).comp tendsto_prop20Size

def prop20SandwichEndpointError (n i : ℕ) : ℝ :=
  (Real.log (prop20Size n)) ^ (3 : ℕ) * ((i : ℝ) + 1) ^ (-(1 / 3 : ℝ))

theorem prop20SmallRank_bounds (n : ℕ) :
    prop20Size n ^ (1 / 6 : ℝ) ≤ (prop20SmallRank n : ℝ) ∧
      (prop20SmallRank n : ℝ) ≤ 2 * prop20Size n ^ (1 / 6 : ℝ) := by
  have hx : 1 ≤ prop20Size n := by unfold prop20Size; exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hp : 1 ≤ prop20Size n ^ (1 / 6 : ℝ) := Real.one_le_rpow hx (by norm_num)
  refine ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (zero_le_one.trans hp)).le.trans ?_⟩
  linarith

private theorem prop20_rank_error_bound {n i : ℕ} (hi : i + 1 ≤ prop20SmallRank n) :
    2 * prop20CurvaturePerturbation n * (airyRankConstant * ((i : ℝ) + 1) ^ (2 / 3 : ℝ)) ≤
      4 * airyRankConstant * prop20Size n ^ (-(5 / 36 : ℝ)) := by
  let x := prop20Size n
  have hx : 0 < x := by unfold x prop20Size; positivity
  have hi' : (i : ℝ) + 1 ≤ 2 * x ^ (1 / 6 : ℝ) :=
    (show (i : ℝ) + 1 ≤ (prop20SmallRank n : ℝ) by exact_mod_cast hi).trans
      (prop20SmallRank_bounds n).2
  have hPow := Real.rpow_le_rpow (show 0 ≤ (i : ℝ) + 1 by positivity) hi'
    (by norm_num : (0 : ℝ) ≤ 2 / 3)
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le] at hPow
  norm_num at hPow
  have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (2 / 3 : ℝ) ≤ 1)
  have hPow' := hPow.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx.le (1 / 9 : ℝ)))
  have hMul := mul_le_mul_of_nonneg_left hPow'
    (show 0 ≤ 2 * x ^ (-(1 / 4 : ℝ)) * airyRankConstant by
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hx.le _)) airyRankConstant_nonneg)
  unfold prop20CurvaturePerturbation
  change 2 * x ^ (-(1 / 4 : ℝ)) * (airyRankConstant * ((i : ℝ) + 1) ^ (2 / 3 : ℝ)) ≤ _
  calc
    _ = (2 * x ^ (-(1 / 4 : ℝ)) * airyRankConstant) * ((i : ℝ) + 1) ^ (2 / 3 : ℝ) := by ring
    _ ≤ _ := hMul
    _ = _ := by
      change 2 * x ^ (-(1 / 4 : ℝ)) * airyRankConstant * (2 * x ^ (1 / 9 : ℝ)) =
        4 * airyRankConstant * x ^ (-(5 / 36 : ℝ))
      rw [show 2 * x ^ (-(1 / 4 : ℝ)) * airyRankConstant * (2 * x ^ (1 / 9 : ℝ)) =
          4 * airyRankConstant * (x ^ (-(1 / 4 : ℝ)) * x ^ (1 / 9 : ℝ)) by ring,
        ← Real.rpow_add hx]
      norm_num

theorem eventually_prop20_endpoint_margin :
    ∀ᶠ n in atTop, ∀ i, i + 1 ≤ prop20SmallRank n →
      2 * prop20SandwichEndpointError n i +
        2 * prop20CurvaturePerturbation n * (airyRankConstant * ((i : ℝ) + 1) ^ (2 / 3 : ℝ)) ≤
      prop20CurvaturePerturbation n * prop20Radius n ^ 2 / Real.sqrt 2 + prop20SandwichShift n := by
  have hLog := (isLittleO_log_rpow_rpow_atTop (s := 5 / 12) 3 (by norm_num)).bound
    (show 0 < 1 / (4 * Real.sqrt 2) by positivity)
  have hSmall : Tendsto (fun n => 4 * airyRankConstant * prop20Size n ^ (-(5 / 36 : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 36)).comp
        tendsto_prop20Size).const_mul (4 * airyRankConstant)
  have hLarge := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 12)).comp tendsto_prop20Size
  filter_upwards [tendsto_prop20Size.eventually hLog,
    hSmall.eventually_lt_const (show (0 : ℝ) < 1 by norm_num), hLarge.eventually_ge_atTop (2 * Real.sqrt 2)]
    with n hLog' hSmall' hLarge' i hi
  let x := prop20Size n
  have hx : 1 ≤ x := by unfold x prop20Size; exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hxp := zero_lt_one.trans_le hx
  have hLogNN : 0 ≤ Real.log x := Real.log_nonneg hx
  change ‖Real.log x ^ (3 : ℝ)‖ ≤ _ at hLog'
  rw [show Real.log x ^ (3 : ℝ) = Real.log x ^ (3 : ℕ) by
      rw [← Real.rpow_natCast (Real.log x) 3]; norm_num,
    Real.norm_of_nonneg (pow_nonneg hLogNN _),
    Real.norm_of_nonneg (Real.rpow_nonneg hxp.le _)] at hLog'
  have hLog'' : 2 * Real.log x ^ (3 : ℕ) ≤ x ^ (5 / 12 : ℝ) / (2 * Real.sqrt 2) := by
    calc
      _ ≤ 2 * (1 / (4 * Real.sqrt 2) * x ^ (5 / 12 : ℝ)) :=
        mul_le_mul_of_nonneg_left hLog' (by norm_num)
      _ = _ := by ring
  have hRank : ((i : ℝ) + 1) ^ (-(1 / 3 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg i)) (by norm_num))
  have hE : prop20SandwichEndpointError n i ≤ Real.log x ^ (3 : ℕ) :=
    mul_le_of_le_one_right (pow_nonneg hLogNN _) hRank
  have hs : 0 < Real.sqrt 2 := by positivity
  have hRatio : 1 ≤ x ^ (5 / 12 : ℝ) / (2 * Real.sqrt 2) :=
    (le_div_iff₀ (by positivity)).mpr (by simpa only [Function.comp_apply, one_mul] using hLarge')
  have hRad : prop20CurvaturePerturbation n * prop20Radius n ^ 2 = x ^ (5 / 12 : ℝ) := by
    change x ^ (-(1 / 4 : ℝ)) * (x ^ (1 / 3 : ℝ)) ^ (2 : ℕ) = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxp.le, ← Real.rpow_add hxp]
    norm_num
  rw [hRad]
  have h := prop20_rank_error_bound hi
  have hShift : 0 ≤ prop20SandwichShift n := Real.rpow_nonneg hxp.le _
  change 4 * airyRankConstant * x ^ (-(5 / 36 : ℝ)) < 1 at hSmall'
  have hHalf : x ^ (5 / 12 : ℝ) / (2 * Real.sqrt 2) +
      x ^ (5 / 12 : ℝ) / (2 * Real.sqrt 2) = x ^ (5 / 12 : ℝ) / Real.sqrt 2 := by ring
  linarith only [hE, h, hSmall', hLog'', hRatio, hShift, hHalf]


def prop20SmallFloorError (n : ℕ) : ℝ := (prop20SmallRank n : ℝ) ^ (-(1 / 30 : ℝ))

private theorem eventually_prop20_pow_bound {a b c : ℝ} (hab : a < b) (hc : 0 < c) :
    ∀ᶠ n in atTop, prop20Size n ^ a ≤ c * prop20Size n ^ b := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp tendsto_prop20Size
  filter_upwards [h.eventually_lt_const hc] with n hn
  have hx : 0 < prop20Size n := by unfold prop20Size; positivity
  change prop20Size n ^ (-(b - a)) < c at hn
  have hmul := mul_le_mul_of_nonneg_right hn.le (Real.rpow_nonneg hx.le b)
  rw [← Real.rpow_add hx, show -(b - a) + b = a by ring] at hmul
  exact hmul

theorem eventually_prop20_floor_margin :
    ∀ᶠ n in atTop, ∀ i, i + 1 = prop20SmallRank n →
      prop20SmallFloorError n + prop20SandwichEndpointError n i +
        2 * prop20CurvaturePerturbation n * (airyRankConstant * ((i : ℝ) + 1) ^ (2 / 3 : ℝ)) ≤
      prop20SandwichShift n := by
  have hL := (isLittleO_log_rpow_rpow_atTop (s := 19 / 360) 3 (by norm_num)).bound
    (show 0 < (1 / 3 : ℝ) by norm_num)
  have hC : 0 < 1 / (3 * (4 * airyRankConstant + 1)) :=
    one_div_pos.mpr (mul_pos (by norm_num) (by linarith only [airyRankConstant_nonneg]))
  filter_upwards [tendsto_prop20Size.eventually hL,
    eventually_prop20_pow_bound (a := -(1 / 180)) (b := -(1 / 360))
      (by norm_num) (show 0 < (1 / 3 : ℝ) by norm_num),
    eventually_prop20_pow_bound (a := -(5 / 36)) (b := -(1 / 360))
      (by norm_num) hC] with n hnLog hnFloor hnRank i hi
  let x := prop20Size n
  have hx : 1 ≤ x := by unfold x prop20Size; exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hk : x ^ (1 / 6 : ℝ) ≤ (i : ℝ) + 1 := by
    simpa only [← hi, Nat.cast_add, Nat.cast_one] using (prop20SmallRank_bounds n).1
  have hLow : 0 < x ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hp _
  have hd (a : ℝ) (ha : a ≤ 0) :
      ((i : ℝ) + 1) ^ a ≤ x ^ ((1 / 6 : ℝ) * a) := by
    rw [Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_nonpos hLow hk ha
  have hFloor : prop20SmallFloorError n ≤ x ^ (-(1 / 180 : ℝ)) := by
    have h := hd (-(1 / 30 : ℝ)) (by norm_num)
    rw [show (1 / 6 : ℝ) * -(1 / 30) = -(1 / 180) by norm_num] at h
    unfold prop20SmallFloorError
    simpa only [← hi, Nat.cast_add, Nat.cast_one] using h
  change ‖Real.log x ^ (3 : ℝ)‖ ≤ _ at hnLog
  have hLogNN : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [show Real.log x ^ (3 : ℝ) = Real.log x ^ (3 : ℕ) by
      rw [← Real.rpow_natCast (Real.log x) 3]; norm_num,
    Real.norm_of_nonneg (pow_nonneg hLogNN _),
    Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)] at hnLog
  have hLog : prop20SandwichEndpointError n i ≤ 1 / 3 * prop20SandwichShift n := by
    have h := hd (-(1 / 3 : ℝ)) (by norm_num)
    rw [show (1 / 6 : ℝ) * -(1 / 3) = -(1 / 18) by norm_num] at h
    calc
      _ ≤ (Real.log x) ^ (3 : ℕ) * x ^ (-(1 / 18 : ℝ)) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg hLogNN _)
      _ ≤ (1 / 3 * x ^ (19 / 360 : ℝ)) * x ^ (-(1 / 18 : ℝ)) :=
        mul_le_mul_of_nonneg_right hnLog (Real.rpow_nonneg hp.le _)
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add hp,
          show (19 / 360 : ℝ) + -(1 / 18) = -(1 / 360) by norm_num]
        rfl
  have hRank := prop20_rank_error_bound hi.le
  have hPos : 0 ≤ 4 * airyRankConstant := mul_nonneg (by norm_num) airyRankConstant_nonneg
  have hThird : 4 * airyRankConstant * (1 / (3 * (4 * airyRankConstant + 1))) ≤ 1 / 3 := by
    rw [one_div, ← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hRank' : 4 * airyRankConstant * x ^ (-(5 / 36 : ℝ)) ≤ 1 / 3 * prop20SandwichShift n := by
    calc
      _ ≤ 4 * airyRankConstant *
          ((1 / (3 * (4 * airyRankConstant + 1))) * prop20SandwichShift n) :=
        mul_le_mul_of_nonneg_left hnRank hPos
      _ = _ * prop20SandwichShift n := by rw [← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hThird (Real.rpow_nonneg hp.le _)
  have hFloor' : prop20SmallFloorError n ≤ 1 / 3 * prop20SandwichShift n := hFloor.trans hnFloor
  linarith only [hFloor', hLog, hRank.trans hRank']

theorem eventually_prop20_smallRank_ge (j : ℕ) :
    ∀ᶠ n in atTop, j ≤ prop20SmallRank n := by
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp tendsto_prop20Size
  filter_upwards [h.eventually_ge_atTop (j : ℝ)] with n hn
  exact_mod_cast hn.trans (prop20SmallRank_bounds n).1

theorem eventually_prop20_sandwich_order :
    ∀ᶠ n in atTop, ∀ (L Z U : Ensemble),
      let T := prop20Radius n
      let m := prop20SmallBottom n
      let δ := prop20CurvaturePerturbation n
      let c := prop20SandwichShift n
      (∀ i ≤ m, ∀ t ∈ ({-T, T} : Set ℝ),
        |Z i t - airyReferenceHeight i t| ≤ prop20SandwichEndpointError n i ∧
        |L i t - (curvedAiryReferenceHeight (1 + δ) i t - c)| ≤ prop20SandwichEndpointError n i ∧
        |U i t - (curvedAiryReferenceHeight (1 - δ) i t + c)| ≤ prop20SandwichEndpointError n i) →
      (∀ t ∈ Icc (-T) T,
        |Z (m + 1) t - airyReferenceHeight (m + 1) t| ≤ prop20SmallFloorError n ∧
        |L (m + 1) t - (curvedAiryReferenceHeight (1 + δ) (m + 1) t - c)| ≤
          prop20SandwichEndpointError n (m + 1) ∧
        |U (m + 1) t - (curvedAiryReferenceHeight (1 - δ) (m + 1) t + c)| ≤
          prop20SandwichEndpointError n (m + 1)) →
      (∀ i ≤ m, ∀ t ∈ ({-T, T} : Set ℝ), L i t ≤ Z i t ∧ Z i t ≤ U i t) ∧
      (∀ t ∈ Icc (-T) T, L (m + 1) t ≤ Z (m + 1) t ∧ Z (m + 1) t ≤ U (m + 1) t) := by
  filter_upwards [eventually_prop20_smallRank_ge 2, eventually_prop20_endpoint_margin,
    eventually_prop20_floor_margin, tendsto_prop20CurvaturePerturbation.eventually_lt_const
      (show 0 < (1 / 2 : ℝ) by norm_num)] with n hn hEnd hFloor hδ L Z U
  dsimp only
  intro hEndpoint hProfile
  have hδ' : 0 ≤ prop20CurvaturePerturbation n := by unfold prop20CurvaturePerturbation prop20Size; positivity
  refine ⟨fun i hi t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨hZ, hL, hU⟩ := hEndpoint i hi t ht
    refine compare_heights_from_profile_errors hδ' hδ.le hZ hL hU ?_
    have htime : t ^ 2 = prop20Radius n ^ 2 := by
      rcases mem_insert_iff.mp ht with rfl | ht
      · exact neg_sq _
      · rw [mem_singleton_iff.mp ht]
    rw [htime, max_self, ← two_mul]
    apply hEnd i
    unfold prop20SmallBottom at hi
    omega
  · obtain ⟨hZ, hL, hU⟩ := hProfile t ht
    refine compare_heights_from_profile_errors hδ' hδ.le hZ hL hU ?_
    rw [max_self]
    apply (hFloor (prop20SmallBottom n + 1) (by unfold prop20SmallBottom; omega)).trans
    exact le_add_of_nonneg_left (div_nonneg (mul_nonneg hδ' (sq_nonneg _)) (Real.sqrt_nonneg _))

end

end AggarwalHuang

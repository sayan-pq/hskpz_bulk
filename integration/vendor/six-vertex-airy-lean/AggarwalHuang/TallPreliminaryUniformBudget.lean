import AggarwalHuang.TallPreliminaryRoundedAspect

/-!
# Uniform parameter bounds for the preliminary rescaling error

The exponent margin is independent of α and β throughout the
parameter range in Proposition 12.9.
-/

namespace AggarwalHuang

open Filter
open scoped Topology

noncomputable section

theorem eventually_tallPreliminaryContraction_small_uniform (B : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ α : ℝ, α ≤ 9/10 →
      tallPreliminaryContraction B L α < η := by
  by_cases hB : 0 ≤ B
  · have hLim := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/10:ℝ))).const_mul (2*B)
    filter_upwards [hLim.eventually_lt_const (by simpa only [mul_zero] using hη),
      eventually_ge_atTop (1:ℝ)] with L hBound hL
    intro α hα
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (show α-1 ≤ -(1/10:ℝ) by linarith only [hα]))
      (by positivity : 0 ≤ 2*B)).trans_lt hBound
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    intro α _
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [le_of_not_ge hB] : 2*B ≤ 0)
      (Real.rpow_nonneg hL _)).trans_lt hη

private theorem preliminary_log_square_uniform {B L α : ℝ}
    (hB : 0 < B) (hL : 0 < L) (hα : -3/20 ≤ α) (hα' : α ≤ 9/10) :
    (Real.log (tallPreliminaryContraction B L α))^2 ≤
      2*(Real.log (2*B))^2+(529/200:ℝ)*(Real.log L)^2 := by
  have hLog : Real.log (tallPreliminaryContraction B L α)=Real.log (2*B)+(α-1)*Real.log L := by
    rw [tallPreliminaryContraction,Real.log_mul (by positivity : 2*B ≠ 0)
      (Real.rpow_pos_of_pos hL _).ne',Real.log_rpow hL]
  have hSquare : (α-1)^2 ≤ (529/400:ℝ) := by
    have h := mul_nonneg (show 0 ≤ (23/20:ℝ)+(α-1) by linarith only [hα])
      (show 0 ≤ (23/20:ℝ)-(α-1) by linarith only [hα'])
    nlinarith only [h]
  rw [hLog]
  have hBound := mul_le_mul_of_nonneg_right hSquare (sq_nonneg (Real.log L))
  nlinarith only [hBound,sq_nonneg (Real.log (2*B)-(α-1)*Real.log L)]

private def preliminaryUniformConstant (B R : ℝ) : ℝ :=
  2*(8*R^2+B)*(2*B*(2*(Real.log (2*B))^2+529/200)+2*B+1)+12*B^2

private theorem preliminaryUniformConstant_pos {B : ℝ} (hB : 0 < B) (R : ℝ) :
    0 < preliminaryUniformConstant B R := by
  unfold preliminaryUniformConstant
  positivity

private theorem preliminary_error_uniform_prefactor {B R L α β : ℝ}
    (hB : 0 < B) (hL : 1 ≤ L) (hβ : 3/8 ≤ β)
    (hα : 2*β-9/10 ≤ α) (hα' : α ≤ 9/10) :
    let θ := tallPreliminaryContraction B L α
    let d := tallPreliminaryScaleExponent α β
    let e := tallPreliminaryErrorExponent α β
    2*((8*R^2+B)*tallPreliminaryTimeError L β θ)+2*θ*B*(1+2*L^d) ≤
      preliminaryUniformConstant B R*(1+(Real.log L)^2)*L^e := by
  intro θ d e
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have he₀ : 0 ≤ L^e := Real.rpow_nonneg hLp.le _
  let H := 1+(Real.log L)^2
  have hH : 1 ≤ H := by dsimp only [H]; linarith only [sq_nonneg (Real.log L)]
  let A := 2*(Real.log (2*B))^2+529/200
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hLog := preliminary_log_square_uniform hB hLp (by linarith only [hα,hβ]) hα'
  have hLog' : (Real.log θ)^2 ≤ A*H := by
    have hExtra := mul_nonneg (show 0 ≤ 2*(Real.log (2*B))^2 by positivity) (sq_nonneg (Real.log L))
    dsimp only [A,H]
    nlinarith only [hLog,hExtra]
  have hLogPower : L^(3/4:ℝ)*θ=2*B*L^(α-1/4) := by
    dsimp only [θ,tallPreliminaryContraction]
    rw [show L^(3/4:ℝ)*(2*B*L^(α-1))=2*B*(L^(3/4:ℝ)*L^(α-1)) by ring,
      ← Real.rpow_add hLp]
    congr 1
    ring
  have hRootPower : L^β*Real.sqrt θ=Real.sqrt (2*B)*L^(β+(α-1)/2) := by
    dsimp only [θ,tallPreliminaryContraction]
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2*B),Real.sqrt_eq_rpow (L^(α-1)),
      ← Real.rpow_mul hLp.le,show (α-1)*(1/2)=(α-1)/2 by ring,Real.rpow_add hLp β ((α-1)/2)]
    ring
  have hRootB : Real.sqrt (2*B) ≤ 2*B+1 := by
    have hSq := Real.sq_sqrt (show 0 ≤ 2*B by positivity)
    nlinarith only [hSq,Real.sqrt_nonneg (2*B),sq_nonneg (Real.sqrt (2*B)-1)]
  have hLogTerm : L^(3/4:ℝ)*θ*(Real.log θ)^2 ≤ (2*B*A)*(H*L^e) := by
    rw [hLogPower]
    have hPow := Real.rpow_le_rpow_of_exponent_le hL
      (le_max_left (α-1/4) (β+(α-1)/2))
    have h := mul_le_mul hPow hLog' (sq_nonneg (Real.log θ)) he₀
    change L^(α-1/4)*(Real.log θ)^2 ≤ L^e*(A*H) at h
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*B by positivity)
    nlinarith only [hh]
  have hRootTerm : L^β*Real.sqrt θ ≤ (2*B+1)*(H*L^e) := by
    rw [hRootPower]
    have hPow := Real.rpow_le_rpow_of_exponent_le hL
      (le_max_right (α-1/4) (β+(α-1)/2))
    have h := mul_le_mul hRootB hPow (Real.rpow_nonneg hLp.le _) (by positivity : 0 ≤ 2*B+1)
    change Real.sqrt (2*B)*L^(β+(α-1)/2) ≤ (2*B+1)*L^e at h
    have hExtra := mul_le_mul_of_nonneg_left hH (show 0 ≤ (2*B+1)*L^e by positivity)
    nlinarith only [h,hExtra]
  have hRankPower : θ*L^d=2*B*L^e := by
    dsimp only [θ,tallPreliminaryContraction]
    rw [mul_assoc,← Real.rpow_add hLp,tallPreliminary_rank_error_eq]
  have hSmallPower : θ ≤ 2*B*L^e := by
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ 2*B by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hL
      ((show α-1 ≤ α-1/4 by linarith only []).trans (le_max_left ..))
  have hRankTerm : 2*θ*B*(1+2*L^d) ≤ 12*B^2*(H*L^e) := by
    have h := mul_le_mul_of_nonneg_left hSmallPower (show 0 ≤ 2*B by positivity)
    have hExtra := mul_le_mul_of_nonneg_left hH (show 0 ≤ 12*B^2*L^e by positivity)
    have hRank := congrArg (fun z : ℝ => 4*B*z) hRankPower
    nlinarith only [h,hRank,hExtra]
  have hCombined := add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add hLogTerm hRootTerm) (show 0 ≤ 2*(8*R^2+B) by positivity))
    hRankTerm
  dsimp only [preliminaryUniformConstant,tallPreliminaryTimeError,A,H] at hCombined ⊢
  nlinarith only [hCombined]

private theorem preliminary_uniform_prefactor_small {B R : ℝ} (hB : 0 < B) :
    ∀ᶠ L : ℝ in atTop,
      preliminaryUniformConstant B R*(1+(Real.log L)^2)*L^(-(1/10000:ℝ)) ≤ 1/2 := by
  have hLog : Tendsto (fun L : ℝ => (Real.log L)^2/L^(1/10000:ℝ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_two] using
      (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : 0 < (1/10000:ℝ))).tendsto_div_nhds_zero
  have hPower := tendsto_rpow_neg_atTop (by norm_num : 0 < (1/10000:ℝ))
  have hLim : Tendsto (fun L : ℝ =>
      preliminaryUniformConstant B R*(1+(Real.log L)^2)*L^(-(1/10000:ℝ))) atTop (𝓝 0) := by
    have h := (hPower.add hLog).const_mul (preliminaryUniformConstant B R)
    simp only [zero_add,mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    rw [Real.rpow_neg hL]
    ring
  exact (hLim.eventually_lt_const (by norm_num : (0:ℝ)<1/2)).mono fun _ h => h.le

/-- The actual rounded-aspect error estimate has a cutoff independent
of α and β throughout the range used in Proposition 12.9. -/
theorem eventually_tallPreliminary_error_le_roundedAspect_uniform {B R : ℝ} (hB : 0 < B) :
    ∀ᶠ L : ℝ in atTop, ∀ α β : ℝ, 3/8 ≤ β → 2*β-9/10 ≤ α → α ≤ 9/10 →
      ∀ k : ℕ, 0 < k →
      let θ := tallPreliminaryContraction B L α
      let d := tallPreliminaryScaleExponent α β
      2*((8*R^2+B)*tallPreliminaryTimeError L β θ)+2*θ*B*(1+2*L^d) ≤
        (tallPreliminaryNextAspect k L d)^(α-1/250) := by
  filter_upwards [preliminary_uniform_prefactor_small (R := R) hB,eventually_ge_atTop (1:ℝ)]
    with L hSmall hL
  intro α β hβ hα hMax k hk θ d
  let e := tallPreliminaryErrorExponent α β
  let q := d*(α-1/250)
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hd := tallPreliminaryScaleExponent_bounds hα
  have hMargin := tallPreliminary_error_exponent_le hα hMax
  have hExp : e ≤ q-1/10000 := by
    have hChange := mul_nonneg (show 0 ≤ d by linarith only [hd.1])
      (show 0 ≤ (1/200:ℝ)-1/250 by norm_num)
    dsimp only [d,e,q] at hChange ⊢
    nlinarith only [hMargin,hChange]
  have hPow := Real.rpow_le_rpow_of_exponent_le hL hExp
  have hFactor : 0 ≤ preliminaryUniformConstant B R*(1+(Real.log L)^2) := by
    exact mul_nonneg (preliminaryUniformConstant_pos hB R).le (by positivity)
  have hBound := (preliminary_error_uniform_prefactor hB hL hβ hα hMax).trans
    (mul_le_mul_of_nonneg_left hPow hFactor)
  have hHalf : 2*((8*R^2+B)*tallPreliminaryTimeError L β θ)+2*θ*B*(1+2*L^d) ≤
      (L^d)^(α-1/250)/2 := by
    have h := mul_le_mul_of_nonneg_right hSmall (Real.rpow_nonneg hLp.le q)
    have hSplit : L^(q-1/10000)=L^(-(1/10000:ℝ))*L^q := by
      rw [← Real.rpow_add hLp]
      congr 1
      ring
    rw [hSplit] at hBound
    have hQ : L^q=(L^d)^(α-1/250) := by
      dsimp only [q]
      exact Real.rpow_mul hLp.le _ _
    rw [← hQ]
    nlinarith only [hBound,h]
  exact hHalf.trans (tallPreliminaryNextAspect_power_lower hk hL (by linarith only [hd.1])
    (by linarith only [hα,hβ]))

end
end AggarwalHuang

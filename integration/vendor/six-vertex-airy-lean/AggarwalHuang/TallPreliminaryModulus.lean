import AggarwalHuang.TallPreliminaryContraction
import AggarwalHuang.TallRectangleCouplingGoodEvent

/-!
# The ICE time-shift modulus in (13.27)
-/

namespace AggarwalHuang

open Set
open SixVertexJams.LineEnsemble

noncomputable section

/-- The dimensionless error in the time-shift estimate. -/
def tallPreliminaryTimeError (L β θ : ℝ) : ℝ :=
  L^(3/4:ℝ)*θ*(Real.log θ)^2+L^β*Real.sqrt θ

theorem tallPreliminary_padding_le {k : ℕ} {D L B α β : ℝ}
    (hk : 0 < k) (hL : 1 ≤ L) (hLK : L ≤ (k:ℝ)^D)
    (hB : 1 ≤ B) (hβ : 3/8 ≤ β) (hα : 2*β-9/10 ≤ α) :
    (k:ℝ)^(-D) ≤ L^β*Real.sqrt (tallPreliminaryContraction B L α) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hKp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hB' : 0 ≤ 2*B := by linarith only [hB]
  have hS : 1 ≤ Real.sqrt (2*B) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 2*B by linarith)
  have hPower : L^β*Real.sqrt (tallPreliminaryContraction B L α) =
      Real.sqrt (2*B)*L^(β+(α-1)/2) := by
    rw [tallPreliminaryContraction,Real.sqrt_mul hB',Real.sqrt_eq_rpow (L^(α-1)),
      ← Real.rpow_mul hLp.le,show (α-1)*(1/2)=(α-1)/2 by ring,
      Real.rpow_add hLp β ((α-1)/2)]
    ring
  rw [hPower]
  calc
    (k:ℝ)^(-D) = ((k:ℝ)^D)⁻¹ := Real.rpow_neg hKp.le _
    _ ≤ L⁻¹ := (inv_le_inv₀ (Real.rpow_pos_of_pos hKp _) hLp).mpr hLK
    _ = L^(-1:ℝ) := (Real.rpow_neg_one L).symm
    _ ≤ L^(β+(α-1)/2) := Real.rpow_le_rpow_of_exponent_le hL (by linarith only [hα,hβ])
    _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hLp.le _) hS

private theorem sqrt_rankRatio_le {r L : ℝ} (hL : 0 ≤ L)
    (h : r ≤ L^(3/2:ℝ)) : Real.sqrt r ≤ L^(3/4:ℝ) := by
  have hu := Real.sqrt_le_sqrt h
  rw [Real.sqrt_eq_rpow (L^(3/2:ℝ)),← Real.rpow_mul hL] at hu
  convert hu using 1; norm_num

private theorem sqrt_smallTime_le {R θ t : ℝ}
    (hR : 1 ≤ R) (ht : t ≤ θ*R) :
    Real.sqrt t ≤ R*Real.sqrt θ := by
  have h := Real.sqrt_le_sqrt ht
  rw [mul_comm θ R,Real.sqrt_mul (zero_le_one.trans hR)] at h
  have hs : Real.sqrt R ≤ R := by
    have hp : R ≤ R^2 := by nlinarith only [hR,sq_nonneg (R-1)]
    simpa only [Real.sqrt_sq (zero_le_one.trans hR)] using Real.sqrt_le_sqrt hp
  exact h.trans (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _))

private theorem one_le_sq_log_of_small {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1/10) :
    1 ≤ (Real.log θ)^2 := by
  have hE : Real.exp 1 < 10 := Real.exp_one_lt_d9.trans (by norm_num)
  have hInv : 10 ≤ θ⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hθ).mpr
    linarith only [hθ']
  have hLog := Real.log_le_log (Real.exp_pos _) (hE.le.trans hInv)
  rw [Real.log_exp,Real.log_inv] at hLog
  nlinarith only [mul_nonneg (show 0 ≤ -Real.log θ-1 by linarith only [hLog])
    (show 0 ≤ -Real.log θ+1 by linarith only [hLog])]

private theorem firstHolder_at_contractedTime {k i : ℕ} {L L' D β R S θ dt : ℝ}
    (hk : 0 < k) (hL : 1 ≤ L) (hL' : 1 ≤ L') (hAspect : L^(3*S*tallRectangleChi) ≤ L')
    (hS : 1 ≤ S) (hβ : 3/8 ≤ β) (hR : 2 ≤ R)
    (hθ : 0 < θ) (hθ' : θ < 1/10)
    (hdt : |dt| ≤ θ*R) (hRank : (i:ℝ)+1 < L^(3*S*tallRectangleChi/2)*(k:ℝ))
    (hPad : (k:ℝ)^(-D) ≤ L'^β*Real.sqrt θ) :
    tallFirstHolderBound k i L D dt ≤ 4*R^2*tallPreliminaryTimeError L' β θ := by
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have hL₀ := zero_le_one.trans hL
  have hL'₀ := zero_le_one.trans hL'
  have hChi : 0 ≤ tallRectangleChi := by unfold tallRectangleChi; positivity
  have hExp : 0 ≤ 3*S*tallRectangleChi/2 := by positivity
  let r := ((max (i+1) k : ℕ):ℝ)/(k:ℝ)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hRk : r ≤ L^(3*S*tallRectangleChi/2) := by
    apply (div_le_iff₀ hK).mpr
    change ((max (i+1) k : ℕ):ℝ) ≤ L^(3*S*tallRectangleChi/2)*(k:ℝ)
    rw [Nat.cast_max,Nat.cast_add,Nat.cast_one]
    exact max_le hRank.le (le_mul_of_one_le_left hK.le (Real.one_le_rpow hL hExp))
  have hAux (p : ℝ) (hp : 0 ≤ p) :
      L^(3*S*tallRectangleChi*p) ≤ L'^p := by
    rw [Real.rpow_mul hL₀]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hL₀ _) hAspect hp
  have hLinear : L^tallRectangleChi*r^(1/3:ℝ) ≤ L'^(3/4:ℝ) := calc
    _ ≤ L^tallRectangleChi*(L^(3*S*tallRectangleChi/2))^(1/3:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr hRk (by norm_num)) (Real.rpow_nonneg hL₀ _)
    _ = L^(tallRectangleChi+S*tallRectangleChi/2) := by
      rw [← Real.rpow_mul hL₀,← Real.rpow_add (zero_lt_one.trans_le hL)]
      congr 1
      ring
    _ ≤ L^(3*S*tallRectangleChi*(3/4:ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le hL
      have h := mul_le_mul_of_nonneg_right hS hChi
      nlinarith only [h,hChi]
    _ ≤ _ := hAux (3/4) (by norm_num)
  have hRoot : Real.sqrt r ≤ L'^β := calc
    _ ≤ Real.sqrt (L^(3*S*tallRectangleChi/2)) := Real.sqrt_le_sqrt hRk
    _ = L^(3*S*tallRectangleChi*(1/4:ℝ)) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hL₀]
      congr 1
      ring
    _ ≤ L'^(1/4:ℝ) := hAux _ (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL' (by linarith only [hβ])
  have hDlin : |dt| ≤ R*(θ*(Real.log θ)^2) := calc
    _ ≤ θ*R := hdt
    _ = R*θ*1 := by ring
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (one_le_sq_log_of_small hθ hθ') (by positivity)
  have hDs := sqrt_smallTime_le (by linarith only [hR] : 1 ≤ R) hdt
  have h1 : L^tallRectangleChi*r^(1/3:ℝ)*|dt| ≤
      R*(L'^(3/4:ℝ)*θ*(Real.log θ)^2) := by
    calc
      _ ≤ L'^(3/4:ℝ)*(R*(θ*(Real.log θ)^2)) :=
        mul_le_mul hLinear hDlin (abs_nonneg _) (Real.rpow_nonneg hL'₀ _)
      _ = _ := by ring
  have h2 : 4*Real.sqrt r*Real.sqrt |dt| ≤ (4*R)*(L'^β*Real.sqrt θ) := by
    calc
      _ ≤ (4*L'^β)*(R*Real.sqrt θ) :=
        mul_le_mul (by linarith only [hRoot]) hDs (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  have hA : 0 ≤ L'^(3/4:ℝ)*θ*(Real.log θ)^2 := by positivity
  have hB : 0 ≤ L'^β*Real.sqrt θ := by positivity
  have hR₁ : R ≤ 4*R^2 := by nlinarith only [hR,sq_nonneg (R-1)]
  have hR₂ : 4*R+1 ≤ 4*R^2 := by nlinarith only [hR,sq_nonneg (R-2)]
  change L^tallRectangleChi*r^(1/3:ℝ)*|dt| +4*Real.sqrt r*Real.sqrt |dt| +(k:ℝ)^(-D) ≤ _
  unfold tallPreliminaryTimeError
  rw [mul_add]
  have hSum := add_le_add (mul_le_mul_of_nonneg_right hR₁ hA) (mul_le_mul_of_nonneg_right hR₂ hB)
  linarith only [h1,h2,hPad,hSum]

private theorem secondHolder_at_contractedTime {k i : ℕ} {L' D β R θ dt : ℝ}
    (hk : 0 < k) (hL' : 1 ≤ L') (hβ : 3/8 ≤ β) (hR : 2 ≤ R)
    (hθ : 0 ≤ θ) (hθ' : θ < 1/10) (hdt : |dt| ≤ θ*R)
    (hRank : ((i:ℝ)+1)/(k:ℝ) ≤ L'^(3/2:ℝ))
    (hPad : (k:ℝ)^(-D) ≤ L'^β*Real.sqrt θ) :
    tallSecondHolderBound k i β R D dt ≤ 4*R^2*tallPreliminaryTimeError L' β θ := by
  have hR₁ : 1 ≤ R := by linarith only [hR]
  have hR₀ : 0 ≤ R := zero_le_one.trans hR₁
  have hRp : 0 < R := zero_lt_one.trans_le hR₁
  have hL'₀ := zero_le_one.trans hL'
  let r := ((i:ℝ)+1)/(k:ℝ)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hRoot := sqrt_rankRatio_le hL'₀ hRank
  have hBeta : r^(2*β/3) ≤ L'^β := calc
    _ ≤ (L'^(3/2:ℝ))^(2*β/3) :=
      Real.rpow_le_rpow hr hRank (by linarith only [hβ])
    _ = _ := by rw [← Real.rpow_mul hL'₀]; congr 1; ring
  have hLog := tallPreliminary_log_time_bound hRp hθ hθ' (abs_nonneg _) hdt
  have hSq := sqrt_smallTime_le hR₁ hdt
  change R*(Real.sqrt r*|dt| *(Real.log (R/|dt|))^2+r^(2*β/3)*Real.sqrt |dt| +(k:ℝ)^(-D)) ≤ _
  let a := L'^(3/4:ℝ)*θ*(Real.log θ)^2
  let b := L'^β*Real.sqrt θ
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have h1 : Real.sqrt r*|dt| *(Real.log (R/|dt|))^2 ≤ R*a := by
    rw [mul_assoc]
    have h := mul_le_mul hRoot hLog (by positivity : 0 ≤ |dt| *(Real.log (R/|dt|))^2)
      (Real.rpow_nonneg hL'₀ _)
    exact h.trans_eq (by dsimp [a]; ring)
  have h2 : r^(2*β/3)*Real.sqrt |dt| ≤ R*b := by
    exact (mul_le_mul hBeta hSq (Real.sqrt_nonneg _) (Real.rpow_nonneg hL'₀ _)).trans_eq
      (by dsimp [b]; ring)
  have hTotal : Real.sqrt r*|dt| *(Real.log (R/|dt|))^2+r^(2*β/3)*Real.sqrt |dt| +(k:ℝ)^(-D) ≤
      4*R*(a+b) := by
    have hPad' : (k:ℝ)^(-D) ≤ b := hPad
    have h₂ : b ≤ R*b := le_mul_of_one_le_left hb hR₁
    calc
      _ ≤ R*a+R*b+b := add_le_add (add_le_add h1 h2) hPad'
      _ ≤ R*a+R*b+R*b := add_le_add_right h₂ _
      _ ≤ _ := by
        apply sub_nonneg.mp
        rw [show 4*R*(a+b)-(R*a+R*b+R*b)=R*(3*a+2*b) by ring]
        exact mul_nonneg hR₀ (by linarith only [ha,hb])
  exact (mul_le_mul_of_nonneg_left hTotal hR₀).trans_eq (by
    change R*(4*R*(a+b))=4*R^2*(a+b)
    ring)

/-- Equation (13.27), with a uniform constant and with the allowance
term treated throughout the full range of negative exponents. -/
theorem tallInitialCouplingEvent_contracted_modulus
    {k n : ℕ} {L L' D A B β R S α : ℝ} {X : Ensemble}
    (hk : 0 < k) (hL : 1 ≤ L) (hL' : 1 ≤ L') (hLK : L' ≤ (k:ℝ)^D)
    (hAspect : L^(3*S*tallRectangleChi) ≤ L')
    (hCount : (n:ℝ)/(k:ℝ) ≤ L'^(3/2:ℝ))
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hS : 1 ≤ S) (hR : 2*A ≤ R)
    (hβ : 3/8 ≤ β) (hα : 2*β-9/10 ≤ α)
    (hθ' : tallPreliminaryContraction B L' α < 1/10)
    (hICE : X ∈ tallInitialCouplingEvent k n L D A B β R S)
    {i : ℕ} (hi : i < n) {t : ℝ} (ht : t ∈ Icc (-A) A) :
    let θ := tallPreliminaryContraction B L' α
    |X i (((1-θ)^2*t)*onScaleTime k)-X i (t*onScaleTime k)| ≤
      onScaleTime k^2*(4*R^2*tallPreliminaryTimeError L' β θ) := by
  intro θ
  have hθ : 0 < θ := tallPreliminaryContraction_pos (zero_lt_one.trans_le hB)
    (zero_lt_one.trans_le hL')
  have hθ₁ : θ ≤ 1 := by linarith only [hθ']
  obtain ⟨hTc,hdt⟩ := tallPreliminary_contractedTime (zero_le_one.trans hA) hR hθ.le hθ₁ ht
  have hPad := tallPreliminary_padding_le hk hL' hLK hB hβ hα
  have hR₂ : 2 ≤ R := by linarith only [hA,hR]
  refine hICE.1 i hi t ht _ hTc |>.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  unfold tallImprovedHolderAllowance
  by_cases hRank : L^(3*S*tallRectangleChi/2)*(k:ℝ) ≤ (i:ℝ)+1
  · rw [if_pos hRank]
    apply (min_le_right ..).trans
    apply secondHolder_at_contractedTime hk hL' hβ hR₂ hθ.le hθ' hdt _ hPad
    exact (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi) (by positivity)).trans hCount
  · rw [if_neg hRank]
    exact firstHolder_at_contractedTime hk hL hL' hAspect hS hβ hR₂ hθ hθ' hdt
      (lt_of_not_ge hRank) hPad

end
end AggarwalHuang

import AggarwalHuang.SpatialCoarseSlopeFromGaps

/-!
# The logarithmic scale in the coarse quantile derivative test
-/

namespace AggarwalHuang

open Filter Set
open SixVertexJams.LineEnsemble
open scoped Topology

noncomputable section

private theorem eventually_rankShift_le (H : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      (H*Real.log ((m:ℝ)+1))^6/((m:ℝ)+1) ≤ ε := by
  let c := ε/(1+H^6)
  have hH : 0 ≤ H^6 := Even.pow_nonneg (by decide : Even 6) H
  have hc : 0 < c := div_pos hε (by linarith only [hH])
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
  change (H*Real.log n)^6/n ≤ ε
  rw [mul_pow]
  apply (div_le_iff₀ hn).mpr
  have hh : H^6*c ≤ ε := by
    dsimp only [c]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 1+H^6 by linarith only [hH])).mpr
    linarith only [hε]
  exact (mul_le_mul_of_nonneg_left hm hH).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hh hn.le)

/-- The hypothesis on the quantile needed in Proposition 11.2(3)
follows from the coarse brackets and the GAP event. -/
theorem eventually_coarse_quantile_slope_of_onScaleGap
    {a b R P D₀ : ℝ} (ha : 0 < a) (hR : 0 ≤ R) (hD : 0 ≤ D₀) (H : ℝ) :
    ∃ C > 1, ∀ᶠ m : ℕ in atTop,
      let n := m+1
      let w := (H*Real.log (n:ℝ))^6/(n:ℝ)
      let e := D₀/(n:ℝ)^2
      ∀ (N : ℕ), n^2 ≤ N → Real.log N ≤ P*Real.log (n:ℝ) →
        ∀ (L : Ensemble) (D : Set ℝ) (t : ℝ), L ∈ onScaleGapEvent N D R → t ∈ D →
        ∀ γ : ℝ → ℝ, Antitone γ →
        (∀ i : ℕ, 0 < i → i ≤ n^2 →
          let x := L (i-1) t/(n:ℝ)^(2/3:ℝ)
          γ ((i:ℝ)/(n:ℝ)+w)-e ≤ x ∧ x ≤ γ ((i:ℝ)/(n:ℝ)-w)+e) →
        ∀ y z : ℝ, a ≤ y → z ≤ b → (Real.log (n:ℝ))^50/(n:ℝ) ≤ z-y →
          |γ y-γ z| ≤ C*|z-y| := by
  let B := (a/2)^(-(1/3:ℝ))
  let A := R*((2/3:ℝ)*B)
  let C := A+2
  let K := 2*A*H^6+2*A+B*P^25+2*D₀
  have hB : 0 ≤ B := Real.rpow_nonneg (half_pos ha).le _
  have hA : 0 ≤ A := mul_nonneg hR (mul_nonneg (by norm_num) hB)
  refine ⟨C,by dsimp only [C]; linarith only [hA],?_⟩
  have hN : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hLog := (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop (max 1 K)
  filter_upwards [hN.eventually_ge_atTop (max (4/a) (b+a/2)),hLog,
    eventually_rankShift_le H (show 0 < a/4 by positivity)] with m hm hLog hW
  intro n w e N hN hLogN L D t hG ht γ hγ hRank y z hy hz hSep
  have hn : 0 < n := Nat.succ_pos m
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hOne : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hLog' : max 1 K ≤ Real.log (n:ℝ) := by
    simpa only [Function.comp_apply,n,Nat.cast_add,Nat.cast_one] using hLog
  have hLog₁ : 1 ≤ Real.log (n:ℝ) := (le_max_left _ _).trans hLog'
  have hLogK : K ≤ Real.log (n:ℝ) := (le_max_right _ _).trans hLog'
  have hm' : max (4/a) (b+a/2) ≤ (n:ℝ) := by
    simpa only [n,Nat.cast_add,Nat.cast_one] using hm
  have hW' : w ≤ a/4 := by simpa only [w,n,Nat.cast_add,Nat.cast_one] using hW
  have hInv : 1/(n:ℝ) ≤ a/4 := by
    have h : 4/a ≤ (n:ℝ) := (le_max_left _ _).trans hm'
    apply (div_le_iff₀ hn').mpr
    have h' := (div_le_iff₀ ha).mp h
    linarith only [h']
  have hMargin : w+1/(n:ℝ) ≤ a/2 := by linarith only [hW',hInv]
  have hCap : z+w+1/(n:ℝ) ≤ n := by
    have h : b+a/2 ≤ (n:ℝ) := (le_max_right _ _).trans hm'
    linarith only [hz,hMargin,h]
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  have hSep₀ : 0 ≤ z-y := (by positivity : 0 ≤ Real.log (n:ℝ)^50/(n:ℝ)).trans hSep
  have hGap := abs_quantile_sub_le_of_onScaleGap hn hN ha hy (sub_nonneg.mp hSep₀) hR hw
    hMargin hCap hG ht hγ hRank
  have hLogN₀ : 0 ≤ Real.log N := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ N from (show 1 ≤ n^2 from pow_pos hn 2).trans hN)
  have hPow := pow_le_pow_left₀ hLogN₀ hLogN 25
  rw [mul_pow] at hPow
  have hRate₀ : 1 ≤ Real.log (n:ℝ)^25 := one_le_pow₀ hLog₁
  have hRate₁ : Real.log (n:ℝ)^6 ≤ Real.log (n:ℝ)^25 :=
    pow_le_pow_right₀ hLog₁ (by decide)
  have hErr :
      A*(2*w+2/(n:ℝ))+(Real.log N)^25/(n:ℝ)*B+2*e ≤
        K*Real.log (n:ℝ)^25/(n:ℝ) := by
    apply (le_div_iff₀ hn').mpr
    have he : (A*(2*w+2/(n:ℝ))+(Real.log N)^25/(n:ℝ)*B+2*e)*(n:ℝ) =
        2*A*H^6*Real.log (n:ℝ)^6+2*A+B*Real.log N^25+(2*D₀)/(n:ℝ) := by
      dsimp only [w,e]
      rw [mul_pow]
      field_simp [hn'.ne']
    rw [he]
    have h₁ := mul_le_mul_of_nonneg_left hRate₁ (by positivity : 0 ≤ 2*A*H^6)
    have h₂ := mul_le_mul_of_nonneg_left hRate₀ (by positivity : 0 ≤ 2*A)
    have h₃ := mul_le_mul_of_nonneg_left hPow hB
    have h₄ : 2*D₀/(n:ℝ) ≤ 2*D₀*Real.log (n:ℝ)^25 := by
      exact (div_le_self (by positivity) hOne).trans (le_mul_of_one_le_right (by positivity) hRate₀)
    dsimp only [K]
    nlinarith only [h₁,h₂,h₃,h₄]
  have hSmall : K*Real.log (n:ℝ)^25/(n:ℝ) ≤ (Real.log (n:ℝ))^50/(n:ℝ) := by
    apply div_le_div_of_nonneg_right _ hn'.le
    refine (mul_le_mul_of_nonneg_right hLogK (by positivity)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hLog₁ (by decide)
  have hFinal := ((hErr.trans hSmall).trans hSep)
  rw [abs_of_nonneg hSep₀]
  change |γ y-γ z| ≤ A*(z-y+2*w+2/(n:ℝ))+(Real.log N)^25/(n:ℝ)*B+2*e at hGap
  dsimp only [C]
  nlinarith only [hGap,hFinal,hSep₀]

end

end AggarwalHuang

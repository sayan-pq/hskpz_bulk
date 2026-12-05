module

public import HalfSpaceKPZ.Polymer.BrownianMelonSweepFrozenChargeMean

/-! # A uniform envelope for terminal sweep retention charges -/

noncomputable section
public section

open MeasureTheory Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- At the natural diameter cap, the frozen deletion charge is bounded
by a summable function of width, with crossover at `T/(T-s)`. -/
theorem exists_lintegral_brownianMelonDriverTopDeletionGap_cappedFrozen_envelope
    {L : ℝ} (hL : 1 ≤ L) : ∃ C : ℝ, 0 < C ∧
    ∀ {j : ℕ}, 0 < j → ∀ {s t : ℝ≥0}, 0 < s → s < t →
      let D := L*√(((j:ℝ)+2)*(t:ℝ))
      ∫⁻ p in brownianMelonDriverCappedFrozen j s t D,
        ENNReal.ofReal (brownianMelonDriverDeletionGap j t (Fin.last j) p) ∂brownianMelonDriverLaw ≤
        ENNReal.ofReal (C*√(t:ℝ)/(√(j:ℝ)*(1+(j:ℝ)*((t:ℝ)-(s:ℝ))/(t:ℝ)))) := by
  let B := (32*L^2)^2+8^4*L^4*gaussianFourthMoment
  let K := 1+B
  have hB : 0 ≤ B := by unfold B; positivity [gaussianFourthMoment_nonneg]
  have hK : 1 ≤ K := by unfold K; linarith only [hB]
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hL' : 0 < L := zero_lt_one.trans_le hL
  refine ⟨24*L*K,by positivity,?_⟩
  intro j hj s t hs hst D
  let J : ℝ := j
  let T : ℝ := t
  let Δ : ℝ := (t:ℝ)-(s:ℝ)
  let w : ℝ := J*Δ/T
  let b : ℝ := (J+1)*Δ/(8*D)
  let P : ℝ := min 1 (exp (-((J+1)^2*Δ/(16*D^2)))+Δ^2*gaussianFourthMoment/b^4)
  have hJ : 0 < J := Nat.cast_pos.mpr hj
  have hJ₁ : 1 ≤ J := by
    change (1:ℝ) ≤ (j:ℝ)
    exact_mod_cast (show (1:ℕ) ≤ j from Nat.succ_le_of_lt hj)
  have hT : 0 < T := NNReal.coe_pos.mpr (hs.trans hst)
  have hΔ : 0 < Δ := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)
  have hΔT : Δ ≤ T := sub_le_self _ s.coe_nonneg
  have hW : 0 < w := by unfold w; positivity
  have hD : 0 < D := by unfold D; positivity
  have hD₂ : D^2 = L^2*(J+2)*T := by
    unfold D
    rw [mul_pow,sq_sqrt (show 0 ≤ (J+2)*T by positivity)]
    ring
  have hb : 0 < b := by unfold b; positivity
  have hP : 0 ≤ P := by unfold P; positivity [gaussianFourthMoment_nonneg]
  have hS : (J+1)*Δ ≤ 4*D^2 := by
    rw [hD₂]
    have hL₂ : 1 ≤ L^2 := by nlinarith only [hL,sq_nonneg (L-1)]
    calc
      _ ≤ (J+1)*T := mul_le_mul_of_nonneg_left hΔT (by positivity)
      _ ≤ (J+2)*T := mul_le_mul_of_nonneg_right (by linarith) hT.le
      _ ≤ _ := by nlinarith only [mul_nonneg (show 0 ≤ 4*L^2-1 by linarith) (show 0 ≤ (J+2)*T by positivity)]
  have h := lintegral_brownianMelonDriverTopDeletionGap_cappedFrozen_le hj hs hst hD hS
  change _ ≤ ENNReal.ofReal (4*D*√P/J) at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hRatio : J*(J+2) ≤ (J+1)^2 := by ring_nf; linarith
  have hDecay : exp (-((J+1)^2*Δ/(16*D^2))) ≤ (32*L^2)^2/w^2 := by
    have hExponent : w/(16*L^2) ≤ (J+1)^2*Δ/(16*D^2) := by
      rw [hD₂]
      have hId : w/(16*L^2) = J*(J+2)*Δ/(16*(L^2*(J+2)*T)) := by
        unfold w
        field_simp
      rw [hId]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hRatio hΔ.le) (by positivity)
    refine (exp_le_exp.mpr (neg_le_neg hExponent)).trans ?_
    let u := w/(32*L^2)
    have hu : 0 < u := by unfold u; positivity
    have huE : u ≤ exp u := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp u)
    have hTwo := pow_le_pow_left₀ hu.le huE 2
    rw [← exp_natCast_mul] at hTwo
    have hInv : exp (-(2*u)) ≤ (u^2)⁻¹ := by
      rw [exp_neg]
      apply inv_anti₀ (by positivity : 0 < u^2)
      exact hTwo
    have he : -(w/(16*L^2)) = -(2*u) := by unfold u; ring
    rw [he]
    refine hInv.trans_eq ?_
    unfold u
    field_simp
  have hQuart : Δ^2*gaussianFourthMoment/b^4 ≤ (8^4*L^4*gaussianFourthMoment)/w^2 := by
    have hRatio₂ := pow_le_pow_left₀ (show 0 ≤ J*(J+2) by positivity) hRatio 2
    have hId : Δ^2*gaussianFourthMoment/b^4 =
        (8^4*L^4*gaussianFourthMoment)*(J*(J+2))^2/((J+1)^2)^2/w^2 := by
      unfold b w
      rw [div_pow,mul_pow,mul_pow,show D^4 = (D^2)^2 by ring,hD₂]
      field_simp
    rw [hId]
    have hc : 0 ≤ (8:ℝ)^4*L^4*gaussianFourthMoment := by positivity [gaussianFourthMoment_nonneg]
    apply div_le_div_of_nonneg_right _ (sq_nonneg w)
    exact (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left hRatio₂ hc)
  have hSP : √P ≤ 2*K/(1+w) := by
    have hBound : P ≤ B/w^2 := by
      refine (min_le_right _ _).trans ?_
      unfold B
      rw [add_div]
      exact add_le_add hDecay hQuart
    by_cases hw : w ≤ 1
    · have hOne : √P ≤ 1 := by simpa only [Real.sqrt_one] using sqrt_le_sqrt (min_le_left 1 _)
      exact hOne.trans ((le_div_iff₀ (by positivity)).mpr (by linarith only [hK,hw]))
    · have hSq : √P ≤ K/w := by
        apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
        rw [sq_sqrt hP,div_pow]
        exact hBound.trans (div_le_div_of_nonneg_right (by unfold K; nlinarith only [hB,sq_nonneg B]) (sq_nonneg w))
      refine hSq.trans ((div_le_div_iff₀ hW (by positivity)).mpr ?_)
      have hw' : (1:ℝ) ≤ w := le_of_lt (lt_of_not_ge hw)
      nlinarith only [mul_nonneg hK'.le (sub_nonneg.mpr hw')]
  have hCap : D ≤ 3*L*(√J*√T) := by
    unfold D
    have hST : (J+2)*T ≤ (9*J)*T := mul_le_mul_of_nonneg_right (by linarith only [hJ₁]) hT.le
    have hsqrt := sqrt_le_sqrt hST
    have hNine : √(9:ℝ) = 3 := by rw [show (9:ℝ) = 3^2 by norm_num,sqrt_sq (by norm_num)]
    rw [sqrt_mul (show 0 ≤ 9*J by positivity),sqrt_mul (by norm_num : (0:ℝ) ≤ 9),
      hNine] at hsqrt
    nlinarith only [mul_le_mul_of_nonneg_left hsqrt hL'.le]
  have hsJ : 0 < √J := sqrt_pos.mpr hJ
  calc
    _ ≤ 4*(3*L*(√J*√T))*(2*K/(1+w))/J := by gcongr
    _ = _ := by
      change _ = 24*L*K*√T/(√J*(1+w))
      field_simp
      ring_nf
      rw [sq_sqrt hJ.le]

end HalfSpaceKPZ.Polymer

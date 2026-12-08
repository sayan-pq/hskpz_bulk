import AggarwalHuang.TallDensityBottomScales
import AggarwalHuang.TallRectangleFullLocation

/-!
# A two-time improved Hölder estimate on a completed tall rectangle
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

/-- The basic allowance in (14.12) before the pathwise mesh padding. -/
def tallDensityBottomAllowance (k n : ℕ) (β d : ℝ) : ℝ :=
  let ρ := (n:ℝ)/(k:ℝ)
  Real.sqrt ρ*d*(Real.log (20/d))^2+ρ^(β/3+1/4:ℝ)*Real.sqrt d

set_option maxHeartbeats 1200000 in
/-- Pointwise Lemma 14.8 on the completed rectangle. It uses a
distant endpoint at either end of the original ensemble's time axis. -/
theorem tallRectangle_density_downwardIncrement_of_completed
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {k N m : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m+1) (hmN : m+1 ≤ N)
    {B L β R s t : ℝ} (hB : 1 ≤ B) (hβ : 0 ≤ β) (hR : 1 ≤ R)
    (hLarge : 192*B^3 ≤ L^(tallRectangleChi/2:ℝ))
    (hRank : L^(tallRectangleChi/2:ℝ) ≤ (((m+1:ℕ):ℝ)/(k:ℝ))^(1/6:ℝ))
    (hWide : 4 ≤ (((m+1:ℕ):ℝ)/(k:ℝ))^(1/3:ℝ))
    (hs : s ∈ Icc (-4:ℝ) 4) (ht : t ∈ Icc (-4:ℝ) 4) (hst : s ≠ t)
    (hPad : (⌈R*Real.log (N:ℝ)*Real.sqrt ((m+1:ℕ):ℝ)⌉₊:ℝ) ≤
      R*Real.sqrt (((m+1:ℕ):ℝ)/(k:ℝ))*(k:ℝ))
    (hNoise : (Real.log ((m+1:ℕ):ℝ))^3 ≤ Real.sqrt (k:ℝ)) :
    μ (((boundaryTallRectangleEvent N k 4 B L ∩ completeTallRectangleEvent N k 4 (192*B^3) L) ∩
      tallDensityAt k N (m+1) L s β R) ∩
      {X | X m (t*onScaleTime k)-X m (s*onScaleTime k) <
        -(tallDensityBottomConstant R+4)*onScaleTime k^2*tallDensityBottomAllowance k (m+1) β |t-s|}) ≤
      ENNReal.ofReal (4*((m+1:ℕ):ℝ)^2*Real.exp (-(4*Real.log ((m+1:ℕ):ℝ))^2)) := by
  let n := m+1
  let q := onScaleTime k
  let U := onScaleTime n
  let ρ := (n:ℝ)/(k:ℝ)
  let r := ρ^(1/4:ℝ)
  let aGap := 1/(R*r^2*q)
  let M := 4*R*ρ^(2*β/3:ℝ)
  let d := |t-s|
  let C := tallDensityBottomConstant R
  let H := tallDensityBottomAllowance k n β d
  let S := s*q
  let T := t*q
  let z := if s < t then 8*U else -8*U
  let a := if s < t then S else z
  let b := if s < t then z else S
  let right := decide (t<s)
  have hk₀ : 0 < k := by omega
  have hq : 0 < q := onScaleTime_pos hk₀
  have hU : 0 < U := onScaleTime_pos (hk₀.trans_le hkm)
  have hqU : q ≤ U := Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hkm) (by norm_num)
  have hρ : 0 < ρ := div_pos (by exact_mod_cast (hk₀.trans_le hkm)) (by exact_mod_cast hk₀)
  have hScale : U = q*ρ^(1/3:ℝ) := by
    dsimp only [U,q,ρ,onScaleTime]
    rw [Real.div_rpow (by positivity) (by positivity)]
    field_simp
  have hLen : 4*U ≤ b-a := by
    by_cases h : s < t
    · simp only [b,a,z,if_pos h]
      have hS := mul_le_mul_of_nonneg_right hs.2 hq.le
      change s*q ≤ 4*q at hS
      change 4*U ≤ 8*U-s*q
      linarith only [hS,hqU]
    · simp only [b,a,z,if_neg h]
      have hS := mul_le_mul_of_nonneg_right hs.1 hq.le
      change -4*q ≤ s*q at hS
      change 4*U ≤ s*q-(-8*U)
      linarith only [hS,hqU]
  have hab : a < b := by linarith only [hLen,hU]
  have hT : T ∈ Ioo a b := by
    by_cases h : s < t
    · simp only [T,a,b,z,if_pos h]
      have h₁ := mul_lt_mul_of_pos_right h hq
      have h₂ := mul_le_mul_of_nonneg_right ht.2 hq.le
      exact ⟨h₁,by linarith only [h₂,hqU,hU]⟩
    · have h' : t < s := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hst)
      simp only [T,a,b,z,if_neg h]
      have h₁ := mul_lt_mul_of_pos_right h' hq
      have h₂ := mul_le_mul_of_nonneg_right ht.1 hq.le
      exact ⟨by linarith only [h₂,hqU,hU],h₁⟩
  let u := unitTimeOfInterval a b hab ⟨T,hT.1.le,hT.2.le⟩
  let u₀ := if right then 1-(u:ℝ) else (u:ℝ)
  have hUval : (u:ℝ) = (T-a)/(b-a) := rfl
  have hUid : physicalTime a b u = T := physicalTime_unitTimeOfInterval hab _
  have hu : 0 < (u:ℝ) := by rw [hUval]; exact div_pos (sub_pos.mpr hT.1) (sub_pos.mpr hab)
  have hu' : (u:ℝ) < 1 := by rw [hUval,div_lt_one (sub_pos.mpr hab)]; linarith only [hT.2]
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hst.symm)
  have hd₁ : d ≤ 8 := abs_le.mpr ⟨by linarith only [ht.1,hs.2],by linarith only [ht.2,hs.1]⟩
  have hFrac : u₀ = (d*q)/(b-a) := by
    by_cases h : s < t
    · have hn : ¬ t < s := not_lt.mpr h.le
      simp only [u₀,right,decide_eq_false hn,Bool.false_eq_true,if_false,hUval,a,T,S,
        if_pos h,d,abs_of_nonneg (sub_nonneg.mpr h.le)]
      ring
    · have h' : t < s := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hst)
      have hDen : S-z ≠ 0 := by simpa only [a,b,if_neg h] using sub_ne_zero.mpr hab.ne'
      have hDif : S-T = d*q := by
        simp only [S,T,d,abs_of_neg (sub_neg.mpr h')]
        ring
      simp only [u₀,right,decide_eq_true h',if_true,hUval,a,b,if_neg h,← hDif]
      field_simp [hDen]
      ring
  have hAnchor : (if right then b else a) = S := by
    by_cases h : s < t
    · simp [right,not_lt.mpr h.le,a,h]
    · have h' : t < s := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hst)
      simp [right,h',b,h]
  have hu₀₀ : 0 < u₀ := by rw [hFrac]; exact div_pos (mul_pos hd hq) (sub_pos.mpr hab)
  have hu₀₁ : u₀ ≤ 1/2 := by
    rw [hFrac,div_le_iff₀ (sub_pos.mpr hab)]
    have hT8 := mul_le_mul_of_nonneg_right hd₁ hq.le
    have hW := mul_le_mul_of_nonneg_left hWide hq.le
    rw [← hScale] at hW
    linarith only [hT8,hW,hLen]
  let p := d/(1-u₀)
  have hP₁ : d ≤ p := (le_div_iff₀ (by linarith only [hu₀₁])).mpr (by
    nlinarith only [mul_nonneg hd.le hu₀₀.le])
  have hP₂ : p ≤ 2*d := (div_le_iff₀ (by linarith only [hu₀₁])).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right hu₀₁ hd.le])
  have hτ : (b-a)*(u₀/(1-u₀)) = p*q := by
    have hEq : (b-a)*u₀ = d*q := by
      rw [hFrac,mul_comm (b-a),div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
    rw [← mul_div_assoc,hEq]
    dsimp only [p]
    ring
  have haGap : 0 < aGap := by
    have hr := Real.rpow_pos_of_pos hρ (1/4:ℝ)
    have hR₀ : 0 < R := zero_lt_one.trans_le hR
    dsimp only [aGap]
    positivity
  have hMass : 0 ≤ M*q^2 := by
    have hR₀ : 0 ≤ R := zero_le_one.trans hR
    dsimp only [M]
    positivity
  have hTail := gibbs_chordCentered_bottom_linear_tail hG (m := m) hab hu hu' right haGap hMass
    (show 0 ≤ 4*Real.log (n:ℝ) from mul_nonneg (by norm_num)
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))))
  let Q := dysonLinearBottomError n aGap (M*q^2) (p*q) (4*Real.log (n:ℝ))
  have hTail' : μ (linearEndpointGap m S aGap (M*q^2) ∩
      {X | chordCentered m a b X m T < -(1-u₀)*Q}) ≤
      ENNReal.ofReal (4*(n:ℝ)^2*Real.exp (-(4*Real.log (n:ℝ))^2)) := by
    dsimp only at hTail
    change μ (linearEndpointGap m (if right then b else a) aGap (M*q^2) ∩
      {X | chordCentered m a b X m (physicalTime a b u) <
        -(1-u₀)*dysonLinearBottomError n aGap (M*q^2)
          ((b-a)*(u₀/(1-u₀))) (4*Real.log (n:ℝ))}) ≤ _ at hTail
    rwa [hτ,hAnchor,hUid] at hTail
  have hErr : Q ≤ C*q^2*H := tallDensityBottomError_le hk hkm hR hβ hd hd₁ hP₁ hP₂ hNoise
  have hQ : 0 ≤ Q := (dysonLinearBottomError_pos n haGap hMass
    (mul_pos (hd.trans_le hP₁) hq) (mul_nonneg (by norm_num)
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))))).le
  have hRankVal : onScaleRankHeight m = U^2 := by
    rw [onScaleTime_sq,onScaleRankHeight,Nat.cast_add,Nat.cast_one]
  have hz : z ∈ onScaleEndpoints n 8 := by unfold z onScaleEndpoints; split <;> simp [U]
  have hST : S ∈ onScaleInterval k 4 := by
    exact ⟨by exact mul_le_mul_of_nonneg_right hs.1 hq.le,by exact mul_le_mul_of_nonneg_right hs.2 hq.le⟩
  have hC₀ : (192*B^3)*q^2 ≤ L^(tallRectangleChi/2:ℝ)*U^2 := by
    have hL₀ : 0 ≤ L^(tallRectangleChi/2:ℝ) :=
      (by positivity : 0 ≤ (192:ℝ)*B^3).trans hLarge
    exact mul_le_mul hLarge (pow_le_pow_left₀ hq.le hqU 2) (sq_nonneg _) hL₀
  have hCDrift : u₀*(2*L^(tallRectangleChi/2:ℝ)*U^2) ≤ q^2*Real.sqrt ρ*d := by
    have hL₀ : 0 ≤ L^(tallRectangleChi/2:ℝ) :=
      (by positivity : 0 ≤ (192:ℝ)*B^3).trans hLarge
    have huv := div_le_div_of_nonneg_left (mul_nonneg hd.le hq.le) (by positivity : 0 < 4*U) hLen
    have hScale₁ : ρ^(1/6:ℝ)*ρ^(1/3:ℝ) = Real.sqrt ρ := by
      rw [← Real.rpow_add hρ,Real.sqrt_eq_rpow]
      norm_num
    calc
      _ ≤ (d*q/(4*U))*(2*L^(tallRectangleChi/2:ℝ)*U^2) := by
        rw [hFrac]
        exact mul_le_mul_of_nonneg_right huv (by positivity)
      _ ≤ (d*q/(4*U))*(2*ρ^(1/6:ℝ)*U^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hRank (by norm_num)) (sq_nonneg _)) (by positivity)
      _ = (1/2)*(q^2*Real.sqrt ρ*d) := by
        have h₀ : (d*q/(4*U))*(2*ρ^(1/6:ℝ)*U^2) =
            1/2*d*q*(ρ^(1/6:ℝ)*U) := by field_simp <;> norm_num
        rw [h₀,hScale]
        have h₁ : ρ^(1/6:ℝ)*(q*ρ^(1/3:ℝ)) = q*Real.sqrt ρ := by
          rw [← mul_assoc,mul_comm (ρ^(1/6:ℝ)) q,mul_assoc,hScale₁]
        rw [h₁]
        ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (by norm_num)
  have hH : Real.sqrt ρ*d ≤ 4*H := by
    have hD : 2 ≤ 20/d := (le_div_iff₀ hd).mpr (by linarith only [hd₁])
    have hLog := (Real.one_sub_inv_le_log_of_pos (show 0 < (2:ℝ) by norm_num)).trans
      (Real.log_le_log (by norm_num) hD)
    norm_num at hLog
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hLog 2
    have hU := mul_le_mul_of_nonneg_left h (mul_nonneg (Real.sqrt_nonneg ρ) hd.le)
    have hV : 0 ≤ ρ^(β/3+1/4:ℝ)*Real.sqrt d := by positivity
    change Real.sqrt ρ*d ≤ 4*(Real.sqrt ρ*d*(Real.log (20/d))^2+ρ^(β/3+1/4:ℝ)*Real.sqrt d)
    nlinarith only [hU,hV]
  have hChord (X : Ensemble) : chordCentered m a b X m T =
      X m T-X m S-u₀*(X m z-X m S) := by
    rw [chordCentered_apply m hab]
    by_cases h : s < t
    · have ha : a = S := if_pos h
      have hb : b = z := if_pos h
      have hu : u₀ = (u:ℝ) := by simp [u₀,right,not_lt.mpr h.le]
      rw [hUval,ha,hb] at hu
      rw [ha,hb,← hu]
      ring
    · have h' : t < s := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hst)
      have ha : a = z := if_neg h
      have hb : b = S := if_neg h
      have hu : u₀ = 1-(u:ℝ) := by simp [u₀,right,h']
      rw [hUval,ha,hb] at hu
      have hR : (T-z)/(S-z) = 1-u₀ := by linarith only [hu]
      rw [ha,hb,hR]
      ring
  refine (measure_mono_ae ?_).trans hTail'
  filter_upwards [hG.2.1] with X hO hX
  have hInit := tallDensityAt_linearEndpointGap hk₀ hkm hmN hR hβ hX.1.2 hO hPad
  have hLower := hX.1.1.1.2.2 m hkm (by omega) z (by norm_num; exact hz)
  rw [hRankVal] at hLower
  have hUpper := (hX.1.1.2.2 m (by omega) S hST).2
  have hD : -(2*L^(tallRectangleChi/2:ℝ)*U^2) ≤ X m z-X m S := by
    have hN : 0 ≤ (192*B^3)⁻¹*onScaleRankHeight m :=
      mul_nonneg (inv_nonneg.mpr (by positivity)) (Real.rpow_nonneg (by positivity) _)
    linarith only [hLower,hUpper,hC₀,hN]
  have hDrift := mul_le_mul_of_nonneg_left hD hu₀₀.le
  have hFail : X m T-X m S < -(C+4)*q^2*H := hX.2
  have hBudget := mul_le_mul_of_nonneg_left hH (sq_nonneg q)
  have hPin := mul_le_mul_of_nonneg_right (show 1-u₀ ≤ 1 by linarith only [hu₀₀]) hQ
  refine ⟨hInit,?_⟩
  change chordCentered m a b X m T < -(1-u₀)*Q
  rw [hChord]
  nlinarith only [hFail,hDrift,hCDrift,hErr,hPin,hBudget]

end
end AggarwalHuang

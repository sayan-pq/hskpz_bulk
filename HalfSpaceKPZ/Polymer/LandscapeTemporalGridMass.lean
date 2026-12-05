module

public import HalfSpaceKPZ.Polymer.LandscapeTemporalWindow

/-! # Short-slab mass bounds at a temporal mesh scale -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Nat

namespace HalfSpaceKPZ.Polymer

/-- Exponential decay dominates any fixed inverse natural power. -/
theorem exp_neg_mul_le_inverse_natPow {c A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (n : ℕ) : exp (-c*A) ≤ ((n.factorial : ℝ)/c^n)/A^n := by
  rw [neg_mul,exp_neg]
  have h := Real.pow_div_factorial_le_exp (c*A) (mul_nonneg hc.le hA.le) n
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hP : 0 < (c*A)^n/(n.factorial : ℝ) := by positivity
  have hh := inv_anti₀ hP h
  refine hh.trans_eq ?_
  rw [mul_pow]
  field_simp [hc.ne',hA.ne',hf.ne']

/-- Across the microscopic and macroscopic physical-duration regimes, the
centered short-slab mass is uniformly bounded by a constant times `A⁻¹`
with arbitrarily high polynomial probability on a time step at most
`A⁻¹⁶`. The spatial window needs to contain the indicated heat-kernel
or KPZ-width neighborhood. -/
theorem exists_landscapeSHE_compact_shortMass_grid_tail_of_crossoverLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (hLaw : FullSHEAiryCrossoverLaw Z)
    (m : ℕ) (hm : m ≠ 0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ {T : ℝ} (hT : 0 < T) (u v y s t R A : ℝ) (hst : s < t),
      1 ≤ T → u < v → 1 ≤ A → t-s ≤ 1/A^16 → 0 < R →
      let σ := landscapeSHESpatialScale T
      let β := landscapeSHEInverseTemperature T
      let d := T*(t-s)
      Icc (σ*y-R) (σ*y+R) ⊆ Icc (σ*u) (σ*v) →
      (4 ≤ (d/2)^(1/3:ℝ) → (d^(1/3:ℝ))^2 ≤ R) →
      (d ≤ 128 → 2*d/R^2 ≤ 1/A) →
      let G (z : ℝ) := landscapeSHEHeight Z hT ⟨((z,s),(y,t)),mem_univ _,mem_univ _,hst⟩
      whiteNoiseLaw {ω | 15*(2:ℝ)^(1/3:ℝ)/A <
        |compactLaplaceValue β u v (fun z => G z ω)+log σ/β|} ≤ C/(ENNReal.ofReal A)^(2*m) := by
  obtain ⟨C,hC,hMicro⟩ := exists_landscapeSHE_compact_short_mass_tail_of_window Z mZ
    (show (0:ℝ) < 128 by norm_num) m hm
  obtain ⟨D,c,hD,hc,hMacro⟩ := exists_landscapeSHE_compact_short_mass_exp_tail_of_crossoverLaw Z mZ hLaw
  let E := ENNReal.ofReal (D*((2*m)!:ℝ)/c^(2*m))
  refine ⟨C+E,ENNReal.add_ne_top.mpr ⟨hC,ENNReal.ofReal_ne_top⟩,?_⟩
  intro T hT u v y s t R A hst hT₁ huv hA hΔ hR σ β d hWindow hBig hSmall G
  have hA₀ : 0 < A := by linarith
  have hd : 0 < d := mul_pos hT (sub_pos.mpr hst)
  let Δ := t-s
  have hΔ₀ : 0 < Δ := sub_pos.mpr hst
  have hΔ₁ : Δ ≤ 1 := hΔ.trans (div_le_one (by positivity) |>.mpr (one_le_pow₀ hA))
  let γ := (2:ℝ)^(1/3:ℝ)
  have hγ : 0 < γ := rpow_pos_of_pos two_pos _
  have hβ : 0 < β := landscapeSHEInverseTemperature_pos hT
  let M (ω : NoiseTests → ℝ) := compactLaplaceValue β u v (fun z => G z ω)+log σ/β
  have hExp (z : ℝ) (hz : 0 ≤ z) : (1/A^16)^z = 1/A^(16*z) := by
    rw [one_div,inv_rpow (by positivity),← rpow_natCast_mul hA₀.le]
    norm_num
  have h13 : Δ^(1/3:ℝ) ≤ 1/A^5 := by
    refine (rpow_le_rpow hΔ₀.le hΔ (by norm_num)).trans ?_
    rw [hExp _ (by norm_num),show (A:ℝ)^5 = A^(5:ℝ) by rw [← rpow_natCast]; norm_num]
    exact one_div_le_one_div_of_le (rpow_pos_of_pos hA₀ _) (rpow_le_rpow_of_exponent_le hA (by norm_num))
  have h14 : Δ^(1/4:ℝ) ≤ 1/A^4 := by
    refine (rpow_le_rpow hΔ₀.le hΔ (by norm_num)).trans_eq ?_
    rw [hExp _ (by norm_num),show (16*(1/4):ℝ) = 4 by norm_num,← rpow_natCast]
    norm_num
  by_cases hκ : 4 ≤ (d/2)^(1/3:ℝ)
  · have hS : 0 < d^(1/3:ℝ) := rpow_pos_of_pos hd _
    have hSfit := hBig hκ
    have hInside : Ioc (σ*y) (σ*y+(d^(1/3:ℝ))^2) ⊆ Icc (σ*u) (σ*v) := by
      refine subset_trans ?_ hWindow
      intro x hx
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hMass := hMacro hT u v y s t hst hκ huv hInside A hA₀
    have hThr : (3*A+12)*γ*Δ^(1/3:ℝ) ≤ 15*γ/A := by
      have hy : 3*A+12 ≤ 15*A := by linarith
      have hz := (mul_le_mul_of_nonneg_right hy hγ.le)
      calc
        _ ≤ (15*A)*γ*(1/A^5) := mul_le_mul hz h13 (rpow_nonneg hΔ₀.le _) (by positivity)
        _ = 15*γ/A^4 := by field_simp [hA₀.ne']
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hA₀ (by
          nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hA (n := 3)) hA₀.le])
    refine ((measure_mono (t := {ω | (3*A+12)*γ*Δ^(1/3:ℝ) < |M ω|}) ?_).trans hMass).trans ?_
    · intro ω h
      exact hThr.trans_lt h
    · have hq := exp_neg_mul_le_inverse_natPow hc hA₀ (2*m)
      have hh : ENNReal.ofReal (D*exp (-c*A)) ≤ E/(ENNReal.ofReal A)^(2*m) := by
        unfold E
        rw [← ENNReal.ofReal_pow hA₀.le,← ENNReal.ofReal_div_of_pos (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hq hD.le
      exact hh.trans (ENNReal.div_le_div (le_add_of_nonneg_left bot_le) le_rfl)
  · have hd₁ : d ≤ 128 := by
      have he : (d/2)^(1/3:ℝ) < (64:ℝ)^(1/3:ℝ) := by
        have h64 : (64:ℝ)^(1/3:ℝ) = 4 := by
          rw [show (64:ℝ) = (4:ℝ)^3 by norm_num,← rpow_natCast_mul (by norm_num : (0:ℝ)≤4),
            show ((3:ℕ):ℝ)*(1/3) = 1 by norm_num,rpow_one]
        rw [h64]
        exact lt_of_not_ge hκ
      have ht' := (rpow_lt_rpow_iff (by positivity : 0 ≤ d/2) (by norm_num : (0:ℝ)≤64)
        (by norm_num : (0:ℝ)<1/3)).mp he
      linarith
    have hheat := hSmall hd₁
    have hheat' : d/R^2 ≤ 1/2 := by
      have hOne : 1/A ≤ 1 := (div_le_one hA₀).mpr hA
      rw [mul_div_assoc] at hheat
      linarith
    have hMass := hMicro hT u v y s t R hst huv hd₁ hR hWindow hheat' A hA
    have hT₃ : 1 ≤ T^(1/3:ℝ) := one_le_rpow hT₁ (by norm_num)
    have hβγ : γ⁻¹ ≤ β := by
      unfold β landscapeSHEInverseTemperature
      rw [← one_div]
      exact div_le_div_of_nonneg_right hT₃ hγ.le
    have hCen : (d/24)/β ≤ γ*128/24/A := by
      have hScale : d/β = γ*(d^(2/3:ℝ)*Δ^(1/3:ℝ)) := by
        have hEq : d = d^(2/3:ℝ)*d^(1/3:ℝ) := by
          rw [← rpow_add hd,show (2/3+1/3:ℝ)=1 by norm_num,rpow_one]
        have hFac : d^(1/3:ℝ) = T^(1/3:ℝ)*Δ^(1/3:ℝ) := mul_rpow hT.le hΔ₀.le
        calc
          d/β = (d^(2/3:ℝ)*d^(1/3:ℝ))/β := congrArg (· / β) hEq
          _ = _ := by
            rw [hFac]
            unfold β landscapeSHEInverseTemperature
            field_simp [(rpow_pos_of_pos hT (1/3:ℝ)).ne',hγ.ne']
            rfl
      have hDpow : d^(2/3:ℝ) ≤ 128 :=
        (rpow_le_rpow hd.le hd₁ (by norm_num)).trans (rpow_le_self_of_one_le (by norm_num) (by norm_num))
      have hi : Δ^(1/3:ℝ) ≤ 1/A := h13.trans (one_div_le_one_div_of_le hA₀ (le_self_pow₀ hA (by decide)))
      calc
        _ = (d/β)/24 := by ring
        _ = γ*(d^(2/3:ℝ)*Δ^(1/3:ℝ))/24 := by rw [hScale]
        _ ≤ _ := by
          have h := mul_le_mul hDpow hi (rpow_nonneg hΔ₀.le _) (by norm_num : (0:ℝ)≤128)
          have h' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hγ.le) (by norm_num : (0:ℝ)≤24)
          exact h'.trans_eq (by ring)
    have hHeat : (2*d/R^2)/β ≤ γ/A := by
      calc
        _ ≤ (1/A)/β := div_le_div_of_nonneg_right hheat hβ.le
        _ ≤ (1/A)/γ⁻¹ := div_le_div_of_nonneg_left (by positivity) (inv_pos.mpr hγ) hβγ
        _ = _ := by field_simp [hγ.ne']
    have hFluct : ((d/128)^(1/4:ℝ)*A^2)/β ≤ γ/A := by
      have hD : (d/128)^(1/4:ℝ) ≤ d^(1/4:ℝ) :=
        rpow_le_rpow (by positivity) ((div_le_self hd.le (by norm_num))) (by norm_num)
      have hFac : d^(1/4:ℝ) = T^(1/4:ℝ)*Δ^(1/4:ℝ) := mul_rpow hT.le hΔ₀.le
      have hTP : T^(1/4:ℝ) ≤ T^(1/3:ℝ) := rpow_le_rpow_of_exponent_le hT₁ (by norm_num)
      have hNum : (d/128)^(1/4:ℝ)*A^2 ≤ T^(1/3:ℝ)/A := by
        have hh : d^(1/4:ℝ) ≤ T^(1/3:ℝ)*(1/A^4) := by
          rw [hFac]
          exact mul_le_mul hTP h14 (rpow_nonneg hΔ₀.le _) (rpow_nonneg hT.le _)
        refine (mul_le_mul_of_nonneg_right (hD.trans hh) (sq_nonneg A)).trans ?_
        have he : T^(1/3:ℝ)*(1/A^4)*A^2 = T^(1/3:ℝ)/A^2 := by field_simp [hA₀.ne']
        rw [he]
        exact div_le_div_of_nonneg_left (rpow_nonneg hT.le _) hA₀ (le_self_pow₀ hA (by decide))
      refine (div_le_div_of_nonneg_right hNum hβ.le).trans_eq ?_
      unfold β landscapeSHEInverseTemperature
      field_simp [(rpow_pos_of_pos hT (1/3:ℝ)).ne']
      rfl
    have hThr : (d/24+2*d/R^2+(d/128)^(1/4:ℝ)*A^2)/β ≤ 15*γ/A := by
      rw [add_div,add_div]
      have h := add_le_add (add_le_add hCen hHeat) hFluct
      refine h.trans ?_
      rw [show γ*128/24/A+γ/A+γ/A = (128/24+1+1)*(γ/A) by ring,
        show 15*γ/A = 15*(γ/A) by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    refine ((measure_mono (t := {ω | (d/24+2*d/R^2+(d/128)^(1/4:ℝ)*A^2)/β < |M ω|}) ?_).trans hMass).trans ?_
    · intro ω h
      exact hThr.trans_lt h
    · exact ENNReal.div_le_div (le_add_of_nonneg_right bot_le) le_rfl

end HalfSpaceKPZ.Polymer

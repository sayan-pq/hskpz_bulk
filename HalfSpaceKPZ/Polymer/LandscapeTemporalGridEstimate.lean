module

public import HalfSpaceKPZ.Polymer.LandscapeTemporalGridMass

/-! # Uniform temporal edge tails on compact subsets of the landscape domain -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

set_option maxHeartbeats 800000 in
/-- On any compact range of endpoints with the older duration bounded away
from zero, a temporal step of size at most `A⁻¹⁶` has a `B/A` modulus
threshold and an arbitrary inverse-power probability bound. The estimate
is uniform in the landscape scale, including physical short times. -/
theorem exists_landscapeSHE_terminalTime_grid_bound_of_crossoverLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (hLaw : FullSHEAiryCrossoverLaw Z)
    {lo hi R₀ : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hR₀ : 0 ≤ R₀)
    (m : ℕ) (hm : m ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ᶠ A : ℝ in atTop, ∀ {T : ℝ} (hT : 0 < T), 1 ≤ T →
      ∀ (x y s r t : ℝ) (hsr : s < r) (hrt : r < t),
      |x| ≤ R₀ → |y| ≤ R₀ → lo ≤ r-s → r-s ≤ hi →
      4 ≤ (T*(r-s)/2)^(1/3:ℝ) → t-r ≤ 1/A^16 →
      whiteNoiseLaw {ω | B/A <
        |landscapeSHEHeight Z hT ⟨((x,s),(y,t)),mem_univ _,mem_univ _,hsr.trans hrt⟩ ω-
         landscapeSHEHeight Z hT ⟨((x,s),(y,r)),mem_univ _,mem_univ _,hsr⟩ ω|} ≤
        C/(ENNReal.ofReal A)^(2*m) := by
  obtain ⟨C,c,B,L₀,D,d,hC,hc,hB,hL₀,hD,hd,hTime⟩ :=
    exists_landscapeSHE_terminalTime_increment_window_bound_of_crossoverLaw Z mZ hLaw
  obtain ⟨E,hE,hMass⟩ := exists_landscapeSHE_compact_shortMass_grid_tail_of_crossoverLaw Z mZ hLaw m hm
  let γ := (2:ℝ)^(1/3:ℝ)
  let ℓ := lo^(2/3:ℝ)
  let w₀ := ℓ/γ
  let U := (hi+1)^(1/3:ℝ)
  let k := w₀^2/(4*U)
  let R := 2*R₀/w₀+2
  let L := max L₀ (64*(R+1))
  let K := 2*(γ*hi^(1/3:ℝ)*(B*L))+17*γ
  have hγ : 0 < γ := rpow_pos_of_pos two_pos _
  have hℓ : 0 < ℓ := rpow_pos_of_pos hlo _
  have hw₀ : 0 < w₀ := div_pos hℓ hγ
  have hU : 0 < U := rpow_pos_of_pos (by linarith) _
  have hk : 0 < k := by unfold k; positivity
  have hL : 0 < L := hL₀.trans_le (le_max_left _ _)
  let Csp : ℝ≥0∞ := ENNReal.ofReal (C*((2*m).factorial:ℝ)/(c*L)^(2*m))
  let Ccut : ℝ≥0∞ := ENNReal.ofReal (D*((2*m+1).factorial:ℝ)/(d*k)^(2*m+1))
  refine ⟨K,by unfold K; positivity,Csp+E+Ccut,
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hE⟩,
      ENNReal.ofReal_ne_top⟩,?_⟩
  let A₀ := 2+8*R₀/(lo*w₀)+4/ℓ+32/ℓ^2
  filter_upwards [eventually_ge_atTop A₀] with A hAg
  intro T hT hT₁ x y s r t hsr hrt hx hy hLow hHigh hκ hStep
  have hA₂ : 2 ≤ A := by
    unfold A₀ at hAg
    linarith [div_nonneg (show 0 ≤ 8*R₀ by positivity) (mul_pos hlo hw₀).le,
      div_pos (by norm_num : (0:ℝ) < 4) hℓ,div_pos (by norm_num : (0:ℝ) < 32) (sq_pos_of_pos hℓ)]
  have hA₁ : 1 ≤ A := by linarith
  have hA : 0 < A := by linarith
  have hPow (n : ℕ) (hn : n ≠ 0) : A ≤ A^n := le_self_pow₀ hA₁ hn
  let σ := landscapeSHESpatialScale T
  let β := landscapeSHEInverseTemperature T
  let S := (T*(r-s))^(1/3:ℝ)
  let Δ := t-r
  let p := x+(y-x)/(t-s)*(r-s)
  let w := S^2/(2*σ*A^4)
  let ρ := σ*w/2
  let ε := 1/A
  let J := 2*(S/β*(B*L/A))
  have hσ : 0 < σ := landscapeSHESpatialScale_pos hT
  have hβ : 0 < β := landscapeSHEInverseTemperature_pos hT
  have hS : 0 < S := rpow_pos_of_pos (mul_pos hT (sub_pos.mpr hsr)) _
  have hΔ : 0 < Δ := sub_pos.mpr hrt
  have hΔ₁ : Δ ≤ 1 := hStep.trans ((div_le_one (by positivity)).2 (one_le_pow₀ hA₁))
  have hw : 0 < w := by unfold w; positivity
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hAge₁ : 8*R₀/(lo*w₀) ≤ A := by
    unfold A₀ at hAg
    linarith [div_pos (by norm_num : (0:ℝ)<4) hℓ,div_pos (by norm_num : (0:ℝ)<32) (sq_pos_of_pos hℓ)]
  have hAge₂ : 4/ℓ ≤ A := by
    unfold A₀ at hAg
    linarith [div_nonneg (show 0 ≤ 8*R₀ by positivity) (mul_pos hlo hw₀).le,
      div_pos (by norm_num : (0:ℝ)<32) (sq_pos_of_pos hℓ)]
  have hAge₃ : 32/ℓ^2 ≤ A := by
    unfold A₀ at hAg
    linarith [div_nonneg (show 0 ≤ 8*R₀ by positivity) (mul_pos hlo hw₀).le,
      div_pos (by norm_num : (0:ℝ)<4) hℓ]
  have hSS : S^2 = T^(2/3:ℝ)*(r-s)^(2/3:ℝ) := by
    unfold S
    rw [← rpow_mul_natCast (by positivity),show (1/3:ℝ)*↑(2:ℕ)=2/3 by norm_num,
      mul_rpow hT.le (sub_nonneg.mpr hsr.le)]
  have hSpace : S^2/σ = (r-s)^(2/3:ℝ)/γ := by
    rw [hSS]
    unfold σ landscapeSHESpatialScale
    change _/(γ*T^(2/3:ℝ)) = _
    field_simp [hγ.ne',(rpow_pos_of_pos hT (2/3:ℝ)).ne']
  have hSpaceLo : w₀ ≤ S^2/σ := by
    rw [hSpace]
    exact div_le_div_of_nonneg_right (rpow_le_rpow hlo.le hLow (by norm_num)) hγ.le
  have hWidth : w = (S^2/σ)/(2*A^4) := by unfold w; ring
  have hwLo : w₀/(2*A^4) ≤ w := by rw [hWidth]; exact div_le_div_of_nonneg_right hSpaceLo (by positivity)
  have hDur : 0 < t-s := sub_pos.mpr (hsr.trans hrt)
  have hDurLo : lo ≤ t-s := by linarith
  have hDurUp : (t-s)^(1/3:ℝ) ≤ U :=
    rpow_le_rpow hDur.le (by linarith) (by norm_num)
  have hxy : |y-x| ≤ 2*R₀ := (abs_sub _ _).trans (by linarith)
  have hChord : |p-y| ≤ w/2 := by
    have hp : p-y = (x-y)*Δ/(t-s) := by unfold p Δ; field_simp [hDur.ne']; ring
    rw [hp,abs_div,abs_mul,abs_of_pos hΔ,abs_of_pos hDur,abs_sub_comm x y]
    have he : 2*R₀*(1/A^16)/lo ≤ w₀/(4*A^4) := by
      have ha := (div_le_iff₀ (mul_pos hlo hw₀)).mp (hAge₁.trans (hPow 12 (by decide)))
      calc
        _ = (8*R₀)/(4*lo*A^16) := by ring
        _ ≤ _ := by
          apply (div_le_div_iff₀ (by positivity) (by positivity)).2
          have h := mul_le_mul_of_nonneg_right ha (show 0 ≤ 4*A^4 by positivity)
          linear_combination h
    calc
      _ ≤ 2*R₀*(1/A^16)/lo := (div_le_div_of_nonneg_right
        (mul_le_mul hxy hStep hΔ.le (by positivity)) hDur.le).trans
          (div_le_div_of_nonneg_left (by positivity) hlo hDurLo)
      _ ≤ _ := he.trans (by
        have h := div_le_div_of_nonneg_right hwLo (by norm_num : (0:ℝ)≤2)
        exact le_trans (by ring_nf; rfl) h)
  have hPos : |σ*(p-w-x)/S^2|+1 ≤ R := by
    have hp : |p-x| ≤ 2*R₀ := by
      have he : p-x = (y-x)*((r-s)/(t-s)) := by unfold p; ring
      rw [he,abs_mul,abs_of_pos (div_pos (sub_pos.mpr hsr) hDur)]
      exact ((mul_le_mul_of_nonneg_left ((div_le_one hDur).2 (by linarith)) (abs_nonneg _)).trans_eq
        (mul_one _)).trans hxy
    have h' : |p-w-x| ≤ 2*R₀+w := by
      rw [show p-w-x = (p-x)-w by ring]
      exact (abs_sub _ _).trans (by rw [abs_of_pos hw]; linarith)
    have he : σ*(2*R₀+w)/S^2 = (2*R₀)/(S^2/σ)+1/(2*A^4) := by
      unfold w
      field_simp [hσ.ne',hS.ne',hA.ne']
    rw [abs_div,abs_mul,abs_of_pos hσ,abs_of_pos (sq_pos_of_pos hS)]
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h' hσ.le) (sq_nonneg S)
    rw [he] at h
    have hFirst := div_le_div_of_nonneg_left (show 0 ≤ 2*R₀ by positivity) hw₀ hSpaceLo
    have hSecond : 1/(2*A^4) ≤ 1 := (div_le_one (by positivity)).2 (by
      linarith [one_le_pow₀ hA₁ (n := 4)])
    unfold R
    linarith
  have hWindow : Icc (σ*y-ρ) (σ*y+ρ) ⊆ Icc (σ*(p-w)) (σ*(p+w)) := by
    obtain ⟨hl,hu⟩ := abs_le.mp hChord
    have h₁ := mul_le_mul_of_nonneg_left hl hσ.le
    have h₂ := mul_le_mul_of_nonneg_left hu hσ.le
    intro u hu'
    change u ∈ Icc (σ*y-σ*w/2) (σ*y+σ*w/2) at hu'
    exact ⟨by nlinarith [hu'.1],by nlinarith [hu'.2]⟩
  have hρLo : T^(2/3:ℝ)*ℓ/(4*A^4) ≤ ρ := by
    have he : ρ = S^2/(4*A^4) := by unfold ρ w; field_simp [hσ.ne']; norm_num
    rw [he,hSS]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_le_rpow hlo.le hLow (by norm_num)) (rpow_nonneg hT.le _))
      (by positivity)
  have hBigFit : ((T*Δ)^(1/3:ℝ))^2 ≤ ρ := by
    have he : Δ^(2/3:ℝ) ≤ 1/A^8 := by
      refine (rpow_le_rpow_of_exponent_ge hΔ hΔ₁ (by norm_num : (1/2:ℝ)≤2/3)).trans ?_
      refine (rpow_le_rpow hΔ.le hStep (by norm_num)).trans_eq ?_
      rw [one_div,inv_rpow (by positivity),← rpow_natCast_mul hA.le,
        show ((16:ℕ):ℝ)*(1/2)=8 by norm_num,← rpow_natCast,one_div]
      norm_num
    have hh : 1/A^8 ≤ ℓ/(4*A^4) := by
      have h' := (div_le_iff₀ hℓ).mp (hAge₂.trans (hPow 4 (by decide)))
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have h'' := mul_le_mul_of_nonneg_right h' (pow_nonneg hA.le 4)
      linear_combination h''
    rw [← rpow_mul_natCast (by positivity),show (1/3:ℝ)*↑(2:ℕ)=2/3 by norm_num,
      mul_rpow hT.le hΔ.le]
    exact (mul_le_mul_of_nonneg_left (he.trans hh) (rpow_nonneg hT.le _)).trans
      (by simpa only [mul_div_assoc] using hρLo)
  have hSmallFit : 2*(T*Δ)/ρ^2 ≤ 1/A := by
    have hTpow : T ≤ (T^(2/3:ℝ))^2 := by
      rw [← rpow_mul_natCast hT.le]
      calc
        T = T^(1:ℝ) := (rpow_one T).symm
        _ ≤ _ := rpow_le_rpow_of_exponent_le hT₁ (by norm_num)
    have hρsq : T*ℓ^2/(16*A^8) ≤ ρ^2 := by
      calc
        _ ≤ (T^(2/3:ℝ))^2*ℓ^2/(16*A^8) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hTpow (sq_nonneg _)) (by positivity)
        _ = (T^(2/3:ℝ)*ℓ/(4*A^4))^2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hρLo 2
    have hh : 32/(ℓ^2*A^8) ≤ 1/A := by
      have h := (div_le_iff₀ (sq_pos_of_pos hℓ)).mp (hAge₃.trans (hPow 7 (by decide)))
      apply (div_le_div_iff₀ (by positivity) hA).2
      have hh := mul_le_mul_of_nonneg_right h hA.le
      linear_combination hh
    calc
      _ ≤ (2*T*(1/A^16))/(T*ℓ^2/(16*A^8)) := by
        apply div_le_div₀ (by positivity) _ (by positivity) hρsq
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hStep (by positivity)
      _ = 32/(ℓ^2*A^8) := by field_simp [hℓ.ne',hA.ne',hT.ne']; ring
      _ ≤ _ := hh
  have hRetRate : k*A ≤ w^2/(Δ*(t-s)^(1/3:ℝ)) := by
    have hDen : Δ*(t-s)^(1/3:ℝ) ≤ U/A^16 := by
      have h := mul_le_mul hStep hDurUp (rpow_nonneg hDur.le _) (by positivity : 0 ≤ 1/A^16)
      exact h.trans_eq (by ring)
    calc
      _ ≤ k*A^8 := mul_le_mul_of_nonneg_left (hPow 8 (by decide)) hk.le
      _ = (w₀/(2*A^4))^2/(U/A^16) := by unfold k; field_simp [hA.ne',hU.ne']; ring
      _ ≤ _ := div_le_div₀ (by positivity)
        (pow_le_pow_left₀ (by positivity) hwLo 2) (by positivity) hDen
  have hε : 0 < ε := by unfold ε; positivity
  have hε₁ : ε ≤ 1/2 := by unfold ε; exact one_div_le_one_div_of_le two_pos hA₂
  have hTime' := hTime hT x y s r t R A L (15*γ/A) ε hsr hrt hκ hA₁
    (le_max_left _ _) (le_max_right _ _) hPos (hChord.trans (by linarith)) hε hε₁
  have hMass' := hMass hT (p-w) (p+w) y r t ρ A hrt hT₁ (by linarith) hA₁ hStep hρ
    hWindow (fun _ => hBigFit) (fun _ => hSmallFit)
  have hSp : ENNReal.ofReal (C*exp (-c*L*A)) ≤ Csp/(ENNReal.ofReal A)^(2*m) := by
    unfold Csp
    rw [← ENNReal.ofReal_pow hA.le,← ENNReal.ofReal_div_of_pos (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [show -c*L*A = -(c*L)*A by ring]
    have hh := mul_le_mul_of_nonneg_left (exp_neg_mul_le_inverse_natPow (mul_pos hc hL) hA (2*m)) hC.le
    exact hh.trans_eq (by ring)
  have hRe : ENNReal.ofReal (D*exp (-d*(w^2/(Δ*(t-s)^(1/3:ℝ))))/ε) ≤ Ccut/(ENNReal.ofReal A)^(2*m) := by
    have hExp : exp (-d*(w^2/(Δ*(t-s)^(1/3:ℝ)))) ≤ exp (-(d*k)*A) := by
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hRetRate hd.le]
    have hPow' := exp_neg_mul_le_inverse_natPow (mul_pos hd hk) hA (2*m+1)
    unfold Ccut
    rw [← ENNReal.ofReal_pow hA.le,← ENNReal.ofReal_div_of_pos (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hExp.trans hPow') hD.le) hε.le).trans_eq ?_
    unfold ε
    rw [pow_succ A]
    field_simp [hA.ne']
  have hThreshold : J+15*γ/A+2*ε/β ≤ K/A := by
    have hδScale : S/β = γ*(r-s)^(1/3:ℝ) := by
      unfold S β landscapeSHEInverseTemperature
      rw [mul_rpow hT.le (sub_nonneg.mpr hsr.le)]
      field_simp [(rpow_pos_of_pos hT (1/3:ℝ)).ne']
      unfold γ
      ring
    have hβγ : γ⁻¹ ≤ β := by
      unfold β landscapeSHEInverseTemperature
      rw [← one_div]
      exact div_le_div_of_nonneg_right (one_le_rpow hT₁ (by norm_num)) hγ.le
    have hSβ : S/β ≤ γ*hi^(1/3:ℝ) := by
      rw [hδScale]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow (sub_nonneg.mpr hsr.le) hHigh (by norm_num)) hγ.le
    have hJ : J ≤ 2*(γ*hi^(1/3:ℝ)*(B*L))/A := by
      unfold J
      have h := mul_le_mul_of_nonneg_right hSβ (show 0 ≤ B*L/A by positivity)
      exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
    have hCut : 2*ε/β ≤ 2*γ/A := by
      refine (div_le_div_of_nonneg_left (by positivity) (inv_pos.mpr hγ) hβγ).trans_eq ?_
      unfold ε
      field_simp [hA.ne',hγ.ne']
    have h := add_le_add (add_le_add hJ (le_rfl (a := 15*γ/A))) hCut
    refine h.trans_eq ?_
    unfold K
    ring
  refine ((measure_mono ?_).trans hTime').trans ?_
  · intro ω hω
    exact hThreshold.trans_lt hω
  · exact (add_le_add (add_le_add hSp hMass') hRe).trans_eq (by
      rw [ENNReal.add_div,ENNReal.add_div])

end HalfSpaceKPZ.Polymer

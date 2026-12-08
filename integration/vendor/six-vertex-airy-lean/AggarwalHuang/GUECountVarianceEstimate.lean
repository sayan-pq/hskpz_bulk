import AggarwalHuang.GUECountVarianceWindow
import AggarwalHuang.HermiteWaveEnvelope

/-!
# Quantitative variance for a GUE count near the positive edge
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

private theorem hermiteWave_window_frequency (n : ℕ) (s x : ℝ)
    (hs : Real.sqrt ((n+1:ℕ):ℝ) ≤ s) (hg : 8 ≤ 2*Real.sqrt ((n+1:ℕ):ℝ)-s)
    (hx : x ∈ Icc (s-(2*Real.sqrt ((n+1:ℕ):ℝ)-s)/4) (s+(2*Real.sqrt ((n+1:ℕ):ℝ)-s)/4)) :
    let S := Real.sqrt ((n+1:ℕ):ℝ)
    let g := 2*S-s
    0 ≤ x ∧ S*g/4 ≤ hermiteWaveFrequencySq (n+1) x ∧
      hermiteWaveFrequencySq (n+1) x ≤ 2*S*g ∧ hermiteWaveAction (n+1) x ≤ 1 := by
  intro S g
  have hS : 1 ≤ S := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  have hS₀ : 0 < S := zero_lt_one.trans_le hS
  have hS₂ : S^2 = ((n+1:ℕ):ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hg' : g ≤ S := by unfold g; linarith only [hs]
  have hg₈ : 8 ≤ g := hg
  change x ∈ Icc (s-g/4) (s+g/4) at hx
  have hx₀ : 0 ≤ x := by linarith only [hx.1,hs,hg',hS]
  have h1 : 3*g/4 ≤ 2*S-x := by unfold g at *; linarith only [hx.2]
  have h2 : 2*S-x ≤ 5*g/4 := by unfold g at *; linarith only [hx.1]
  have h3 : 2*S+x ≤ 4*S := by linarith only [h1,hg₈]
  let p := hermiteWaveFrequencySq (n+1) x
  have hId : p = (2*S-x)*(2*S+x)/4+1/2 := by
    unfold p hermiteWaveFrequencySq
    rw [← hS₂]
    ring
  have hLow : S*g/4 ≤ p := by
    rw [hId]
    have h := mul_le_mul h1 (show 2*S ≤ 2*S+x by linarith only [hx₀])
      (by positivity : 0 ≤ 2*S) (by linarith only [h1,hg₈])
    nlinarith only [h,mul_nonneg hS₀.le (show 0 ≤ g by linarith only [hg₈])]
  have hUp : p ≤ 2*S*g := by
    rw [hId]
    have h := mul_le_mul h2 h3 (by positivity : 0 ≤ 2*S+x) (by linarith only [hg₈])
    have hsg := mul_le_mul hS hg₈ (by norm_num : (0:ℝ) ≤ 8) hS₀.le
    nlinarith only [h,hsg]
  have hp : 0 < p := (by positivity : 0 < S*g/4).trans_le hLow
  have hAct : hermiteWaveAction (n+1) x ≤ 1 := by
    unfold hermiteWaveAction
    change x/(8*p*Real.sqrt p) ≤ 1
    apply (div_le_one (by positivity)).mpr
    have hP : 2*S ≤ p := by
      have h := mul_le_mul_of_nonneg_left hg₈ hS₀.le
      linarith only [h,hLow]
    have hRoot : 1 ≤ Real.sqrt p := by
      exact Real.le_sqrt_of_sq_le (by linarith only [hP,hS] : (1:ℝ)^2 ≤ p)
    have h := mul_le_mul hP hRoot (by norm_num : (0:ℝ) ≤ 1) (by positivity)
    nlinarith only [h,h1,hg₈,hS₀]
  exact ⟨hx₀,hLow,hUp,hAct⟩

theorem hermiteWaveAction_le_one_of_edge_distance {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs : Real.sqrt (n:ℝ) ≤ s) (hg : 8 ≤ 2*Real.sqrt (n:ℝ)-s) :
    hermiteWaveAction n s ≤ 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hx : s ∈ Icc (s-(2*Real.sqrt ((k+1:ℕ):ℝ)-s)/4)
      (s+(2*Real.sqrt ((k+1:ℕ):ℝ)-s)/4) := by
    constructor <;> linarith only [hg]
  exact (hermiteWave_window_frequency k s s hs hg hx).2.2.2

/-- A near-edge variance bound sufficient for a polynomial exponential
tail at the critical rank. The separated contribution is controlled by
the oscillator energy at the threshold. -/
theorem gueCountVarianceProxy_le_edge_distance (n : ℕ) (s : ℝ)
    (hs : Real.sqrt ((n+1:ℕ):ℝ) ≤ s) (hg : 8 ≤ 2*Real.sqrt ((n+1:ℕ):ℝ)-s) :
    let m := ((n+1:ℕ):ℝ)
    let S := Real.sqrt m
    let g := 2*S-s
    let ρ := Real.sqrt (S*g)
    gueCountVarianceProxy (n+1) s ≤
      100000*(1+Real.log (m+1)+S*ρ/g^2) := by
  intro m S g ρ
  let A (z : ℝ) := hermiteWave (n+1) z^2
  let B (z : ℝ) := (deriv (hermiteWave (n+1)) z)^2
  let U := ∫ x in Ioi s, A x
  let V := ∫ x in Ioi s, B x
  let M := ∫ x, B x
  have hS : 1 ≤ S := Real.le_sqrt_of_sq_le (by unfold m; norm_num)
  have hS₀ : 0 < S := zero_lt_one.trans_le hS
  have hS₂ : S^2 = m := Real.sq_sqrt (Nat.cast_nonneg _)
  have hs' : S ≤ s := hs
  have hs₀ := hS₀.trans_le hs'
  have hg' : g ≤ S := by unfold g; linarith only [hs']
  have hg₈ : 8 ≤ g := hg
  have hg₀ : 0 < g := (by norm_num : (0:ℝ) < 8).trans_le hg₈
  have hρ₀ : 0 < ρ := Real.sqrt_pos.mpr (mul_pos hS₀ hg₀)
  have hρ₂ : ρ^2 = S*g := Real.sq_sqrt (mul_nonneg hS₀.le hg₀.le)
  have hρ₁ : 1 ≤ ρ := Real.le_sqrt_of_sq_le (by
    have h := mul_le_mul hS hg₈ (by norm_num : (0:ℝ) ≤ 8) hS₀.le
    linarith only [h])
  have hρS : ρ ≤ S := (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hg' hS₀.le)).trans_eq
    (by rw [← pow_two,Real.sqrt_sq hS₀.le])
  have hWindow (x : ℝ) (hx : x ∈ Icc (s-g/4) (s+g/4)) :
      0 ≤ x ∧ 0 < hermiteWaveFrequencySq (n+1) x ∧
        ρ/2 ≤ Real.sqrt (hermiteWaveFrequencySq (n+1) x) ∧
        Real.sqrt (hermiteWaveFrequencySq (n+1) x) ≤ 2*ρ ∧
        hermiteWaveFrequencySq (n+1) x ≤ 2*ρ^2 ∧ hermiteWaveAction (n+1) x ≤ 1 := by
    obtain ⟨h₀,hL,hU,hA⟩ := hermiteWave_window_frequency n s x hs hg hx
    have hp : 0 < hermiteWaveFrequencySq (n+1) x :=
      (show 0 < S*g/4 by positivity).trans_le hL
    have hL' : ρ/2 ≤ Real.sqrt (hermiteWaveFrequencySq (n+1) x) := by
      apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt hp.le,show (ρ/2)^2 = S*g/4 by rw [div_pow,hρ₂]; norm_num]
      exact hL
    have hU' : Real.sqrt (hermiteWaveFrequencySq (n+1) x) ≤ 2*ρ := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      change hermiteWaveFrequencySq (n+1) x ≤ (2*ρ)^2
      rw [mul_pow,hρ₂]
      nlinarith only [hU,mul_nonneg hS₀.le hg₀.le]
    exact ⟨h₀,hp,hL',hU',by rw [hρ₂,← mul_assoc]; exact hU,hA⟩
  have hℓ : 0 < ρ⁻¹ := inv_pos.mpr hρ₀
  have hℓd : ρ⁻¹ ≤ g/4 := by
    refine ((inv_le_one₀ hρ₀).mpr hρ₁).trans ?_
    linarith only [hg₈]
  have hWave (x : ℝ) (hx : x ∈ Icc (s-g/4) (s+g/4)) :
      A x ≤ 100/ρ ∧ B x ≤ 100*ρ := by
    obtain ⟨hx₀,hp,hρL,hρU,_,hAct⟩ := hWindow x hx
    obtain ⟨hA,hB⟩ := hermiteWave_sq_envelope (n+1) hx₀ hp hAct
    refine ⟨hA.trans ?_,hB.trans ?_⟩
    · refine (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 9) (by positivity) hρL).trans ?_
      rw [div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right (by norm_num) hρ₀.le
    · have h := mul_le_mul_of_nonneg_left hρU (by norm_num : (0:ℝ) ≤ 36)
      linarith only [h,hρ₀]
  have hDiag (x : ℝ) (hx : x ∈ Icc s (s+ρ⁻¹)) : hermiteWaveKernel (n+1) x x ≤ 100*ρ := by
    obtain ⟨hx₀,hp,_,hρU,_,hAct⟩ := hWindow x
      ⟨(sub_le_self s (by positivity)).trans hx.1,hx.2.trans (add_le_add_right hℓd _)⟩
    rw [hermiteWaveKernel_diag,gaussianHermiteKernel_diag_eq_waveEnergy]
    have h := hermiteWaveRawEnergy_le (n+1) hx₀ hp hAct
    have hRaw : (deriv (hermiteWave (n+1)) x)^2+((n:ℝ)+1-x^2/4)*hermiteWave (n+1) x^2 ≤
        hermiteWaveRawEnergy (n+1) x := by
      unfold hermiteWaveRawEnergy hermiteWaveFrequencySq
      push_cast
      refine add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) _
    exact hRaw.trans (h.trans (by nlinarith only [hρU,hρ₀]))
  have hSWin : s ∈ Icc (s-g/4) (s+g/4) := by constructor <;> linarith only [hg₀]
  obtain ⟨hsN,hpS,_,hFreq,hFreq₂,hActS⟩ := hWindow s hSWin
  have hMass : ∫ x, A x = 1 := integral_sq_hermiteWave _
  have hU₀ : 0 ≤ U := integral_nonneg fun _ => sq_nonneg _
  have hU₁ : U ≤ 1 := by
    rw [← hMass]
    exact setIntegral_le_integral (integrable_sq_hermiteWave _) (ae_of_all _ fun _ => sq_nonneg _)
  have hU : U ≤ 180*ρ/S := by
    refine (integral_Ioi_hermiteWave_sq_le _ hs₀).trans ?_
    have hEnergy := (hermiteWaveRawEnergy_le (n+1) hsN hpS hActS).trans
      (mul_le_mul_of_nonneg_left hFreq (by norm_num : (0:ℝ) ≤ 45))
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hEnergy (by norm_num : (0:ℝ) ≤ 2))
      hs₀.le).trans ?_
    have h := div_le_div_of_nonneg_left (show 0 ≤ 180*ρ by positivity) hS₀ hs'
    convert h using 1
    ring
  have hV : V ≤ 378*S*ρ := by
    refine (integral_Ioi_sq_deriv_hermiteWave_le _ hsN).trans ?_
    have hv := abs_hermiteWave_mul_deriv_le (n+1) hsN hpS hActS
    have hTail := mul_le_mul hFreq₂ hU hU₀ (by positivity : 0 ≤ 2*ρ^2)
    have hr := mul_le_mul_of_nonneg_right hρS (show 0 ≤ ρ by positivity)
    have hR : ρ^2 ≤ S^2 := pow_le_pow_left₀ hρ₀.le hρS 2
    have hQ : ρ^2/S ≤ S := (div_le_iff₀ hS₀).mpr (by nlinarith only [hR])
    have hQ' := mul_le_mul_of_nonneg_left hQ (show 0 ≤ 360*ρ by positivity)
    have hEq : (2*ρ^2)*(180*ρ/S) = (360*ρ)*(ρ^2/S) := by ring
    rw [hEq] at hTail
    have hOne := mul_le_mul hS hρ₁ (by norm_num : (0:ℝ) ≤ 1) hS₀.le
    linarith only [hv,hTail,hQ',hOne]
  have hM₀ : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  have hM : M ≤ 2*S^2 := by
    refine (integral_sq_deriv_hermiteWave_le (n+1)).trans ?_
    change (m+1/2)*(∫ x, A x) ≤ _
    rw [hMass,mul_one,hS₂]
    have hm : 1 ≤ m := by unfold m; norm_num
    linarith only [hm]
  have hL : Real.log ((g/4)/ρ⁻¹) ≤ Real.log (m+1) := by
    apply Real.log_le_log (by positivity)
    rw [div_inv_eq_mul]
    have h := mul_le_mul hg' hρS hρ₀.le hS₀.le
    nlinarith only [h,hS₂]
  have hLog : 0 ≤ Real.log (m+1) := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hTailProd := mul_le_mul hU hM hM₀ (by positivity : 0 ≤ 180*ρ/S)
  have heq : (180*ρ/S)*(2*S^2) = 360*S*ρ := by field_simp; ring
  rw [heq] at hTailProd
  have hTailSum : U*M+V ≤ 738*S*ρ := (add_le_add hTailProd hV).trans_eq (by ring)
  have hMain := gueCountVarianceProxy_le_window n s (ρ := ρ) (ℓ := ρ⁻¹) (d := g/4) (C := 100)
    hρ₀ hℓ hℓd (by norm_num) hWave hDiag
  change gueCountVarianceProxy (n+1) s ≤
    100*ρ*ρ⁻¹+6*100^2*Real.log ((g/4)/ρ⁻¹)+(3/4)*U*(∫ y, A y)+
      2*((3/(g/4)^2)*(U*M+V*(∫ y, A y))+(3/4)*U*(∫ y, A y)) at hMain
  simp only [hMass,mul_one] at hMain
  rw [mul_assoc (100:ℝ),mul_inv_cancel₀ hρ₀.ne',mul_one] at hMain
  have hTail := mul_le_mul_of_nonneg_left hTailSum (show 0 ≤ (3:ℝ)/(g/4)^2 by positivity)
  have hConst := mul_le_mul_of_nonneg_left hU₁ (show 0 ≤ (3/4:ℝ) by norm_num)
  have hLg := mul_le_mul_of_nonneg_left hL (show 0 ≤ (6:ℝ)*100^2 by norm_num)
  have hRat : 0 ≤ S*ρ/g^2 := by positivity
  have hTailEq : (3/(g/4)^2)*(738*S*ρ) = 35424*(S*ρ/g^2) := by field_simp; ring
  rw [hTailEq] at hTail
  nlinarith only [hMain,hTail,hConst,hLg,hRat,hLog]

end
end AggarwalHuang

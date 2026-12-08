import AggarwalHuang.DysonMixedSteepHalfHeightGeometry

/-! # Individual logarithmic distances from a fixed opposite-phase core point -/
namespace AggarwalHuang
open Complex Set
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

theorem dyson_opposite_core_half_height_log_distances {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v E A P q r : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (hE : |E| ≤ P)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hCut : (P^2)⁻¹ ≤ q+r) {w z : ℂ}
    (hW : finiteDysonPhase t E x w=
      finiteDysonPhase t E x (stieltjesSpectralPoint u v)-(q:ℂ))
    (hZ : finiteDysonPhase t E x z=
      finiteDysonPhase t E x (stieltjesSpectralPoint u v)+(r:ℂ))
    (hwIm : Real.sqrt t/8*Real.exp (-4*q) ≤ w.im)
    (hzIm : Real.sqrt t/8*Real.exp (-4*r) ≤ z.im) :
    0 < ‖w-z‖ ∧ 0 < ‖w-conj z‖ ∧
      |Real.log ‖w-z‖| ≤ Real.log 768+6*Real.log P+Real.log 2+2*Real.log P+6*(q+r) ∧
      |Real.log ‖w-conj z‖| ≤ Real.log 768+6*Real.log P+Real.log 2+5*(q+r) := by
  let c := finiteDysonPhase t E x (stieltjesSpectralPoint u v)
  let B := dysonPhasePairRadiusBase (m+1) t E A c
  let H := Real.sqrt t/4
  have hH : 0 < H := by dsimp only [H];positivity
  have hH2 : 0 < H/2 := by positivity
  obtain ⟨hB,hEB⟩ := dysonPhasePairRadiusBase_bounds (n:=m+1) (E:=E) ht.le hA c
  change 1 ≤ B at hB
  change |E| ≤ B at hEB
  obtain ⟨hWN,hZN⟩ := norm_steep_pair_le_source_radius x ht hA hX hq hr hW hZ
  change ‖w‖ ≤ B+(q+r) at hWN
  change ‖z‖ ≤ B+(q+r) at hZN
  have hWH : H/2*Real.exp (-4*(q+r)) ≤ w.im := by
    have hScale : H/2=Real.sqrt t/8 := by dsimp only [H];ring
    rw [hScale]
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)).trans hwIm
    linarith only [hr]
  have hZH : H/2*Real.exp (-4*(q+r)) ≤ z.im := by
    have hScale : H/2=Real.sqrt t/8 := by dsimp only [H];ring
    rw [hScale]
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)).trans hzIm
    linarith only [hq]
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hε1 : (P^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hP)
  have hSame := dyson_steep_pair_log_distance_budget_of_cutoff x ht hB hH2
    (by norm_num : (0:ℝ) ≤ 4) hEB hWN hZN hWH hZH hε hε1 hCut hW hZ
  have hCross := dyson_cross_pair_log_distance_budget hB hH2 (by norm_num : (0:ℝ) ≤ 4)
    (add_nonneg hq hr) hWN hZN hWH (by
      have hPos : 0 < H/2*Real.exp (-4*(q+r)) := by positivity
      linarith only [hPos,hZH])
  have hPref := dyson_saddle_log_prefactors_le_commonCap x ht hv hMass hP hN hT hInv hA hAP hX hE
  change max (Real.log (2*B)) (Real.log (2*B/t+((m+1:ℕ):ℝ)/H)) ≤ Real.log 768+6*Real.log P ∧
    max (Real.log (2*B)) (-Real.log H) ≤ Real.log 768+6*Real.log P at hPref
  have hHalf := mixed_radius_log_prefactors_half_height_le (zero_lt_one.trans_le hB) ht
    (show 0 ≤ ((m+1:ℕ):ℝ) by positivity) hH
  have hSamePositive : 0 < ‖w-z‖ := by
    apply norm_pos_iff.mpr
    apply sub_ne_zero.mpr
    intro h
    have hEq := congrArg Complex.re (hW.symm.trans ((congrArg (finiteDysonPhase t E x) h).trans hZ))
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re] at hEq
    linarith only [hEq,hCut,hε]
  have hLog : -Real.log ((P^2)⁻¹)=2*Real.log P := by rw [Real.log_inv,Real.log_pow];ring
  refine ⟨hSamePositive,?_,?_,?_⟩
  · simpa only [Complex.star_def] using hCross.1
  · nlinarith only [hSame,hPref.1,hHalf.1,hLog]
  · have hCross' := hCross.2
    simp only [Complex.star_def] at hCross'
    nlinarith only [hCross',hPref.2,hHalf.2]

end
end AggarwalHuang

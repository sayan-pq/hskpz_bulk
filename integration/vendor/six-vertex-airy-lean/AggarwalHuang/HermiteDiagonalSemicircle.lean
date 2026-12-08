import AggarwalHuang.HermiteWaveOrigin

/-!
# Quantitative diagonal Hermite approximation inside the oscillatory zone
-/

namespace AggarwalHuang

open ProbabilityTheory

noncomputable section

private theorem hermiteWaveAction_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hp : 0 < hermiteWaveFrequencySq n x) : 0 ≤ hermiteWaveAction n x := by
  unfold hermiteWaveAction
  positivity

theorem abs_hermiteWaveEnergy_sub_zero_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hp : 0 < hermiteWaveFrequencySq n x) (hA : hermiteWaveAction n x ≤ 1) :
    |hermiteWaveEnergy n x-hermiteWaveEnergy n 0| ≤
      2*hermiteWaveAction n x*hermiteWaveEnergy n 0 := by
  let A := hermiteWaveAction n x
  let E := hermiteWaveEnergy n
  obtain ⟨hL,hU⟩ := hermiteWaveEnergy_bounds n hx hp
  have h₀ : 0 ≤ E 0 := hermiteWaveEnergy_nonneg _ _ (by unfold hermiteWaveFrequencySq; simp; positivity)
  have hP : 0 ≤ A := hermiteWaveAction_nonneg n hx hp
  have hPos := Real.abs_exp_sub_one_le (show |A| ≤ 1 by rwa [abs_of_nonneg hP])
  have hNeg := Real.abs_exp_sub_one_le (show |-A| ≤ 1 by rwa [abs_neg,abs_of_nonneg hP])
  rw [abs_of_nonneg hP] at hPos
  rw [abs_neg,abs_of_nonneg hP] at hNeg
  have hm := mul_le_mul_of_nonneg_right (abs_le.mp hNeg).1 h₀
  have hM := mul_le_mul_of_nonneg_right (abs_le.mp hPos).2 h₀
  change |E x-E 0| ≤ 2*A*E 0
  change E 0*Real.exp (-A) ≤ E x at hL
  change E x ≤ E 0*Real.exp A at hU
  exact abs_le.mpr ⟨by linarith only [hm,hL],by linarith only [hM,hU]⟩

theorem hermiteWaveEnergy_scaled_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hp : 0 < hermiteWaveFrequencySq n x) (hA : hermiteWaveAction n x ≤ 1) :
    Real.pi*hermiteWaveEnergy n x ≤ 9 := by
  let E := hermiteWaveEnergy n
  have h₀ : 0 ≤ E 0 := hermiteWaveEnergy_nonneg _ _ (by unfold hermiteWaveFrequencySq; simp; positivity)
  have hd := (abs_le.mp (abs_hermiteWaveEnergy_sub_zero_le n hx hp hA)).2
  have hq : E x ≤ 3*E 0 := by
    have h := mul_le_mul_of_nonneg_right hA (show 0 ≤ 2*E 0 by positivity)
    change E x-E 0 ≤ 2*hermiteWaveAction n x*E 0 at hd
    linarith only [hd,h]
  have hz := (abs_le.mp (hermiteWaveEnergy_zero_error n)).2
  have hInv : 2/((n:ℝ)+1) ≤ 2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hInit : Real.pi*E 0 ≤ 3 := by linarith only [hz,hInv]
  have hm := mul_le_mul_of_nonneg_left hq Real.pi_pos.le
  linarith only [hm,hInit]

private theorem hermiteWaveEnergy_difference_scaled_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hp : 0 < hermiteWaveFrequencySq n x) (hA : hermiteWaveAction n x ≤ 1) :
    |Real.pi*hermiteWaveEnergy n x-1| ≤
      6*hermiteWaveAction n x+2/((n:ℝ)+1) := by
  let E := hermiteWaveEnergy n
  let A := hermiteWaveAction n x
  have hz := hermiteWaveEnergy_zero_error n
  have hInv : 2/((n:ℝ)+1) ≤ 2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hInit : Real.pi*E 0 ≤ 3 := by
    change |Real.pi*E 0-1| ≤ _ at hz
    linarith only [(abs_le.mp hz).2,hInv]
  have hDiff := abs_hermiteWaveEnergy_sub_zero_le n hx hp hA
  change |E x-E 0| ≤ 2*A*E 0 at hDiff
  change |Real.pi*E x-1| ≤ 6*A+_
  refine (abs_sub_le (Real.pi*E x) (Real.pi*E 0) 1).trans (add_le_add ?_ hz)
  rw [← mul_sub,abs_mul,abs_of_nonneg Real.pi_pos.le]
  refine (mul_le_mul_of_nonneg_left hDiff Real.pi_pos.le).trans ?_
  have h := mul_le_mul_of_nonneg_left hInit (show 0 ≤ 2*A by
    exact mul_nonneg (by norm_num) (hermiteWaveAction_nonneg n hx hp))
  linarith only [h]

private theorem hermiteWaveKernelEnergy_error (n : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hp : 0 < hermiteWaveFrequencySq n x) (hA : hermiteWaveAction n x ≤ 1) :
    let p := hermiteWaveFrequencySq n x
    let R := Real.sqrt p
    |(deriv (hermiteWave n) x)^2+(p-1/2)*(hermiteWave n x)^2-R*hermiteWaveEnergy n x| ≤
      (2*(x/(8*p))+1/(2*R))*hermiteWaveEnergy n x := by
  intro p R
  let E := hermiteWaveEnergy n x
  let v := hermiteWave n x
  let d := deriv (hermiteWave n) x
  let q := hermiteWaveCorrectedDerivative n x
  let b := x/(8*p)
  have hp' : 0 < p := hp
  have hR : 0 < R := Real.sqrt_pos.mpr hp'
  have hR₂ : R^2 = p := Real.sq_sqrt hp'.le
  have hb : 0 ≤ b := by unfold b; positivity
  have hA' : b/R ≤ 1 := by rwa [show b/R = hermiteWaveAction n x by unfold b hermiteWaveAction; rw [div_div]]
  have hE : 0 ≤ E := hermiteWaveEnergy_nonneg n x hp
  have hE' : E*R = q^2+p*v^2 := by
    change ((q^2+p*v^2)/R)*R = _
    field_simp
  have hD : d = q+b*v := by
    change d = d+(-x/(8*p))*v+x/(8*p)*v
    ring
  have hCouple : |2*q*v| ≤ E := by
    apply (le_div_iff₀ hR).mpr
    change |2*q*v| * R ≤ q^2+p*v^2
    rw [← hR₂,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),← sq_abs q,← sq_abs v]
    nlinarith only [sq_nonneg (|q|-R*|v|)]
  have hv : v^2 ≤ E/R := by
    apply (le_div_iff₀ hR).mpr
    apply le_of_mul_le_mul_right _ hR
    rw [hE',mul_assoc,← pow_two,hR₂]
    linarith only [sq_nonneg q]
  have hB : (b^2+1/2)/R ≤ b+1/(2*R) := by
    have h := mul_le_mul_of_nonneg_left hA' hb
    calc
      _ = b*(b/R)+1/(2*R) := by ring
      _ ≤ _ := add_le_add_left (by simpa only [mul_one] using h) _
  change |d^2+(p-1/2)*v^2-R*E| ≤ _
  rw [mul_comm R E,hE',hD,show (q+b*v)^2+(p-1/2)*v^2-(q^2+p*v^2) =
    b*(2*q*v)+(b^2-1/2)*v^2 by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul b,abs_mul (b^2-1/2),abs_of_nonneg hb,abs_of_nonneg (sq_nonneg v)]
  have hBE : |b^2-1/2| * v^2 ≤ (b^2+1/2)*(E/R) :=
    mul_le_mul ((abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg (sq_nonneg b),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)])) hv
      (sq_nonneg _) (by positivity)
  have hCE : (b^2+1/2)*(E/R) ≤ (b+1/(2*R))*E := by
    have heq : (b^2+1/2)*(E/R) = ((b^2+1/2)/R)*E := by ring
    exact heq.le.trans (mul_le_mul_of_nonneg_right hB hE)
  have hDE := mul_le_mul_of_nonneg_left hCouple hb
  change b*|2*q*v| + |b^2-1/2| * v^2 ≤ (2*b+1/(2*R))*E
  linarith only [hBE,hCE,hDE]

/-- The diagonal projection agrees with the semicircle density up to the
inverse distance from the turning point, on the indicated interior zone. -/
theorem gaussianHermiteKernel_diag_semicircle_error (n : ℕ) (hn : 0 < n)
    {x : ℝ} (hx : 0 ≤ x) (he : x < 2*Real.sqrt (n:ℝ)) (hA : hermiteWaveAction n x ≤ 1) :
    |Real.pi*(gaussianPDFReal 0 1 x*gaussianHermiteKernel n x x)-
      Real.sqrt ((n:ℝ)-x^2/4)| ≤ 26/(2*Real.sqrt (n:ℝ)-x) := by
  let N := (n:ℝ)
  let p₀ := N-x^2/4
  let p := hermiteWaveFrequencySq n x
  let R := Real.sqrt p
  let R₀ := Real.sqrt p₀
  let S := Real.sqrt N
  let η := 2*S-x
  let b := x/(8*p)
  let D := gaussianPDFReal 0 1 x*gaussianHermiteKernel n x x
  let E := hermiteWaveEnergy n x
  have hN : 0 < N := by change (0:ℝ) < (n:ℝ); exact_mod_cast hn
  have hS : 0 < S := Real.sqrt_pos.mpr hN
  have hS₂ : S^2 = N := Real.sq_sqrt hN.le
  have hη : 0 < η := sub_pos.mpr he
  have hp₀' : p₀ = η*(2*S+x)/4 := by unfold p₀ η; rw [← hS₂]; ring
  have hp₀ : 0 < p₀ := by rw [hp₀']; positivity
  have hp' : p = p₀+1/2 := by unfold p hermiteWaveFrequencySq p₀ N; ring
  have hp : 0 < p := by rw [hp']; positivity
  have hR : 0 < R := Real.sqrt_pos.mpr hp
  have hR₂ : R^2 = p := Real.sq_sqrt hp.le
  have hB : 0 ≤ b := by unfold b; positivity
  have hE : 0 ≤ E := hermiteWaveEnergy_nonneg _ _ hp
  have hDen : D = (deriv (hermiteWave n) x)^2+(p-1/2)*(hermiteWave n x)^2 := by
    have hDiff : p-1/2 = N-x^2/4 := by unfold p hermiteWaveFrequencySq N; ring
    rw [hDiff]
    unfold D N
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [gaussianHermiteKernel_diag_eq_waveEnergy]
    push_cast
    rfl
  have hDiag := hermiteWaveKernelEnergy_error n hx hp hA
  change |(deriv (hermiteWave n) x)^2+(p-1/2)*(hermiteWave n x)^2-R*E| ≤
    (2*b+1/(2*R))*E at hDiag
  rw [← hDen] at hDiag
  have hScale := mul_le_mul_of_nonneg_left hDiag Real.pi_pos.le
  have hEbound : Real.pi*E ≤ 9 := hermiteWaveEnergy_scaled_le n hx hp hA
  have hDiag' : |Real.pi*D-R*(Real.pi*E)| ≤ 9*(2*b+1/(2*R)) := by
    rw [show Real.pi*D-R*(Real.pi*E) = Real.pi*(D-R*E) by ring,abs_mul,abs_of_nonneg Real.pi_pos.le]
    refine hScale.trans ?_
    have h := mul_le_mul_of_nonneg_right hEbound (show 0 ≤ 2*b+1/(2*R) by positivity)
    linarith only [h]
  have hRate : R*hermiteWaveAction n x = b := by
    change R*(x/(8*p*R)) = x/(8*p)
    field_simp
  have hDiff := mul_le_mul_of_nonneg_left (hermiteWaveEnergy_difference_scaled_le n hx hp hA) hR.le
  have hMid : |R*(Real.pi*E)-R| ≤ 6*b+2*R/(N+1) := by
    rw [show R*(Real.pi*E)-R = R*(Real.pi*E-1) by ring,abs_mul,abs_of_nonneg hR.le]
    refine hDiff.trans_eq ?_
    change R*(6*hermiteWaveAction n x+2/(N+1)) = _
    rw [mul_add,show R*(6*hermiteWaveAction n x) = 6*(R*hermiteWaveAction n x) by ring,hRate]
    ring
  have hR₀R : R₀ ≤ R := Real.sqrt_le_sqrt (by rw [hp']; linarith)
  have hRdiff : |R-R₀| ≤ 1/(2*R) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hR₀R)]
    apply (le_div_iff₀ (by positivity : 0 < 2*R)).mpr
    have h₂ : R₀^2 = p₀ := Real.sq_sqrt hp₀.le
    have hh : (R-R₀)*R ≤ (R-R₀)*(R+R₀) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg p₀))
      (sub_nonneg.mpr hR₀R)
    nlinarith only [hh,hR₂,h₂,hp']
  have hLocal : |Real.pi*D-R₀| ≤ 24*b+5/R+2*R/(N+1) := by
    have h := (abs_sub_le (Real.pi*D) (R*(Real.pi*E)) R₀).trans
      (add_le_add hDiag' ((abs_sub_le _ R _).trans (add_le_add hMid hRdiff)))
    exact h.trans_eq (by ring)
  have hpLower : η*S/2 ≤ p := by
    rw [hp',hp₀']
    nlinarith only [mul_nonneg hη.le hx]
  have hpLower' : η^2/4 ≤ p := by
    rw [hp',hp₀']
    have h := mul_le_mul_of_nonneg_left (show η ≤ 2*S+x by unfold η; linarith only [hx]) hη.le
    nlinarith only [h]
  have hX : 24*b ≤ 12/η := by
    rw [show 24*b = 3*x/p by unfold b; ring,div_le_div_iff₀ hp hη]
    have hd := mul_le_mul_of_nonneg_right he.le hη.le
    nlinarith only [hpLower,hd]
  have hY : 5/R ≤ 10/η := by
    rw [div_le_div_iff₀ hR hη]
    have hd : η/2 ≤ R := by
      apply (sq_le_sq₀ (by positivity) hR.le).mp
      nlinarith only [hpLower',hR₂]
    linarith only [hd]
  have hZ : 2*R/(N+1) ≤ 4/η := by
    rw [div_le_div_iff₀ (by positivity : 0 < N+1) hη]
    have h₁ : R ≤ Real.sqrt (N+1) := Real.sqrt_le_sqrt (by
      unfold p hermiteWaveFrequencySq N
      linarith only [sq_nonneg x])
    have h₂ : η ≤ 2*Real.sqrt (N+1) := by
      have h := Real.sqrt_le_sqrt (show N ≤ N+1 by linarith)
      unfold η S
      linarith only [h,hx]
    have h := mul_le_mul h₁ h₂ hη.le (Real.sqrt_nonneg _)
    have hf := Real.sq_sqrt (show 0 ≤ N+1 by positivity)
    nlinarith only [h,hf]
  change |Real.pi*D-R₀| ≤ 26/η
  exact hLocal.trans ((add_le_add (add_le_add hX hY) hZ).trans_eq (by ring))

end
end AggarwalHuang

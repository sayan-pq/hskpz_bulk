import AggarwalHuang.HermiteKernelEdgeLimit

/-!
# Uniform spatial domination of the extended Hermite kernel

The diagonal Mehler bound controls a weighted Cauchy inequality at
two sites. The resulting majorant is integrable at the right edge in
both spatial coordinates.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

private theorem weighted_product_le (a X Y : ℝ) (ha : 0 < a) :
    |X| * |Y| ≤ (a*X^2+a⁻¹*Y^2)/2 := by
  have h := sq_nonneg (a * |X| - |Y|)
  rw [show (a * |X| - |Y|)^2 =
    a^2 * |X|^2 + |Y|^2 - 2*a*(|X| * |Y|) by ring,sq_abs,sq_abs] at h
  have hDiv : 2*a*(|X| * |Y|) ≤ a^2*X^2+Y^2 := by linarith only [h]
  have hD : 2*a*(|X| * |Y|) ≤ 2*a*((a*X^2+a⁻¹*Y^2)/2) := by
    refine hDiv.trans_eq ?_
    field_simp [ha.ne']
  exact le_of_mul_le_mul_left hD (by positivity)

private theorem hermiteMeshTerm_bound_by_diagonals (forward : Bool) {n : ℕ} (hn : 0 < n)
    {d D a : ℝ} (hD : 0 < D) (ha : 0 < a) (hDir : if forward then D ≤ d else d ≤ D)
    (x y : ℝ) :
    |∫ z in Ici (0:ℝ), hermiteMeshTerm forward n d x y z| ≤
      (a * (hermiteEdgeStep n * ∑' k, Real.exp (D*spectralEdgeOffset n k) *
          hermiteEdgeTransplanted n k x^2) +
        a⁻¹ * (hermiteEdgeStep n * ∑' k, Real.exp (D*spectralEdgeOffset n k) *
          hermiteEdgeTransplanted n k y^2))/2 := by
  let Mx (k : ℕ) := Real.exp (D*spectralEdgeOffset n k)*hermiteEdgeTransplanted n k x^2
  let My (k : ℕ) := Real.exp (D*spectralEdgeOffset n k)*hermiteEdgeTransplanted n k y^2
  let M (k : ℕ) := (a*Mx k + a⁻¹*My k)/2
  let g (j : ℕ) := if spectralMeshValid forward n j then M (spectralMeshDegreeAt forward n j) else 0
  have hN := (hermiteEdgeStep_pos hn).le
  have hd : forward = true → 0 < d := by
    intro h
    subst forward
    exact hD.trans_le hDir
  have hSx : Summable Mx := summable_hermiteSpectralDiagonal hn hD x
  have hSy : Summable My := summable_hermiteSpectralDiagonal hn hD y
  have hM : Summable M := ((hSx.mul_left a).add (hSy.mul_left a⁻¹)).div_const 2
  have hMn (k : ℕ) : 0 ≤ M k := by unfold M Mx My; positivity
  have hg : Summable g := summable_valid_spectralDegrees forward n hM
  have hTerm (j : ℕ) : |hermiteMeshCoefficient forward n d x y j| ≤ g j := by
    by_cases hv : spectralMeshValid forward n j
    · let k := spectralMeshDegreeAt forward n j
      have hExp : d*spectralEdgeOffset n k ≤ D*spectralEdgeOffset n k := by
        have hOff := hermiteMeshCoefficient_offset forward j hv
        cases forward
        · have h₁ : 0 ≤ spectralEdgeOffset n k := by
            change 0 ≤ spectralEdgeOffset n (spectralMeshDegreeAt false n j)
            rw [hOff]
            simp only [Bool.false_eq_true,if_false]
            positivity
          exact mul_le_mul_of_nonneg_right hDir h₁
        · have h₁ : spectralEdgeOffset n k ≤ 0 := by
            change spectralEdgeOffset n (spectralMeshDegreeAt true n j) ≤ 0
            rw [hOff]
            simp only [if_true]
            exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hN
          exact mul_le_mul_of_nonpos_right hDir h₁
      simp only [g,hermiteMeshCoefficient,if_pos hv]
      change |hermiteSpectralTerm n k d x y| ≤ M k
      simp only [hermiteSpectralTerm,abs_mul,Real.abs_exp]
      have h := weighted_product_le a (hermiteEdgeTransplanted n k x)
        (hermiteEdgeTransplanted n k y) ha
      calc
        _ ≤ Real.exp (d*spectralEdgeOffset n k) *
            ((a*hermiteEdgeTransplanted n k x^2+a⁻¹*hermiteEdgeTransplanted n k y^2)/2) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
        _ ≤ Real.exp (D*spectralEdgeOffset n k) *
            ((a*hermiteEdgeTransplanted n k x^2+a⁻¹*hermiteEdgeTransplanted n k y^2)/2) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hExp) (by positivity)
        _ = _ := by dsimp only [M,Mx,My]; ring
    · simp [g,hermiteMeshCoefficient,hv]
  have hAbs := summable_abs_hermiteMeshCoefficient forward hn hd x y
  have hTs : |∑' j, hermiteMeshCoefficient forward n d x y j| ≤ ∑' j, g j := by
    have hNorm : Summable (fun j : ℕ => ‖hermiteMeshCoefficient forward n d x y j‖) := by
      simpa only [Real.norm_eq_abs] using hAbs
    have h := norm_tsum_le_tsum_norm hNorm
    simp only [Real.norm_eq_abs] at h
    exact h.trans (hAbs.tsum_le_tsum hTerm hg)
  rw [integral_hermiteMeshTerm_eq_sum forward hn hd,abs_mul,abs_of_nonneg hN]
  refine (mul_le_mul_of_nonneg_left (hTs.trans
    (sum_valid_spectralDegrees_le forward n hMn hM)) hN).trans_eq ?_
  dsimp only [M]
  rw [tsum_div_const,(hSx.mul_left a).tsum_add (hSy.mul_left a⁻¹),tsum_mul_left,tsum_mul_left]
  dsimp only [Mx,My]
  ring

private theorem diagonal_bound_above {D : ℝ} (hD : 0 < D) {n : ℕ} (hn : 0 < n)
    (hStep : D*hermiteEdgeStep n ≤ 1) {A x : ℝ} (hAx : A ≤ x) :
    (hermiteEdgeStep n * ∑' k, Real.exp (D*spectralEdgeOffset n k) *
      hermiteEdgeTransplanted n k x^2) ≤
      Real.sqrt (1/(Real.pi*D))*Real.exp (D^3/12+D*max (-A) 0)*Real.exp (-(D/2)*x) := by
  have hE : ∀ k : ℕ, D*spectralEdgeOffset n k = ((n:ℝ)-(k:ℝ))*D*hermiteEdgeStep n := by
    intro k
    unfold spectralEdgeOffset
    ring
  simp only [hE]
  refine (hermiteEdge_mehler_weight_bound_of_step hD hn hStep x).trans ?_
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left
    (max_le_max (neg_le_neg hAx) (le_refl (0:ℝ))) hD.le
  have h₂ := mul_le_mul_of_nonneg_left (le_max_left x (0:ℝ))
    (show 0 ≤ D/2 by positivity)
  linarith only [h₁,h₂]

/-- At any pair of fixed times, the prelimit kernel has a uniform
integrable majorant on a right half-line, including at equal times. -/
theorem exists_rescaledExtendedHermiteKernel_exponential_bound (s t A : ℝ) :
    ∃ C > 0, ∃ b > 0, ∀ᶠ n : ℕ in atTop, ∀ x ≥ A, ∀ y ≥ A,
      |rescaledExtendedHermiteKernel n s x t y| ≤ C*Real.exp (-b*(x+y)) := by
  let D := if s<t then (t-s)/2 else 1
  let b := D/4
  let C := Real.sqrt (1/(Real.pi*D))*Real.exp (D^3/12+D*max (-A) 0)
  have hD : 0 < D := by
    by_cases hst : s<t
    · simpa only [D,if_pos hst] using div_pos (sub_pos.mpr hst) (by norm_num : 0 < (2:ℝ))
    · simpa only [D,if_neg hst] using (zero_lt_one : (0:ℝ)<1)
  have hb : 0 < b := by unfold b; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,b,hb,?_⟩
  have hStep : ∀ᶠ n : ℕ in atTop, D*hermiteEdgeStep n ≤ 1 :=
    ((tendsto_hermiteEdgeStep.mono_right nhdsWithin_le_nhds).const_mul D).eventually_le_const
      (by simpa only [mul_zero] using (zero_lt_one : (0:ℝ)<1))
  filter_upwards [eventually_gt_atTop 0,hStep] with n hn hN x hx y hy
  let a := Real.exp (b*(x-y))
  have ha : 0 < a := Real.exp_pos _
  have he₁ : a*(C*Real.exp (-(D/2)*x)) = C*Real.exp (-b*(x+y)) := by
    dsimp only [a,b]
    rw [mul_left_comm,← Real.exp_add]
    congr 2
    ring
  have he₂ : a⁻¹*(C*Real.exp (-(D/2)*y)) = C*Real.exp (-b*(x+y)) := by
    dsimp only [a,b]
    rw [← Real.exp_neg,mul_left_comm,← Real.exp_add]
    congr 2
    ring
  have hX := diagonal_bound_above hD hn hN hx
  have hY := diagonal_bound_above hD hn hN hy
  change _ ≤ C*Real.exp (-(D/2)*x) at hX
  change _ ≤ C*Real.exp (-(D/2)*y) at hY
  have hFin := add_le_add (mul_le_mul_of_nonneg_left hX ha.le)
    (mul_le_mul_of_nonneg_left hY (inv_nonneg.mpr ha.le))
  rw [he₁,he₂] at hFin
  have hBound (forward : Bool) (hDir : if forward then D ≤ t-s else t-s ≤ D) :
      |∫ z in Ici (0:ℝ), hermiteMeshTerm forward n (t-s) x y z| ≤
        C*Real.exp (-b*(x+y)) := by
    refine (hermiteMeshTerm_bound_by_diagonals forward hn hD ha hDir x y).trans
      ((div_le_div_of_nonneg_right hFin (show (0:ℝ) ≤ 2 by norm_num)).trans_eq ?_)
    ring
  rw [rescaledExtendedHermiteKernel_eq_integral hn]
  by_cases hst : s<t
  · rw [if_pos hst,abs_neg]
    apply hBound true
    simp only [if_true,D,if_pos hst]
    linarith only [sub_pos.mpr hst]
  · rw [if_neg hst]
    apply hBound false
    simp only [Bool.false_eq_true,if_false,D,if_neg hst]
    linarith only [le_of_not_gt hst]

end

end AggarwalHuang

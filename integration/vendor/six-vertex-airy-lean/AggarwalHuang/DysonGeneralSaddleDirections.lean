import AggarwalHuang.DysonGeneralSaddleLinearization

/-!
# Orthogonal steep local directions at arbitrary positive Dyson saddles
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem exists_unit_opposite_phase_directions (H : ℂ) :
    ∃ b c : ℂ, ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ H*b^2 = -(‖H‖:ℂ) ∧
      H*c^2 = (‖H‖:ℂ) ∧ b = I*c := by
  let c := Complex.exp (-((Complex.arg H/2:ℝ):ℂ)*I)
  have hNorm : ‖c‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hC : c^2 = Complex.exp (-((Complex.arg H:ℝ):ℂ)*I) := by
    dsimp only [c]
    rw [pow_two,← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hHC : H*c^2 = (‖H‖:ℂ) := by
    rw [hC]
    calc
      _ = (‖H‖:ℂ)*Complex.exp ((Complex.arg H:ℂ)*I)*Complex.exp (-((Complex.arg H:ℝ):ℂ)*I) := by
        rw [Complex.norm_mul_exp_arg_mul_I]
      _ = _ := by
        rw [mul_assoc,← Complex.exp_add]
        simp only [neg_mul,add_neg_cancel,Complex.exp_zero,mul_one]
  refine ⟨I*c,c,?_,hNorm,?_,hHC,rfl⟩
  · rw [norm_mul,Complex.norm_I,hNorm,mul_one]
  · rw [mul_pow,Complex.I_sq,neg_one_mul,mul_neg,hHC]

theorem hasDerivAt_signed_re_finiteDysonPhase_generalRay
    {n : ℕ} (x : Fin n → ℝ) {t u v σ q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (hσ : σ^2 = 1)
    (b : ℂ) (hb : ‖b‖ = 1)
    (hQuad : σ*(dysonSaddleHessian x u v*b^2).re = -‖dysonSaddleHessian x u v‖)
    (hq : |q| ≤ v/100) :
    let s := (u:ℂ)+(v:ℂ)*I
    let y := dysonGraphEdge t x u v
    ∃ d : ℝ, HasDerivAt (fun r : ℝ => σ*(finiteDysonPhase t y x (s+(r:ℂ)*b)).re) d q ∧
      |d+‖dysonSaddleHessian x u v‖*q| ≤ (3/100:ℝ)*‖dysonSaddleHessian x u v‖*|q| := by
  intro s y
  let W (r : ℝ) := s+(r:ℂ)*b
  let F (w : ℂ) := (w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹
  let H := dysonSaddleHessian x u v
  have hDiff : W q-s = (q:ℂ)*b := by dsimp only [W]; ring
  have hDist : ‖W q-s‖ = |q| := by
    rw [hDiff,norm_mul,Complex.norm_real,Real.norm_eq_abs,hb,mul_one]
  have hDisk : ‖W q-s‖ ≤ v/2 := by rw [hDist]; linarith only [hq,hv]
  have hPos : 0 < (W q).im := by
    have h := Complex.abs_im_le_norm (W q-s)
    rw [hDist,Complex.sub_im] at h
    have hs : s.im = v := by simp [s]
    rw [hs] at h
    have hLower := (abs_le.mp h).1
    linarith only [hq,hLower,hv]
  have hSlit (i : Fin n) : W q-(x i:ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hPos.ne'))
  have hW : HasDerivAt W b q := by
    unfold W
    simpa only [id_eq, Complex.ofReal_one, one_mul] using ((hasDerivAt_id q).ofReal_comp.mul_const b).const_add s
  have hP := (hasDerivAt_finiteDysonPhase x ht y (W q) hSlit).scomp q hW
  have hD := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt q hP).const_mul σ
  change HasDerivAt (fun r : ℝ => σ*(finiteDysonPhase t y x (W r)).re)
    (σ*(b*F (W q)).re) q at hD
  refine ⟨σ*(b*F (W q)).re,hD,?_⟩
  have hLeading : b*(H*(W q-s)) = (H*b^2)*(q:ℂ) := by rw [hDiff]; ring
  have hReal : (b*(F (W q)-H*(W q-s))).re =
      (b*F (W q)).re-q*(H*b^2).re := by
    rw [mul_sub,hLeading,Complex.sub_re]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    ring
  have hEq : σ*(b*F (W q)).re+‖H‖*q = σ*(b*(F (W q)-H*(W q-s))).re := by
    rw [hReal]
    change σ*(H*b^2).re = -‖H‖ at hQuad
    linear_combination q*hQuad
  rw [hEq,abs_mul]
  have hAbsσ : |σ| = 1 := by rw [← Real.sqrt_sq_eq_abs,hσ,Real.sqrt_one]
  rw [hAbsσ,one_mul]
  have hLin := norm_dysonPhaseDeriv_sub_hessian_le x ht hv hMass hDisk
  change ‖F (W q)-H*(W q-s)‖ ≤ 3*‖H‖/v*‖W q-s‖^2 at hLin
  rw [hDist] at hLin
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,hb,one_mul]
  apply hLin.trans
  have h := mul_le_mul_of_nonneg_left hq (show 0 ≤ 3*‖H‖*|q| by positivity)
  have he : 3*‖H‖/v*|q|^2 = (3*‖H‖*|q|^2)/v := by ring
  rw [he]
  apply (div_le_iff₀ hv).mpr
  nlinarith only [h]

/-- Unit steep directions have a quadratic phase loss on a universal fraction of the
saddle-height disk, for every finite starting configuration. -/
theorem signed_re_finiteDysonPhase_generalRay_le
    {n : ℕ} (x : Fin n → ℝ) {t u v σ ρ : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (hσ : σ^2 = 1)
    (b : ℂ) (hb : ‖b‖ = 1)
    (hQuad : σ*(dysonSaddleHessian x u v*b^2).re = -‖dysonSaddleHessian x u v‖)
    (hρ : |ρ| ≤ v/100) :
    let s := (u:ℂ)+(v:ℂ)*I
    let y := dysonGraphEdge t x u v
    σ*((finiteDysonPhase t y x (s+(ρ:ℂ)*b)).re-(finiteDysonPhase t y x s).re) ≤
      -(‖dysonSaddleHessian x u v‖/4)*ρ^2 := by
  intro s y
  let H := dysonSaddleHessian x u v
  let P (r : ℝ) := σ*(finiteDysonPhase t y x (s+(r:ℂ)*b)).re+‖H‖*r^2/4
  have hP (r : ℝ) : HasDerivAt (fun q : ℝ => ‖H‖*q^2/4) (‖H‖*r/2) r := by
    convert (((hasDerivAt_id r).pow 2).const_mul ‖H‖).div_const 4 using 1
    · rfl
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,id_eq,mul_one]
    ring
  have hD (r : ℝ) (hr : |r| ≤ v/100) : ∃ d : ℝ, HasDerivAt P d r ∧
      (0 ≤ r → d ≤ 0) ∧ (r ≤ 0 → 0 ≤ d) := by
    obtain ⟨d,hd,hError⟩ := hasDerivAt_signed_re_finiteDysonPhase_generalRay x ht hv hMass hσ b hb hQuad hr
    refine ⟨d+‖H‖*r/2,hd.add (hP r),?_,?_⟩
    · intro hr₀
      rw [abs_of_nonneg hr₀] at hError
      have h := (abs_le.mp hError).2
      have hN := mul_nonneg (norm_nonneg H) hr₀
      nlinarith only [h,hN]
    · intro hr₀
      rw [abs_of_nonpos hr₀] at hError
      have h := (abs_le.mp hError).1
      have hN := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg H) hr₀
      nlinarith only [h,hN]
  have hZero : P 0 = σ*(finiteDysonPhase t y x s).re := by simp [P]
  have hResult : P ρ ≤ P 0 := by
    rcases le_or_gt 0 ρ with hPos | hNeg
    · have hR (r : ℝ) (hr : r ∈ Icc 0 ρ) : |r| ≤ v/100 := by
        rw [abs_of_nonneg hr.1]
        exact hr.2.trans (by rwa [abs_of_nonneg hPos] at hρ)
      have hAnti : AntitoneOn P (Icc 0 ρ) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun r hr => ((hD r (hR r hr)).choose_spec.1.continuousAt).continuousWithinAt)
        · intro r hr
          exact (hD r (hR r (interior_subset hr))).choose_spec.1.differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro r hr
          obtain ⟨d,hd,he,-⟩ := hD r (hR r ⟨hr.1.le,hr.2.le⟩)
          rw [hd.deriv]
          exact he hr.1.le
      exact hAnti ⟨le_rfl,hPos⟩ ⟨hPos,le_rfl⟩ hPos
    · have hR (r : ℝ) (hr : r ∈ Icc ρ 0) : |r| ≤ v/100 := by
        rw [abs_of_nonpos hr.2]
        have hρ' := hρ
        rw [abs_of_neg hNeg] at hρ'
        linarith only [hr.1,hρ']
      have hMono : MonotoneOn P (Icc ρ 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun r hr => ((hD r (hR r hr)).choose_spec.1.continuousAt).continuousWithinAt)
        · intro r hr
          exact (hD r (hR r (interior_subset hr))).choose_spec.1.differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro r hr
          obtain ⟨d,hd,-,he⟩ := hD r (hR r ⟨hr.1.le,hr.2.le⟩)
          rw [hd.deriv]
          exact he hr.2.le
      exact hMono ⟨le_rfl,hNeg.le⟩ ⟨hNeg.le,le_rfl⟩ hNeg.le
  rw [hZero] at hResult
  dsimp only [P] at hResult
  nlinarith only [hResult]

end
end AggarwalHuang

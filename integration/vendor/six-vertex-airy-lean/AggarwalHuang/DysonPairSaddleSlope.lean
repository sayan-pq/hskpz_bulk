import AggarwalHuang.DysonPairSaddleFactor

/-!
# Transverse local directions at the complex Dyson saddles
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

/-- Two oppositely tilted directions through the upper saddle. -/
def dysonPairSaddleRay (σ u v ρ : ℝ) : ℂ :=
  ((u+σ*ρ/2:ℝ):ℂ)+((v+ρ:ℝ):ℂ)*I

private theorem coeff_along_pairRay {σ u v ρ : ℝ} (hσ : σ^2=1) :
    let W := dysonPairSaddleRay σ u v ρ
    let zPlus := (u:ℂ)+(v:ℂ)*I
    let zMinus := (u:ℂ)-(v:ℂ)*I
    let B := ((((σ/2:ℝ):ℂ)+I)*(W-zPlus)*(W-zMinus))
    B.re = -σ*((11/8:ℝ)*ρ^2+2*v*ρ) ∧ B.im = -((1/4:ℝ)*ρ^2+(3/2:ℝ)*v*ρ) := by
  dsimp only [dysonPairSaddleRay]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,one_mul,mul_one,zero_add,add_zero,sub_zero,zero_sub,sub_self]
  constructor
  · linear_combination (σ*ρ^2/8)*hσ
  · linear_combination ((3/4:ℝ)*ρ^2+v*ρ/2)*hσ

private theorem re_inv_dysonPair_denom {d p a : ℝ} (hd : 0<d) (hp : 0<p) :
    let z := (d:ℂ)*((p:ℂ)+(a:ℂ)*I)
    (z⁻¹).re=d⁻¹*(p/(p^2+a^2)) ∧ (z⁻¹).im=-(a/p)*(z⁻¹).re := by
  intro z
  have hRe : z.re=d*p := by simp [z,Complex.add_re,Complex.mul_re]
  have hIm : z.im=d*a := by simp [z,Complex.add_im,Complex.mul_im]
  have hN : Complex.normSq z=d^2*(p^2+a^2) := by
    rw [Complex.normSq_apply,hRe,hIm]
    ring
  have hPos : 0<p^2+a^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) (sq_nonneg _)
  constructor
  · rw [Complex.inv_re,hRe,hN]
    field_simp [hd.ne',hPos.ne']
  · rw [Complex.inv_im,Complex.inv_re,hIm,hRe,hN]
    field_simp [hd.ne',hp.ne',hPos.ne']

private theorem complex_weighted_resolvent_re_im_bounds {n : ℕ} (D p : Fin n → ℝ)
    (hD : ∀ i, 0<D i) (hp : ∀ i, p i∈Icc (1/2:ℝ) (3/2))
    {a : ℝ} (ha : a∈Icc (0:ℝ) (1/8)) :
    let S := ∑ i, ((D i:ℂ)*((p i:ℂ)+(a:ℂ)*I))⁻¹
    (∑ i, (D i)⁻¹)/5 ≤ S.re ∧ -(S.re/4) ≤ S.im ∧ S.im ≤ 0 := by
  intro S
  let z (i : Fin n) := ((D i:ℂ)*((p i:ℂ)+(a:ℂ)*I))⁻¹
  have hp' (i : Fin n) : 0<p i := (by norm_num : (0:ℝ)<1/2).trans_le (hp i).1
  have hInv (i : Fin n) := re_inv_dysonPair_denom (hD i) (hp' i) (a:=a)
  have hRe (i : Fin n) : (D i)⁻¹/5 ≤ (z i).re := by
    rw [show (z i).re=(D i)⁻¹*(p i/((p i)^2+a^2)) from (hInv i).1,
      div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (hD i).le)
    have hPos : 0<(p i)^2+a^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos (hp' i)) (sq_nonneg _)
    apply (le_div_iff₀ hPos).2
    have hpp := pow_le_pow_left₀ (hp' i).le (hp i).2 2
    have haa := pow_le_pow_left₀ ha.1 ha.2 2
    nlinarith only [hpp,haa,(hp i).1]
  have hIm (i : Fin n) : -((z i).re/4) ≤ (z i).im ∧ (z i).im ≤ 0 := by
    have hz : 0≤(z i).re :=
      (div_nonneg (inv_nonneg.mpr (hD i).le) (by norm_num : (0:ℝ)≤5)).trans (hRe i)
    rw [show (z i).im=-(a/p i)*(z i).re from (hInv i).2]
    have hA : a/p i ≤ 1/4 := (div_le_iff₀ (hp' i)).2 (by linarith [ha.2,(hp i).1])
    constructor
    · rw [neg_mul,neg_le_neg_iff,
        show (z i).re/4=(1/4:ℝ)*(z i).re from by ring]
      exact mul_le_mul_of_nonneg_right hA hz
    · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg ha.1 (hp' i).le)) hz
  have hSR : S.re=∑ i, (z i).re := by
    unfold S z
    rw [← Complex.reCLM_apply,map_sum]
    rfl
  have hSI : S.im=∑ i, (z i).im := by
    unfold S z
    rw [← Complex.imCLM_apply,map_sum]
    rfl
  rw [hSR,hSI]
  refine ⟨?_,?_,Finset.sum_nonpos (fun i _ => (hIm i).2)⟩
  · have h := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => hRe i)
    simpa only [Finset.sum_div] using h
  · have h := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => (hIm i).1)
    simpa only [Finset.sum_neg_distrib,Finset.sum_div] using h

private theorem pairRay_derivative_products {σ ρ v A B N : ℝ}
    (hσ : σ^2=1) (hv : 0<v) (hρ : -v≤ρ) (hN : 0<N)
    (hA : N/5≤A) (hB₀ : -(A/4)≤B) (hB₁ : B≤0) :
    let D := -((11/8:ℝ)*ρ^2+2*v*ρ)*A+σ*((1/4:ℝ)*ρ^2+(3/2:ℝ)*v*ρ)*B
    (0≤ρ → D≤ -(N/5)*(ρ^2+v*ρ)) ∧
    (ρ≤0 → N/20*v*(-ρ)≤D) := by
  intro D
  have hA₀ : 0≤A := by linarith
  have hAbsσ : |σ|=1 := by
    calc
      |σ| = Real.sqrt (σ^2) := (Real.sqrt_sq_eq_abs σ).symm
      _ = 1 := by rw [hσ,Real.sqrt_one]
  have hAbsB : |B|≤A/4 := by rw [abs_of_nonpos hB₁]; linarith
  have hProd (M : ℝ) : |σ*M*B| ≤ |M| * (A/4) := by
    rw [abs_mul,abs_mul,hAbsσ,one_mul]
    exact mul_le_mul_of_nonneg_left hAbsB (abs_nonneg M)
  constructor
  · intro hr
    let M := (1/4:ℝ)*ρ^2+(3/2:ℝ)*v*ρ
    have hM : 0≤M := by unfold M; positivity
    have hS := le_abs_self (σ*M*B)
    have hU := (hS.trans (hProd M))
    rw [abs_of_nonneg hM] at hU
    have hCoeff : ρ^2+v*ρ ≤ (11/8:ℝ)*ρ^2+2*v*ρ-M/4 := by
      unfold M
      nlinarith only [sq_nonneg ρ,mul_nonneg hv.le hr]
    have hMul := mul_le_mul_of_nonneg_right hCoeff hA₀
    have hMul' := mul_le_mul_of_nonneg_right hA (show 0≤ρ^2+v*ρ by positivity)
    dsimp only [D]
    change σ*((1/4:ℝ)*ρ^2+(3/2:ℝ)*v*ρ)*B ≤ M*(A/4) at hU
    dsimp only [M] at hU hMul
    nlinarith only [hU,hMul,hMul']
  · intro hr
    let M := (1/4:ℝ)*ρ^2+(3/2:ℝ)*v*ρ
    have hSq : ρ^2≤v*(-ρ) := by nlinarith only [mul_nonneg (show 0≤v+ρ by linarith) (neg_nonneg.mpr hr)]
    have hM : M≤0 := by unfold M; nlinarith only [hSq,mul_nonneg hv.le (neg_nonneg.mpr hr)]
    have hL := (neg_le_neg (hProd M)).trans (neg_abs_le (σ*M*B))
    rw [abs_of_nonpos hM] at hL
    have hCoeff : v*(-ρ)/4 ≤ -((11/8:ℝ)*ρ^2+2*v*ρ)+M/4 := by
      unfold M
      nlinarith only [hSq,mul_nonneg hv.le (neg_nonneg.mpr hr)]
    have hMul := mul_le_mul_of_nonneg_right hCoeff hA₀
    have hMul' := mul_le_mul_of_nonneg_right hA
      (div_nonneg (mul_nonneg hv.le (neg_nonneg.mpr hr)) (by norm_num : (0:ℝ)≤4))
    dsimp only [D]
    dsimp only [M] at hL hMul
    nlinarith only [hL,hMul,hMul']

/-- On the two tilted paths through conjugate saddles, the phase gains
a uniform cubic derivative contribution on the outward part, and
retains a quadratic phase scale on the inner part. -/
theorem hasDerivAt_signed_re_finiteDysonPhase_pairRay {n : ℕ} (x : Fin n → ℝ)
    {t u v σ ρ : ℝ} (ht : 0<t) (hv : 0<v) (hσ : σ^2=1)
    (hMass : dysonHeightMass x u v=t⁻¹)
    (ha : v+ρ∈Icc (0:ℝ) (1/8)) (hp : ∀ i, u+σ*ρ/2-x i∈Icc (1/2:ℝ) (3/2)) :
    let y := dysonGraphEdge t x u v
    ∃ d : ℝ, HasDerivAt (fun q : ℝ => σ*(finiteDysonPhase t y x (dysonPairSaddleRay σ u v q)).re) d ρ ∧
      (0≤ρ → d≤ -(t⁻¹/5)*(ρ^2+v*ρ)) ∧ (ρ≤0 → t⁻¹/20*v*(-ρ)≤d) := by
  intro y
  let W := dysonPairSaddleRay σ u v
  let W' := (((σ/2:ℝ):ℂ)+I)
  let D (i : Fin n) := dysonDistanceSq (u-x i) v
  let p (i : Fin n) := u+σ*ρ/2-x i
  let S := ∑ i, ((D i:ℂ)*((p i:ℂ)+((v+ρ:ℝ):ℂ)*I))⁻¹
  let zPlus := (u:ℂ)+(v:ℂ)*I
  let zMinus := (u:ℂ)-(v:ℂ)*I
  let B := W'*(W ρ-zPlus)*(W ρ-zMinus)
  have hS (i : Fin n) : W ρ-(x i:ℂ)=((p i:ℝ):ℂ)+((v+ρ:ℝ):ℂ)*I := by
    unfold W dysonPairSaddleRay p
    push_cast
    ring
  have hSlit (i : Fin n) : W ρ-(x i:ℂ)∈Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff,hS]
    left
    simpa only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero]
      using (by norm_num : (0:ℝ)<1/2).trans_le (hp i).1
  have hD (i : Fin n) : 0<D i := by
    unfold D dysonDistanceSq
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)
  have hSB := complex_weighted_resolvent_re_im_bounds D p hD hp ha
  change (∑ i, (D i)⁻¹)/5≤S.re ∧ -(S.re/4)≤S.im ∧ S.im≤0 at hSB
  rw [show ∑ i, (D i)⁻¹=t⁻¹ from hMass] at hSB
  have hW : HasDerivAt W W' ρ := by
    have hA := ((((hasDerivAt_id ρ).const_mul σ).div_const 2).const_add u).ofReal_comp
    have hC := (((hasDerivAt_id ρ).const_add v).ofReal_comp).mul_const I
    convert hA.add hC using 1
    · rfl
    · simp only [W', mul_one, Complex.ofReal_one, one_mul]
  have hh := hasDerivAt_finiteDysonPhase_pairPath ht hv hMass hW hSlit
  dsimp only at hh
  simp_rw [hS] at hh
  change HasDerivAt (fun q => finiteDysonPhase t y x (W q)) (B*S) ρ at hh
  have hd := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt ρ hh).const_mul σ)
  change HasDerivAt (fun q => σ*(finiteDysonPhase t y x (W q)).re) (σ*(B*S).re) ρ at hd
  obtain ⟨hBr,hBi⟩ := coeff_along_pairRay (u:=u) (v:=v) (ρ:=ρ) hσ
  change B.re = _ at hBr
  change B.im = _ at hBi
  have hEq : σ*(B*S).re =
      -((11/8:ℝ)*ρ^2+2*v*ρ)*S.re+σ*((1/4:ℝ)*ρ^2+(3/2:ℝ)*v*ρ)*S.im := by
    rw [Complex.mul_re,hBr,hBi]
    linear_combination (-((11/8:ℝ)*ρ^2+2*v*ρ)*S.re)*hσ
  refine ⟨_,hd,?_⟩
  rw [hEq]
  exact pairRay_derivative_products hσ hv (by linarith [ha.1]) (inv_pos.mpr ht)
    hSB.1 hSB.2.1 hSB.2.2

end
end AggarwalHuang

import AggarwalHuang.DysonPairSaddleFactor

/-!
# A source-independent relative Hessian estimate at every positive Dyson saddle
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped ComplexConjugate Topology

noncomputable section

def dysonSaddleWeightedResolvent {n : ℕ} (x : Fin n → ℝ) (u v : ℝ) (w : ℂ) : ℂ :=
  ∑ i, (((dysonDistanceSq (u-x i) v:ℝ):ℂ)*(w-(x i:ℂ)))⁻¹

def dysonSaddleHessian {n : ℕ} (x : Fin n → ℝ) (u v : ℝ) : ℂ :=
  ((2*v:ℝ):ℂ)*I*dysonSaddleWeightedResolvent x u v ((u:ℂ)+(v:ℂ)*I)

theorem dysonSaddleWeightedResolvent_im {n : ℕ} (x : Fin n → ℝ) (u v : ℝ) :
    (dysonSaddleWeightedResolvent x u v ((u:ℂ)+(v:ℂ)*I)).im =
      -v*dysonHeightMassSq x u v := by
  unfold dysonSaddleWeightedResolvent dysonHeightMassSq
  rw [← Complex.imCLM_apply,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let D := dysonDistanceSq (u-x i) v
  have hNorm : Complex.normSq ((u:ℂ)+(v:ℂ)*I-(x i:ℂ)) = D := by
    simp [D,dysonDistanceSq,Complex.normSq_apply,pow_two]
  rw [Complex.imCLM_apply,mul_inv_rev,Complex.mul_im,← Complex.ofReal_inv,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,zero_add,Complex.inv_im,hNorm]
  simp only [Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.ofReal_im,
    Complex.ofReal_re,Complex.I_re,Complex.I_im,mul_one,zero_mul,add_zero,zero_add,sub_zero]
  dsimp only [D]
  simp only [← inv_pow]
  ring

theorem dysonSaddleHessian_re {n : ℕ} (x : Fin n → ℝ) (u v : ℝ) :
    (dysonSaddleHessian x u v).re = 2*v^2*dysonHeightMassSq x u v := by
  simp only [dysonSaddleHessian,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
    mul_one,sub_self,dysonSaddleWeightedResolvent_im]
  ring

theorem dysonSaddleHessian_re_pos {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ)
    (u : ℝ) {v : ℝ} (hv : 0 < v) : 0 < (dysonSaddleHessian x u v).re := by
  rw [dysonSaddleHessian_re]
  exact mul_pos (by positivity) (dysonHeightMassSq_pos x u hv)

theorem norm_dysonSaddleHessian {n : ℕ} (x : Fin n → ℝ) (u : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    ‖dysonSaddleHessian x u v‖ = 2*v*‖dysonSaddleWeightedResolvent x u v ((u:ℂ)+(v:ℂ)*I)‖ := by
  rw [dysonSaddleHessian,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    Complex.norm_I,mul_one]

private theorem saddle_distance_comparison {n : ℕ} (x : Fin n → ℝ)
    {u v : ℝ} {w : ℂ} (hw : ‖w-((u:ℂ)+(v:ℂ)*I)‖ ≤ v/2) (i : Fin n) :
    let s := (u:ℂ)+(v:ℂ)*I
    v ≤ ‖s-(x i:ℂ)‖ ∧ ‖s-(x i:ℂ)‖/2 ≤ ‖w-(x i:ℂ)‖ := by
  intro s
  have hV : v ≤ ‖s-(x i:ℂ)‖ := by
    have h := Complex.im_le_norm (s-(x i:ℂ))
    simpa only [s,Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.ofReal_im,
      Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,zero_mul,add_zero,zero_add,sub_zero] using h
  have hTri := dist_triangle s w (x i:ℂ)
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,norm_sub_rev s w] at hTri
  exact ⟨hV,by linarith only [hV,hTri,hw]⟩

theorem norm_dysonSaddleWeightedResolvent_sub_le {n : ℕ} (x : Fin n → ℝ)
    {u v : ℝ} (hv : 0 < v) {w : ℂ} (hw : ‖w-((u:ℂ)+(v:ℂ)*I)‖ ≤ v/2) :
    ‖dysonSaddleWeightedResolvent x u v w-
      dysonSaddleWeightedResolvent x u v ((u:ℂ)+(v:ℂ)*I)‖ ≤
        2*‖w-((u:ℂ)+(v:ℂ)*I)‖*dysonHeightMassSq x u v := by
  let s := (u:ℂ)+(v:ℂ)*I
  let D (i : Fin n) := dysonDistanceSq (u-x i) v
  have hD (i : Fin n) : 0 < D i := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)
  have hDist (i : Fin n) := saddle_distance_comparison x hw i
  have hSi (i : Fin n) : s-(x i:ℂ) ≠ 0 :=
    norm_pos_iff.mp (hv.trans_le (hDist i).1)
  have hWi (i : Fin n) : w-(x i:ℂ) ≠ 0 :=
    norm_pos_iff.mp ((half_pos (hv.trans_le (hDist i).1)).trans_le (hDist i).2)
  have hSq (i : Fin n) : ‖s-(x i:ℂ)‖^2 = D i := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [s,D,dysonDistanceSq,pow_two]
  have hInv (i : Fin n) : ‖(((D i:ℝ):ℂ)*(w-(x i:ℂ))*(s-(x i:ℂ)))⁻¹‖ ≤
      2*(D i^2)⁻¹ := by
    rw [norm_inv,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hD i).le]
    have hDen : D i^2/2 ≤ D i*‖w-(x i:ℂ)‖*‖s-(x i:ℂ)‖ := by
      have h := mul_le_mul_of_nonneg_left (hDist i).2 (hD i).le
      have h := mul_le_mul_of_nonneg_right h (norm_nonneg (s-(x i:ℂ)))
      change D i*(‖s-(x i:ℂ)‖/2)*‖s-(x i:ℂ)‖ ≤ _ at h
      have he : D i*(‖s-(x i:ℂ)‖/2)*‖s-(x i:ℂ)‖ = D i^2/2 := by
        calc
          _ = D i*‖s-(x i:ℂ)‖^2/2 := by ring
          _ = _ := by rw [hSq i]; ring
      rwa [he] at h
    have h := inv_anti₀ (div_pos (pow_pos (hD i) 2) (by norm_num)) hDen
    convert h using 1
    field_simp
  have hEq : dysonSaddleWeightedResolvent x u v w-dysonSaddleWeightedResolvent x u v s =
      (s-w)*∑ i, (((D i:ℝ):ℂ)*(w-(x i:ℂ))*(s-(x i:ℂ)))⁻¹ := by
    unfold dysonSaddleWeightedResolvent
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (((D i:ℝ):ℂ)*(w-(x i:ℂ)))⁻¹-(((D i:ℝ):ℂ)*(s-(x i:ℂ)))⁻¹ = _
    field_simp [Complex.ofReal_ne_zero.mpr (hD i).ne',hWi i,hSi i]
    ring
  rw [hEq,norm_mul,norm_sub_rev s w]
  have hSum : ‖∑ i, (((D i:ℝ):ℂ)*(w-(x i:ℂ))*(s-(x i:ℂ)))⁻¹‖ ≤
      2*dysonHeightMassSq x u v := by
    apply (norm_sum_le _ _).trans
    simpa only [dysonHeightMassSq,Finset.mul_sum,D] using Finset.sum_le_sum (fun i _ => hInv i)
  exact (mul_le_mul_of_nonneg_left hSum (norm_nonneg _)).trans_eq (by ring)

/-- The phase derivative is uniformly close to its true complex Hessian on a fixed
fraction of the saddle-height disk, independently of the starting configuration. -/
theorem norm_dysonPhaseDeriv_sub_hessian_le {n : ℕ} (x : Fin n → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v = t⁻¹)
    {w : ℂ} (hw : ‖w-((u:ℂ)+(v:ℂ)*I)‖ ≤ v/2) :
    let s := (u:ℂ)+(v:ℂ)*I
    let y := dysonGraphEdge t x u v
    ‖((w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹)-dysonSaddleHessian x u v*(w-s)‖ ≤
      3*‖dysonSaddleHessian x u v‖/v*‖w-s‖^2 := by
  intro s y
  let z := (u:ℂ)-(v:ℂ)*I
  let S := dysonSaddleWeightedResolvent x u v
  let H := dysonSaddleHessian x u v
  let δ := ‖w-s‖
  let B := (w-s)*S s+(w-z)*(S w-S s)
  have hδ : 0 ≤ δ := norm_nonneg _
  have hWi (i : Fin n) : w ≠ (x i:ℂ) := by
    have hDist := (saddle_distance_comparison x hw i)
    exact sub_ne_zero.mp (norm_pos_iff.mp
      ((half_pos (hv.trans_le hDist.1)).trans_le hDist.2))
  have hH : H = (s-z)*S s := by
    have he : s-z = ((2*v:ℝ):ℂ)*I := by dsimp only [s,z]; push_cast; ring
    rw [he]
    rfl
  have hF := dysonPhaseDeriv_eq_conj_pair x ht hv hMass w hWi
  change (w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹ = (w-s)*(w-z)*S w at hF
  have hEq : ((w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹)-H*(w-s) = (w-s)*B := by
    rw [hF,hH]
    dsimp only [B]
    ring
  have hC : ‖s-z‖ = 2*v := by
    have he : s-z = ((2*v:ℝ):ℂ)*I := by dsimp only [s,z]; push_cast; ring
    rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),Complex.norm_I,mul_one]
  have hWZ : ‖w-z‖ ≤ (5/2:ℝ)*v := by
    have h := dist_triangle w s z
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,hC] at h
    linarith only [h,hw]
  have hSdiff : ‖S w-S s‖ ≤ 2*δ*dysonHeightMassSq x u v :=
    norm_dysonSaddleWeightedResolvent_sub_le x hv hw
  have hJ : 0 ≤ dysonHeightMassSq x u v := by unfold dysonHeightMassSq; positivity
  have hB : ‖B‖ ≤ δ*‖S s‖+5*v*δ*dysonHeightMassSq x u v := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    have h := mul_le_mul hWZ hSdiff (norm_nonneg _) (by positivity)
    dsimp only [B,δ]
    change ‖w-s‖*‖S s‖+‖w-z‖*‖S w-S s‖ ≤ _
    nlinarith only [h]
  have hNormH : ‖H‖ = 2*v*‖S s‖ := norm_dysonSaddleHessian x u hv.le
  have hLower : 2*v^2*dysonHeightMassSq x u v ≤ ‖H‖ := by
    exact (dysonSaddleHessian_re x u v).symm.trans_le (Complex.re_le_norm H)
  have hBscaled : 2*v*‖B‖ ≤ 6*‖H‖*δ := by
    have h := mul_le_mul_of_nonneg_left hB (show 0 ≤ 2*v by positivity)
    have h' := mul_le_mul_of_nonneg_left hLower (show 0 ≤ 5*δ by positivity)
    have hHδ := congrArg (fun r : ℝ => δ*r) hNormH
    nlinarith only [h,h',hHδ]
  rw [hEq,norm_mul]
  change δ*‖B‖ ≤ 3*‖H‖/v*δ^2
  have h := mul_le_mul_of_nonneg_left hBscaled hδ
  have he : 3*‖H‖/v*δ^2 = (3*‖H‖*δ^2)/v := by ring
  rw [he]
  apply (le_div_iff₀ hv).mpr
  nlinarith only [h]

theorem hasDerivAt_dysonPhaseDeriv_at_saddle {n : ℕ} (x : Fin n → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v = t⁻¹) :
    let s := (u:ℂ)+(v:ℂ)*I
    let y := dysonGraphEdge t x u v
    HasDerivAt (fun w : ℂ => (w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹)
      (dysonSaddleHessian x u v) s := by
  intro s y
  let z := (u:ℂ)-(v:ℂ)*I
  let S := dysonSaddleWeightedResolvent x u v
  let D (i : Fin n) := dysonDistanceSq (u-x i) v
  have hD (i : Fin n) : 0 < D i := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)
  have hSi (i : Fin n) : s-(x i:ℂ) ≠ 0 := by
    intro he
    have h := congrArg Complex.im he
    simp only [s,Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,zero_mul,add_zero,zero_add,sub_zero,Complex.zero_im] at h
    exact hv.ne' h
  have hTerm (i : Fin n) : HasDerivAt (fun w : ℂ => ((D i:ℂ)*(w-(x i:ℂ)))⁻¹)
      (-(D i:ℂ)/((D i:ℂ)*(s-(x i:ℂ)))^2) s := by
    have h := (((hasDerivAt_id s).sub_const (x i:ℂ)).const_mul (D i:ℂ)).inv
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (hD i).ne') (hSi i))
    rw [mul_one] at h
    exact h
  have hS := HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) => hTerm i)
  change HasDerivAt S _ s at hS
  have hG := ((hasDerivAt_id s).sub_const z).mul hS
  have hP := ((hasDerivAt_id s).sub_const s).mul hG
  have hH : (s-z)*S s = dysonSaddleHessian x u v := by
    have he : s-z = ((2*v:ℝ):ℂ)*I := by dsimp only [s,z]; push_cast; ring
    rw [he]
    rfl
  simp only [id_eq,sub_self,one_mul,zero_mul,add_zero,Pi.mul_apply,hH] at hP
  apply hP.congr_of_eventuallyEq
  have hPos : ∀ᶠ w : ℂ in 𝓝 s, 0 < w.im :=
    Complex.continuous_im.continuousAt.eventually (Ioi_mem_nhds (by simpa only
      [s,Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
        Complex.I_im,Complex.I_re,mul_one,zero_mul,zero_add,add_zero] using hv))
  filter_upwards [hPos] with w hw
  simpa only [Pi.mul_apply, mul_assoc, s, y, z, S, dysonSaddleWeightedResolvent] using
    dysonPhaseDeriv_eq_conj_pair x ht hv hMass w (fun i he => hw.ne' (by rw [he]; simp))

end
end AggarwalHuang

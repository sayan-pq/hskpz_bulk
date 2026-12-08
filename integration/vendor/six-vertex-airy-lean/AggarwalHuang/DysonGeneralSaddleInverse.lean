import AggarwalHuang.DysonGeneralSaddleLinearization
import AggarwalHuang.ComplexInverseDisk

/-!
# A quantitative inverse coordinate at an arbitrary positive Dyson saddle

The normalized phase derivative is a holomorphic coordinate on a fixed fraction
of the saddle-height disk. No separation or diameter assumption on the sources
is used.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

def dysonSaddleWeightedResolventDerivative {n : ℕ} (x : Fin n → ℝ)
    (u v : ℝ) (w : ℂ) : ℂ :=
  -∑ i, (((dysonDistanceSq (u-x i) v:ℝ):ℂ)*(w-(x i:ℂ))^2)⁻¹

theorem hasDerivAt_dysonSaddleWeightedResolvent {n : ℕ} (x : Fin n → ℝ)
    {u v : ℝ} (hv : 0 < v) {w : ℂ} (hw : ∀ i, w ≠ (x i:ℂ)) :
    HasDerivAt (dysonSaddleWeightedResolvent x u v)
      (dysonSaddleWeightedResolventDerivative x u v w) w := by
  let D (i : Fin n) := dysonDistanceSq (u-x i) v
  have hD (i : Fin n) : D i ≠ 0 := ne_of_gt (by
    dsimp only [D,dysonDistanceSq]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv))
  have hTerm (i : Fin n) : HasDerivAt (fun z : ℂ => ((D i:ℂ)*(z-(x i:ℂ)))⁻¹)
      (-(((D i:ℂ)*(w-(x i:ℂ))^2)⁻¹)) w := by
    convert (((hasDerivAt_id w).sub_const (x i:ℂ)).const_mul (D i:ℂ)).inv
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (hD i)) (sub_ne_zero.mpr (hw i))) using 1
    · funext z
      simp [one_div]
    · simp only [id_eq,mul_one]
      field_simp [Complex.ofReal_ne_zero.mpr (hD i), sub_ne_zero.mpr (hw i)]
  unfold dysonSaddleWeightedResolvent
  simpa only [dysonSaddleWeightedResolventDerivative,
    ← Finset.sum_neg_distrib,D] using
      HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) => hTerm i)

theorem norm_dysonSaddleWeightedResolventDerivative_le {n : ℕ} (x : Fin n → ℝ)
    {u v : ℝ} (hv : 0 < v) {w : ℂ}
    (hw : ‖w-((u:ℂ)+(v:ℂ)*I)‖ ≤ v/2) :
    ‖dysonSaddleWeightedResolventDerivative x u v w‖ ≤
      4*dysonHeightMassSq x u v := by
  let s := (u:ℂ)+(v:ℂ)*I
  let D (i : Fin n) := dysonDistanceSq (u-x i) v
  have hD (i : Fin n) : 0 < D i :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)
  have hNorm (i : Fin n) : ‖s-(x i:ℂ)‖^2 = D i := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [s,D,dysonDistanceSq,pow_two]
  have hDist (i : Fin n) : ‖s-(x i:ℂ)‖/2 ≤ ‖w-(x i:ℂ)‖ := by
    have hV : v ≤ ‖s-(x i:ℂ)‖ := by
      simpa only [s,Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.ofReal_im,
        Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,zero_mul,add_zero,zero_add,
        sub_zero] using Complex.im_le_norm (s-(x i:ℂ))
    have hTri := dist_triangle s w (x i:ℂ)
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,norm_sub_rev s w] at hTri
    linarith only [hV,hTri,hw]
  have hEach (i : Fin n) : ‖(((D i:ℝ):ℂ)*(w-(x i:ℂ))^2)⁻¹‖ ≤
      4*(D i^2)⁻¹ := by
    rw [norm_inv,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (hD i).le]
    have hSq : D i/4 ≤ ‖w-(x i:ℂ)‖^2 := by
      have h := sq_le_sq₀ (by positivity : 0 ≤ ‖s-(x i:ℂ)‖/2)
        (norm_nonneg (w-(x i:ℂ))) |>.mpr (hDist i)
      rw [div_pow,hNorm i] at h
      norm_num at h ⊢
      exact h
    have hDen : D i^2/4 ≤ D i*‖w-(x i:ℂ)‖^2 := by
      have h := mul_le_mul_of_nonneg_left hSq (hD i).le
      nlinarith only [h]
    have h := inv_anti₀ (div_pos (pow_pos (hD i) 2) (by norm_num)) hDen
    convert h using 1
    field_simp
  rw [dysonSaddleWeightedResolventDerivative,norm_neg]
  apply (norm_sum_le _ _).trans
  simpa only [dysonHeightMassSq,Finset.mul_sum,D] using
    Finset.sum_le_sum (fun i _ => hEach i)

/-- The true second derivative remains relatively close to its saddle value on
one half of the saddle-height disk. -/
theorem hasDerivAt_dysonPhaseDeriv_near_saddle {n : ℕ} (x : Fin n → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v = t⁻¹)
    {w : ℂ} (hw : ‖w-((u:ℂ)+(v:ℂ)*I)‖ ≤ v/2) :
    let s := (u:ℂ)+(v:ℂ)*I
    let y := dysonGraphEdge t x u v
    ∃ A : ℂ, HasDerivAt (fun z : ℂ => (z-(y:ℂ))/(t:ℂ)+∑ i, (z-(x i:ℂ))⁻¹) A w ∧
      ‖A-dysonSaddleHessian x u v‖ ≤
        9*‖dysonSaddleHessian x u v‖/v*‖w-s‖ := by
  intro s y
  let z := (u:ℂ)-(v:ℂ)*I
  let S := dysonSaddleWeightedResolvent x u v
  let S' := dysonSaddleWeightedResolventDerivative x u v
  let H := dysonSaddleHessian x u v
  let δ := ‖w-s‖
  have hδ : 0 ≤ δ := norm_nonneg _
  have hIm : 0 < w.im := by
    have h := Complex.abs_im_le_norm (w-s)
    have hs : s.im = v := by simp [s]
    rw [Complex.sub_im,hs] at h
    have h' := (abs_le.mp h).1
    linarith only [h',hw,hv]
  have hS := hasDerivAt_dysonSaddleWeightedResolvent x (u := u) hv (w := w)
    (fun i he => hIm.ne' (by rw [he]; simp))
  have hA := (((hasDerivAt_id w).sub_const s).mul
    ((hasDerivAt_id w).sub_const z)).mul hS
  let A := ((w-s)+(w-z))*S w+(w-s)*(w-z)*S' w
  simp only [id_eq,one_mul,mul_one,Pi.mul_apply] at hA
  have hA : HasDerivAt (fun q : ℂ => (q-s)*(q-z)*S q) A w := by
    convert hA using 1
    dsimp only [A]
    ring
  have hA' : HasDerivAt (fun z : ℂ => (z-(y:ℂ))/(t:ℂ)+∑ i, (z-(x i:ℂ))⁻¹) A w := by
    apply hA.congr_of_eventuallyEq
    have hPos : ∀ᶠ q : ℂ in 𝓝 w, 0 < q.im :=
      Complex.continuous_im.continuousAt.eventually (Ioi_mem_nhds hIm)
    filter_upwards [hPos] with q hq
    simpa only [Pi.mul_apply,mul_assoc,y,s,z,S,dysonSaddleWeightedResolvent] using
      dysonPhaseDeriv_eq_conj_pair x ht hv hMass q
        (fun i he => hq.ne' (by rw [he]; simp))
  refine ⟨A,hA',?_⟩
  have hH : H = (s-z)*S s := by
    have he : s-z = ((2*v:ℝ):ℂ)*I := by dsimp only [s,z]; push_cast; ring
    rw [he]
    rfl
  have hSZ : ‖s-z‖ = 2*v := by
    have he : s-z = ((2*v:ℝ):ℂ)*I := by dsimp only [s,z]; push_cast; ring
    rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),Complex.norm_I,mul_one]
  have hWZ : ‖w-z‖ ≤ (5/2:ℝ)*v := by
    have h := norm_sub_le_norm_sub_add_norm_sub w s z
    rw [hSZ] at h
    linarith only [hw,h]
  have hTwo : ‖(w-s)+(w-z)‖ ≤ 3*v := by
    have h := norm_add_le (w-s) (w-z)
    linarith only [h,hWZ,hw]
  have hEq : A-H = (2:ℂ)*(w-s)*S s+
      ((w-s)+(w-z))*(S w-S s)+(w-s)*(w-z)*S' w := by
    rw [hH]
    dsimp only [A]
    ring
  have hBound : ‖A-H‖ ≤ 2*δ*‖S s‖+16*v*δ*dysonHeightMassSq x u v := by
    rw [hEq]
    apply ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans
    simp only [norm_mul,Complex.norm_ofNat]
    have h1 := mul_le_mul hTwo (norm_dysonSaddleWeightedResolvent_sub_le x hv hw)
      (norm_nonneg _) (by positivity : 0 ≤ 3*v)
    have h2 := mul_le_mul_of_nonneg_left
      (norm_dysonSaddleWeightedResolventDerivative_le x hv hw) (show 0 ≤ δ*‖w-z‖ by positivity)
    have hJ : 0 ≤ dysonHeightMassSq x u v := by unfold dysonHeightMassSq; positivity
    have h3 := mul_le_mul_of_nonneg_right hWZ (show 0 ≤ 4*δ*dysonHeightMassSq x u v by positivity)
    dsimp only [δ] at h1 h2 h3 ⊢
    nlinarith only [h1,h2,h3]
  have hNormH : ‖H‖ = 2*v*‖S s‖ := norm_dysonSaddleHessian x u hv.le
  have hLower : 2*v^2*dysonHeightMassSq x u v ≤ ‖H‖ :=
    (dysonSaddleHessian_re x u v).symm.trans_le (Complex.re_le_norm H)
  have h := mul_le_mul_of_nonneg_left hBound hv.le
  have h' := mul_le_mul_of_nonneg_left hLower (show 0 ≤ 8*δ by positivity)
  have h'' := congrArg (fun r : ℝ => δ*r) hNormH
  change ‖A-H‖ ≤ 9*‖H‖/v*δ
  rw [show 9*‖H‖/v*δ = (9*‖H‖*δ)/v by ring]
  apply (le_div_iff₀ hv).mpr
  nlinarith only [h,h',h'']

/-- The normalized gradient of the actual phase is one-to-one and has a
holomorphic inverse on an explicit height disk. -/
theorem exists_dysonSaddleGradient_inverse {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) :
    let s := (u:ℂ)+(v:ℂ)*I
    let y := dysonGraphEdge t x u v
    let H := dysonSaddleHessian x u v
    let F := fun w : ℂ => ((w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹)/H
    ∃ G : OpenPartialHomeomorph ℂ ℂ,
      (G : ℂ → ℂ) = F ∧ G.source = Metric.ball s (v/20) ∧
      Metric.closedBall 0 (v/80) ⊆ G.target ∧
      DifferentiableOn ℂ G.symm G.target ∧ G s = 0 := by
  intro s y H F
  let D := fun w : ℂ => (w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹
  have hHp : 0 < ‖H‖ := lt_of_lt_of_le
    (dysonSaddleHessian_re_pos x u hv) (Complex.re_le_norm H)
  have hH : H ≠ 0 := norm_pos_iff.mp hHp
  have hNear (w : ℂ) (hw : w ∈ Metric.ball s (v/20)) :
      ∃ A : ℂ, HasDerivAt D A w ∧ ‖A-H‖ ≤ ‖H‖/2 := by
    rw [Metric.mem_ball,dist_eq_norm] at hw
    obtain ⟨A,hA,hBound⟩ := hasDerivAt_dysonPhaseDeriv_near_saddle x ht hv hMass
      (show ‖w-s‖ ≤ v/2 by linarith only [hw,hv])
    refine ⟨A,hA,?_⟩
    change ‖A-H‖ ≤ 9*‖H‖/v*‖w-s‖ at hBound
    have hMul := (le_div_iff₀ hv).mp (show ‖A-H‖ ≤ (9*‖H‖*‖w-s‖)/v by
      convert hBound using 1
      ring)
    have hSmall := mul_le_mul_of_nonneg_left hw.le hHp.le
    apply (mul_le_mul_iff_left₀ hv).mp
    nlinarith only [hMul,hSmall,mul_pos hHp hv]
  have hF (w : ℂ) (hw : w ∈ Metric.ball s (v/20)) :
      HasDerivAt F (deriv D w/H) w := by
    obtain ⟨A,hA,-⟩ := hNear w hw
    simpa only [hA.deriv] using hA.div_const H
  have hBound (w : ℂ) (hw : w ∈ Metric.ball s (v/20)) :
      ‖deriv D w/H-1‖ ≤ ‖(1:ℂ)‖/2 := by
    obtain ⟨A,hA,hB⟩ := hNear w hw
    rw [hA.deriv,show A/H-1 = (A-H)/H by field_simp,norm_div,norm_one]
    exact (div_le_iff₀ hHp).mpr (by linarith only [hB])
  have hZero : F s = 0 := by
    have hFactor := dysonPhaseDeriv_eq_conj_pair x ht hv hMass s
      (fun i he => hv.ne' (by
        have him := congrArg Complex.im he
        simpa only [s,Complex.add_im,Complex.mul_im,Complex.ofReal_im,
          Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,zero_mul,add_zero,
          zero_add] using him))
    change D s = (s-s)*(s-((u:ℂ)-(v:ℂ)*I))*_ at hFactor
    simp only [sub_self,zero_mul] at hFactor
    change D s/H = 0
    rw [hFactor,zero_div]
  obtain ⟨G,hG,hSrc,hTarget,hDiff⟩ := exists_holomorphic_inverse_on_disk
    (show 0 < v/20 by positivity) (by norm_num : (1:ℂ) ≠ 0) hF hBound
  refine ⟨G,hG,hSrc,?_,hDiff,?_⟩
  · simpa only [hZero,norm_one,one_mul,div_div,show (20:ℝ)*4 = 80 by norm_num] using hTarget
  · rw [hG]
    exact hZero

end
end AggarwalHuang

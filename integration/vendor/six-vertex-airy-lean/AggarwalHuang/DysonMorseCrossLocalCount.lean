import AggarwalHuang.DysonMorseLocalCount

/-!
# Cross-conjugate local count bounds on the actual curved Morse segments
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped ComplexConjugate Topology

noncomputable section

def dysonMorseCrossLocalCountIntegrand {n : ℕ} (x : Fin n → ℝ) (t u v : ℝ)
    (G : OpenPartialHomeomorph ℂ ℂ) (b c : ℂ) (p : ℝ × ℝ) : ℂ :=
  let C := dysonSaddleMorseCoordinate x t u v
  let W := G.symm ((p.1:ℂ)*b)
  let Z := G.symm ((p.2:ℂ)*c)
  let y := dysonGraphEdge t x u v
  (b*(deriv C W)⁻¹)*(conj (c*(deriv C Z)⁻¹))*
    (((W-(y:ℂ))/(t:ℂ)+∑ i, (W-(x i:ℂ))⁻¹)/(W-conj Z))*
      Complex.exp (finiteDysonPhase t y x W-finiteDysonPhase t y x (conj Z))

theorem norm_dysonMorseCrossLocalCountIntegrand_le {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source = Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (b c : ℂ) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hDes : dysonSaddleHessian x u v*b^2 = -(‖dysonSaddleHessian x u v‖:ℂ))
    (hAsc : dysonSaddleHessian x u v*c^2 = (‖dysonSaddleHessian x u v‖:ℂ))
    {p : ℝ × ℝ} (hp : p ∈ (Icc (-v/1600) (v/1600)) ×ˢ (Icc (-v/1600) (v/1600))) :
    ‖dysonMorseCrossLocalCountIntegrand x t u v G b c p‖ ≤
      4*‖dysonSaddleHessian x u v‖*
        Real.exp (-(‖dysonSaddleHessian x u v‖/2)*(p.1^2+p.2^2)) := by
  let s := (u:ℂ)+(v:ℂ)*I
  let C := dysonSaddleMorseCoordinate x t u v
  have hGC : (G : ℂ → ℂ) = C := hG
  let H := dysonSaddleHessian x u v
  let W := G.symm ((p.1:ℂ)*b)
  let Z := G.symm ((p.2:ℂ)*c)
  let y := dysonGraphEdge t x u v
  let D := fun z : ℂ => (z-(y:ℂ))/(t:ℂ)+∑ i, (z-(x i:ℂ))⁻¹
  have hq : |p.1| ≤ v/1600 := abs_le.mpr ⟨by simpa only [neg_div] using hp.1.1,hp.1.2⟩
  have hr : |p.2| ≤ v/1600 := abs_le.mpr ⟨by simpa only [neg_div] using hp.2.1,hp.2.2⟩
  have hMem (q : ℝ) (d : ℂ) (hd : ‖d‖ = 1) (hq : |q| ≤ v/1600) :
      (q:ℂ)*d ∈ G.target := hTarget (by
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,hd,mul_one]
    exact hq)
  have hWmem := hMem p.1 b hb hq
  have hZmem := hMem p.2 c hc hr
  have hW : W ∈ Metric.ball s (v/400) := by rw [← hSrc]; exact G.map_target hWmem
  have hZ : Z ∈ Metric.ball s (v/400) := by rw [← hSrc]; exact G.map_target hZmem
  have hW' : W ∈ Metric.ball s (v/100) := by
    rw [Metric.mem_ball,dist_eq_norm] at hW ⊢
    linarith only [hW,hv]
  have hCW : C W = (p.1:ℂ)*b := by rw [← hGC]; exact G.right_inv hWmem
  have hCZ : C Z = (p.2:ℂ)*c := by rw [← hGC]; exact G.right_inv hZmem
  have hDC := dysonPhaseDeriv_eq_morseCoordinate x ht hv hMass hW'
  change D W = H*C W*deriv C W at hDC
  have hNZ : deriv C W ≠ 0 := by
    have hE := norm_deriv_dysonSaddleMorseCoordinate_sub_one_le x ht hv hMass hW
    intro he
    rw [he,zero_sub,norm_neg,norm_one] at hE
    norm_num at hE
  have hCancel : (b*(deriv C W)⁻¹)*D W = -(‖H‖:ℂ)*(p.1:ℂ) := by
    rw [hDC,hCW]
    calc
      _ = (H*b^2)*(p.1:ℂ) := by field_simp
      _ = _ := by rw [hDes]
  have hVZ : ‖conj (c*(deriv C Z)⁻¹)‖ ≤ 2 := by
    rw [Complex.norm_conj,norm_mul,hc,one_mul]
    exact (dysonSaddleMorse_inverse_derivative_bound x ht hv hMass hG hSrc hZmem).2
  have hDistance : |p.1| ≤ ‖W-conj Z‖ := by
    have h1 := dist_triangle s W (conj s)
    have h2 := dist_triangle W (conj Z) (conj s)
    have hBase : dist s (conj s) = 2*v := by
      rw [dist_eq_norm]
      have he : s-conj s = ((2*v:ℝ):ℂ)*I := by
        dsimp only [s]
        simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
        push_cast
        ring
      rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),Complex.norm_I,mul_one]
    have hSW : dist s W < v/400 := by
      rw [dist_comm]
      exact Metric.mem_ball.mp hW
    have hZS : dist (conj Z) (conj s) < v/400 := by
      rw [dist_eq_norm,← map_sub,Complex.norm_conj]
      simpa only [dist_eq_norm] using Metric.mem_ball.mp hZ
    rw [hBase] at h1
    simp only [dist_eq_norm] at h1 h2 hSW hZS
    linarith only [h1,h2,hSW,hZS,hq,hv]
  have hPref : ‖(b*(deriv C W)⁻¹)*(conj (c*(deriv C Z)⁻¹))*(D W/(W-conj Z))‖ ≤ 4*‖H‖ := by
    rw [show (b*(deriv C W)⁻¹)*(conj (c*(deriv C Z)⁻¹))*(D W/(W-conj Z)) =
      ((b*(deriv C W)⁻¹)*D W)*(conj (c*(deriv C Z)⁻¹))/(W-conj Z) by ring,hCancel]
    by_cases he : W-conj Z = 0
    · rw [he,div_zero,norm_zero]
      positivity
    rw [norm_div,norm_mul,norm_mul,norm_neg,Complex.norm_real,norm_norm,
      Complex.norm_real,Real.norm_eq_abs]
    apply (div_le_iff₀ (norm_pos_iff.mpr he)).mpr
    have h := mul_le_mul_of_nonneg_left hVZ (show 0 ≤ ‖H‖*|p.1| by positivity)
    have h' := mul_le_mul_of_nonneg_left hDistance (norm_nonneg H)
    nlinarith only [h,h',mul_nonneg (norm_nonneg H) (norm_nonneg (W-conj Z))]
  have hPW := dysonSaddleMorse_inverse_phase x ht hv hMass hG hSrc hWmem
  have hPZ := dysonSaddleMorse_inverse_phase x ht hv hMass hG hSrc hZmem
  have hPWc : finiteDysonPhase t y x W-finiteDysonPhase t y x s =
      -((‖H‖*p.1^2/2:ℝ):ℂ) := by
    rw [hPW,mul_pow,show H*((p.1:ℂ)^2*b^2) = (H*b^2)*(p.1:ℂ)^2 by ring,hDes]
    push_cast
    ring
  have hPZc : finiteDysonPhase t y x Z-finiteDysonPhase t y x s =
      ((‖H‖*p.2^2/2:ℝ):ℂ) := by
    rw [hPZ,mul_pow,show H*((p.2:ℂ)^2*c^2) = (H*c^2)*(p.2:ℂ)^2 by ring,hAsc]
    push_cast
    ring
  have hPW' := congrArg Complex.re hPWc
  have hPZ' := congrArg Complex.re hPZc
  simp only [Complex.neg_re,Complex.ofReal_re] at hPW' hPZ'
  have hPhase : (finiteDysonPhase t y x W-finiteDysonPhase t y x (conj Z)).re =
      -(‖H‖/2)*(p.1^2+p.2^2) := by
    have hZpos : 0 < Z.im := by
      have hDist : ‖Z-s‖ < v/400 := by
        simpa only [dist_eq_norm] using Metric.mem_ball.mp hZ
      have him := Complex.abs_im_le_norm (Z-s)
      rw [Complex.sub_im,show s.im = v by simp [s]] at him
      linarith only [(abs_le.mp him).1,hDist,hv]
    have hZslit (i : Fin n) : Z-(x i:ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by
        simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hZpos.ne'))
    rw [finiteDysonPhase_conj x t y Z hZslit,Complex.sub_re,Complex.conj_re]
    rw [Complex.sub_re] at hPW' hPZ'
    linarith only [hPW',hPZ']
  change ‖((b*(deriv C W)⁻¹)*(conj (c*(deriv C Z)⁻¹))*(D W/(W-conj Z)))*
    Complex.exp (finiteDysonPhase t y x W-finiteDysonPhase t y x (conj Z))‖ ≤ _
  rw [norm_mul,Complex.norm_exp,hPhase]
  exact mul_le_mul_of_nonneg_right hPref (Real.exp_nonneg _)

/-- The singular local contribution on the actual curved steep segments has a
universal bound, with both contour velocities included. -/
theorem norm_integral_dysonMorseCrossLocalCount_le {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source = Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (b c : ℂ) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hDes : dysonSaddleHessian x u v*b^2 = -(‖dysonSaddleHessian x u v‖:ℂ))
    (hAsc : dysonSaddleHessian x u v*c^2 = (‖dysonSaddleHessian x u v‖:ℂ)) :
    let μ := (volume : Measure ℝ).prod volume
    let J := (Icc (-v/1600) (v/1600)) ×ˢ (Icc (-v/1600) (v/1600))
    let f := J.indicator (dysonMorseCrossLocalCountIntegrand x t u v G b c)
    Integrable f μ ∧ ‖∫ p : ℝ × ℝ, f p ∂μ‖ ≤ 8*Real.pi := by
  intro μ J f
  let H := dysonSaddleHessian x u v
  let C := dysonSaddleMorseCoordinate x t u v
  let y := dysonGraphEdge t x u v
  let a := ‖H‖/2
  let B (p : ℝ × ℝ) := 4*‖H‖*(Real.exp (-a*p.1^2)*Real.exp (-a*p.2^2))
  have hH : 0 < ‖H‖ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm H)
  have ha : 0 < a := div_pos hH (by norm_num)
  have hB : Integrable B μ :=
    ((integrable_exp_neg_mul_sq ha).mul_prod (integrable_exp_neg_mul_sq ha)).const_mul (4*‖H‖)
  have hJ : MeasurableSet J := measurableSet_Icc.prod measurableSet_Icc
  have hMem (q : ℝ) (d : ℂ) (hd : ‖d‖ = 1) (hq : |q| ≤ v/1600) :
      (q:ℂ)*d ∈ G.target := hTarget (by
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,hd,mul_one]
    exact hq)
  let W := fun p : ℝ × ℝ => G.symm ((p.1:ℂ)*b)
  let Z := fun p : ℝ × ℝ => G.symm ((p.2:ℂ)*c)
  have hW : ContinuousOn W J := G.continuousOn_symm.comp
    (by fun_prop : ContinuousOn (fun p : ℝ × ℝ => (p.1:ℂ)*b) J) (by
      intro p hp
      exact hMem p.1 b hb (abs_le.mpr ⟨by simpa only [neg_div] using hp.1.1,hp.1.2⟩))
  have hZ : ContinuousOn Z J := G.continuousOn_symm.comp
    (by fun_prop : ContinuousOn (fun p : ℝ × ℝ => (p.2:ℂ)*c) J) (by
      intro p hp
      exact hMem p.2 c hc (abs_le.mpr ⟨by simpa only [neg_div] using hp.2.1,hp.2.2⟩))
  let Wbar := J.piecewise W (fun _ => 0)
  let Zbar := J.piecewise Z (fun _ => 0)
  have hWbar : Measurable Wbar := hW.measurable_piecewise continuousOn_const hJ
  have hZbar : Measurable Zbar := hZ.measurable_piecewise continuousOn_const hJ
  let F := fun w z : ℂ => (b*(deriv C w)⁻¹)*(conj (c*(deriv C z)⁻¹))*
    (((w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹)/(w-conj z))*
      Complex.exp (finiteDysonPhase t y x w-finiteDysonPhase t y x (conj z))
  have hDeriv : Measurable (deriv C) := measurable_deriv C
  have hF : Measurable (fun p : ℝ × ℝ => F (Wbar p) (Zbar p)) := by
    dsimp only [F,finiteDysonPhase]
    fun_prop
  have hEq : f = J.indicator (fun p : ℝ × ℝ => F (Wbar p) (Zbar p)) := by
    funext p
    by_cases hp : p ∈ J
    · simp only [f,indicator_of_mem hp,Wbar,Zbar,Set.piecewise_eq_of_mem J W (fun _ => 0) hp,
        Set.piecewise_eq_of_mem J Z (fun _ => 0) hp]
      rfl
    · simp only [f,indicator_of_notMem hp]
  have hMeas : AEStronglyMeasurable f μ := by
    rw [hEq]
    exact (hF.indicator hJ).aestronglyMeasurable
  have hBound (p : ℝ × ℝ) : ‖f p‖ ≤ B p := by
    by_cases hp : p ∈ J
    · rw [show f p = dysonMorseCrossLocalCountIntegrand x t u v G b c p from indicator_of_mem hp _]
      have h := norm_dysonMorseCrossLocalCountIntegrand_le x ht hv hMass G hG hSrc hTarget b c hb hc hDes hAsc hp
      change ‖dysonMorseCrossLocalCountIntegrand x t u v G b c p‖ ≤
        4*‖H‖*Real.exp (-(‖H‖/2)*(p.1^2+p.2^2)) at h
      dsimp only [B,a]
      rw [← Real.exp_add]
      rw [show -(‖H‖/2)*p.1^2+-(‖H‖/2)*p.2^2 = -(‖H‖/2)*(p.1^2+p.2^2) by ring]
      exact h
    · rw [show f p = 0 from indicator_of_notMem hp _,norm_zero]
      dsimp only [B]
      positivity
  have hI : Integrable f μ := hB.mono' hMeas (ae_of_all _ hBound)
  refine ⟨hI,(norm_integral_le_of_norm_le hB (ae_of_all _ hBound)).trans_eq ?_⟩
  unfold μ
  rw [show B = (fun p : ℝ × ℝ => 4*‖H‖*(Real.exp (-a*p.1^2)*Real.exp (-a*p.2^2))) from rfl,
    integral_const_mul,integral_prod_mul (μ := volume) (ν := volume)
      (fun q : ℝ => Real.exp (-a*q^2)) (fun q : ℝ => Real.exp (-a*q^2)),integral_gaussian a,
    ← pow_two,Real.sq_sqrt (div_nonneg Real.pi_pos.le ha.le)]
  dsimp only [a]
  field_simp [hH.ne']
  norm_num

/-- The local bound is for the actual entire inverse-heat integrand of the
finite Dyson count contour. -/
theorem dysonMorseCrossLocalCountIntegrand_eq_actual {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hSrc : G.source = Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (b c : ℂ) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    {p : ℝ × ℝ} (hp : p ∈ (Icc (-v/1600) (v/1600)) ×ˢ (Icc (-v/1600) (v/1600))) :
    let C := dysonSaddleMorseCoordinate x t u v
    let W := G.symm ((p.1:ℂ)*b)
    let Z := G.symm ((p.2:ℂ)*c)
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
    dysonMorseCrossLocalCountIntegrand x t u v G b c p =
      (b*(deriv C W)⁻¹)*(conj (c*(deriv C Z)⁻¹))*((F (conj Z))⁻¹*deriv F W/(W-conj Z)) := by
  intro C W Z F
  let s := (u:ℂ)+(v:ℂ)*I
  have hPos (q : ℝ) (d : ℂ) (hd : ‖d‖ = 1) (hq : |q| ≤ v/1600) :
      0 < (G.symm ((q:ℂ)*d)).im := by
    have hMem : (q:ℂ)*d ∈ G.target := hTarget (by
      rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,hd,mul_one]
      exact hq)
    have hW : G.symm ((q:ℂ)*d) ∈ Metric.ball s (v/400) := by
      rw [← hSrc]
      exact G.map_target hMem
    have hDist : ‖G.symm ((q:ℂ)*d)-s‖ < v/400 := by
      simpa only [dist_eq_norm] using Metric.mem_ball.mp hW
    have h := Complex.abs_im_le_norm (G.symm ((q:ℂ)*d)-s)
    rw [Complex.sub_im,show s.im = v by simp [s]] at h
    have h' := (abs_le.mp h).1
    linarith only [h',hDist,hv]
  have hPW := hPos p.1 b hb (abs_le.mpr ⟨by simpa only [neg_div] using hp.1.1,hp.1.2⟩)
  have hPZ := hPos p.2 c hc (abs_le.mpr ⟨by simpa only [neg_div] using hp.2.1,hp.2.2⟩)
  have hEq := gaussianInverseHeat_simplePole_eq_phaseDerivative x ht (dysonGraphEdge t x u v) W (conj Z)
    (fun i => Complex.mem_slitPlane_iff.mpr (Or.inr (by
      simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hPW.ne')))
    (fun i he => by
      have him := congrArg Complex.im he
      simp only [Complex.conj_im,Complex.ofReal_im] at him
      exact hPZ.ne' (by linarith only [him]))
  dsimp only at hEq
  rw [hEq]
  dsimp only [dysonMorseCrossLocalCountIntegrand,C,W,Z]
  ring

/-- Every positive saddle admits curved cross-conjugate local count segments
with a universal bound, with no source-width or saddle-angle premise. -/
theorem exists_dysonMorseCrossLocalCount_bound {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) :
    ∃ (G : OpenPartialHomeomorph ℂ ℂ) (b c : ℂ),
      (G : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u v ∧
      G.source = Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400) ∧
      Metric.closedBall 0 (v/1600) ⊆ G.target ∧
      ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ b = I*c ∧
      Integrable (((Icc (-v/1600) (v/1600)) ×ˢ (Icc (-v/1600) (v/1600))).indicator
        (dysonMorseCrossLocalCountIntegrand x t u v G b c)) ((volume : Measure ℝ).prod volume) ∧
      ‖∫ p : ℝ × ℝ, (((Icc (-v/1600) (v/1600)) ×ˢ (Icc (-v/1600) (v/1600))).indicator
        (dysonMorseCrossLocalCountIntegrand x t u v G b c)) p ∂((volume : Measure ℝ).prod volume)‖ ≤ 8*Real.pi := by
  obtain ⟨G,hG,hSrc,hTarget,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv hMass
  obtain ⟨b,c,hb,hc,hDes,hAsc,hOrth⟩ := exists_unit_opposite_phase_directions (dysonSaddleHessian x u v)
  obtain ⟨hI,hB⟩ := norm_integral_dysonMorseCrossLocalCount_le x ht hv hMass G hG hSrc hTarget b c hb hc hDes hAsc
  exact ⟨G,b,c,hG,hSrc,hTarget,hb,hc,hOrth,hI,hB⟩


/-- The lower ascent velocity in the cross integral is its actual real derivative. -/
theorem hasDerivAt_dysonMorse_conjugate_inverse_ray {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source = Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (c : ℂ) (hc : ‖c‖ = 1) {q : ℝ} (hq : |q| ≤ v/1600) :
    let C := dysonSaddleMorseCoordinate x t u v
    HasDerivAt (fun r : ℝ => conj (G.symm ((r:ℂ)*c)))
      (conj (c*(deriv C (G.symm ((q:ℂ)*c)))⁻¹)) q := by
  intro C
  have hD := hasDerivAt_dysonMorse_inverse_ray x ht hv hMass hG hSrc hTarget c hc hq
  dsimp only at hD
  have h := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt q hD
  convert h using 1 <;> rfl

/-- One chart and one pair of steep directions control both upper count sectors.
Neither the source width nor the conditioning of the complex Hessian is restricted. -/
theorem exists_dysonMorse_bothLocalCount_bounds {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v = t⁻¹) :
    ∃ (G : OpenPartialHomeomorph ℂ ℂ) (b c : ℂ),
      (G : ℂ → ℂ) = dysonSaddleMorseCoordinate x t u v ∧
      G.source = Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400) ∧
      Metric.closedBall 0 (v/1600) ⊆ G.target ∧
      ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ b = I*c ∧
      (let μ := (volume : Measure ℝ).prod volume
       let J := (Icc (-v/1600) (v/1600)) ×ˢ (Icc (-v/1600) (v/1600))
       let f := J.indicator (dysonMorseLocalCountIntegrand x t u v G b c)
       let g := J.indicator (dysonMorseCrossLocalCountIntegrand x t u v G b c)
       Integrable f μ ∧ Integrable g μ ∧
         ‖∫ p : ℝ × ℝ, f p ∂μ‖+‖∫ p : ℝ × ℝ, g p ∂μ‖ ≤ 16*Real.pi) := by
  obtain ⟨G,hG,hSrc,hTarget,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv hMass
  obtain ⟨b,c,hb,hc,hDes,hAsc,hOrth⟩ := exists_unit_opposite_phase_directions (dysonSaddleHessian x u v)
  obtain ⟨hI,hB⟩ := norm_integral_dysonMorseLocalCount_le x ht hv hMass G hG hSrc hTarget b c hb hc hOrth hDes hAsc
  obtain ⟨hIC,hBC⟩ := norm_integral_dysonMorseCrossLocalCount_le x ht hv hMass G hG hSrc hTarget b c hb hc hDes hAsc
  exact ⟨G,b,c,hG,hSrc,hTarget,hb,hc,hOrth,hI,hIC,by linarith only [hB,hBC]⟩

end
end AggarwalHuang

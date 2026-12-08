import AggarwalHuang.DysonGeneralLocalCount

/-!
# Source-independent local count bounds between the conjugate Dyson saddles
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped ComplexConjugate

noncomputable section

def dysonGeneralCrossLocalCountIntegrand {n : ℕ} (t u v : ℝ) (x : Fin n → ℝ)
    (b c : ℂ) (p : ℝ × ℝ) : ℂ :=
  let s := (u:ℂ)+(v:ℂ)*I
  let w := s+(p.1:ℂ)*b
  let z := conj (s+(p.2:ℂ)*c)
  let y := dysonGraphEdge t x u v
  ((w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹)/(w-z)*
    Complex.exp (finiteDysonPhase t y x w-finiteDysonPhase t y x z)

theorem norm_dysonGeneralCrossLocalCountIntegrand_le {n : ℕ} (x : Fin n → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v = t⁻¹)
    (b c : ℂ) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hDes : dysonSaddleHessian x u v*b^2 = -(‖dysonSaddleHessian x u v‖:ℂ))
    (hAsc : dysonSaddleHessian x u v*c^2 = (‖dysonSaddleHessian x u v‖:ℂ))
    {p : ℝ × ℝ} (hp : p ∈ (Icc (-v/100) (v/100)) ×ˢ (Icc (-v/100) (v/100))) :
    ‖dysonGeneralCrossLocalCountIntegrand t u v x b c p‖ ≤
      2*‖dysonSaddleHessian x u v‖*
        Real.exp (-(‖dysonSaddleHessian x u v‖/4)*(p.1^2+p.2^2)) := by
  let s := (u:ℂ)+(v:ℂ)*I
  let W := s+(p.1:ℂ)*b
  let Z := s+(p.2:ℂ)*c
  let H := dysonSaddleHessian x u v
  let y := dysonGraphEdge t x u v
  let F := (W-(y:ℂ))/(t:ℂ)+∑ i, (W-(x i:ℂ))⁻¹
  have hq : |p.1| ≤ v/100 := abs_le.mpr ⟨by simpa only [neg_div] using hp.1.1,hp.1.2⟩
  have hr : |p.2| ≤ v/100 := abs_le.mpr ⟨by simpa only [neg_div] using hp.2.1,hp.2.2⟩
  have hW := signed_re_finiteDysonPhase_generalRay_le x ht hv hMass
    (by norm_num : (1:ℝ)^2 = 1) b hb (by rw [hDes]; simp) hq
  have hZ := signed_re_finiteDysonPhase_generalRay_le x ht hv hMass
    (by norm_num : (-1:ℝ)^2 = 1) c hc (by rw [hAsc]; simp) hr
  have hDistW : ‖W-s‖ = |p.1| := by
    dsimp only [W]
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,hb,mul_one]
  have hDistZ : ‖Z-s‖ = |p.2| := by
    dsimp only [Z]
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,hc,mul_one]
  have hZpos : 0 < Z.im := by
    have h := Complex.abs_im_le_norm (Z-s)
    rw [hDistZ,Complex.sub_im] at h
    have hs : s.im = v := by simp [s]
    rw [hs] at h
    linarith only [(abs_le.mp h).1,hr,hv]
  have hZslit (i : Fin n) : Z-(x i:ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hZpos.ne'))
  have hPhase : (finiteDysonPhase t y x W-finiteDysonPhase t y x (conj Z)).re ≤
      -(‖H‖/4)*(p.1^2+p.2^2) := by
    rw [finiteDysonPhase_conj x t y Z hZslit,Complex.sub_re,Complex.conj_re]
    change 1*((finiteDysonPhase t y x W).re-(finiteDysonPhase t y x s).re) ≤ _ at hW
    change (-1)*((finiteDysonPhase t y x Z).re-(finiteDysonPhase t y x s).re) ≤ _ at hZ
    nlinarith only [hW,hZ]
  have hDisk : ‖W-s‖ ≤ v/2 := by rw [hDistW]; linarith only [hq,hv]
  have hLin := norm_dysonPhaseDeriv_sub_hessian_le x ht hv hMass hDisk
  change ‖F-H*(W-s)‖ ≤ 3*‖H‖/v*‖W-s‖^2 at hLin
  rw [hDistW] at hLin
  have hErr : ‖F-H*(W-s)‖ ≤ ‖H‖*|p.1| := by
    apply hLin.trans
    rw [show 3*‖H‖/v*|p.1|^2 = (3*‖H‖*|p.1|^2)/v by ring]
    apply (div_le_iff₀ hv).mpr
    have h := mul_le_mul_of_nonneg_left hq (show 0 ≤ 3*‖H‖*|p.1| by positivity)
    have hN := mul_nonneg (norm_nonneg H) (abs_nonneg p.1)
    nlinarith only [h,hN,mul_nonneg hv.le hN]
  have hF : ‖F‖ ≤ 2*‖H‖*|p.1| := by
    have h := norm_add_le (F-H*(W-s)) (H*(W-s))
    rw [sub_add_cancel,norm_mul,hDistW] at h
    linarith only [h,hErr]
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
    have hSW : dist s W = |p.1| := by rw [dist_eq_norm,norm_sub_rev,hDistW]
    have hZS : dist (conj Z) (conj s) = |p.2| := by
      rw [dist_eq_norm,← map_sub,Complex.norm_conj,hDistZ]
    rw [hBase,hSW] at h1
    rw [hZS,dist_eq_norm] at h2
    simp only [dist_eq_norm] at h1 h2
    nlinarith only [h1,h2,hq,hr,hv]
  have hRatio : ‖F/(W-conj Z)‖ ≤ 2*‖H‖ := by
    by_cases he : W-conj Z = 0
    · rw [he,div_zero,norm_zero]
      positivity
    rw [norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr he)).mpr
    exact hF.trans (mul_le_mul_of_nonneg_left hDistance (by positivity))
  unfold dysonGeneralCrossLocalCountIntegrand
  change ‖(F/(W-conj Z))*Complex.exp (finiteDysonPhase t y x W-finiteDysonPhase t y x (conj Z))‖ ≤ _
  rw [norm_mul,Complex.norm_exp]
  exact mul_le_mul hRatio (Real.exp_le_exp.mpr hPhase) (Real.exp_nonneg _) (by positivity)

theorem norm_integral_dysonGeneralCrossLocalCount_le {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v = t⁻¹)
    (b c : ℂ) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hDes : dysonSaddleHessian x u v*b^2 = -(‖dysonSaddleHessian x u v‖:ℂ))
    (hAsc : dysonSaddleHessian x u v*c^2 = (‖dysonSaddleHessian x u v‖:ℂ)) :
    let μ := (volume : Measure ℝ).prod volume
    let J := (Icc (-v/100) (v/100)) ×ˢ (Icc (-v/100) (v/100))
    let f := J.indicator (dysonGeneralCrossLocalCountIntegrand t u v x b c)
    Integrable f μ ∧ ‖∫ p : ℝ × ℝ, f p ∂μ‖ ≤ 8*Real.pi := by
  intro μ J f
  let H := dysonSaddleHessian x u v
  let a := ‖H‖/4
  let B (p : ℝ × ℝ) := 2*‖H‖*(Real.exp (-a*p.1^2)*Real.exp (-a*p.2^2))
  have hH : 0 < ‖H‖ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm H)
  have ha : 0 < a := div_pos hH (by norm_num)
  have hB : Integrable B μ :=
    ((integrable_exp_neg_mul_sq ha).mul_prod (integrable_exp_neg_mul_sq ha)).const_mul (2*‖H‖)
  have hJ : MeasurableSet J := measurableSet_Icc.prod measurableSet_Icc
  have hMeas : AEStronglyMeasurable f μ := by
    apply Measurable.aestronglyMeasurable
    apply Measurable.indicator _ hJ
    unfold dysonGeneralCrossLocalCountIntegrand dysonGraphEdge finiteDysonPhase
    fun_prop
  have hBound (p : ℝ × ℝ) : ‖f p‖ ≤ B p := by
    by_cases hp : p ∈ J
    · rw [show f p = dysonGeneralCrossLocalCountIntegrand t u v x b c p from indicator_of_mem hp _]
      have h := norm_dysonGeneralCrossLocalCountIntegrand_le x ht hv hMass b c hb hc hDes hAsc hp
      change ‖dysonGeneralCrossLocalCountIntegrand t u v x b c p‖ ≤
        2*‖H‖*Real.exp (-(‖H‖/4)*(p.1^2+p.2^2)) at h
      dsimp only [B,a]
      rw [← Real.exp_add,show -(‖H‖/4)*p.1^2+-(‖H‖/4)*p.2^2 =
        -(‖H‖/4)*(p.1^2+p.2^2) by ring]
      exact h
    · rw [show f p = 0 from indicator_of_notMem hp _,norm_zero]
      dsimp only [B]
      positivity
  have hI : Integrable f μ := hB.mono' hMeas (ae_of_all _ hBound)
  refine ⟨hI,(norm_integral_le_of_norm_le hB (ae_of_all _ hBound)).trans_eq ?_⟩
  unfold μ
  rw [show B = (fun p : ℝ × ℝ => 2*‖H‖*(Real.exp (-a*p.1^2)*Real.exp (-a*p.2^2))) from rfl,
    integral_const_mul,integral_prod_mul (μ := volume) (ν := volume)
      (fun q : ℝ => Real.exp (-a*q^2)) (fun q : ℝ => Real.exp (-a*q^2)),integral_gaussian a,
    ← pow_two,Real.sq_sqrt (div_nonneg Real.pi_pos.le ha.le)]
  dsimp only [a]
  field_simp [hH.ne']
  norm_num

end
end AggarwalHuang

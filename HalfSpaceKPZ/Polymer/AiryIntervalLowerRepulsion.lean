module

public import HalfSpaceKPZ.Polymer.AiryIntervalRepulsion
public import HalfSpaceKPZ.Polymer.AiryDifferentialEquation
public import HalfSpaceKPZ.Polymer.AiryKernelTrace
public import HalfSpaceKPZ.Polymer.FredholmSecondDifference
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # A lower bound on the Airy two-particle intensity near the origin -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private def airyTwoFeatureDet (x y u v : ℝ) : ℝ :=
  airyAi (x+u)*airyAi (y+v) - airyAi (x+v)*airyAi (y+u)

private def airyTwoFeatureDetDerivative (x y u v : ℝ) : ℝ :=
  airyAi (x+u)*deriv airyAi (y+v) - airyAi (x+v)*deriv airyAi (y+u)

private theorem exists_airyTwoFeatureDetDerivative_pos :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ 0 < airyTwoFeatureDetDerivative 0 0 u v := by
  have hEx : ∃ v > 0, airyTwoFeatureDetDerivative 0 0 1 v ≠ 0 := by
    by_contra! h
    let c := deriv airyAi 1 / airyAi 1
    have he (v : ℝ) (hv : 0 < v) : deriv airyAi v = c * airyAi v := by
      have hp := h v hv
      simp only [airyTwoFeatureDetDerivative, zero_add] at hp
      unfold c
      field_simp [airyAi_one_pos.ne']
      linarith only [hp]
    have hLoc (v : ℝ) (hv : 0 < v) (hp : 0 < airyAi v) : v = c^2 := by
      have hh : ∀ᶠ z in 𝓝 v, z ∈ Ioi (0:ℝ) := Ioi_mem_nhds hv
      have he' : deriv airyAi =ᶠ[𝓝 v] fun z ↦ c*airyAi z := hh.mono fun _ hz ↦ he _ hz
      have hD := ((hasDerivAt_airyAi v).const_mul c).congr_of_eventuallyEq he'
      have hD' := hD.deriv
      rw [(hasDerivAt_deriv_airyAi v).deriv, he v hv] at hD'
      apply mul_right_cancel₀ hp.ne'
      nlinarith only [hD']
    have hAi : ∀ᶠ v in 𝓝[>] (1:ℝ), 0 < airyAi v :=
      (continuous_airyAi.continuousAt.eventually_const_lt airyAi_one_pos).filter_mono nhdsWithin_le_nhds
    obtain ⟨v,hv,hAv⟩ := (eventually_mem_nhdsWithin.and hAi).exists
    have hv' : 1 < v := hv
    have h1 := hLoc 1 zero_lt_one airyAi_one_pos
    have h2 := hLoc v (zero_lt_one.trans hv') hAv
    linarith only [hv',h1,h2]
  obtain ⟨v,hv,hn⟩ := hEx
  rcases lt_or_gt_of_ne hn with h | h
  · refine ⟨v,1,hv,zero_lt_one,?_⟩
    unfold airyTwoFeatureDetDerivative at *
    linarith
  · exact ⟨1,v,zero_lt_one,hv,h⟩

private theorem exists_airyTwoFeatureDet_derivative_lower :
    ∃ u v ε c : ℝ, ε < u ∧ ε < v ∧ 0 < ε ∧ 0 < c ∧
      ∀ x ∈ Icc 0 ε, ∀ y ∈ Icc 0 ε, ∀ s ∈ Icc (u-ε) (u+ε), ∀ t ∈ Icc (v-ε) (v+ε),
        c ≤ airyTwoFeatureDetDerivative x y s t := by
  obtain ⟨u,v,hu,hv,hW⟩ := exists_airyTwoFeatureDetDerivative_pos
  let c := airyTwoFeatureDetDerivative 0 0 u v/2
  have hc : 0 < c := by unfold c; positivity
  let P := (ℝ × ℝ) × (ℝ × ℝ)
  let F (p : P) := airyTwoFeatureDetDerivative p.1.1 p.1.2 p.2.1 p.2.2
  let p₀ : P := ((0,0),(u,v))
  have hAi : Continuous (deriv airyAi) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_deriv_airyAi x).continuousAt
  have hF : Continuous F := by
    unfold F airyTwoFeatureDetDerivative
    exact ((continuous_airyAi.comp (continuous_fst.fst.add continuous_snd.fst)).mul
      (hAi.comp (continuous_fst.snd.add continuous_snd.snd))).sub
      ((continuous_airyAi.comp (continuous_fst.fst.add continuous_snd.snd)).mul
        (hAi.comp (continuous_fst.snd.add continuous_snd.fst)))
  have hp := (Metric.continuousAt_iff.mp (hF.continuousAt (x := p₀))) c hc
  obtain ⟨r,hr,hR⟩ := hp
  let ε := min (r/2) (min (u/2) (v/2))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hεᵤ : ε < u := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hεᵥ : ε < v := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  refine ⟨u,v,ε,c,hεᵤ,hεᵥ,hε,hc,?_⟩
  intro x hx y hy s hs t ht
  have hDist : dist (((x,y),(s,t)) : P) p₀ < r := by
    have hx' : |x-0| ≤ ε := by rw [sub_zero, abs_of_nonneg hx.1]; exact hx.2
    have hy' : |y-0| ≤ ε := by rw [sub_zero, abs_of_nonneg hy.1]; exact hy.2
    have hs' : |s-u| ≤ ε := abs_le.mpr ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
    have ht' : |t-v| ≤ ε := abs_le.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    have hε' := (min_le_left (r/2) (min (u/2) (v/2))).trans_lt (by linarith : r/2 < r)
    simpa only [p₀, Prod.dist_eq, Real.dist_eq, max_lt_iff] using
      ⟨⟨hx'.trans_lt hε',hy'.trans_lt hε'⟩,⟨hs'.trans_lt hε',ht'.trans_lt hε'⟩⟩
  have hz := hR hDist
  change |airyTwoFeatureDetDerivative x y s t - airyTwoFeatureDetDerivative 0 0 u v| < c at hz
  have hZ := (abs_lt.mp hz).1
  unfold c at *
  linarith only [hZ]

private theorem airyTwoFeatureDet_le_of_derivative {x y ε c u v : ℝ}
    (hx : x ∈ Icc 0 ε) (hy : y ∈ Icc 0 ε) (hxy : x ≤ y)
    (hBound : ∀ z ∈ Icc 0 ε, c ≤ airyTwoFeatureDetDerivative x z u v) :
    c*(y-x) ≤ airyTwoFeatureDet x y u v := by
  let f (z : ℝ) := airyTwoFeatureDet x z u v
  have hd (z : ℝ) : HasDerivAt f (airyTwoFeatureDetDerivative x z u v) z := by
    have hu := ((hasDerivAt_airyAi (z+u)).comp z ((hasDerivAt_id z).add_const u))
    have hv := ((hasDerivAt_airyAi (z+v)).comp z ((hasDerivAt_id z).add_const v))
    have h := (hv.const_mul (airyAi (x+u))).sub (hu.const_mul (airyAi (x+v)))
    simp only [Function.comp_def, id_eq, mul_one] at h
    exact h
  have hf : Differentiable ℝ f := fun z ↦ (hd z).differentiableAt
  have hb := (convex_Icc 0 ε).mul_sub_le_image_sub_of_le_deriv hf.continuous.continuousOn
    hf.differentiableOn (fun z hz ↦ by rw [(hd z).deriv]; exact hBound z (interior_subset hz)) x hx y hy hxy
  have he : f x = 0 := by unfold f airyTwoFeatureDet; ring
  rwa [he, sub_zero] at hb

private theorem integrableOn_airyAi_mul_translated (x y : ℝ) :
    IntegrableOn (fun u ↦ airyAi (x+u)*airyAi (y+u)) (Ioi 0) := by
  refine ((Lp.memLp (airyFeature x)).integrable_mul (Lp.memLp (airyFeature y))).congr ?_
  filter_upwards [coeFn_airyFeature x,coeFn_airyFeature y] with u hx hy
  simp only [Pi.mul_apply,hx,hy]

private theorem integral_airyTwoFeatureDet_sq (x y : ℝ) :
    let μ := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
    Integrable (fun p : ℝ × ℝ ↦ airyTwoFeatureDet x y p.1 p.2 ^ 2) (μ.prod μ) ∧
      (∫ p : ℝ × ℝ, airyTwoFeatureDet x y p.1 p.2 ^ 2 ∂μ.prod μ) =
        2*(airyKernel x x*airyKernel y y - airyKernel x y*airyKernel y x) := by
  intro μ
  let X : Fin 2 → ℝ := ![x,y]
  let F (i : Fin 2) (u : ℝ) := airyAi (X i+u)
  let D (u : Fin 2 → ℝ) := (Matrix.of fun i j ↦ F i (u j)).det
  let ρ := Measure.pi fun _ : Fin 2 ↦ μ
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have hE : MeasurePreserving e ρ (μ.prod μ) :=
    measurePreserving_piFinTwo (fun _ : Fin 2 ↦ μ)
  have hI (i j : Fin 2) : Integrable (fun u ↦ F i u * F j u) μ :=
    integrableOn_airyAi_mul_translated (X i) (X j)
  have hId (u : Fin 2 → ℝ) : D u = airyTwoFeatureDet x y (e u).1 (e u).2 := by
    simp [D, Matrix.det_fin_two, F, X, e, airyTwoFeatureDet]
  have hInt := integrable_det_mul_det_pi μ F F hI
  change Integrable (fun u ↦ D u*D u) ρ at hInt
  simp_rw [hId, ← pow_two] at hInt
  refine ⟨(hE.integrable_comp_emb e.measurableEmbedding).mp hInt, ?_⟩
  have he := integral_det_mul_det_pi μ F F hI
  change (∫ u, D u*D u ∂ρ) = _ at he
  simp_rw [hId, ← pow_two] at he
  rw [hE.integral_comp' (fun p : ℝ × ℝ ↦ airyTwoFeatureDet x y p.1 p.2 ^ 2)] at he
  rw [Fintype.card_fin] at he
  have hK (i j : Fin 2) : (∫ u, F i u * F j u ∂μ) = airyKernel (X i) (X j) := rfl
  simp_rw [hK] at he
  simpa [Matrix.det_fin_two, X] using he


/-- On a fixed small interval the two-by-two Airy kernel determinant is
bounded below by a positive constant times the squared separation. -/
theorem exists_airyKernel_twoPoint_lower :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ x ∈ Icc 0 ε, ∀ y ∈ Icc 0 ε, x ≤ y →
      c*(y-x)^2 ≤ airyKernel x x*airyKernel y y - airyKernel x y*airyKernel y x := by
  obtain ⟨u,v,ε,d,hεu,hεv,hε,hd,hBound⟩ := exists_airyTwoFeatureDet_derivative_lower
  let μ := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  let U := Icc (u-ε) (u+ε)
  let V := Icc (v-ε) (v+ε)
  let W := U ×ˢ V
  have hU : U ⊆ Ioi (0:ℝ) := fun s hs ↦ by
    have hs' := hs.1
    change (0:ℝ) < s
    linarith only [hεu,hs']
  have hV : V ⊆ Ioi (0:ℝ) := fun s hs ↦ by
    have hs' := hs.1
    change (0:ℝ) < s
    linarith only [hεv,hs']
  have mW : MeasurableSet W := measurableSet_Icc.prod measurableSet_Icc
  have hW : μ.prod μ W = ENNReal.ofReal (2*ε)^2 := by
    unfold W μ
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Icc, Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr hU, inter_eq_left.mpr hV]
    simp only [U,V,Real.volume_Icc]
    rw [show u+ε-(u-ε) = 2*ε by ring, show v+ε-(v-ε) = 2*ε by ring, pow_two]
  have hWreal : (μ.prod μ).real W = (2*ε)^2 := by
    rw [Measure.real, hW, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  have hWfin : μ.prod μ W ≠ ⊤ := by rw [hW]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  refine ⟨d^2*(2*ε)^2/2,ε,by positivity,hε,?_⟩
  intro x hx y hy hxy
  let f (p : ℝ × ℝ) := airyTwoFeatureDet x y p.1 p.2 ^ 2
  have hP := integral_airyTwoFeatureDet_sq x y
  have hf : Integrable f (μ.prod μ) := hP.1
  have hPt (p : ℝ × ℝ) (hp : p ∈ W) : (d*(y-x))^2 ≤ f p := by
    have h := airyTwoFeatureDet_le_of_derivative hx hy hxy
      (fun z hz ↦ hBound x hx z hz p.1 hp.1 p.2 hp.2)
    exact pow_le_pow_left₀ (mul_nonneg hd.le (sub_nonneg.mpr hxy)) h 2
  have hSmall := setIntegral_mono_on (integrableOn_const hWfin) hf.integrableOn mW hPt
  have hWhole := setIntegral_le_integral hf (ae_of_all _ fun _ ↦ sq_nonneg _) (s := W)
  rw [setIntegral_const, smul_eq_mul, hWreal] at hSmall
  have hh := hSmall.trans hWhole
  change (2*ε)^2 * (d*(y-x))^2 ≤ ∫ p, f p ∂μ.prod μ at hh
  have he : (∫ p, f p ∂μ.prod μ) = _ := hP.2
  rw [he] at hh
  nlinarith only [hh]

private theorem airyKernel_twoPoint_nonneg (x y : ℝ) :
    0 ≤ airyKernel x x*airyKernel y y - airyKernel x y*airyKernel y x := by
  have h : 0 ≤ 2*(airyKernel x x*airyKernel y y - airyKernel x y*airyKernel y x) :=
    (integral_airyTwoFeatureDet_sq x y).2 ▸ integral_nonneg (fun _ ↦ sq_nonneg _)
  linarith

private theorem integrable_airyKernel_twoPoint_on_short_interval (δ : ℝ) :
    let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) δ)
    Integrable (fun p : ℝ × ℝ ↦ airyKernel p.1 p.1*airyKernel p.2 p.2 -
      airyKernel p.1 p.2*airyKernel p.2 p.1) (μ.prod μ) := by
  intro μ
  let d (p : ℝ × ℝ) := airyKernel p.1 p.1*airyKernel p.2 p.2 - airyKernel p.1 p.2*airyKernel p.2 p.1
  have md : Measurable d := by
    apply Measurable.sub
    · exact (measurable_airyKernel.comp (measurable_fst.prodMk measurable_fst)).mul
        (measurable_airyKernel.comp (measurable_snd.prodMk measurable_snd))
    · exact measurable_airyKernel.mul (measurable_airyKernel.comp measurable_swap)
  have hF : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Ioc (0:ℝ) δ ∧ p.2 ∈ Ioc (0:ℝ) δ := by
    apply (Measure.ae_prod_iff_ae_ae ((measurable_fst measurableSet_Ioc).inter
      (measurable_snd measurableSet_Ioc))).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact ⟨hx,hy⟩
  refine (integrable_const (airyDiagonalBound 0 ^ 2)).mono' md.aestronglyMeasurable ?_
  filter_upwards [hF] with p hp
  have hSymm : airyKernel p.1 p.2 = airyKernel p.2 p.1 := by unfold airyKernel; simp_rw [mul_comm]
  have hDiag (x : ℝ) (hx : 0 ≤ x) : airyKernel x x ≤ airyDiagonalBound 0 := by
    rw [airyKernel_eq_inner, real_inner_self_eq_norm_sq]
    refine (norm_airyFeature_sq_le x).trans ?_
    unfold airyDiagonalBound
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith)) (sq_nonneg _)) (by norm_num)
  have hi (x : ℝ) : 0 ≤ airyKernel x x := by
    unfold airyKernel
    exact integral_nonneg fun _ ↦ mul_self_nonneg _
  rw [Real.norm_of_nonneg (airyKernel_twoPoint_nonneg p.1 p.2)]
  calc
    d p ≤ airyKernel p.1 p.1*airyKernel p.2 p.2 := by unfold d; rw [← hSymm]; nlinarith [sq_nonneg (airyKernel p.1 p.2)]
    _ ≤ airyDiagonalBound 0 ^ 2 := by
      rw [pow_two]
      exact mul_le_mul (hDiag _ hp.1.1.le) (hDiag _ hp.2.1.le) (hi _) (by unfold airyDiagonalBound; positivity)

/-- The second Fredholm coefficient for a short interval adjacent to the
origin has a uniform quartic lower bound. -/
theorem exists_fredholmTerm_airy_two_interval_lower :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ δ, 0 < δ → δ ≤ ε →
      c*δ^4 ≤ fredholmTerm (volume.restrict (Ioc (0:ℝ) δ)) airyKernel 2 := by
  obtain ⟨c,ε,hc,hε,hDet⟩ := exists_airyKernel_twoPoint_lower
  refine ⟨c/128,ε,by positivity,hε,?_⟩
  intro δ hδ hδε
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) δ)
  let S := Ioc (0:ℝ) (δ/4)
  let T := Ioc (3*δ/4) δ
  let W := S ×ˢ T
  let d (p : ℝ × ℝ) := airyKernel p.1 p.1*airyKernel p.2 p.2 - airyKernel p.1 p.2*airyKernel p.2 p.1
  have mW : MeasurableSet W := measurableSet_Ioc.prod measurableSet_Ioc
  have hS : S ⊆ Ioc (0:ℝ) δ := Ioc_subset_Ioc_right (by linarith)
  have hT : T ⊆ Ioc (0:ℝ) δ := Ioc_subset_Ioc_left (by positivity)
  have hVol : μ.prod μ W = ENNReal.ofReal (δ/4)^2 := by
    unfold W μ
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr hS, inter_eq_left.mpr hT]
    simp only [S,T,Real.volume_Ioc,sub_zero]
    rw [show δ-3*δ/4 = δ/4 by ring, pow_two]
  have hVol' : (μ.prod μ).real W = (δ/4)^2 := by
    rw [Measure.real, hVol, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  have hFin : μ.prod μ W ≠ ⊤ := by rw [hVol]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hK : Integrable d (μ.prod μ) := integrable_airyKernel_twoPoint_on_short_interval δ
  have hPt (p : ℝ × ℝ) (hp : p ∈ W) : c*(δ/2)^2 ≤ d p := by
    have hx := hS hp.1
    have hy := hT hp.2
    have hgap : δ/2 ≤ p.2-p.1 := by linarith only [hp.1.2,hp.2.1]
    have he := hDet p.1 ⟨hx.1.le,hx.2.trans hδε⟩ p.2 ⟨hy.1.le,hy.2.trans hδε⟩ (by linarith)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hgap 2) hc.le).trans he
  have hB := setIntegral_mono_on (integrableOn_const hFin) hK.integrableOn mW hPt
  rw [setIntegral_const, smul_eq_mul, hVol'] at hB
  have hTotal := hB.trans (setIntegral_le_integral hK
    (ae_of_all _ fun p ↦ airyKernel_twoPoint_nonneg p.1 p.2) (s := W))
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have hE := measurePreserving_piFinTwo (fun _ : Fin 2 ↦ μ)
  have he (x : Fin 2 → ℝ) : (Matrix.of fun i j ↦ airyKernel (x i) (x j)).det = d (e x) := by
    simp [Matrix.det_fin_two, d, e]
  unfold fredholmTerm
  simp_rw [he]
  rw [hE.integral_comp' d]
  norm_num
  nlinarith only [hTotal]


/-- The two-point term in the deletion second difference dominates its
higher terms in a short interval. -/
theorem exists_airyGramFredholmDet_secondDifference_lower :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ δ, 0 < δ → δ ≤ ε →
      let μ := volume.restrict (Ioc (0:ℝ) δ)
      c*δ^4 ≤ 1-2*gramFredholmDet (ENNReal.ofReal (1/2) • μ) airyKernel+gramFredholmDet μ airyKernel := by
  obtain ⟨c,ε,hc,hε,hLower⟩ := exists_fredholmTerm_airy_two_interval_lower
  obtain ⟨C,B,hC,hB,hUpper⟩ := exists_fredholmTerm_airy_short_interval_bound 0
  let D := C*B^2
  have hD : 0 ≤ D := by unfold D; positivity
  let ε' := min ε (min (1/(2*(B+1))) (c/(8*(D+1))))
  refine ⟨c/4,ε',by positivity,lt_min hε (lt_min (by positivity) (by positivity)),?_⟩
  intro δ hδ hδε μ
  let M := B*δ
  let C' := D*δ^5
  have hM : M ≤ 1/2 := by
    have h := hδε.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h' := (le_div_iff₀ (by positivity : 0 < 2*(B+1))).mp h
    dsimp only [M]
    nlinarith only [h',hδ.le]
  have hTail (n : ℕ) : ‖fredholmTerm μ airyKernel (n+3)‖ ≤ C'*M^n := by
    have h := hUpper (n+1) 0 δ le_rfl hδ.le
    rw [sub_zero] at h
    refine h.trans ((div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos (n+1+2))).trans_eq ?_)
    unfold C' D M
    rw [show n+1+1 = n+2 by omega,show n+1+4 = n+5 by omega,
      pow_add B n 2,pow_add δ n 5,mul_pow]
    ring
  have hS := gramFredholmDet_secondDifference_ge_term_two_sub_tail μ airyKernel
    (show 0 ≤ M from by unfold M; positivity) (hM.trans_lt (by norm_num)) hTail
  have hLo := hLower δ hδ (hδε.trans (min_le_left _ _))
  have hR : C'/(1-M) ≤ (c/4)*δ^4 := by
    have h := hδε.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h' := (le_div_iff₀ (by positivity : 0 < 8*(D+1))).mp h
    have hBase : 2*D*δ ≤ c/4 := by nlinarith only [h',hδ.le]
    calc
      _ ≤ C'/(1/2:ℝ) := div_le_div_of_nonneg_left (by unfold C'; positivity) (by norm_num) (by linarith)
      _ = (2*D*δ)*δ^4 := by unfold C'; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hBase (by positivity)
  refine le_trans ?_ hS
  linarith only [hLo,hR]

end HalfSpaceKPZ.Polymer

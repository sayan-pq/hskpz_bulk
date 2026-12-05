module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

/-! # The Euler beta product rule for complex boundary weights -/

noncomputable section

public section

open Filter MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

/-- The Euler beta density on the positive unit interval. -/
@[expose] def whittakerBetaDensity (a b : ℂ) (x : ℝ) : ℂ :=
  Complex.exp ((a-1)*(log x:ℂ)+(b-1)*(log (1-x):ℂ))

private theorem measurable_whittakerBetaDensity (a b : ℂ) : Measurable (whittakerBetaDensity a b) := by
  unfold whittakerBetaDensity
  fun_prop

private theorem whittakerBetaDensity_eq (a b : ℂ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    whittakerBetaDensity a b x = (x:ℂ)^(a-1)*(1-(x:ℂ))^(b-1) := by
  rw [show 1-(x:ℂ) = ((1-x:ℝ):ℂ) by push_cast; rfl,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.1.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast (sub_pos.mpr hx.2).ne'),
    ← Complex.ofReal_log hx.1.le,← Complex.ofReal_log (sub_pos.mpr hx.2).le,
    ← Complex.exp_add,whittakerBetaDensity]
  congr 1
  ring

theorem integral_whittakerBetaDensity (a b : ℂ) :
    (∫ x in Ioo (0:ℝ) 1, whittakerBetaDensity a b x) = Complex.betaIntegral a b := by
  rw [Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  exact fun _ hx ↦ whittakerBetaDensity_eq a b hx

theorem integrableOn_whittakerBetaDensity {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    IntegrableOn (whittakerBetaDensity a b) (Ioo (0:ℝ) 1) :=
  ((Complex.betaIntegral_convergent ha hb).1.mono_set Ioo_subset_Ioc_self).congr
    (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hx ↦ (whittakerBetaDensity_eq a b hx).symm)

private theorem affineUnitIntervalImage {m : ℝ} (hm : 0 < m) (q : ℝ) :
    (fun x : ℝ ↦ m*x+q) '' Ioo 0 1 = Ioo q (m+q) := by
  rw [image_affine_Ioo hm]
  simp only [mul_zero,zero_add,mul_one]

private theorem integral_affineUnitInterval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {m : ℝ} (hm : 0 < m) (q : ℝ) :
    (∫ t in Ioo q (m+q), f t) = ∫ u in Ioo (0:ℝ) 1, m • f (m*u+q) := by
  have hD (x : ℝ) : HasDerivAt (fun t : ℝ ↦ m*t+q) m x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul m).add_const q
  have hInjective : Function.Injective (fun t : ℝ ↦ m*t+q) := fun _ _ h ↦
    mul_left_cancel₀ hm.ne' (add_right_cancel h)
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0:ℝ) 1)
    measurableSet_Ioo (fun x _ ↦ (hD x).hasDerivWithinAt) hInjective.injOn f
  simpa only [affineUnitIntervalImage hm q,abs_of_pos hm] using h

private theorem integrableOn_affineUnitInterval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {m : ℝ} (hm : 0 < m) (q : ℝ) :
    IntegrableOn f (Ioo q (m+q)) ↔ IntegrableOn (fun u : ℝ ↦ m • f (m*u+q)) (Ioo (0:ℝ) 1) := by
  have hD (x : ℝ) : HasDerivAt (fun t : ℝ ↦ m*t+q) m x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul m).add_const q
  have hInjective : Function.Injective (fun t : ℝ ↦ m*t+q) := fun _ _ h ↦
    mul_left_cancel₀ hm.ne' (add_right_cancel h)
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Ioo (0:ℝ) 1)
    measurableSet_Ioo (fun x _ ↦ (hD x).hasDerivWithinAt) hInjective.injOn f
  simpa only [affineUnitIntervalImage hm q,abs_of_pos hm] using h

private def betaTriangle (a b c : ℂ) (f : ℝ → ℂ) (t k : ℝ) : ℂ :=
  Complex.exp ((a-1)*(log k:ℂ)+(b-1)*(log (t-k):ℂ)+(c-1)*(log (1-t):ℂ))*f k

private theorem betaTriangle_mul (a b c : ℂ) (f : ℝ → ℂ) {t v : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    (t:ℂ)*betaTriangle a b c f t (t*v) =
      whittakerBetaDensity (a+b) c t*whittakerBetaDensity a b v*f (t*v) := by
  have h : Complex.exp (log t:ℂ) = (t:ℂ) := by rw [← Complex.ofReal_exp,exp_log ht.1]
  rw [betaTriangle,whittakerBetaDensity,whittakerBetaDensity,← mul_assoc,← h,
    ← Complex.exp_add,← Complex.exp_add,show t-t*v = t*(1-v) by ring,
    log_mul ht.1.ne' hv.1.ne',log_mul ht.1.ne' (sub_pos.mpr hv.2).ne']
  push_cast
  congr 2
  ring

private theorem betaTriangle_affine (a b c : ℂ) (f : ℝ → ℂ) {k u : ℝ}
    (hk : k ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1) :
    ((1-k:ℝ):ℂ)*betaTriangle a b c f ((1-k)*u+k) k =
      (whittakerBetaDensity a (b+c) k*f k)*whittakerBetaDensity b c u := by
  have hk' := sub_pos.mpr hk.2
  have h : Complex.exp (log (1-k):ℂ) = ((1-k:ℝ):ℂ) := by rw [← Complex.ofReal_exp,exp_log hk']
  rw [betaTriangle,whittakerBetaDensity,whittakerBetaDensity,← mul_assoc,← h,← Complex.exp_add,
    show (1-k)*u+k-k = (1-k)*u by ring,show 1-((1-k)*u+k) = (1-k)*(1-u) by ring,
    log_mul hk'.ne' hu.1.ne',log_mul hk'.ne' (sub_pos.mpr hu.2).ne']
  rw [mul_right_comm,← Complex.exp_add]
  push_cast
  congr 2
  ring

/-- If the product of the two beta variables is tested against `f`, one
beta integral separates and the product variable has the sum of the
remaining two shape parameters. The parameters may be complex. -/
theorem whittakerBetaDensity_product (a b c : ℂ) {f : ℝ → ℂ}
    (mf : Measurable f) (hb : 0 < b.re) (hc : 0 < c.re)
    (hf : IntegrableOn (fun k ↦ whittakerBetaDensity a (b+c) k*f k) (Ioo (0:ℝ) 1)) :
    let μ := (volume : Measure ℝ).restrict (Ioo (0:ℝ) 1)
    Integrable (fun q : ℝ × ℝ ↦
      whittakerBetaDensity (a+b) c q.1*whittakerBetaDensity a b q.2*f (q.1*q.2)) (μ.prod μ) ∧
    (∫ t in Ioo (0:ℝ) 1, ∫ v in Ioo (0:ℝ) 1,
      whittakerBetaDensity (a+b) c t*whittakerBetaDensity a b v*f (t*v)) =
      Complex.betaIntegral b c*(∫ k in Ioo (0:ℝ) 1, whittakerBetaDensity a (b+c) k*f k) := by
  intro μ
  let I := Ioo (0:ℝ) 1
  let A := betaTriangle a b c f
  let K (q : ℝ × ℝ) := if q.2 < q.1 then A q.1 q.2 else 0
  let S (q : ℝ × ℝ) := whittakerBetaDensity (a+b) c q.1*whittakerBetaDensity a b q.2*f (q.1*q.2)
  have mA : Measurable (fun q : ℝ × ℝ ↦ A q.1 q.2) := by
    unfold A betaTriangle
    fun_prop
  have mK : Measurable K := mA.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
  have hrow (t : ℝ) (ht : t ∈ I) : μ.restrict (Iio t) = (volume : Measure ℝ).restrict (Ioo 0 t) := by
    rw [Measure.restrict_restrict measurableSet_Iio]
    congr 1
    ext x
    simp only [mem_inter_iff,mem_Iio,mem_Ioo]
    constructor
    · intro h
      exact ⟨h.2.1,h.1⟩
    · intro h
      exact ⟨h.2,h.1,h.2.trans ht.2⟩
  have hcol (k : ℝ) (hk : k ∈ I) : μ.restrict (Ioi k) = (volume : Measure ℝ).restrict (Ioo k 1) := by
    rw [Measure.restrict_restrict measurableSet_Ioi]
    congr 1
    ext x
    simp only [mem_inter_iff,mem_Ioi,mem_Ioo]
    constructor
    · intro h
      exact ⟨h.1,h.2.2⟩
    · intro h
      exact ⟨h.1,hk.1.trans h.1,h.2⟩
  have hColInt (k : ℝ) (hk : k ∈ I) : Integrable (fun t : ℝ ↦ K (t,k)) μ := by
    have hAff := integrableOn_affineUnitInterval (A · k) (sub_pos.mpr hk.2) k
    rw [sub_add_cancel] at hAff
    have hIn : IntegrableOn (A · k) (Ioo k 1) := by
      apply hAff.mpr
      refine ((integrableOn_whittakerBetaDensity hb hc).const_mul (whittakerBetaDensity a (b+c) k*f k)).congr ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_
      simpa only [Complex.real_smul] using (betaTriangle_affine a b c f hk hu).symm
    change Integrable (A · k) ((volume : Measure ℝ).restrict (Ioo k 1)) at hIn
    rw [← hcol k hk] at hIn
    change Integrable ((Ioi k).indicator (A · k)) μ
    exact (integrable_indicator_iff measurableSet_Ioi).mpr hIn
  have hColNorm (k : ℝ) (hk : k ∈ I) :
      (∫ t : ℝ, ‖K (t,k)‖ ∂μ) = ‖whittakerBetaDensity a (b+c) k*f k‖ *
        (∫ u in Ioo (0:ℝ) 1, ‖whittakerBetaDensity b c u‖) := by
    have h1 (t : ℝ) : ‖K (t,k)‖ = (Ioi k).indicator (fun t ↦ ‖A t k‖) t := by
      by_cases h : k < t <;> simp [K,h]
    simp_rw [h1]
    rw [integral_indicator measurableSet_Ioi,show (∫ t in Ioi k, ‖A t k‖ ∂μ) =
      ∫ t in Ioo k ((1-k)+k), ‖A t k‖ by rw [hcol k hk]; ring_nf]
    rw [integral_affineUnitInterval (fun t ↦ ‖A t k‖) (sub_pos.mpr hk.2) k,← integral_const_mul]
    apply integral_congr_ae
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_
    have h := congrArg norm (betaTriangle_affine a b c f hk hu)
    simpa only [A,norm_mul,Complex.norm_of_nonneg (sub_pos.mpr hk.2).le,smul_eq_mul] using h
  have hK : Integrable K (μ.prod μ) := by
    apply integrable_swap_iff.mp
    refine (integrable_prod_iff (mK.comp measurable_swap).aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact ae_restrict_of_forall_mem measurableSet_Ioo hColInt
    · exact (hf.norm.mul_const _).congr (ae_restrict_of_forall_mem measurableSet_Ioo
        fun k hk ↦ (hColNorm k hk).symm)
  have hS : Integrable S (μ.prod μ) := by
    have mProd : Measurable (fun q : ℝ × ℝ ↦ q.1*q.2) := measurable_fst.mul measurable_snd
    have mS : Measurable S :=
      (((measurable_whittakerBetaDensity (a+b) c).comp measurable_fst).mul
        ((measurable_whittakerBetaDensity a b).comp measurable_snd)).mul (mf.comp mProd)
    refine (integrable_prod_iff mS.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [hK.prod_right_ae,ae_restrict_mem measurableSet_Ioo] with t ht htI
      have hAff := integrableOn_affineUnitInterval (A t) htI.1 0
      simp only [add_zero] at hAff
      have h : IntegrableOn (A t) (Ioo 0 t) := by
        change Integrable ((Iio t).indicator (A t)) μ at ht
        have hi := (integrable_indicator_iff measurableSet_Iio).mp ht
        change Integrable (A t) (μ.restrict (Iio t)) at hi
        rwa [hrow t htI] at hi
      refine (hAff.mp h).congr (ae_restrict_of_forall_mem measurableSet_Ioo fun v hv ↦ ?_)
      change (t:ℂ)*A t (t*v) = S (t,v)
      exact betaTriangle_mul a b c f htI hv
    · have hNorm (t : ℝ) (ht : t ∈ I) :
          (∫ v : ℝ, ‖S (t,v)‖ ∂μ) = ∫ k : ℝ, ‖K (t,k)‖ ∂μ := by
        have h1 (k : ℝ) : ‖K (t,k)‖ = (Iio t).indicator (fun k ↦ ‖A t k‖) k := by
          by_cases h : k < t <;> simp [K,h]
        simp_rw [h1]
        rw [integral_indicator measurableSet_Iio,show (∫ k in Iio t, ‖A t k‖ ∂μ) =
          ∫ k in Ioo (0:ℝ) (t+0), ‖A t k‖ by rw [hrow t ht,add_zero]]
        rw [integral_affineUnitInterval (fun k ↦ ‖A t k‖) ht.1 0]
        apply integral_congr_ae
        refine ae_restrict_of_forall_mem measurableSet_Ioo fun v hv ↦ ?_
        have he := congrArg norm (betaTriangle_mul a b c f ht hv)
        simpa only [S,A,Complex.norm_of_nonneg ht.1.le,norm_mul,smul_eq_mul,add_zero] using he.symm
      exact hK.norm.integral_prod_left.congr
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ (hNorm t ht).symm)
  have hRow (t : ℝ) (ht : t ∈ I) :
      (∫ v in I, whittakerBetaDensity (a+b) c t*whittakerBetaDensity a b v*f (t*v)) =
        ∫ k : ℝ, K (t,k) ∂μ := by
    change _ = ∫ k : ℝ, (Iio t).indicator (A t) k ∂μ
    rw [integral_indicator measurableSet_Iio,show (∫ k in Iio t, A t k ∂μ) =
      ∫ k in Ioo (0:ℝ) (t+0), A t k by rw [hrow t ht,add_zero]]
    rw [integral_affineUnitInterval (A t) ht.1 0]
    apply integral_congr_ae
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun v hv ↦ ?_
    simpa only [Complex.real_smul,add_zero] using (betaTriangle_mul a b c f ht hv).symm
  have hCol (k : ℝ) (hk : k ∈ I) : (∫ t : ℝ, K (t,k) ∂μ) =
      Complex.betaIntegral b c*(whittakerBetaDensity a (b+c) k*f k) := by
    change (∫ t : ℝ, (Ioi k).indicator (A · k) t ∂μ) = _
    rw [integral_indicator measurableSet_Ioi,show (∫ t in Ioi k, A t k ∂μ) =
      ∫ t in Ioo k ((1-k)+k), A t k by rw [hcol k hk]; ring_nf]
    rw [integral_affineUnitInterval (A · k) (sub_pos.mpr hk.2) k,mul_comm,← integral_whittakerBetaDensity,
      ← integral_const_mul]
    apply integral_congr_ae
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_
    simpa only [Complex.real_smul] using betaTriangle_affine a b c f hk hu
  refine ⟨hS,?_⟩
  change (∫ t : ℝ, ∫ v : ℝ, whittakerBetaDensity (a+b) c t*whittakerBetaDensity a b v*f (t*v) ∂μ ∂μ) = _
  calc
    _ = ∫ t : ℝ, ∫ k : ℝ, K (t,k) ∂μ ∂μ :=
      integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo hRow)
    _ = ∫ k : ℝ, ∫ t : ℝ, K (t,k) ∂μ ∂μ := integral_integral_swap (f := fun t k ↦ K (t,k)) hK
    _ = _ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo hCol)

theorem integral_whittakerBetaDensity_product (a b c : ℂ) {f : ℝ → ℂ}
    (mf : Measurable f) (hb : 0 < b.re) (hc : 0 < c.re)
    (hf : IntegrableOn (fun k ↦ whittakerBetaDensity a (b+c) k*f k) (Ioo (0:ℝ) 1)) :
    (∫ t in Ioo (0:ℝ) 1, ∫ v in Ioo (0:ℝ) 1,
      whittakerBetaDensity (a+b) c t*whittakerBetaDensity a b v*f (t*v)) =
      Complex.betaIntegral b c*(∫ k in Ioo (0:ℝ) 1, whittakerBetaDensity a (b+c) k*f k) :=
  (whittakerBetaDensity_product a b c mf hb hc hf).2

end HalfSpaceKPZ.Polymer

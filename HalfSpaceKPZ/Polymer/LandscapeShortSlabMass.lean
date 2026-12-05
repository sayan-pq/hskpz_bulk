module

public import HalfSpaceKPZ.Polymer.LandscapeShortSlabMoments
import Mathlib.Analysis.Convex.Integral

/-! # Compact short-time SHE mass relative to its heat mass -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Positivity on a common compact window lets a positive convex function
pass from the pointwise random field to its average against fixed weights. -/
private theorem lintegral_convex_average_le_of_pointwise {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {W : Set ℝ} (hW : IsCompact W) (hW₀ : W.Nonempty) (hν : ∀ᵐ z ∂ν, z ∈ W)
    (F : ℝ → Ω → ℝ) (mF : Measurable (Function.uncurry F))
    (hF : ∀ᵐ ω ∂μ, ContinuousOn (fun z => F z ω) W ∧ ∀ z ∈ W, 0 < F z ω)
    {g : ℝ → ℝ} (mg : Measurable g) (hg : ConvexOn ℝ (Ioi 0) g)
    (hgc : ContinuousOn g (Ioi 0)) (hg₀ : ∀ x > 0, 0 ≤ g x) (C : ℝ≥0∞)
    (hC : ∀ z ∈ W, (∫⁻ ω, ENNReal.ofReal (g (F z ω)) ∂μ) ≤ C) :
    (∫⁻ ω, ENNReal.ofReal (g (∫ z, F z ω ∂ν)) ∂μ) ≤ C := by
  have hProduct : Measurable (Function.uncurry (fun (ω : Ω) z => ENNReal.ofReal (g (F z ω)))) :=
    ENNReal.measurable_ofReal.comp (mg.comp (mF.comp measurable_swap))
  calc
    _ ≤ ∫⁻ ω, ∫⁻ z, ENNReal.ofReal (g (F z ω)) ∂ν ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hF] with ω hω
      obtain ⟨z₀,hz₀,hmin⟩ := hW.exists_isMinOn hW₀ hω.1
      let c := F z₀ ω
      have hc : 0 < c := hω.2 _ hz₀
      have hsub : Ici c ⊆ Ioi (0:ℝ) := fun _ hz => hc.trans_le hz
      have hValues : ∀ z ∈ W, F z ω ∈ Ici c := fun z hz => hmin hz
      have hfi : Integrable (fun z => F z ω) ν := by
        rw [← Measure.restrict_eq_self_of_ae_mem hν]
        exact hω.1.integrableOn_compact hW
      have hgi : Integrable (fun z => g (F z ω)) ν := by
        rw [← Measure.restrict_eq_self_of_ae_mem hν]
        exact (hgc.comp hω.1 (fun z hz => hω.2 z hz)).integrableOn_compact hW
      rw [← ofReal_integral_eq_lintegral_ofReal hgi (hν.mono fun z hz => hg₀ _ (hω.2 z hz))]
      exact ENNReal.ofReal_le_ofReal ((hg.subset hsub (convex_Ici c)).map_integral_le (hgc.mono hsub)
        isClosed_Ici (hν.mono hValues) hfi hgi)
    _ = ∫⁻ z, ∫⁻ ω, ENNReal.ofReal (g (F z ω)) ∂μ ∂ν :=
      lintegral_lintegral_swap hProduct.aemeasurable
    _ ≤ C := (lintegral_mono_ae (hν.mono hC)).trans_eq (by simp)

/-- Compact initial mass divided by the integral of the deterministic heat kernel
over the same compact interval. -/
@[expose] def fullSHECompactMassRatio (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (u v y s t : ℝ) (hst : s < t) (ω : NoiseTests → ℝ) : ℝ :=
  (∫ z in Icc u v, Z.kernel ⟨((z,s),(y,t)),mem_univ _,mem_univ _,hst⟩ ω) /
    (∫ z in Icc u v, fullChainKernel (t-s) z y)

private theorem lintegral_convex_fullSHECompactMassRatio_le
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    {u v y s t : ℝ} (huv : u < v) (hst : s < t)
    {g : ℝ → ℝ} (mg : Measurable g) (hg : ConvexOn ℝ (Ioi 0) g)
    (hgc : ContinuousOn g (Ioi 0)) (hg₀ : ∀ x > 0, 0 ≤ g x) (C : ℝ≥0∞)
    (hC : ∀ z ∈ Icc u v, (∫⁻ ω, ENNReal.ofReal (g
      (Z.kernel ⟨((z,s),(y,t)),mem_univ _,mem_univ _,hst⟩ ω / fullChainKernel (t-s) z y)) ∂whiteNoiseLaw) ≤ C) :
    (∫⁻ ω, ENNReal.ofReal (g (fullSHECompactMassRatio Z u v y s t hst ω)) ∂whiteNoiseLaw) ≤ C := by
  let W := Icc u v
  let k (z : ℝ) := fullChainKernel (t-s) z y
  let e (z : ℝ) : SHEEndpointDomain univ := ⟨((z,s),(y,t)),mem_univ _,mem_univ _,hst⟩
  let K := ∫ z in W, k z
  have hk : Continuous k := by
    unfold k fullChainKernel
    exact (continuous_heatKernel (t-s).toNNReal).comp (continuous_const.sub continuous_id)
  have he : Continuous e :=
    ((continuous_id.prodMk continuous_const).prodMk continuous_const).subtype_mk _
  have hk₀ (z : ℝ) : 0 < k z := heatKernel_pos (Real.toNNReal_pos.mpr (sub_pos.mpr hst)).ne' _
  have hki : IntegrableOn k W := hk.continuousOn.integrableOn_compact isCompact_Icc
  have hK : 0 < K := by
    unfold K
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun z => (hk₀ z).le) hki]
    have hSupport : Function.support k = univ := eq_univ_of_forall fun z => (hk₀ z).ne'
    rw [hSupport,univ_inter,Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
  let ν := (volume.restrict W).withDensity (fun z => ENNReal.ofReal (k z/K))
  have hkn (z : ℝ) : 0 ≤ k z/K := div_nonneg (hk₀ z).le hK.le
  have mk : Measurable (fun z => ENNReal.ofReal (k z/K)) := (hk.measurable.div_const _).ennreal_ofReal
  have : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    unfold ν
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hki.div_const _) (ae_of_all _ hkn),integral_div]
    change ENNReal.ofReal (K/K) = _
    rw [div_self hK.ne',ENNReal.ofReal_one]
  have hν : ∀ᵐ z ∂ν, z ∈ W :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc)
  let F (z : ℝ) (ω : NoiseTests → ℝ) := Z.kernel (e z) ω / k z
  have mF : Measurable (Function.uncurry F) :=
    (mZ.comp ((he.measurable.comp measurable_fst).prodMk measurable_snd)).div (hk.measurable.comp measurable_fst)
  have hF : ∀ᵐ ω ∂whiteNoiseLaw, ContinuousOn (fun z => F z ω) W ∧ ∀ z ∈ W, 0 < F z ω := by
    filter_upwards [Z.ae_continuous_and_holder,Z.ae_pos_full] with ω hCont hPos
    exact ⟨((hCont.1.comp he).div hk (fun z => (hk₀ z).ne')).continuousOn,
      fun z _ => div_pos (hPos _) (hk₀ z)⟩
  have heq (ω : NoiseTests → ℝ) : (∫ z, F z ω ∂ν) = fullSHECompactMassRatio Z u v y s t hst ω := by
    unfold ν
    rw [integral_withDensity_eq_integral_toReal_smul mk (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    change (∫ z in W, (ENNReal.ofReal (k z/K)).toReal * F z ω) = _
    simp_rw [ENNReal.toReal_ofReal (hkn _)]
    have hIdentity (z : ℝ) : (k z/K)*F z ω = Z.kernel (e z) ω / K := by
      unfold F
      field_simp [(hk₀ z).ne']
    simp_rw [hIdentity,integral_div]
    rfl
  simpa only [heq] using lintegral_convex_average_le_of_pointwise whiteNoiseLaw ν isCompact_Icc
    (nonempty_Icc.mpr huv.le) hν F mF hF mg hg hgc hg₀ C hC


private theorem convexOn_sub_one_evenPow (m : ℕ) :
    ConvexOn ℝ (Ioi 0) (fun x : ℝ => (x-1)^(2*m)) := by
  refine ⟨convex_Ioi _,?_⟩
  intro x _ y _ a b ha hb hab
  have h := (even_two_mul m).convexOn_pow.2 (mem_univ (x-1)) (mem_univ (y-1)) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rw [show a*x+b*y-1 = a*(x-1)+b*(y-1) by rw [mul_sub,mul_sub]; linarith]
  exact h

private theorem lintegral_evenPow_of_lp_rep {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : ℕ} (hm : m ≠ 0) {f : Ω → ℝ}
    (X : Lp ℝ ((2*m : ℕ) : ℝ≥0∞) μ) (hX : ⇑X =ᵐ[μ] f) :
    (∫⁻ ω, ENNReal.ofReal (f ω^(2*m)) ∂μ) = ENNReal.ofReal ‖X‖ ^ (2*m) := by
  have hn : 0 < 2*m := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hm)
  have hE : (ENNReal.ofReal ‖X‖ : ℝ≥0∞) = eLpNorm X ((2*m : ℕ) : ℝ≥0∞) μ := by
    rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top X)]
  have hpt (x : ℝ) : ‖x‖ₑ ^ ((2*m : ℕ) : ℝ) = ENNReal.ofReal (x^(2*m)) := by
    rw [ENNReal.rpow_natCast,Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),
      pow_mul,pow_mul,sq_abs]
  rw [hE,eLpNorm_eq_eLpNorm' (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top _) (Lp.aestronglyMeasurable X)]
  rw [← ENNReal.rpow_natCast]
  change _ = eLpNorm' X ((2*m : ℕ) : ℝ) μ ^ ((2*m : ℕ) : ℝ)
  rw [← lintegral_rpow_eNorm_eq_rpow_eLpNorm' (by exact_mod_cast hn : (0:ℝ) < (2*m:ℕ))]
  apply lintegral_congr_ae
  filter_upwards [hX] with ω hω
  rw [hpt,hω]

/-- Every even moment of the compact relative mass minus one has
the short-time rate inherited from the stochastic kernel. -/
theorem exists_evenMoment_fullSHECompactMassRatio_sub_one_le
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    {D : ℝ} (hD : 0 < D) (m : ℕ) (hm : m ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u v y s t : ℝ} (hst : s < t), u < v → t-s ≤ D →
      (∫⁻ ω, ENNReal.ofReal ((fullSHECompactMassRatio Z u v y s t hst ω-1)^(2*m))
        ∂whiteNoiseLaw) ≤ ENNReal.ofReal (C*((t-s)/D)^(1/4:ℝ))^(2*m) := by
  obtain ⟨C,hC,hLp⟩ := exists_lp_fullSHERelativeFluctuation_le Z hD m hm
  refine ⟨C,hC,?_⟩
  intro u v y s t hst huv hdt
  apply lintegral_convex_fullSHECompactMassRatio_le Z mZ (y := y) huv hst
    (g := fun x => (x-1)^(2*m)) (by fun_prop) (convexOn_sub_one_evenPow m) (by fun_prop)
    (fun x _ => (even_two_mul m).pow_nonneg _) _
  intro z _
  obtain ⟨X,hX,hNorm⟩ := hLp ⟨((z,s),(y,t)),mem_univ _,mem_univ _,hst⟩ hdt
  exact (lintegral_evenPow_of_lp_rep hm X hX).trans_le
    (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hNorm) _)


private theorem fullSHECompactMassRatio_pos_ae
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    {u v y s t : ℝ} (huv : u < v) (hst : s < t) :
    ∀ᵐ ω ∂whiteNoiseLaw, 0 < fullSHECompactMassRatio Z u v y s t hst ω := by
  let e (z : ℝ) : SHEEndpointDomain univ := ⟨((z,s),(y,t)),mem_univ _,mem_univ _,hst⟩
  have he : Continuous e :=
    ((continuous_id.prodMk continuous_const).prodMk continuous_const).subtype_mk _
  have hInt {g : ℝ → ℝ} (hg : Continuous g) (hPos : ∀ z, 0 < g z) :
      0 < ∫ z in Icc u v, g z := by
    have hI := hg.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := u) (b := v))
    have hSupport : Function.support g = univ := eq_univ_of_forall fun z => (hPos z).ne'
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun z => (hPos z).le) hI,
      hSupport,univ_inter,Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
  filter_upwards [Z.ae_continuous_and_holder,Z.ae_pos_full] with ω hCont hPos
  have hK : Continuous (fun z => fullChainKernel (t-s) z y) := by
    unfold fullChainKernel
    exact (continuous_heatKernel (t-s).toNNReal).comp (continuous_const.sub continuous_id)
  exact div_pos (hInt (hCont.1.comp he) fun z => hPos (e z))
    (hInt hK fun z => heatKernel_pos (Real.toNNReal_pos.mpr (sub_pos.mpr hst)).ne' _)

private theorem ofReal_neg_nat_zpow {x : ℝ} (hx : 0 < x) (q : ℕ) :
    ENNReal.ofReal (x^(-(q:ℤ))) = (ENNReal.ofReal x)⁻¹^q := by
  rw [zpow_neg,zpow_natCast,← inv_pow,ENNReal.ofReal_pow (inv_nonneg.mpr hx.le),← one_div,
    ENNReal.ofReal_div_of_pos hx,ENNReal.ofReal_one,one_div]

/-- The heat-normalized compact mass has bounded inverse moments even when
the positive duration approaches zero. -/
theorem exists_uniform_inversePowerMoment_fullSHECompactMassRatio
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    {D : ℝ} (hD : 0 < D) (q : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {u v y s t : ℝ} (hst : s < t), u < v → t-s ≤ D →
      inversePowerMoment whiteNoiseLaw (q:ℝ) (fullSHECompactMassRatio Z u v y s t hst) ≤ C := by
  obtain ⟨C,hC,hBound⟩ := exists_uniform_inversePowerMoment_fullSHERelative Z hD q
  refine ⟨C,hC,?_⟩
  intro u v y s t hst huv hdt
  have hG : ContinuousOn (fun x : ℝ => x^(-(q:ℤ))) (Ioi 0) :=
    (continuousOn_zpow₀ _).mono (fun x hx => (show 0 < x from hx).ne')
  have h := lintegral_convex_fullSHECompactMassRatio_le Z mZ (y := y) huv hst
    (g := fun x : ℝ => x^(-(q:ℤ))) (by fun_prop) (convexOn_zpow _) hG
    (fun x hx => zpow_nonneg hx.le _) C
  have hPt (z : ℝ) := hBound ⟨((z,s),(y,t)),mem_univ _,mem_univ _,hst⟩ hdt
  have hE (z : ℝ) :
      (∫⁻ ω, ENNReal.ofReal ((Z.kernel ⟨((z,s),(y,t)),mem_univ _,mem_univ _,hst⟩ ω /
        fullChainKernel (t-s) z y)^(-(q:ℤ))) ∂whiteNoiseLaw) =
      inversePowerMoment whiteNoiseLaw (q:ℝ) (fun ω =>
        Z.kernel ⟨((z,s),(y,t)),mem_univ _,mem_univ _,hst⟩ ω / fullChainKernel (t-s) z y) := by
    simp only [inversePowerMoment,ENNReal.rpow_natCast]
    apply lintegral_congr_ae
    filter_upwards [Z.ae_pos_full] with ω hp
    exact ofReal_neg_nat_zpow (div_pos (hp _) (heatKernel_pos (Real.toNNReal_pos.mpr (sub_pos.mpr hst)).ne' _)) q
  have hInt : inversePowerMoment whiteNoiseLaw (q:ℝ) (fullSHECompactMassRatio Z u v y s t hst) =
      ∫⁻ ω, ENNReal.ofReal ((fullSHECompactMassRatio Z u v y s t hst ω)^(-(q:ℤ))) ∂whiteNoiseLaw := by
    simp only [inversePowerMoment,ENNReal.rpow_natCast]
    exact lintegral_congr_ae ((fullSHECompactMassRatio_pos_ae Z huv hst).mono
      fun _ hp => (ofReal_neg_nat_zpow hp q).symm)
  rw [hInt]
  exact h (fun z hz => (hE z).trans_le (hPt z))


private theorem measurable_fullSHECompactMassRatio
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (u v y s t : ℝ) (hst : s < t) :
    Measurable (fullSHECompactMassRatio Z u v y s t hst) := by
  let e (z : ℝ) : SHEEndpointDomain univ := ⟨((z,s),(y,t)),mem_univ _,mem_univ _,hst⟩
  have he : Measurable e := ((measurable_id.prodMk measurable_const).prodMk measurable_const).subtype_mk
  have mF : Measurable (fun p : (NoiseTests → ℝ) × ℝ => Z.kernel (e p.2) p.1) :=
    mZ.comp ((he.comp measurable_snd).prodMk measurable_fst)
  exact (mF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc u v))).measurable.div_const _

private theorem abs_log_le_mul_of_inv_le {x b : ℝ} (hx : 0 < x) (hb : 1 ≤ b) (hi : x⁻¹ ≤ b) :
    |Real.log x| ≤ |x-1| * b := by
  by_cases h : 1 ≤ x
  · rw [abs_of_nonneg (Real.log_nonneg h),abs_of_nonneg (sub_nonneg.mpr h)]
    exact Real.log_le_sub_one_of_pos hx |>.trans (le_mul_of_one_le_right (sub_nonneg.mpr h) hb)
  · have h' := le_of_not_ge h
    rw [abs_of_nonpos (Real.log_nonpos hx.le h'),abs_of_nonpos (sub_nonpos.mpr h')]
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv] at hlog
    have he : x⁻¹-1 = -(x-1)*x⁻¹ := by
      field_simp
      ring
    exact hlog.trans (he.le.trans (mul_le_mul_of_nonneg_left hi (neg_nonneg.mpr (sub_nonpos.mpr h'))))

/-- On a bounded physical time interval the heat-normalized compact log mass
has arbitrary polynomial tails at the one-quarter-power duration scale. -/
theorem exists_fullSHECompactMassRatio_log_tail
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    {D : ℝ} (hD : 0 < D) (m : ℕ) (hm : m ≠ 0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {u v y s t : ℝ} (hst : s < t), u < v → t-s ≤ D →
      ∀ L : ℝ, 1 ≤ L →
      whiteNoiseLaw {ω | ((t-s)/D)^(1/4:ℝ)*L^2 <
        |Real.log (fullSHECompactMassRatio Z u v y s t hst ω)|} ≤ C/(ENNReal.ofReal L)^(2*m) := by
  obtain ⟨C,hC,hMom⟩ := exists_evenMoment_fullSHECompactMassRatio_sub_one_le Z mZ hD m hm
  obtain ⟨B,hB,hInv⟩ := exists_uniform_inversePowerMoment_fullSHECompactMassRatio Z mZ hD (2*m)
  refine ⟨(ENNReal.ofReal C)^(2*m)+B,ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top ENNReal.ofReal_ne_top,hB⟩,?_⟩
  intro u v y s t hst huv hdt L hL
  let f := fullSHECompactMassRatio Z u v y s t hst
  let d := ((t-s)/D)^(1/4:ℝ)
  let k := 2*m
  let a := d*L
  let c := ENNReal.ofReal L
  let A := {ω | a < |f ω-1|}
  let G := {ω | L < (f ω)⁻¹}
  have mF : Measurable f := measurable_fullSHECompactMassRatio Z mZ u v y s t hst
  have hFa := fullSHECompactMassRatio_pos_ae Z huv hst (y := y)
  have hd : 0 < d := Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hst) hD) _
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have ha : 0 < a := mul_pos hd hL₀
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr hL₀).ne'
  have hU : whiteNoiseLaw {ω | d*L^2 < |Real.log (f ω)|} ≤ whiteNoiseLaw (A ∪ G) := by
    apply measure_mono_ae
    filter_upwards [hFa] with ω hω hbad
    by_contra hb
    have hb' := not_or.mp (show ¬(a < |f ω-1| ∨ L < (f ω)⁻¹) from hb)
    have h := (abs_log_le_mul_of_inv_le hω hL (le_of_not_gt hb'.2)).trans
      (mul_le_mul_of_nonneg_right (le_of_not_gt hb'.1) hL₀.le)
    exact (not_lt_of_ge (h.trans_eq (by unfold a; ring))) hbad
  let q : ℝ≥0∞ := ENNReal.ofReal a ^ k
  have hq : q ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr ha).ne'
  let F (ω : NoiseTests → ℝ) := ENNReal.ofReal ((f ω-1)^k)
  have mA : AEMeasurable F whiteNoiseLaw := (((mF.sub_const _).pow_const _).ennreal_ofReal).aemeasurable
  have hA : whiteNoiseLaw A ≤ (ENNReal.ofReal C)^k/c^k := by
    refine (measure_mono (show A ⊆ {ω | q ≤ F ω} from ?_)).trans ?_
    · intro ω hω
      change a < |f ω-1| at hω
      change ENNReal.ofReal a^k ≤ ENNReal.ofReal ((f ω-1)^k)
      have hAbs (r : ℝ) : |r|^k = r^k := by unfold k; rw [pow_mul,pow_mul,sq_abs]
      rw [← ENNReal.ofReal_pow ha.le,← hAbs (f ω-1)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha.le hω.le _)
    · refine (meas_ge_le_lintegral_div mA hq (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).trans ?_
      have h := hMom (u := u) (v := v) (y := y) hst huv hdt
      change (∫⁻ ω, F ω ∂whiteNoiseLaw) ≤ ENNReal.ofReal (C*d)^k at h
      refine (ENNReal.div_le_div h le_rfl).trans_eq ?_
      unfold q c
      rw [← ENNReal.ofReal_pow (mul_nonneg hC hd.le),← ENNReal.ofReal_pow ha.le,
        ← ENNReal.ofReal_div_of_pos (pow_pos ha _),← ENNReal.ofReal_pow hC,
        ← ENNReal.ofReal_pow hL₀.le,← ENNReal.ofReal_div_of_pos (pow_pos hL₀ _),← div_pow,← div_pow]
      congr 2
      unfold a
      field_simp
  let V (ω : NoiseTests → ℝ) := (ENNReal.ofReal (f ω))⁻¹^k
  have mV : AEMeasurable V whiteNoiseLaw := (mF.ennreal_ofReal.inv.pow_const _).aemeasurable
  have hG : whiteNoiseLaw G ≤ B/c^k := by
    refine (measure_mono_ae (s := G) (t := {ω | c^k ≤ V ω}) ?_).trans ?_
    · filter_upwards [hFa] with ω hω hgt
      change L < (f ω)⁻¹ at hgt
      have he : ENNReal.ofReal ((f ω)⁻¹) = (ENNReal.ofReal (f ω))⁻¹ :=
        by rw [← one_div,ENNReal.ofReal_div_of_pos hω,ENNReal.ofReal_one,one_div]
      change (ENNReal.ofReal L)^k ≤ (ENNReal.ofReal (f ω))⁻¹^k
      rw [← he]
      exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hgt.le) _
    · refine (meas_ge_le_lintegral_div mV (pow_ne_zero _ hc)
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).trans ?_
      apply ENNReal.div_le_div _ le_rfl
      simpa only [inversePowerMoment,ENNReal.rpow_natCast] using hInv (u := u) (v := v) (y := y) hst huv hdt
  exact (hU.trans (measure_union_le _ _)).trans ((add_le_add hA hG).trans_eq ENNReal.add_div.symm)

end HalfSpaceKPZ.Polymer

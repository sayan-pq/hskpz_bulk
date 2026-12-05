module

public import HalfSpaceKPZ.Polymer.WhittakerWeylSymmetry
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Recovery of a Whittaker inner product from one exact spectral norm -/

public section

open Filter MeasureTheory Real Set
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Topology

namespace HalfSpaceKPZ.Polymer

@[expose] noncomputable def whittakerSpectralCutoff {n : ℕ} (m : ℕ) (x : WhittakerSpectrum n) : ℝ :=
  smoothTransition ((m+1:ℝ)^2-‖x‖^2)

private theorem contDiff_whittakerSpectralCutoff {n : ℕ} (m : ℕ) :
    ContDiff ℝ ∞ (whittakerSpectralCutoff (n := n) m) :=
  smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

private theorem hasCompactSupport_whittakerSpectralCutoff {n : ℕ} (m : ℕ) :
    HasCompactSupport (whittakerSpectralCutoff (n := n) m) := by
  refine (isCompact_closedBall (0 : WhittakerSpectrum n) (m+1:ℝ)).of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall)
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! hm
  exact hx (smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg x, Nat.cast_nonneg (α := ℝ) m]))

private theorem whittakerSpectralCutoff_perm {n : ℕ} (m : ℕ) (σ : Equiv.Perm (Fin (n+1)))
    (x : WhittakerSpectrum n) : whittakerSpectralCutoff m (whittakerSpectrumPerm σ x) = whittakerSpectralCutoff m x := by
  have h : ‖whittakerSpectrumPerm σ x‖ = ‖x‖ :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm).norm_map x
  simp only [whittakerSpectralCutoff,h]

private theorem whittakerSpectralCutoff_eventually_eq_one {n : ℕ} (x : WhittakerSpectrum n) :
    ∀ᶠ m : ℕ in atTop, whittakerSpectralCutoff m x = 1 := by
  obtain ⟨M,hM⟩ := exists_nat_ge (‖x‖+1)
  filter_upwards [eventually_ge_atTop M] with m hm
  have hmx : ‖x‖+1 ≤ (m:ℝ) := hM.trans (Nat.cast_le.mpr hm)
  exact smoothTransition.one_of_one_le (by nlinarith [norm_nonneg x, Nat.cast_nonneg (α := ℝ) m])

theorem pairing_eq_Lp_inner {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F G : X → ℂ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    (∫ x, F x*conj (G x) ∂μ) = ⟪hG.toLp G,hF.toLp F⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp,hG.coeFn_toLp] with x hx hy
  rw [hx,hy]
  rfl

theorem norm_sq_toLp_eq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : X → ℂ} (hF : MemLp F 2 μ) : ‖hF.toLp F‖^2 = ∫ x, ‖F x‖^2 ∂μ := by
  have h := congrArg Complex.re (pairing_eq_Lp_inner hF hF)
  rw [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow] at h
  have hR (t : ℝ) : ((RCLike.ofReal t : ℂ)).re = t := by rfl
  rw [hR] at h
  simp_rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,integral_complex_ofReal,Complex.ofReal_re] at h
  exact h.symm

private theorem integral_cutoff_tendsto {n : ℕ} {a : WhittakerSpectrum n → ℂ}
    (ha : Integrable a) (p : ℕ) :
    Tendsto (fun m : ℕ ↦ ∫ x, ((whittakerSpectralCutoff m x:ℂ)^p)*a x) atTop (𝓝 (∫ x, a x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖a x‖)
    (Eventually.of_forall fun m ↦ ((Complex.continuous_ofReal.comp
      (contDiff_whittakerSpectralCutoff m).continuous).aestronglyMeasurable.pow p).mul ha.aestronglyMeasurable)
    (Eventually.of_forall fun m ↦ ae_of_all _ fun x ↦ ?_) ha.norm (ae_of_all _ fun x ↦ ?_)
  · rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ whittakerSpectralCutoff m x from
      smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (smoothTransition.nonneg _) (smoothTransition.le_one _))
  · apply tendsto_const_nhds.congr'
    filter_upwards [whittakerSpectralCutoff_eventually_eq_one x] with m hm
    simp [hm]

/-- The normalized Sklyanin integral in Euclidean spectral coordinates. -/
theorem integral_whittakerSklyaninMeasure_eq_weighted {n : ℕ} (T : (Fin (n+1) → ℝ) → ℂ) :
    let c := ((2*π)^(n+1):ℝ)*((n+1).factorial:ℝ)
    (∫ ξ, T ξ ∂whittakerSklyaninMeasure n) =
      c⁻¹ • ∫ x : WhittakerSpectrum n, T x.ofLp*(whittakerSpectralWeight x:ℂ) := by
  intro c
  let e := MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ)
  let A (x : Fin (n+1) → ℝ) := whittakerSpectralWeight (e x)
  have hA (x : Fin (n+1) → ℝ) : 0 ≤ A x := by
    unfold A whittakerSpectralWeight
    exact Finset.prod_nonneg fun _ _ ↦ ite_nonneg zero_le_one (inv_nonneg.mpr (norm_nonneg _))
  have hc : 0 < c := by dsimp [c]; positivity
  have mA : Measurable A := by
    have h (x : Fin (n+1) → ℝ) : A x =
        (Matrix.vandermonde x).det*whittakerSklyaninSinhFactor x :=
      whittakerSklyanin_ordered_gamma_product_eq_mul_sinh x
    rw [show A = fun x ↦ (Matrix.vandermonde x).det*whittakerSklyaninSinhFactor x from funext h]
    have hD : Continuous (fun x : Fin (n+1) → ℝ ↦ (Matrix.vandermonde x).det) := by
      apply Continuous.matrix_det
      exact continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).pow j.val
    exact (hD.mul (continuous_whittakerSklyaninSinhFactor _)).measurable
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp _
  change (∫ ξ, T ξ ∂volume.withDensity fun x ↦ ENNReal.ofReal (A x/c)) = _
  rw [integral_withDensity_eq_integral_toReal_smul (mA.div_const c).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← he.integral_comp' (fun x : WhittakerSpectrum n ↦ T x.ofLp*(whittakerSpectralWeight x:ℂ)),
    ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (hA x) hc.le),Complex.real_smul,Complex.real_smul,Complex.ofReal_div,
    Complex.ofReal_inv]
  change _ = (c:ℂ)⁻¹*(T x*(A x:ℂ))
  ring

theorem integral_whittakerWeightedPacket_adjoint {n : ℕ} {f : WhittakerSpectrum n → ℂ}
    (hf : Continuous f) (hfK : HasCompactSupport f) {H : GRSKAnchorDiag (n+1) → ℂ} (mH : Measurable H)
    (hHE : Integrable (fun d ↦ ‖H d‖*‖grskImaginaryWhittaker (fun _ ↦ 0) d‖)) :
    (∫ d, grskWhittakerWavePacket (whittakerWeightedTest f) d*conj (H d)) =
      ∫ x : WhittakerSpectrum n, f x*conj (grskWhittakerTransform H x.ofLp)*
        (whittakerSpectralWeight x:ℂ) := by
  obtain ⟨mf,hi⟩ := continuous_integrable_whittakerWeightedTest hf hfK
  let e := MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ)
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp _
  rw [integral_grskWhittakerWavePacket_mul_conj_eq mf.measurable hi mH hHE,
    ← he.integral_comp' (fun x : WhittakerSpectrum n ↦ f x*conj (grskWhittakerTransform H x.ofLp)*
      (whittakerSpectralWeight x:ℂ))]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [whittakerWeightedTest,e,MeasurableEquiv.toLp_apply,WithLp.ofLp_toLp]
  ring

/-- If a physical profile has its exact spectral norm, its normalized
compact smooth Whittaker packets converge to it in physical `L²`. -/
theorem exists_tendsto_grskWhittakerPackets_of_norm {n : ℕ} {F : GRSKAnchorDiag (n+1) → ℂ}
    (mF : Measurable F) (hF : MemLp F 2 volume)
    (hFE : Integrable (fun d ↦ ‖F d‖*‖grskImaginaryWhittaker (fun _ ↦ 0) d‖)) :
    let f (x : WhittakerSpectrum n) := grskWhittakerTransform F x.ofLp
    let c := ((2*π)^(n+1):ℝ)*((n+1).factorial:ℝ)
    let fcut (m : ℕ) (x : WhittakerSpectrum n) := (whittakerSpectralCutoff m x:ℂ)*f x
    let A (m : ℕ) := grskWhittakerWavePacket (whittakerWeightedTest (fcut m))
    ContDiff ℝ ∞ f →
    Integrable (fun x ↦ ‖f x‖^2*whittakerSpectralWeight x) →
    (∫ d, ‖F d‖^2) = c⁻¹*∫ x, ‖f x‖^2*whittakerSpectralWeight x →
    (∀ m, ContDiff ℝ ∞ (fcut m) ∧ HasCompactSupport (fcut m) ∧
      ∀ (σ : Equiv.Perm (Fin (n+1))) x, fcut m (whittakerSpectrumPerm σ x) = fcut m x) ∧
    ∃ ha : ∀ m, MemLp (A m) 2 volume,
      Tendsto (fun m ↦ ((c⁻¹:ℝ):ℂ) • (ha m).toLp (A m)) atTop (𝓝 (hF.toLp F)) := by
  intro f c fcut A hf hSpec hNorm
  have pc : 0 < c := by dsimp [c]; positivity
  have hCut (m : ℕ) : ContDiff ℝ ∞ (fcut m) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_whittakerSpectralCutoff m)).mul hf
  have hCutK (m : ℕ) : HasCompactSupport (fcut m) := by
    apply (hasCompactSupport_whittakerSpectralCutoff (n := n) m).of_isClosed_subset isClosed_closure
    apply closure_minimal (fun x hx ↦ ?_) isClosed_closure
    apply subset_tsupport (whittakerSpectralCutoff m)
    intro h0
    exact hx (by simp [fcut,h0])
  have hSym (m : ℕ) (σ : Equiv.Perm (Fin (n+1))) (x : WhittakerSpectrum n) :
      fcut m (whittakerSpectrumPerm σ x) = fcut m x := by
    dsimp only [fcut]
    rw [whittakerSpectralCutoff_perm]
    exact congrArg (((whittakerSpectralCutoff m x):ℂ)* ·) (grskWhittakerTransform_comp_perm F σ x.ofLp)
  have hSmooth (m : ℕ) := continuous_integrable_whittakerWeightedTest (hCut m).continuous (hCutK m)
  have mA (m : ℕ) : Measurable (A m) := measurable_grskWhittakerWavePacket (hSmooth m).1.measurable
  have hA (m : ℕ) := integral_norm_sq_grskWhittakerWeightedPacket (hCut m) (hCutK m) (hSym m)
  have ha (m : ℕ) : MemLp (A m) 2 volume :=
    (memLp_two_iff_integrable_sq_norm (mA m).aestronglyMeasurable).mpr (hA m).1
  let a (m : ℕ) := ((c⁻¹:ℝ):ℂ) • (ha m).toLp (A m)
  let F₂ := hF.toLp F
  have hSpecC : Integrable (fun x ↦ ((‖f x‖^2*whittakerSpectralWeight x:ℝ):ℂ)) := hSpec.ofReal
  have hA₂ : Tendsto (fun m ↦ ‖a m‖^2) atTop (𝓝 (‖F₂‖^2)) := by
    have ht := (Complex.continuous_re.continuousAt.tendsto.comp (integral_cutoff_tendsto hSpecC 2)).const_mul c⁻¹
    simp only [Function.comp_apply,← Complex.ofReal_pow,← Complex.ofReal_mul,integral_complex_ofReal,
      Complex.ofReal_re] at ht
    rw [norm_sq_toLp_eq_integral hF,hNorm]
    refine ht.congr' (Eventually.of_forall fun m ↦ ?_)
    dsimp only [a]
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr pc.le),mul_pow,norm_sq_toLp_eq_integral (ha m),
      (hA m).2]
    change _ = c⁻¹^2*(c*∫ x, ‖fcut m x‖^2*whittakerSpectralWeight x)
    have hn (x : WhittakerSpectrum n) : ‖whittakerSpectralCutoff m x‖ = whittakerSpectralCutoff m x :=
      Real.norm_of_nonneg (smoothTransition.nonneg _)
    simp only [fcut,norm_mul,Complex.norm_real,hn,mul_pow,mul_assoc]
    rw [← mul_assoc,show c⁻¹^2*c = c⁻¹ by field_simp]
  have hPairF : Tendsto (fun m ↦ (⟪F₂,a m⟫_ℂ).re) atTop (𝓝 (‖F₂‖^2)) := by
    have ht := (Complex.continuous_re.continuousAt.tendsto.comp (integral_cutoff_tendsto hSpecC 1)).const_mul c⁻¹
    simp only [Function.comp_apply,pow_one,← Complex.ofReal_mul,integral_complex_ofReal,Complex.ofReal_re] at ht
    rw [norm_sq_toLp_eq_integral hF,hNorm]
    refine ht.congr' (Eventually.of_forall fun m ↦ ?_)
    dsimp only [a]
    rw [inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      ← pairing_eq_Lp_inner (ha m) hF,integral_whittakerWeightedPacket_adjoint (hCut m).continuous (hCutK m) mF hFE]
    congr 1
    have he (x : WhittakerSpectrum n) : fcut m x*conj (f x)*(whittakerSpectralWeight x:ℂ) =
        ((whittakerSpectralCutoff m x*(‖f x‖^2*whittakerSpectralWeight x):ℝ):ℂ) := by
      dsimp only [fcut]
      rw [mul_assoc _ (f x),Complex.mul_conj,Complex.normSq_eq_norm_sq,
        Complex.ofReal_mul,Complex.ofReal_mul,mul_assoc]
    change _ = (∫ x, fcut m x*conj (f x)*(whittakerSpectralWeight x:ℂ)).re
    simp only [he,integral_complex_ofReal,Complex.ofReal_re]
  have hz : Tendsto (fun m ↦ ‖a m-F₂‖^2) atTop (𝓝 0) := by
    have ht := (hA₂.add (tendsto_const_nhds (x := ‖F₂‖^2))).sub (hPairF.const_mul 2)
    convert ht using 1
    · funext m
      rw [norm_sub_rev,norm_sub_sq (𝕜 := ℂ)]
      change ‖F₂‖^2-2*(⟪F₂,a m⟫_ℂ).re+‖a m‖^2 = _
      ring
    · congr 1
      ring
  have hLim : Tendsto a atTop (𝓝 F₂) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    convert (continuous_sqrt.continuousAt.tendsto.comp hz) using 1
    · funext m
      exact (sqrt_sq (norm_nonneg _)).symm
    · rw [sqrt_zero]
  exact ⟨fun m ↦ ⟨hCut m,hCutK m,hSym m⟩,ha,hLim⟩

/-- A physical test whose exact spectral norm is known satisfies the
Whittaker pairing with any other test for which the two absolute Fubini
bounds and the spectral product integrability are available. -/
theorem integral_grskWhittaker_pairing_of_norm {n : ℕ} {F G : GRSKAnchorDiag (n+1) → ℂ}
    (mF : Measurable F) (mG : Measurable G) (hF : MemLp F 2 volume) (hG : MemLp G 2 volume)
    (hFE : Integrable (fun d ↦ ‖F d‖*‖grskImaginaryWhittaker (fun _ ↦ 0) d‖))
    (hGE : Integrable (fun d ↦ ‖G d‖*‖grskImaginaryWhittaker (fun _ ↦ 0) d‖)) :
    let f (x : WhittakerSpectrum n) := grskWhittakerTransform F x.ofLp
    let g (x : WhittakerSpectrum n) := grskWhittakerTransform G x.ofLp
    let c := ((2*π)^(n+1):ℝ)*((n+1).factorial:ℝ)
    ContDiff ℝ ∞ f →
    Integrable (fun x ↦ ‖f x‖^2*whittakerSpectralWeight x) →
    Integrable (fun x ↦ f x*conj (g x)*(whittakerSpectralWeight x:ℂ)) →
    (∫ d, ‖F d‖^2) = c⁻¹*∫ x, ‖f x‖^2*whittakerSpectralWeight x →
    (∫ d, F d*conj (G d)) = c⁻¹ • ∫ x, f x*conj (g x)*(whittakerSpectralWeight x:ℂ) := by
  intro f g c hf hSpec hProd hNorm
  let fcut (m : ℕ) (x : WhittakerSpectrum n) := (whittakerSpectralCutoff m x:ℂ)*f x
  let A (m : ℕ) := grskWhittakerWavePacket (whittakerWeightedTest (fcut m))
  obtain ⟨hCut,ha,hLim⟩ := exists_tendsto_grskWhittakerPackets_of_norm mF hF hFE hf hSpec hNorm
  let a (m : ℕ) := ((c⁻¹:ℝ):ℂ) • (ha m).toLp (A m)
  let F₂ := hF.toLp F
  let G₂ := hG.toLp G
  have hCont : Continuous (fun v : Lp ℂ 2 (volume : Measure (GRSKAnchorDiag (n+1))) ↦ ⟪G₂,v⟫_ℂ) :=
    continuous_const.inner continuous_id
  have hPhys := hCont.continuousAt (x := F₂) |>.tendsto |>.comp hLim
  have hSpect := (integral_cutoff_tendsto hProd 1).const_smul c⁻¹
  have hEq (m : ℕ) : ⟪G₂,a m⟫_ℂ =
      c⁻¹ • ∫ x, (whittakerSpectralCutoff m x:ℂ)*(f x*conj (g x)*(whittakerSpectralWeight x:ℂ)) := by
    dsimp only [a]
    rw [inner_smul_right,← pairing_eq_Lp_inner (ha m) hG,integral_whittakerWeightedPacket_adjoint (hCut m).1.continuous (hCut m).2.1 mG hGE,Complex.real_smul]
    simp only [f,g,mul_assoc]
  simp only [pow_one] at hSpect
  exact (pairing_eq_Lp_inner hF hG).trans (tendsto_nhds_unique hPhys (hSpect.congr' (Eventually.of_forall fun m ↦ (hEq m).symm)))

end HalfSpaceKPZ.Polymer

module

public import HalfSpaceKPZ.Polymer.WhittakerMeasureCoordinates
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Identifying the spectral limit on the absolute forward-transform domain -/

public section

open Finset MeasureTheory Real Filter Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace HalfSpaceKPZ.Polymer

theorem measurable_grskWhittakerTransform {n : ℕ} {H : GRSKAnchorDiag (n+1) → ℂ}
    (mH : Measurable H) : Measurable (grskWhittakerTransform H) := by
  have hm : Measurable (fun p : (Fin (n+1) → ℝ) × GRSKAnchorDiag (n+1) ↦
      H p.2 * conj (grskImaginaryWhittaker p.1 p.2)) :=
    (mH.comp measurable_snd).mul (Complex.continuous_conj.measurable.comp measurable_uncurry_grskImaginaryWhittaker)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem norm_grskWhittakerTransform_le_envelope {n : ℕ} {H : GRSKAnchorDiag (n+1) → ℂ}
    (mH : Measurable H) (hHE : Integrable (fun d ↦ ‖H d‖*‖grskImaginaryWhittaker (fun _ ↦ 0) d‖))
    (ξ : Fin (n+1) → ℝ) :
    ‖grskWhittakerTransform H ξ‖ ≤ ∫ d, ‖H d‖*‖grskImaginaryWhittaker (fun _ ↦ 0) d‖ := by
  let F (d : GRSKAnchorDiag (n+1)) := H d * conj (grskImaginaryWhittaker ξ d)
  have mK : Measurable (grskImaginaryWhittaker ξ) := by
    change Measurable (Function.uncurry (grskImaginaryWhittaker (n := n)) ∘
      (fun d : GRSKAnchorDiag (n+1) ↦ (ξ,d)))
    exact measurable_uncurry_grskImaginaryWhittaker.comp (measurable_const.prodMk measurable_id)
  have mF : Measurable F := mH.mul (Complex.continuous_conj.measurable.comp mK)
  have hB (d : GRSKAnchorDiag (n+1)) : ‖F d‖ ≤ ‖H d‖*‖grskImaginaryWhittaker (fun _ ↦ 0) d‖ := by
    dsimp only [F]
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (norm_grskImaginaryWhittaker_le_zero _ _) (norm_nonneg _)
  exact (norm_integral_le_integral_norm F).trans (integral_mono_ae
    (hHE.mono' mF.aestronglyMeasurable (ae_of_all _ hB)).norm hHE (ae_of_all _ hB))

private theorem inner_whittakerPacketToLp {n : ℕ} (f g : whittakerSmoothTests n) :
    ⟪whittakerPacketToLp g,whittakerPacketToLp f⟫_ℂ =
      ⟪whittakerTestToLp g,whittakerTestToLp f⟫_ℂ := by
  let c := whittakerNormalization n
  have hc : c ≠ 0 := (whittakerNormalization_pos n).ne'
  unfold whittakerPacketToLp whittakerTestToLp
  rw [inner_smul_left,inner_smul_right,map_inv₀,Complex.conj_ofReal,← pairing_eq_Lp_inner,← pairing_eq_Lp_inner,
    integral_grskWhittakerWeightedPacket_pairing f.property.1 g.property.1 f.property.2.1 g.property.2.1
      f.property.2.2 g.property.2.2,integral_whittakerEuclideanMeasure]
  have he (x : WhittakerSpectrum n) :
      whittakerSpectralWeight x • (f.val x*conj (g.val x)) = f.val x*conj (g.val x)*(whittakerSpectralWeight x:ℂ) := by
    rw [Complex.real_smul,mul_comm]
  simp_rw [he,Complex.real_smul]
  simp only [Complex.ofReal_inv]
  have hc' : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  change (c:ℂ)⁻¹ * ((c:ℂ)⁻¹ * ((c:ℂ) * _)) = (c:ℂ)⁻¹ * _
  rw [inv_mul_cancel_left₀ hc']

private theorem inner_whittakerPacketToLp_adjoint {n : ℕ} (f : whittakerSmoothTests n)
    {H : GRSKAnchorDiag (n+1) → ℂ} (mH : Measurable H) (hH : MemLp H 2 volume)
    (hHE : Integrable (fun d ↦ ‖H d‖*‖grskImaginaryWhittaker (fun _ ↦ 0) d‖)) :
    ⟪hH.toLp H,whittakerPacketToLp f⟫_ℂ =
      ∫ x : WhittakerSpectrum n, f.val x * conj (grskWhittakerTransform H x.ofLp) ∂whittakerEuclideanMeasure n := by
  unfold whittakerPacketToLp
  rw [inner_smul_right,← pairing_eq_Lp_inner,
    integral_whittakerWeightedPacket_adjoint f.property.1.continuous f.property.2.1 mH hHE,
    integral_whittakerEuclideanMeasure,Complex.real_smul,Complex.ofReal_inv]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by dsimp only; rw [Complex.real_smul,mul_comm]

private theorem ae_whittakerEuclideanPerm_eq_of_test_limit {n : ℕ} {f : ℕ → whittakerSmoothTests n}
    {g : Lp ℂ 2 (whittakerEuclideanMeasure n)}
    (hg : Tendsto (fun m ↦ whittakerTestToLp (f m)) atTop (𝓝 g))
    (σ : Equiv.Perm (Fin (n+1))) :
    ∀ᵐ x ∂whittakerEuclideanMeasure n, g (whittakerSpectrumPerm σ x) = g x := by
  have hP := measurePreserving_whittakerEuclideanPerm (n := n) σ
  obtain ⟨u,hu,hA⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  have hB : ∀ᵐ x ∂whittakerEuclideanMeasure n, ∀ m, whittakerTestToLp (f (u m)) x = (f (u m)).val x :=
    ae_all_iff.mpr fun m ↦ coeFn_whittakerTestToLp (f (u m))
  filter_upwards [hA,hB,hP.quasiMeasurePreserving.ae hA,hP.quasiMeasurePreserving.ae hB]
    with x hx₁ hx₂ hx₃ hx₄
  have he (m : ℕ) : whittakerTestToLp (f (u m)) (whittakerSpectrumPerm σ x) =
      whittakerTestToLp (f (u m)) x := by
    rw [hx₄ m,hx₂ m,(f (u m)).property.2.2 σ x]
  simp_rw [he] at hx₃
  exact tendsto_nhds_unique hx₃ hx₁

private theorem whittakerSpectrumPerm_mul {n : ℕ} (σ τ : Equiv.Perm (Fin (n+1)))
    (x : WhittakerSpectrum n) :
    whittakerSpectrumPerm σ (whittakerSpectrumPerm τ x) = whittakerSpectrumPerm (τ * σ) x := rfl

private theorem integral_symmetrized_real_test {n : ℕ} (f : WhittakerSpectrum n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hK : HasCompactSupport f) {g : WhittakerSpectrum n → ℂ}
    (hg : LocallyIntegrable g (whittakerEuclideanMeasure n))
    (hSym : ∀ σ : Equiv.Perm (Fin (n+1)),
      ∀ᵐ x ∂whittakerEuclideanMeasure n, g (whittakerSpectrumPerm σ x) = g x) :
    let fS (x : WhittakerSpectrum n) := ∑ σ : Equiv.Perm (Fin (n+1)), (f (whittakerSpectrumPerm σ x):ℂ)
    fS ∈ whittakerSmoothTests n ∧
      (∫ x, fS x * g x ∂whittakerEuclideanMeasure n) =
        (((Fintype.card (Fin (n+1))).factorial:ℕ):ℂ) * (∫ x, f x • g x ∂whittakerEuclideanMeasure n) := by
  intro fS
  let e (σ : Equiv.Perm (Fin (n+1))) := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm
  have hE (σ : Equiv.Perm (Fin (n+1))) : (e σ : WhittakerSpectrum n → WhittakerSpectrum n) =
      whittakerSpectrumPerm σ := rfl
  have hDiff (σ : Equiv.Perm (Fin (n+1))) : ContDiff ℝ ∞ (fun x ↦ (f (whittakerSpectrumPerm σ x):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hf.comp (hE σ ▸ (e σ).toContinuousLinearEquiv.contDiff))
  have hSupp (σ : Equiv.Perm (Fin (n+1))) : HasCompactSupport (fun x ↦ (f (whittakerSpectrumPerm σ x):ℂ)) := by
    exact (hK.comp_homeomorph (e σ).toHomeomorph).comp_left (map_zero Complex.ofRealCLM)
  have hfS : HasCompactSupport fS := by
    have h := HasCompactSupport.finset_sum (s := univ)
      (f := fun (σ : Equiv.Perm (Fin (n+1))) x ↦ (f (whittakerSpectrumPerm σ x):ℂ))
      (fun σ _ ↦ hSupp σ)
    convert h using 1
    funext x
    exact (Finset.sum_apply x univ (fun σ ↦ fun y ↦ (f (whittakerSpectrumPerm σ y):ℂ))).symm
  refine ⟨⟨ContDiff.sum (fun σ _ ↦ hDiff σ),hfS,?_⟩,?_⟩
  · intro τ x
    unfold fS
    simp_rw [whittakerSpectrumPerm_mul]
    exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ ↦ (f (whittakerSpectrumPerm σ x):ℂ))
  have hI (σ : Equiv.Perm (Fin (n+1))) :
      Integrable (fun x ↦ (f (whittakerSpectrumPerm σ x):ℂ)*g x) (whittakerEuclideanMeasure n) :=
    hg.integrable_smul_left_of_hasCompactSupport (hDiff σ).continuous (hSupp σ)
  unfold fS
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun σ _ ↦ hI σ)]
  have hEach (σ : Equiv.Perm (Fin (n+1))) :
      (∫ x, (f (whittakerSpectrumPerm σ x):ℂ)*g x ∂whittakerEuclideanMeasure n) =
        ∫ x, f x • g x ∂whittakerEuclideanMeasure n := by
    let E := (e σ).toHomeomorph.toMeasurableEquiv
    have hP : MeasurePreserving E (whittakerEuclideanMeasure n) (whittakerEuclideanMeasure n) :=
      measurePreserving_whittakerEuclideanPerm σ
    rw [← hP.integral_comp' (fun x ↦ f x • g x)]
    refine integral_congr_ae ((hSym σ).mono fun x hx ↦ ?_)
    change _ = f (whittakerSpectrumPerm σ x) • g (whittakerSpectrumPerm σ x)
    rw [hx,Complex.real_smul]
  simp_rw [hEach]
  simp [Fintype.card_perm]

/-- For a physical (L²) input with the absolute zero-parameter
envelope, the spectral (L²) limit is exactly its integral transform. -/
theorem memLp_grskWhittakerTransform_and_norm_of_envelope {n : ℕ}
    (hDense : DenseRange (whittakerPacketToLp (n := n))) {H : GRSKAnchorDiag (n+1) → ℂ}
    (mH : Measurable H) (hH : MemLp H 2 volume)
    (hHE : Integrable (fun d ↦ ‖H d‖*‖grskImaginaryWhittaker (fun _ ↦ 0) d‖)) :
    ∃ h : MemLp (fun x : WhittakerSpectrum n ↦ grskWhittakerTransform H x.ofLp)
        2 (whittakerEuclideanMeasure n),
      ‖h.toLp _‖ = ‖hH.toLp H‖ := by
  obtain ⟨f,g,hF,hG,hNorm⟩ := exists_tendsto_whittakerPacketToLp_and_test hDense (hH.toLp H)
  let T (x : WhittakerSpectrum n) := grskWhittakerTransform H x.ofLp
  have mT : Measurable T := (measurable_grskWhittakerTransform mH).comp (PiLp.continuous_ofLp _ _).measurable
  have hTc : LocallyIntegrable (fun x ↦ conj (T x)) (whittakerEuclideanMeasure n) := by
    let C := ∫ d, ‖H d‖*‖grskImaginaryWhittaker (fun _ ↦ 0) d‖
    have hC : 0 ≤ C := integral_nonneg fun _ ↦ by positivity
    refine (locallyIntegrable_const (c := C)).mono
      (Complex.continuous_conj.measurable.comp mT).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Complex.norm_conj,Real.norm_of_nonneg hC]
    exact norm_grskWhittakerTransform_le_envelope mH hHE x.ofLp
  have hg : LocallyIntegrable (fun x ↦ conj (g x)) (whittakerEuclideanMeasure n) :=
    (Lp.memLp g).star.locallyIntegrable (by norm_num)
  have hInner (a : whittakerSmoothTests n) :
      (∫ x, a.val x*conj (g x) ∂whittakerEuclideanMeasure n) =
        ∫ x, a.val x*conj (T x) ∂whittakerEuclideanMeasure n := by
    have hP' := hF.inner tendsto_const_nhds (𝕜 := ℂ) (y := whittakerPacketToLp a)
    have hG' := hG.inner tendsto_const_nhds (𝕜 := ℂ) (y := whittakerTestToLp a)
    simp_rw [inner_whittakerPacketToLp a] at hP'
    have hLim := tendsto_nhds_unique hG' hP'
    rw [inner_whittakerPacketToLp_adjoint a mH hH hHE] at hLim
    have hPair : (∫ x, a.val x*conj (g x) ∂whittakerEuclideanMeasure n) = ⟪g,whittakerTestToLp a⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ((coeFn_whittakerTestToLp a).mono fun x hx ↦ ?_)
      simp only [RCLike.inner_apply,hx]
    exact hPair.trans hLim
  have hAe' : ∀ᵐ x ∂whittakerEuclideanMeasure n, conj (g x) = conj (T x) := by
    apply ae_eq_of_integral_contDiff_smul_eq hg hTc
    intro a ha hK
    let aS (x : WhittakerSpectrum n) := ∑ σ : Equiv.Perm (Fin (n+1)), (a (whittakerSpectrumPerm σ x):ℂ)
    have hSg := integral_symmetrized_real_test a ha hK hg
      (fun σ ↦ (ae_whittakerEuclideanPerm_eq_of_test_limit hG σ).mono (fun _ h ↦ congrArg conj h))
    have hSt := integral_symmetrized_real_test a ha hK hTc (fun σ ↦ ae_of_all _ fun x ↦ by
      change conj (grskWhittakerTransform H (x.ofLp ∘ σ)) = _
      rw [grskWhittakerTransform_comp_perm H σ x.ofLp])
    have h := hInner ⟨aS,hSg.1⟩
    change (∫ x, aS x * conj (g x) ∂whittakerEuclideanMeasure n) =
      ∫ x, aS x * conj (T x) ∂whittakerEuclideanMeasure n at h
    rw [hSg.2,hSt.2] at h
    exact mul_left_cancel₀ (by positivity : (((Fintype.card (Fin (n+1))).factorial:ℕ):ℂ) ≠ 0) h
  have hAe : ⇑g =ᵐ[whittakerEuclideanMeasure n] T := hAe'.mono fun x hx ↦ (starRingEnd ℂ).injective hx
  have hT : MemLp T 2 (whittakerEuclideanMeasure n) := (memLp_congr_ae hAe).mp (Lp.memLp g)
  refine ⟨hT,?_⟩
  have he : hT.toLp T = g := Lp.ext (hT.coeFn_toLp.trans hAe.symm)
  rw [he]
  exact hNorm.symm

end HalfSpaceKPZ.Polymer

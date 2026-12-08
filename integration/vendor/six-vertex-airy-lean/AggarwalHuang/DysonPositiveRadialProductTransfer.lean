import AggarwalHuang.QuadraticPositivePhaseProduct
import AggarwalHuang.DysonRadialPhaseBranch
import AggarwalHuang.DysonSignedSteepPolePair

/-! # Actual positive radial ascent products inherit their affine-phase integrals -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem deriv_dyson_positive_radial_ascent_eq_phase_velocity {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ)) {r : ℝ} (hr : 0 < r) :
    deriv S r=((‖dysonSaddleHessian x u v‖*r:ℝ):ℂ)*
      (deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (S r))⁻¹ := by
  let H := ‖dysonSaddleHessian x u v‖
  let s := stieltjesSpectralPoint u v
  let Z := dysonRadialPhaseBranch S hDiff.continuous H
  have hH : 0 < H := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hZ := dysonRadialPhaseBranch_properties x hv S hDiff.continuous hUpper hPhase
  have hQ : 0 < dysonRadialPhaseParameter H r := dysonRadialPhaseParameter_pos hH hr.ne'
  have hAt : positiveCurveExtension Z s (dysonRadialPhaseParameter H r)=S r := by
    rw [positiveCurveExtension_of_pos Z s hQ]
    exact dysonRadialPhaseBranch_at_quadratic S hDiff.continuous hH hr
  have hZDeriv := hasDerivAt_positiveCurveExtension_of_steepPhase x ht hv hMass
    (σ := 1) (by norm_num) Z hZ.1
    (fun q => by simpa only [Complex.ofReal_one,mul_one] using hZ.2 q) hQ
  have hComp := hZDeriv.scomp r (hasDerivAt_dysonRadialPhaseParameter H r)
  have hEqual : S =ᶠ[𝓝 r] (fun q => positiveCurveExtension Z s (dysonRadialPhaseParameter H q)) := by
    have hMem : r ∈ Ioi (0 : ℝ) := mem_Ioi.mpr hr
    filter_upwards [isOpen_Ioi.mem_nhds hMem] with q hq
    have hq0 := mem_Ioi.mp hq
    have hPos : 0 < dysonRadialPhaseParameter H q := dysonRadialPhaseParameter_pos hH hq0.ne'
    rw [positiveCurveExtension_of_pos Z s hPos]
    exact (dysonRadialPhaseBranch_at_quadratic S hDiff.continuous hH hq0).symm
  have hUnique := (hDiff r).hasDerivAt.unique (hComp.congr_of_eventuallyEq hEqual)
  simpa only [s,H,Complex.ofReal_one,one_mul,hAt,Complex.real_smul] using hUnique

theorem dysonConjugateIf_real_mul (f : Bool) (a : ℝ) (z : ℂ) :
    dysonConjugateIf f ((a:ℂ)*z)=(a:ℂ)*dysonConjugateIf f z := by
  cases f <;> simp [dysonConjugateIf,map_mul]

def dysonAscentPhaseProductKernel {n : ℕ} (x : Fin n → ℝ) (t u₁ v₁ u₂ v₂ : ℝ)
    (Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (f₁ f₂ : Bool) (F : ℂ → ℂ → ℂ) (p : ℝ×ℝ) : ℂ :=
  let z₁ := positiveCurveExtension Z₁ (stieltjesSpectralPoint u₁ v₁) p.1
  let z₂ := positiveCurveExtension Z₂ (stieltjesSpectralPoint u₂ v₂) p.2
  dysonConjugateIf f₁ ((deriv (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x) z₁)⁻¹)*
    dysonConjugateIf f₂ ((deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) z₂)⁻¹)*
    F (dysonConjugateIf f₁ z₁) (dysonConjugateIf f₂ z₂)

def dysonPositiveRadialProductKernel (S₁ S₂ : ℝ → ℂ) (f₁ f₂ : Bool)
    (F : ℂ → ℂ → ℂ) (p : ℝ×ℝ) : ℂ :=
  dysonConjugateIf f₁ (deriv S₁ p.1)*dysonConjugateIf f₂ (deriv S₂ p.2)*
    F (dysonConjugateIf f₁ (S₁ p.1)) (dysonConjugateIf f₂ (S₂ p.2))

set_option maxHeartbeats 1000000 in
theorem dyson_positive_radial_product_phase_transfer {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (S₁ S₂ : ℝ → ℂ) (hDiff₁ : Differentiable ℝ S₁) (hDiff₂ : Differentiable ℝ S₂)
    (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (f₁ f₂ : Bool) (F : ℂ → ℂ → ℂ) :
    let Z₁ := dysonRadialPhaseBranch S₁ hDiff₁.continuous ‖dysonSaddleHessian x u₁ v₁‖
    let Z₂ := dysonRadialPhaseBranch S₂ hDiff₂.continuous ‖dysonSaddleHessian x u₂ v₂‖
    let P := dysonAscentPhaseProductKernel x t u₁ v₁ u₂ v₂ Z₁ Z₂ f₁ f₂ F
    let K := dysonPositiveRadialProductKernel S₁ S₂ f₁ f₂ F
    IntegrableOn P (Ioi 0 ×ˢ Ioi 0) (volume.prod volume) →
      IntegrableOn K (Ioi 0 ×ˢ Ioi 0) (volume.prod volume) ∧
      (∫ p in Ioi 0 ×ˢ Ioi 0,K p ∂volume.prod volume)=
        (∫ p in Ioi 0 ×ˢ Ioi 0,P p ∂volume.prod volume) ∧
      (∫ p in Ioi 0 ×ˢ Ioi 0,‖K p‖ ∂volume.prod volume)=
        (∫ p in Ioi 0 ×ˢ Ioi 0,‖P p‖ ∂volume.prod volume) := by
  intro Z₁ Z₂ P K hP
  let H₁ := ‖dysonSaddleHessian x u₁ v₁‖
  let H₂ := ‖dysonSaddleHessian x u₂ v₂‖
  have hH₁ : 0 < H₁ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  have hH₂ : 0 < H₂ := (dysonSaddleHessian_re_pos x u₂ hv₂).trans_le (Complex.re_le_norm _)
  let L := fun p : ℝ×ℝ => |(H₁*p.1)*(H₂*p.2)| •
    P (dysonRadialPhaseParameter H₁ p.1,dysonRadialPhaseParameter H₂ p.2)
  have hEq : EqOn K L (Ioi 0 ×ˢ Ioi 0) := by
    intro p hp
    have hQ₁ := dysonRadialPhaseParameter_pos hH₁ hp.1.ne'
    have hQ₂ := dysonRadialPhaseParameter_pos hH₂ hp.2.ne'
    have hAt₁ : positiveCurveExtension Z₁ (stieltjesSpectralPoint u₁ v₁) (dysonRadialPhaseParameter H₁ p.1)=S₁ p.1 := by
      rw [positiveCurveExtension_of_pos Z₁ _ hQ₁]
      exact dysonRadialPhaseBranch_at_quadratic S₁ hDiff₁.continuous hH₁ hp.1
    have hAt₂ : positiveCurveExtension Z₂ (stieltjesSpectralPoint u₂ v₂) (dysonRadialPhaseParameter H₂ p.2)=S₂ p.2 := by
      rw [positiveCurveExtension_of_pos Z₂ _ hQ₂]
      exact dysonRadialPhaseBranch_at_quadratic S₂ hDiff₂.continuous hH₂ hp.2
    have hD₁ := deriv_dyson_positive_radial_ascent_eq_phase_velocity x ht hv₁ hMass₁ S₁ hDiff₁ hUpper₁ hPhase₁ hp.1
    have hD₂ := deriv_dyson_positive_radial_ascent_eq_phase_velocity x ht hv₂ hMass₂ S₂ hDiff₂ hUpper₂ hPhase₂ hp.2
    dsimp only [K,dysonPositiveRadialProductKernel,L,P,dysonAscentPhaseProductKernel]
    rw [hAt₁,hAt₂,hD₁,hD₂,dysonConjugateIf_real_mul,dysonConjugateIf_real_mul,
      abs_of_pos (mul_pos (mul_pos hH₁ hp.1) (mul_pos hH₂ hp.2)),Complex.real_smul]
    push_cast
    ring
  have hAE : K =ᵐ[(volume.prod volume).restrict (Ioi 0 ×ˢ Ioi 0)] L :=
    (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mono (fun p hp => hEq hp)
  have hL : IntegrableOn L (Ioi 0 ×ˢ Ioi 0) (volume.prod volume) :=
    (positive_quadratic_pair_integrableOn_iff hH₁ hH₂ P).mp hP
  refine ⟨hL.congr hAE.symm,?_,?_⟩
  · exact (integral_congr_ae hAE).trans (positive_quadratic_pair_integral_eq hH₁ hH₂ P).symm
  · have hNorm := positive_quadratic_pair_integral_eq hH₁ hH₂ (fun p => ‖P p‖)
    have hJac : (∫ p in Ioi 0 ×ˢ Ioi 0,‖L p‖ ∂volume.prod volume)=
        ∫ p in Ioi 0 ×ˢ Ioi 0,‖P p‖ ∂volume.prod volume := by
      simpa only [L,norm_smul,Real.norm_eq_abs,abs_abs,smul_eq_mul] using hNorm.symm
    exact (integral_congr_ae (hAE.fun_comp norm)).trans hJac

end
end AggarwalHuang

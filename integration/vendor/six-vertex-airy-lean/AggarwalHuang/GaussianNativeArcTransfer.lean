import AggarwalHuang.GaussianPoleStripNorm
import AggarwalHuang.DysonContourSubarcs
import AggarwalHuang.DysonAffineVerticalArc
import AggarwalHuang.TwoParameterJacobian
import AggarwalHuang.PiecewiseAffineNullCrossing

/-! # Genuine Gaussian joint integrals depend on native paths and their affine cap coordinates -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

theorem gaussianPoleStripKernel_native_path_transfer {a b c d : ℝ}
    (γ η : DysonContourArc c d) (hPath : EqOn η.path γ.path (Icc c d))
    (F : ℂ → ℂ) (X V : ℝ → ℂ) (τ : ℝ × ℝ → ℂ) (e : Bool)
    (hI : IntegrableOn (gaussianPoleStripKernel F X V η.path η.velocity τ e)
      (Icc a b ×ˢ Icc c d) (volume.prod volume)) :
    IntegrableOn (gaussianPoleStripKernel F X V γ.path γ.velocity τ e)
      (Icc a b ×ˢ Icc c d) (volume.prod volume) ∧
      (∫ p in Icc a b ×ˢ Icc c d,‖gaussianPoleStripKernel F X V γ.path γ.velocity τ e p‖ ∂volume.prod volume)=
      (∫ p in Icc a b ×ˢ Icc c d,‖gaussianPoleStripKernel F X V η.path η.velocity τ e p‖ ∂volume.prod volume) := by
  have hBase : ∀ᵐ q : ℝ ∂volume.restrict (Icc c d),η.path q=γ.path q ∧ η.velocity q=γ.velocity q := by
    have hNc : ∀ᵐ q : ℝ ∂volume,q ≠ c := ae_iff.mpr (by simp)
    have hNd : ∀ᵐ q : ℝ ∂volume,q ≠ d := ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hNc,ae_restrict_of_ae hNd] with q hq hqc hqd
    exact ⟨hPath hq,γ.velocity_eq_of_path_eqOn η hPath ⟨lt_of_le_of_ne hq.1 hqc.symm,lt_of_le_of_ne hq.2 hqd⟩⟩
  have hEq : gaussianPoleStripKernel F X V η.path η.velocity τ e =ᵐ[(volume.prod volume).restrict (Icc a b ×ˢ Icc c d)]
      gaussianPoleStripKernel F X V γ.path γ.velocity τ e := by
    rw [←Measure.prod_restrict]
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hBase] with p hp
    simp only [gaussianPoleStripKernel,hp.1,hp.2]
  exact ⟨hI.congr hEq,(integral_congr_ae (hEq.mono fun _ h => congrArg norm h)).symm⟩

theorem image_affineIntervalParameter_Icc_uIcc {h₀ h₁ α β : ℝ} (hαβ : α < β) :
    affineIntervalParameter h₀ h₁ α β '' Icc α β=uIcc h₀ h₁ := by
  apply Subset.antisymm
  · rintro _ ⟨q,hq,rfl⟩
    exact affineIntervalParameter_mapsTo_uIcc hαβ hq
  · have hC : ContinuousOn (affineIntervalParameter h₀ h₁ α β) (Icc α β) := by
      unfold affineIntervalParameter
      fun_prop
    by_cases h : h₀ ≤ h₁
    · have hRange := intermediate_value_Icc hαβ.le hC
      simpa only [affineIntervalParameter_left,affineIntervalParameter_right _ _ _ _ hαβ.ne,uIcc_of_le h] using hRange
    · have hRange := intermediate_value_Icc' hαβ.le hC
      simpa only [affineIntervalParameter_left,affineIntervalParameter_right _ _ _ _ hαβ.ne,uIcc_of_ge (le_of_not_ge h)] using hRange

theorem gaussianPoleStripKernel_affine_vertical_transfer {a b h₀ h₁ α β : ℝ}
    (hHeight : h₀ ≠ h₁) (hαβ : α < β) (U : ℝ)
    (F : ℂ → ℂ) (X V τ : ℝ → ℂ) (e : Bool)
    (hI : IntegrableOn (gaussianPoleStripKernel F X V (verticalLinePoint U) (fun _ => I) (fun p => τ p.1) e)
      (Icc a b ×ˢ uIcc h₀ h₁) (volume.prod volume)) :
    let γ := affineVerticalDysonContourArc U h₀ h₁ α β hαβ
    IntegrableOn (gaussianPoleStripKernel F X V γ.path γ.velocity (fun p => τ p.1) e)
      (Icc a b ×ˢ Icc α β) (volume.prod volume) ∧
      (∫ p in Icc a b ×ˢ Icc α β,‖gaussianPoleStripKernel F X V γ.path γ.velocity (fun p => τ p.1) e p‖ ∂volume.prod volume)=
      (∫ p in Icc a b ×ˢ uIcc h₀ h₁,‖gaussianPoleStripKernel F X V (verticalLinePoint U) (fun _ => I) (fun p => τ p.1) e p‖ ∂volume.prod volume) := by
  intro γ
  let Q := affineIntervalParameter h₀ h₁ α β
  let k := (h₁-h₀)/(β-α)
  let K := gaussianPoleStripKernel F X V (verticalLinePoint U) (fun _ => I) (fun p => τ p.1) e
  have hk : k ≠ 0 := div_ne_zero (sub_ne_zero.mpr hHeight.symm) (sub_ne_zero.mpr hαβ.ne')
  have hD₁ : ∀ q ∈ Icc a b,HasDerivAt (id : ℝ → ℝ) 1 q := fun q _ => hasDerivAt_id q
  have hD₂ : ∀ q ∈ Icc α β,HasDerivAt Q k q := fun q _ => hasDerivAt_affineIntervalParameter h₀ h₁ α β q
  have hQInj : InjOn Q (Icc α β) := (injective_affineIntervalParameter hHeight hαβ.ne).injOn
  have hImage : Q '' Icc α β=uIcc h₀ h₁ := image_affineIntervalParameter_Icc_uIcc hαβ
  have hJac : IntegrableOn (fun p : ℝ × ℝ => |k| • K (p.1,Q p.2)) (Icc a b ×ˢ Icc α β) (volume.prod volume) := by
    have h := (integrableOn_twoParameter_image_iff id Q (fun _ => 1) (fun _ => k)
      measurableSet_Icc measurableSet_Icc hD₁ hD₂ (fun _ _ _ _ he => he) hQInj K).mp
    rw [Set.image_id,hImage] at h
    simpa only [one_mul,twoParameterMap,Prod.map_def,id_eq] using h hI
  have hVel (q : ℝ) : γ.velocity q=(k:ℂ)*I := by
    change (k:ℂ)*deriv (verticalLinePoint U) (Q q)=(k:ℂ)*I
    rw [deriv_verticalLinePoint]
  have hPath (q : ℝ) : γ.path q=verticalLinePoint U (Q q) := rfl
  have hPoint (p : ℝ × ℝ) : gaussianPoleStripKernel F X V γ.path γ.velocity (fun p => τ p.1) e p=
      (k:ℂ)*K (p.1,Q p.2) := by
    dsimp only [gaussianPoleStripKernel,K]
    rw [hVel,hPath]
    cases e <;> simp only [poleStripReflection,Bool.false_eq_true,↓reduceIte,map_mul,Complex.conj_ofReal] <;> ring
  have hEq (p : ℝ × ℝ) : gaussianPoleStripKernel F X V γ.path γ.velocity (fun p => τ p.1) e p=
      ((k/|k|:ℝ):ℂ)*(|k| • K (p.1,Q p.2)) := by
    rw [hPoint,Complex.real_smul,←mul_assoc,←Complex.ofReal_mul,div_mul_cancel₀ _ (abs_ne_zero.mpr hk)]
  have hOutI : IntegrableOn (gaussianPoleStripKernel F X V γ.path γ.velocity (fun p => τ p.1) e)
      (Icc a b ×ˢ Icc α β) (volume.prod volume) :=
    (hJac.const_mul ((k/|k|:ℝ):ℂ)).congr (ae_of_all _ (fun p => (hEq p).symm))
  refine ⟨hOutI,?_⟩
  have hIntegral := integral_twoParameter_image_eq id Q (fun _ => 1) (fun _ => k)
    measurableSet_Icc measurableSet_Icc hD₁ hD₂ (fun _ _ _ _ he => he) hQInj (fun p => ‖K p‖)
  rw [Set.image_id,hImage] at hIntegral
  rw [hIntegral]
  apply integral_congr_ae
  filter_upwards [] with p
  rw [hPoint]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,one_mul,smul_eq_mul]
  rfl

end
end AggarwalHuang

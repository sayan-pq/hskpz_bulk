import AggarwalHuang.DysonSinglePhaseInverseGradientMoment
import AggarwalHuang.DysonSmallPhaseInverseGradient
import AggarwalHuang.ExponentialQuadrantLogIntegral

/-! # A fully explicit Gaussian inverse-gradient moment on the whole actual steep branch -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2600000

def halfGaussianInverseSqrtWeight (q : ℝ) : ℝ := Real.exp (-q/2)/Real.sqrt q

theorem halfGaussianInverseSqrtWeight_integrable_integral_le_four :
    IntegrableOn halfGaussianInverseSqrtWeight (Ioi (0:ℝ)) volume ∧
      (∫ q in Ioi (0:ℝ),halfGaussianInverseSqrtWeight q) ≤ 4 := by
  let F := fun q : ℝ => Real.exp (-q)*q^(-(1/2:ℝ))
  have hBase : IntegrableOn F (Ioi (0:ℝ)) volume := integrable_positive_exp_half_inverse
  have hComp := (integrableOn_Ioi_comp_mul_left_iff F (0:ℝ) (a:=(1/2:ℝ)) (by norm_num)).mpr
    (by simpa only [mul_zero] using hBase)
  have hMeas : Measurable halfGaussianInverseSqrtWeight := by unfold halfGaussianInverseSqrtWeight;fun_prop
  have hDom (q : ℝ) (hq : q ∈ Ioi (0:ℝ)) : halfGaussianInverseSqrtWeight q ≤ F ((1/2)*q) := by
    have hq0 : 0 < q := hq
    have hPow := Real.rpow_le_rpow_of_nonpos (show 0 < (1/2:ℝ)*q from by positivity)
      (show (1/2:ℝ)*q ≤ q by linarith only [hq0]) (by norm_num : -(1/2:ℝ) ≤ 0)
    have h := mul_le_mul_of_nonneg_left hPow (Real.exp_nonneg (-q/2))
    change Real.exp (-q/2)/Real.sqrt q ≤ Real.exp (-((1/2)*q))*((1/2)*q)^(-(1/2:ℝ))
    rw [show -((1/2:ℝ)*q)= -q/2 by ring,div_eq_mul_inv,Real.sqrt_eq_rpow]
    simpa only [Real.rpow_neg hq0.le] using h
  have hI : IntegrableOn halfGaussianInverseSqrtWeight (Ioi (0:ℝ)) volume :=
    hComp.mono' hMeas.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono (fun q hq => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold halfGaussianInverseSqrtWeight;positivity)]
      exact hDom q hq))
  have hCompare := integral_mono_ae hI hComp ((ae_restrict_mem measurableSet_Ioi).mono hDom)
  rw [integral_comp_mul_left_Ioi F 0 (by norm_num : (0:ℝ)<1/2)] at hCompare
  simp only [mul_zero,smul_eq_mul,show ((1/2:ℝ)⁻¹)=2 by norm_num] at hCompare
  have hExact : (∫ q in Ioi (0:ℝ),F q)=Real.sqrt Real.pi := integral_positive_exp_half_inverse
  rw [hExact] at hCompare
  have hSqrt : Real.sqrt Real.pi ≤ 2 := by
    have hSq := Real.sq_sqrt Real.pi_pos.le
    nlinarith only [hSq,Real.sqrt_nonneg Real.pi,Real.pi_lt_four]
  exact ⟨hI,hCompare.trans (by linarith only [hSqrt])⟩

theorem dyson_steep_inverse_gradient_halfGaussian_whole_moment_le_commonCap {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P σ : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (hE : |dysonGraphEdge t x u v| ≤ P) (hσ : |σ|=1)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+((σ*q.val:ℝ):ℂ)) :
    let s := stieltjesSpectralPoint u v
    let K := fun q : ℝ => Real.exp (-q/2)*
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (positiveCurveExtension W s q))⁻¹‖
    IntegrableOn K (Ioi (0:ℝ)) volume ∧
      (∫ q in Ioi (0:ℝ),K q) ≤ 30000000*P^3*Real.log P := by
  intro s K
  let ε := (P^2)⁻¹
  have hP2 : 2 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε];positivity
  have hKM : Measurable K := (by fun_prop : Measurable (fun q : ℝ => Real.exp (-q/2))).mul
    (((measurable_deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x)).comp
      (measurable_positiveComplexCurveExtension W s)).inv.norm)
  have hσOr : σ=1 ∨ σ= -1 := by
    rcases le_total 0 σ with h0|h0
    · exact Or.inl (by simpa only [abs_of_nonneg h0] using hσ)
    · exact Or.inr (by rw [abs_of_nonpos h0] at hσ;linarith only [hσ])
  have hSmallDom (q : ℝ) (hq : q ∈ Ioc (0:ℝ) ε) : K q ≤ (4*P)*halfGaussianInverseSqrtWeight q := by
    have hPoint := sqrt_phase_mul_norm_inverse_gradient_le_four_commonCap x ht hv hMass k hBand
      hP hN hT hσOr hq.1 hq.2 (hUpper ⟨q,hq.1⟩) (hPhase ⟨q,hq.1⟩)
    have hDiv : ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (W ⟨q,hq.1⟩))⁻¹‖ ≤
        (4*P)/Real.sqrt q := (le_div_iff₀ (Real.sqrt_pos.mpr hq.1)).mpr
          (by simpa only [mul_comm] using hPoint)
    have h := mul_le_mul_of_nonneg_left hDiv (Real.exp_nonneg (-q/2))
    dsimp only [K]
    rw [positiveCurveExtension_of_pos W s hq.1]
    exact h.trans_eq (by unfold halfGaussianInverseSqrtWeight;ring)
  have hBase := halfGaussianInverseSqrtWeight_integrable_integral_le_four
  have hSubset : Ioc (0:ℝ) ε ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have hBaseSmall := hBase.1.mono_set hSubset
  have hSmall : IntegrableOn K (Ioc (0:ℝ) ε) volume := (hBaseSmall.const_mul (4*P)).mono'
    hKM.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono (fun q hq => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp only [K];positivity)]
      exact hSmallDom q hq))
  have hSmallMass : (∫ q in Ioc (0:ℝ) ε,K q) ≤ 16*P := by
    have hCompare := integral_mono_ae hSmall (hBaseSmall.const_mul (4*P))
      ((ae_restrict_mem measurableSet_Ioc).mono hSmallDom)
    rw [integral_const_mul] at hCompare
    have hMon := setIntegral_mono_set hBase.1
      (ae_of_all _ (fun q => by unfold halfGaussianInverseSqrtWeight;positivity))
      (ae_of_all volume fun _ hq => hSubset hq)
    have hBound := hMon.trans hBase.2
    exact hCompare.trans ((mul_le_mul_of_nonneg_left hBound (by positivity)).trans_eq (by ring))
  have hLarge := dyson_steep_inverse_gradient_halfGaussian_cutoff_moment_le_commonCap x ht hv hMass k hBand
    hP2 hN hT hInv hA hAP hX hE hσ W hUpper hPhase
  change IntegrableOn K (Ioi ε) volume ∧ (∫ q in Ioi ε,K q) ≤ 20000000*P^3*Real.log P at hLarge
  have hWhole : IntegrableOn K (Ioi (0:ℝ)) volume := by
    simpa only [Ioc_union_Ioi_eq_Ioi hε.le] using hSmall.union hLarge.1
  refine ⟨hWhole,?_⟩
  rw [←Ioc_union_Ioi_eq_Ioi hε.le,setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hSmall hLarge.1]
  have hLog : (1/2:ℝ) ≤ Real.log P := dyson_log_two_le_log_count hP2
  have hP3 : P ≤ P^3 := by nlinarith only [hP2,sq_nonneg (P-1),mul_nonneg (sub_nonneg.mpr (show 1 ≤ P by linarith only [hP])) (sq_nonneg P)]
  have hBudget := mul_le_mul_of_nonneg_left hLog (by positivity : 0 ≤ P^3)
  have hExtra : 16*P ≤ 10000000*P^3*Real.log P := by
    calc
      16*P ≤ 16*P^3 := mul_le_mul_of_nonneg_left hP3 (by norm_num)
      _ ≤ 32*P^3*Real.log P := by nlinarith only [hBudget]
      _ ≤ 10000000*P^3*Real.log P := by
        have hNN : 0 ≤ P^3*Real.log P := mul_nonneg (pow_nonneg hP0.le 3) (by linarith only [hLog])
        nlinarith only [hNN]
  exact (add_le_add hSmallMass hLarge.2).trans (by nlinarith only [hExtra])

theorem dyson_steep_halfGaussian_phase_velocity_integrable_norm_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P σ : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (hE : |dysonGraphEdge t x u v| ≤ P) (hσ : |σ|=1)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+((σ*q.val:ℝ):ℂ)) :
    let s := stieltjesSpectralPoint u v
    let F := fun q : ℝ => (Real.exp (-q/2):ℂ)*(σ:ℂ)*
      (deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (positiveCurveExtension W s q))⁻¹
    IntegrableOn F (Ioi (0:ℝ)) volume ∧
      (∫ q in Ioi (0:ℝ),‖F q‖) ≤ 30000000*P^3*Real.log P ∧
      ‖∫ q in Ioi (0:ℝ),F q‖ ≤ 30000000*P^3*Real.log P := by
  intro s F
  let K := fun q : ℝ => Real.exp (-q/2)*
    ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (positiveCurveExtension W s q))⁻¹‖
  have hRoot := dyson_steep_inverse_gradient_halfGaussian_whole_moment_le_commonCap x ht hv hMass k hBand
    hP hN hT hInv hA hAP hX hE hσ W hUpper hPhase
  change IntegrableOn K (Ioi (0:ℝ)) volume ∧ (∫ q in Ioi (0:ℝ),K q) ≤ 30000000*P^3*Real.log P at hRoot
  have hM : Measurable F := by
    have hD := (measurable_deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x)).comp
      (measurable_positiveComplexCurveExtension W s)
    exact ((Complex.measurable_ofReal.comp (by fun_prop : Measurable (fun q : ℝ => Real.exp (-q/2)))).mul
      measurable_const).mul hD.inv
  have hNorm (q : ℝ) : ‖F q‖=K q := by
    simp only [F,K,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _),hσ,mul_one]
  have hNI : IntegrableOn (fun q => ‖F q‖) (Ioi (0:ℝ)) volume :=
    hRoot.1.congr (ae_of_all _ (fun q => (hNorm q).symm))
  have hFI : IntegrableOn F (Ioi (0:ℝ)) volume := (integrable_norm_iff hM.aestronglyMeasurable).mp hNI
  have hBound : (∫ q in Ioi (0:ℝ),‖F q‖) ≤ 30000000*P^3*Real.log P := by
    simpa only [hNorm] using hRoot.2
  exact ⟨hFI,hBound,(norm_integral_le_integral_norm F).trans hBound⟩

end
end AggarwalHuang

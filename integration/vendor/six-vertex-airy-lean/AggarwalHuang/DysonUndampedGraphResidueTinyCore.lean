import AggarwalHuang.DysonUndampedGraphResidueFarIntegral
import AggarwalHuang.DysonSmallPhaseUnsquaredPairIntegral
import AggarwalHuang.RationalArmLogCutCancellation
import AggarwalHuang.DysonTinyPhaseLeftEndpointGap
import AggarwalHuang.DysonMorseSmallPhaseScale

/-! # First-order cancellation of the actual undamped endpoint kernel in the tiny core -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

theorem dyson_undamped_graph_residue_small_phase_integrable_integral_norm_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v κ R Rgap : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    {d : ℂ} (hd : ‖d‖=1) (hκ : 0 < κ)
    (hDir : dysonSaddleHessian x u v*d^2= -(κ:ℂ))
    (hR : 0 < R) (hRSmall : R ≤ v/6400)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWU : ∀ q,0 < (W q).im) (hZU : ∀ q,0 < (Z q).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hZP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    (z₀ : ℂ) (hGap : 0 < Rgap)
    (hRealGap : ∀ p ∈ Ioo 0 (κ*R^2/2) ×ˢ Ioo 0 (κ*R^2/2),
      Rgap ≤ (positiveCurveExtension W (stieltjesSpectralPoint u v) p.1).re-z₀.re ∧
      Rgap ≤ (positiveCurveExtension Z (stieltjesSpectralPoint u v) p.2).re-z₀.re) :
    let F := dysonUndampedGraphResiduePhaseKernel x t (dysonGraphEdge t x u v) W Z
      (stieltjesSpectralPoint u v) z₀
    IntegrableOn F (Ioo 0 (κ*R^2/2) ×ˢ Ioo 0 (κ*R^2/2)) ((volume : Measure ℝ).prod volume) ∧
      (∫ p in Ioo 0 (κ*R^2/2) ×ˢ Ioo 0 (κ*R^2/2),‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤
        13500*R/Rgap := by
  intro F
  have hMeas := measurable_dysonUndampedGraphResiduePhaseKernel x t (dysonGraphEdge t x u v) W Z
    (stieltjesSpectralPoint u v) z₀
  have hDom (p : ℝ×ℝ) (hp : p ∈ Ioo 0 (κ*R^2/2) ×ˢ Ioo 0 (κ*R^2/2)) :
      ‖F p‖ ≤ (2/Rgap)*dysonSteepPhaseUnsquaredPair x t (dysonGraphEdge t x u v)
        (dysonGraphEdge t x u v) W Z (stieltjesSpectralPoint u v) (stieltjesSpectralPoint u v) p := by
    let w := positiveCurveExtension W (stieltjesSpectralPoint u v) p.1
    let z := positiveCurveExtension Z (stieltjesSpectralPoint u v) p.2
    let A := -(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w)⁻¹
    let B := (deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) z)⁻¹
    have hPoint := norm_velocity_rationalArmLogCut_div_sq_le (a:=A) (b:=B) hGap
      (hRealGap p hp).1 (hRealGap p hp).2
    have hWP' : finiteDysonPhase t (dysonGraphEdge t x u v) x w=
        finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(p.1:ℂ) := by
      dsimp only [w]
      rw [positiveCurveExtension_of_pos W _ hp.1.1]
      exact hWP ⟨p.1,hp.1.1⟩
    have hZP' : finiteDysonPhase t (dysonGraphEdge t x u v) x z=
        finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(p.2:ℂ) := by
      dsimp only [z]
      rw [positiveCurveExtension_of_pos Z _ hp.2.1]
      exact hZP ⟨p.2,hp.2.1⟩
    have hExp : ‖Complex.exp (finiteDysonPhase t (dysonGraphEdge t x u v) x w-
        finiteDysonPhase t (dysonGraphEdge t x u v) x z)‖ ≤ 1 := by
      rw [Complex.norm_exp,hWP',hZP']
      simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re]
      exact Real.exp_le_one_iff.mpr (by linarith only [hp.1.1,hp.2.1])
    have hEq : ‖F p‖=‖Complex.exp (finiteDysonPhase t (dysonGraphEdge t x u v) x w-
        finiteDysonPhase t (dysonGraphEdge t x u v) x z)‖*
          ‖A*B*rationalArmLogCut w z z₀/(w-z)^2‖ := by
      change ‖A*B*Complex.exp (finiteDysonPhase t (dysonGraphEdge t x u v) x w-
        finiteDysonPhase t (dysonGraphEdge t x u v) x z)*rationalArmLogCut w z z₀/(w-z)^2‖=_
      simp only [norm_mul,norm_div,norm_pow]
      ring
    rw [hEq]
    have h := mul_le_mul hExp hPoint (norm_nonneg (A*B*rationalArmLogCut w z z₀/(w-z)^2)) zero_le_one
    exact h.trans_eq (by dsimp only [A,B,w,z,dysonSteepPhaseUnsquaredPair];simp only [norm_neg,one_mul];ring)
  obtain ⟨hI,hB⟩ := dyson_small_phase_unsquared_pair_dom_integrable_integral_norm_le x ht hv hv
    hMass hMass k k hBand hBand G G hG hG hSrc hSrc hTarget hTarget hd
    (by simp only [sub_self,norm_zero];norm_num) (by rw [hd];norm_num) hκ hDir hDir hR hRSmall hRSmall
    (by simp only [sub_self,norm_zero];exact hR.le) W Z hWU hZU hWP hZP
    (by positivity : 0 ≤ 2/Rgap) hMeas.aestronglyMeasurable hDom
  exact ⟨hI,hB.trans_eq (by ring)⟩

theorem dyson_undamped_graph_residue_tiny_core_integrable_integral_norm_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hInv : t⁻¹ ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWU : ∀ q,0 < (W q).im) (hZU : ∀ q,0 < (Z q).im)
    (hWP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZP : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    {z₀ : ℂ} (hLeft : z₀.re ≤ u₂-dysonResidueRadialCutoff x u₂ v₂ P/4) :
    let Q := (P^2)⁻¹/10000
    let F := dysonUndampedGraphResiduePhaseKernel x t (dysonGraphEdge t x u₁ v₁) W Z
      (stieltjesSpectralPoint u₁ v₁) z₀
    IntegrableOn F (Ioo 0 Q ×ˢ Ioo 0 Q) ((volume : Measure ℝ).prod volume) ∧
      (∫ p in Ioo 0 Q ×ˢ Ioo 0 Q,‖F p‖ ∂((volume : Measure ℝ).prod volume)) ≤ 2700 := by
  intro Q F
  let r₁ := dysonResidueRadialCutoff x u₁ v₁ P
  let r₂ := dysonResidueRadialCutoff x u₂ v₂ P
  let κ := ‖dysonSaddleHessian x u₁ v₁‖
  let R := r₁/100
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr₁,hScale⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  obtain ⟨hr₂,-⟩ := dysonResidueRadialCutoff_properties x u₂ hv₂ hP0
  change 0 < r₁ at hr₁
  change 0 < r₂ at hr₂
  change κ*r₁^2/2=(P^2)⁻¹ at hScale
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  obtain ⟨G,hG,hSrc,hTarget,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv₁ hMass₁
  obtain ⟨d,c,hd,-,hDir,-,-⟩ := exists_unit_opposite_phase_directions (dysonSaddleHessian x u₁ v₁)
  have hScale' : ‖dysonSaddleHessian x u₁ v₁*d^2/2‖*r₁^2=(P^2)⁻¹ := by
    rw [hDir]
    simp only [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),Complex.norm_ofNat]
    change κ/2*r₁^2=(P^2)⁻¹
    linarith only [hScale]
  have hSmall := dysonMorse_scaled_radius_le_height_div_25600 x ht hv₁ k₁
    (show 100000 ≤ P by linarith only [hP]) (by rw [hd];norm_num)
    (hBand₁.trans (by norm_num)) hScale'
  have hR : 0 < R := by dsimp only [R];positivity
  have hRSmall : R ≤ v₁/6400 := by dsimp only [R];linarith only [hSmall,hv₁]
  have hQ : κ*R^2/2=Q := by dsimp only [R,Q];nlinarith only [hScale]
  obtain ⟨-,-,-,hCompare,-,-,-,-,-,-⟩ := dyson_nearby_residue_cutoff_budgets x ht hv₂ hv₁ hMass₂ hMass₁
    k₂ k₁ hBand₂ hBand₁ hP hInv (by simpa only [abs_sub_comm] using hShift)
    (by simpa only [norm_sub_rev,abs_sub_comm] using hCenters)
  change r₁ ≤ 2*r₂ at hCompare
  have hGap : 0 < r₂/10 := by positivity
  have hBudget : Q ≤ (P^2)⁻¹/1000 := by
    dsimp only [Q]
    have hε : 0 < (P^2)⁻¹ := by positivity
    linarith only [hε]
  have hRealGap : ∀ p ∈ Ioo 0 (κ*R^2/2) ×ˢ Ioo 0 (κ*R^2/2),
      r₂/10 ≤ (positiveCurveExtension W (stieltjesSpectralPoint u₁ v₁) p.1).re-z₀.re ∧
      r₂/10 ≤ (positiveCurveExtension Z (stieltjesSpectralPoint u₁ v₁) p.2).re-z₀.re := by
    intro p hp
    rw [hQ] at hp
    rw [positiveCurveExtension_of_pos W _ hp.1.1,positiveCurveExtension_of_pos Z _ hp.2.1]
    constructor
    · apply dyson_tiny_phase_real_gap_of_left_endpoint x ht hv₂ hv₁ hMass₂ hMass₁ k₂ k₁
        hBand₂ hBand₁ hP hInv (by simpa only [abs_sub_comm] using hShift)
        (by simpa only [norm_sub_rev,abs_sub_comm] using hCenters) hLeft
        (Or.inr rfl : (-1:ℝ)=1 ∨ (-1:ℝ)= -1) hp.1.1.le (hp.1.2.le.trans hBudget) (hWU ⟨p.1,hp.1.1⟩)
      rw [hWP]
      push_cast
      ring
    · apply dyson_tiny_phase_real_gap_of_left_endpoint x ht hv₂ hv₁ hMass₂ hMass₁ k₂ k₁
        hBand₂ hBand₁ hP hInv (by simpa only [abs_sub_comm] using hShift)
        (by simpa only [norm_sub_rev,abs_sub_comm] using hCenters) hLeft
        (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1) hp.2.1.le (hp.2.2.le.trans hBudget) (hZU ⟨p.2,hp.2.1⟩)
      simpa only [Complex.ofReal_one,mul_one] using hZP ⟨p.2,hp.2.1⟩
  obtain ⟨hI,hB⟩ := dyson_undamped_graph_residue_small_phase_integrable_integral_norm_le x ht hv₁ hMass₁ k₁
    (hBand₁.trans_lt (by norm_num)) G hG hSrc hTarget hd hκ hDir hR hRSmall W Z hWU hZU hWP hZP z₀ hGap hRealGap
  rw [hQ] at hI hB
  refine ⟨hI,hB.trans ?_⟩
  apply (div_le_iff₀ hGap).mpr
  dsimp only [R]
  nlinarith only [hCompare]

end
end AggarwalHuang

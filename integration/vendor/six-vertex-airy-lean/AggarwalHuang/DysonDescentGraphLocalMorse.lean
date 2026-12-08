import AggarwalHuang.DysonBandDescentGraphPhaseData
import AggarwalHuang.DysonBandPhaseBranchMorseCoordinate
import AggarwalHuang.HeightCurveGlobalIntegral
import AggarwalHuang.DysonMorseRayRegularityBounds

/-! # The actual descent graph agrees with the signed local Morse ray -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2000000

namespace DysonDescentGraphPhaseData
variable {m : ℕ} {x : Fin (m+1) → ℝ} {t u v : ℝ} {ht : 0 < t} {hv : 0 < v}
  {hMass : dysonHeightMass x u v=t⁻¹}

theorem high_height_gt (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (q : Ioi (0:ℝ)) :
    v < (D.high q).im := by
  let H := dyson_high_descent_height_data x ht hv hMass D.high D.high_upper D.high_phase D.high_endpoint D.high_height
  exact (positiveHeightOrderIso D.high H.1 H.2.1 D.high_height q).property

theorem low_height_lt (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (q : Ioi (0:ℝ)) :
    (D.low q).im < v := by
  let L := dyson_low_descent_height_data x ht hv hMass D.low D.low_upper D.low_phase D.low_endpoint D.low_mass
  exact (lowerHeightOrderIso D.low L.1 L.2.1 D.low_height q).property.2

theorem graph_path_high_height (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (q : Ioi (0:ℝ)) :
    D.graph.path (D.high q).im=D.high q := by
  let H := dyson_high_descent_height_data x ht hv hMass D.high D.high_upper D.high_phase D.high_endpoint D.high_height
  rw [D.high_path (D.high_height_gt q)]
  dsimp only [positiveHeightCurvePath]
  rw [positiveHeightInverseParameter_height D.high H.1 H.2.1 D.high_height q,
    positiveCurveExtension_of_pos D.high _ q.property]

theorem graph_path_low_height (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (q : Ioi (0:ℝ)) :
    D.graph.path (D.low q).im=D.low q := by
  let L := dyson_low_descent_height_data x ht hv hMass D.low D.low_upper D.low_phase D.low_endpoint D.low_mass
  rw [D.low_path ⟨D.low_upper q,D.low_height_lt q⟩]
  dsimp only [lowerHeightCurvePath]
  rw [lowerHeightInverseParameter_height D.low L.1 L.2.1 D.low_height q,
    positiveCurveExtension_of_pos D.low _ q.property]

theorem high_ne_low (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (q : Ioi (0:ℝ)) :
    D.high q ≠ D.low q := by
  intro h
  have hi := congrArg Complex.im h
  linarith only [hi,D.high_height_gt q,D.low_height_lt q]

theorem hasDerivAt_graph_path_of_pos_ne_saddle
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) {y : ℝ}
    (hy : 0 < y) (hNe : y ≠ v) :
    HasDerivAt D.graph.path (D.graph.velocity y) y := by
  rcases lt_or_gt_of_ne hNe with hLow|hHigh
  · let L := dyson_low_descent_height_data x ht hv hMass D.low D.low_upper D.low_phase D.low_endpoint D.low_mass
    let V := fun q : ℝ => -(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x)
      (positiveCurveExtension D.low (stieltjesSpectralPoint u v) q))⁻¹
    have hEq : D.graph.path =ᶠ[𝓝 y]
        lowerHeightCurvePath D.low L.1 L.2.1 D.low_height (stieltjesSpectralPoint u v) := by
      filter_upwards [Ioo_mem_nhds hy hLow] with z hz
      exact D.low_path hz
    have hDeriv := hasDerivAt_lowerHeightCurvePath D.low L.1 L.2.1 D.low_height
      (stieltjesSpectralPoint u v) V L.2.2.2.1 L.2.2.2.2 ⟨hy,hLow⟩
    rw [D.graph.velocity_eq_of_eventuallyEq_path hEq hDeriv]
    exact hDeriv.congr_of_eventuallyEq hEq
  · let H := dyson_high_descent_height_data x ht hv hMass D.high D.high_upper D.high_phase D.high_endpoint D.high_height
    let V := fun q : ℝ => -(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x)
      (positiveCurveExtension D.high (stieltjesSpectralPoint u v) q))⁻¹
    have hEq : D.graph.path =ᶠ[𝓝 y]
        positiveHeightCurvePath D.high H.1 H.2.1 D.high_height (stieltjesSpectralPoint u v) := by
      filter_upwards [Ioi_mem_nhds hHigh] with z hz
      exact D.high_path hz
    have hDeriv := hasDerivAt_positiveHeightCurvePath D.high H.1 H.2.1 D.high_height
      (stieltjesSpectralPoint u v) V H.2.2.2.1 H.2.2.2.2 hHigh
    rw [D.graph.velocity_eq_of_eventuallyEq_path hEq hDeriv]
    exact hDeriv.congr_of_eventuallyEq hEq

theorem graph_path_morseRay_height
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) {d : ℂ} {K ρ : ℝ}
    (hK : 0 < K) (hDirection : dysonSaddleHessian x u v*d^2=(-K:ℂ))
    (hd : ‖d‖ ≤ 8/7) (hρ : 0 < ρ) (hρMax : ρ ≤ v/6400)
    {p : ℝ} (hp : |p| ≤ ρ) :
    D.graph.path (dysonMorseRay G d p).im=dysonMorseRay G d p := by
  let Q := K*ρ^2/2
  have hQ : 0 < Q := by dsimp only [Q];positivity
  have hDir : dysonSaddleHessian x u v*d^2=(((-1:ℝ)*K:ℝ):ℂ) := by
    simpa only [neg_one_mul,Complex.ofReal_neg] using hDirection
  have hHighPhase (q : Ioi (0:ℝ)) :
      finiteDysonPhase t (dysonGraphEdge t x u v) x (D.high q)=
        finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ)*((-1:ℝ):ℂ) := by
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,sub_eq_add_neg] using D.high_phase q
  have hLowPhase (q : Ioi (0:ℝ)) :
      finiteDysonPhase t (dysonGraphEdge t x u v) x (D.low q)=
        finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ)*((-1:ℝ):ℂ) := by
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,sub_eq_add_neg] using D.low_phase q
  obtain ⟨εH,hεH,hH⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv hMass k hBand
    (Or.inr rfl) hG hSrc hTarget hK hDir hd hρ.le hρMax hQ (le_refl Q)
      D.high D.high_upper hHighPhase
  obtain ⟨εL,hεL,hL⟩ := exists_dyson_band_phase_branch_quadratic_parameter x ht hv hMass k hBand
    (Or.inr rfl) hG hSrc hTarget hK hDir hd hρ.le hρMax hQ (le_refl Q)
      D.low D.low_upper hLowPhase
  have hNe : εH ≠ εL := by
    intro h
    have h1 := hH ρ hρ (le_refl Q)
    have h2 := hL ρ hρ (le_refl Q)
    apply D.high_ne_low ⟨Q,hQ⟩
    rw [h1,h2,h]
  by_cases hp0 : p=0
  · subst p
    have hZero : dysonMorseRay G d 0=stieltjesSpectralPoint u v := by
      change G.symm ((0:ℂ)*d)=_
      rw [zero_mul]
      have hs : stieltjesSpectralPoint u v ∈ G.source := by
        rw [hSrc,Metric.mem_ball]
        change dist (stieltjesSpectralPoint u v) (stieltjesSpectralPoint u v) < v/400
        rw [dist_self]
        positivity
      have hZ : G (stieltjesSpectralPoint u v)=0 := by
        rw [hG]
        exact (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1
      rw [←hZ]
      exact G.left_inv hs
    rw [hZero,stieltjesSpectralPoint_im,D.at_saddle]
  · have habs : 0 < |p| := abs_pos.mpr hp0
    have hSmall : K*|p|^2/2 ≤ Q := by
      have hSq := (sq_le_sq₀ (abs_nonneg p) hρ.le).mpr hp
      have h := mul_le_mul_of_nonneg_left hSq hK.le
      dsimp only [Q]
      linarith only [h]
    have hHP := hH |p| habs hSmall
    have hLP := hL |p| habs hSmall
    have hCover :
        dysonMorseRay G d p=D.high ⟨K*|p|^2/2,show 0 < K*|p|^2/2 by positivity⟩ ∨
          dysonMorseRay G d p=D.low ⟨K*|p|^2/2,show 0 < K*|p|^2/2 by positivity⟩ := by
      rcases hεH with hH1|hHm <;> rcases hεL with hL1|hLm
      · exact False.elim (hNe (hH1.trans hL1.symm))
      · by_cases hpos : 0 ≤ p
        · left
          simpa only [hH1,one_mul,abs_of_nonneg hpos] using hHP.symm
        · right
          simpa only [hLm,neg_one_mul,abs_of_neg (lt_of_not_ge hpos),neg_neg] using hLP.symm
      · by_cases hpos : 0 ≤ p
        · right
          simpa only [hL1,one_mul,abs_of_nonneg hpos] using hLP.symm
        · left
          simpa only [hHm,neg_one_mul,abs_of_neg (lt_of_not_ge hpos),neg_neg] using hHP.symm
      · exact False.elim (hNe (hHm.trans hLm.symm))
    rcases hCover with h | h
    · rw [h]
      exact D.graph_path_high_height _
    · rw [h]
      exact D.graph_path_low_height _

theorem injOn_morseRay_height
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) {d : ℂ} {K ρ : ℝ}
    (hK : 0 < K) (hDirection : dysonSaddleHessian x u v*d^2=(-K:ℂ))
    (hd : ‖d‖ ≤ 8/7) (hρ : 0 < ρ) (hρMax : ρ ≤ v/6400)
    : Set.InjOn (fun p => (dysonMorseRay G d p).im) (Icc (-ρ) ρ) := by
  have hd0 : d ≠ 0 := by
    intro he
    rw [he,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero] at hDirection
    exact (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hK.ne')) hDirection.symm
  intro p hp q hq hHeight
  change (dysonMorseRay G d p).im=(dysonMorseRay G d q).im at hHeight
  have hpAbs : |p| ≤ ρ := abs_le.mpr hp
  have hqAbs : |q| ≤ ρ := abs_le.mpr hq
  have hP := D.graph_path_morseRay_height k hBand hG hSrc hTarget hK hDirection hd hρ hρMax hpAbs
  have hQ := D.graph_path_morseRay_height k hBand hG hSrc hTarget hK hDirection hd hρ hρMax hqAbs
  have hRay : dysonMorseRay G d p=dysonMorseRay G d q := by rw [←hP,←hQ,hHeight]
  have hCP := (dysonMorseRay_point_data x hv G hG hSrc hTarget hd hρMax hpAbs).2.2
  have hCQ := (dysonMorseRay_point_data x hv G hG hSrc hTarget hd hρMax hqAbs).2.2
  have h := congrArg (dysonSaddleMorseCoordinate x t u v) hRay
  rw [hCP,hCQ] at h
  exact Complex.ofReal_injective (mul_right_cancel₀ hd0 h)

theorem graph_velocity_mul_morseRay_height_deriv
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) {d : ℂ} {K ρ : ℝ}
    (hK : 0 < K) (hDirection : dysonSaddleHessian x u v*d^2=(-K:ℂ))
    (hd : ‖d‖ ≤ 8/7) (hρ : 0 < ρ) (hρMax : ρ ≤ v/6400)
    {p : ℝ} (hp : |p| < ρ) (hp0 : p ≠ 0) :
    D.graph.velocity (dysonMorseRay G d p).im*
      ((deriv (fun q => (dysonMorseRay G d q).im) p:ℝ):ℂ)=deriv (dysonMorseRay G d) p := by
  have hData := dysonMorseRay_point_data x hv G hG hSrc hTarget hd hρMax hp.le
  have hd0 : d ≠ 0 := by
    intro he
    rw [he,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero] at hDirection
    exact (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hK.ne')) hDirection.symm
  have hUpper : 0 < (dysonMorseRay G d p).im := by
    have hDist : ‖dysonMorseRay G d p-stieltjesSpectralPoint u v‖ < v/400 := by
      simpa only [Metric.mem_ball, dist_eq_norm, stieltjesSpectralPoint] using hData.2.1
    have hIm := Complex.abs_im_le_norm (dysonMorseRay G d p-stieltjesSpectralPoint u v)
    simp only [Complex.sub_im,stieltjesSpectralPoint_im] at hIm
    have hLow := neg_abs_le ((dysonMorseRay G d p).im-v)
    linarith only [hIm,hDist,hLow,hv]
  have hNe : (dysonMorseRay G d p).im ≠ v := by
    intro he
    have hRay : dysonMorseRay G d p=stieltjesSpectralPoint u v := by
      rw [←D.graph_path_morseRay_height k hBand hG hSrc hTarget hK hDirection hd hρ hρMax hp.le,he]
      exact D.at_saddle
    have hC := hData.2.2
    rw [hRay] at hC
    change dysonSaddleMorseCoordinate x t u v ((u:ℂ)+(v:ℂ)*I)=(p:ℂ)*d at hC
    rw [(dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1] at hC
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr hp0) hd0) hC.symm
  obtain ⟨V,hD,_⟩ := dysonMorseRay_derivative_bound x ht hv hMass G hG hSrc hTarget hd hρMax hp.le
  have hRayD : HasDerivAt (dysonMorseRay G d) (deriv (dysonMorseRay G d) p) p :=
    hD.differentiableAt.hasDerivAt
  have hHeightD := Complex.imCLM.hasFDerivAt.comp_hasDerivAt p hRayD
  change HasDerivAt (fun q => (dysonMorseRay G d q).im) (deriv (dysonMorseRay G d) p).im p at hHeightD
  have hComp := (D.hasDerivAt_graph_path_of_pos_ne_saddle hUpper hNe).scomp p hHeightD
  have hEq : (fun q => D.graph.path (dysonMorseRay G d q).im)=ᶠ[𝓝 p] dysonMorseRay G d := by
    filter_upwards [Ioo_mem_nhds (abs_lt.mp hp).1 (abs_lt.mp hp).2] with q hq
    exact D.graph_path_morseRay_height k hBand hG hSrc hTarget hK hDirection hd hρ hρMax
      (abs_le.mpr ⟨hq.1.le,hq.2.le⟩)
  have hVal := (hComp.congr_of_eventuallyEq hEq.symm).unique hRayD
  rw [hHeightD.deriv]
  simpa only [real_smul,mul_comm] using hVal


end DysonDescentGraphPhaseData
end
end AggarwalHuang

import AggarwalHuang.DysonCappedLeftTailAnchor
import AggarwalHuang.DysonCappedLeftSuffixPhase
import AggarwalHuang.DysonAscentSuffixCauchyTransport

/-! # A source logarithmic bound for the capped incoming contour above a phase gap -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 3500000

theorem DysonDescentGraphPhaseData.capped_left_suffix_reflected_pole_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v A P T p q : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i, |x i| ≤ A) (hE : |dysonGraphEdge t x u v| ≤ P)
    (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    (hZero : S 0=stieltjesSpectralPoint u v) (hUpper : ∀ p, 0 < (S p).im)
    (hPhase : ∀ p, finiteDysonPhase t (dysonGraphEdge t x u v) x (S p) =
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v) +
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (hOwn : ∀ p, (D.graph.path (S p).im).re < (S p).re ↔ 0 < p)
    {G : VerticalGraph} (C : DysonRealCappedFarArcPair S G D.graph (dysonResidueRadialCutoff x u v P) T)
    (hFar : A+Real.sqrt (((m+1:ℕ):ℝ)*t)+1 ≤ |(S (-T)).re|)
    (hRemote : (S (-T)).re < u-4*dysonResidueRadialCutoff x u v P)
    (hpT : p ≤ T) (hrp : dysonResidueRadialCutoff x u v P ≤ p) (hq : (P^2)⁻¹ ≤ q) :
    let κ := ‖dysonSaddleHessian x u v‖
    let d := κ*p^2/2
    let Z := dysonRadialPhaseBranch (fun s => S (-s)) (hS.continuous.comp continuous_neg) κ
    ∀ hOrder : -T-1 ≤ -p, ∀ hEnd : -p ≤ -dysonResidueRadialCutoff x u v P,
      ∀ hq0 : 0 < q, dysonBandPhaseInverseRadius q/8 ≤ d-q →
      ‖nativeReflectedPoleIntegral (C.leftArc.subarc le_rfl hOrder hEnd) (Z ⟨q,hq0⟩)‖ ≤
        (10^8:ℝ)*(Real.log P+q+d)^2 := by
  intro κ d Z hOrder hEnd hq0 hGap
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let W := positiveCurveExtension Z (stieltjesSpectralPoint u v)
  let r := dysonResidueRadialCutoff x u v P
  let ε := (P^2)⁻¹
  let a := ε/4
  let U := C.leftArc.subarc le_rfl hOrder hEnd
  let V := C.leftArc.subarc hOrder hEnd le_rfl
  let R := c1DysonContourArc S hS hSD (-p) (-r)
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  obtain ⟨hr,hrPhase⟩ := dysonResidueRadialCutoff_properties x u hv hP0
  change 0 < r at hr
  change κ*r^2/2=ε at hrPhase
  have hp0 : 0 < p := hr.trans_le hrp
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have ha : 0 < a := by dsimp only [a]; positivity
  have haq : a ≤ q := by change ε ≤ q at hq; dsimp only [a]; linarith only [hε,hq]
  have hd0 : 0 < d := by dsimp only [d]; positivity
  have hRPhase (s : ℝ) : Φ (S (-s))=Φ (stieltjesSpectralPoint u v)+((κ*s^2/2:ℝ):ℂ) := by
    simpa only [neg_sq] using hPhase (-s)
  have hZ := dysonRadialPhaseBranch_properties x hv (fun s => S (-s))
    (hS.continuous.comp continuous_neg) (fun s => hUpper (-s)) hRPhase
  change (∀ s, 0 < (Z s).im) ∧ (∀ s, Φ (Z s)=Φ (stieltjesSpectralPoint u v)+(s.val:ℂ)) at hZ
  have hZp : Z ⟨d,hd0⟩=S (-p) := by
    exact dysonRadialPhaseBranch_at_quadratic _ _ hκ hp0
  have hZa : Z ⟨a,ha⟩=S (-r/2) := by
    have hr2 : 0 < r/2 := by positivity
    have h := dysonRadialPhaseBranch_at_quadratic (fun s => S (-s))
      (hS.continuous.comp continuous_neg) hκ hr2
    have hEq : κ*(r/2)^2/2=a := by dsimp only [a]; nlinarith only [hrPhase]
    convert h using 2
    · exact Subtype.ext hEq.symm
    · ring_nf
  have hNo : Z ⟨a,ha⟩ ∉ C.leftArc.path '' Icc (-T-1) (-r) := by
    rintro ⟨s,hs,he⟩
    have h := C.left_real_phase_cutoff x ht hv hP0 hX S hUpper hPhase hFar s hs
    change (Φ (stieltjesSpectralPoint u v)).re+ε ≤ (Φ (C.leftArc.path s)).re at h
    rw [he,hZ.2,Complex.add_re,Complex.ofReal_re] at h
    change (Φ (stieltjesSpectralPoint u v)).re+ε ≤ (Φ (stieltjesSpectralPoint u v)).re+a at h
    dsimp only [a] at h
    linarith only [h,hε]
  have hNoC : Z ⟨a,ha⟩ ∉ C.leftArc.conjugate.path '' Icc (-T-1) (-r) := by
    rintro ⟨s,hs,he⟩
    have h := congrArg Complex.im he
    change -(C.leftArc.path s).im=(Z ⟨a,ha⟩).im at h
    linarith only [h,(C.left_data s hs).1,hZ.1 ⟨a,ha⟩]
  have hSplit := C.leftArc.reflectedPoleIntegral_eq_add_subarcs hOrder hEnd hNo hNoC
  have hPath : EqOn V.path R.path (Icc (-p) (-r)) := by
    intro s hs
    exact C.left_radial s ⟨(neg_le_neg hpT).trans hs.1,hs.2⟩
  have hV := V.reflectedPoleIntegral_eq_of_path_eqOn R hEnd hPath (Z ⟨a,ha⟩)
  have hSep (s : ℝ) (hs : s ∈ Icc (κ*r^2/2) d) :
      dysonBandPhaseInverseRadius s/8 ≤ |s-a| := by
    rw [hrPhase] at hs
    have hρ : dysonBandPhaseInverseRadius s ≤ s/2 := min_le_left _ _
    have hsA : a ≤ s := by dsimp only [a]; linarith only [hε,hs.1]
    rw [abs_of_nonneg (sub_nonneg.mpr hsA)]
    dsimp only [a]
    linarith only [hρ,hε,hs.1]
  have hShort := dyson_negative_radial_reflected_pole_bound x ht hv hMass k hBand hP1 hN hT hInv
    hA hAP hX hE S hS hSD hUpper hPhase hr hrp ⟨a,ha⟩ hrPhase.ge hSep
  change ‖nativeReflectedPoleIntegral R (Z ⟨a,ha⟩)‖ ≤
    64*(2*Real.log 768+14*Real.log P+Real.log 32+10*(d+a))*(2*d+2*Real.log P)+4*Real.pi at hShort
  have hAnchor := D.capped_left_reflected_pole_half_cutoff_bound k hBand hP hN hT hInv
    hA hAP hX hE S hS.continuous hZero hUpper hPhase hOwn C hFar hRemote
  change ‖nativeReflectedPoleIntegral C.leftArc (S (-r/2))‖ ≤ _ at hAnchor
  rw [←hZa] at hAnchor
  have hAdd : nativeReflectedPoleIntegral C.leftArc (Z ⟨a,ha⟩)=
      nativeReflectedPoleIntegral U (Z ⟨a,ha⟩)+nativeReflectedPoleIntegral R (Z ⟨a,ha⟩) := hSplit.trans (congrArg _ hV)
  have hAnchorU : ‖nativeReflectedPoleIntegral U (Z ⟨a,ha⟩)‖ ≤
      ‖nativeReflectedPoleIntegral C.leftArc (Z ⟨a,ha⟩)‖+‖nativeReflectedPoleIntegral R (Z ⟨a,ha⟩)‖ := by
    convert norm_sub_le (nativeReflectedPoleIntegral C.leftArc (Z ⟨a,ha⟩))
      (nativeReflectedPoleIntegral R (Z ⟨a,ha⟩)) using 2
    rw [hAdd]; ring
  have hTwice : ((2*P)^2)⁻¹=a := by
    change ((2*P)^2)⁻¹=(P^2)⁻¹/4
    field_simp
    <;> ring
  have hStart : conj (U.path (-T-1)) = U.path (-T-1) := by
    change conj (C.leftArc.path (-T-1))=C.leftArc.path (-T-1)
    rw [C.left_start,Complex.conj_ofReal]
  have hEndU : U.path (-p)=Z ⟨d,hd0⟩ := by
    change C.leftArc.path (-p)=Z ⟨d,hd0⟩
    rw [C.left_radial (-p) ⟨neg_le_neg hpT,hEnd⟩,hZp]
  have hHigher (s : ℝ) (hs : s ∈ Icc (-T-1) (-p)) : (Φ (stieltjesSpectralPoint u v)).re+d ≤ (Φ (U.path s)).re := by
    have h := C.left_suffix_real_phase x ht hX S hUpper hPhase hp0.le hrp hpT hFar s hs
    change (Φ (S (-p))).re ≤ (Φ (U.path s)).re at h
    rwa [hRPhase,Complex.add_re,Complex.ofReal_re] at h
  have hTrans := dyson_ascent_suffix_reflected_pole_transport_bound x ht hv hMass k hBand
    (show 1 ≤ 2*P by linarith only [hP1]) (hN.trans (by linarith only [hP0])) (hT.trans (by linarith only [hP0]))
    (hInv.trans (by linarith only [hP0])) hA (hAP.trans (by linarith only [hP0])) hX
    (hE.trans (by linarith only [hP0])) Z hZ.1 hZ.2 ⟨d,hd0⟩ hTwice.le haq hGap U hOrder hStart hEndU
    (fun s hs => (C.left_data s ⟨hs.1,hs.2.trans hEnd⟩).1) hHigher
  change ‖nativeReflectedPoleIntegral U (W q)-nativeReflectedPoleIntegral U (W a)‖ ≤
      64*(2*Real.log 768+14*Real.log (2*P)+Real.log 32+10*(q+d))*(2*q+2*Real.log (2*P)) at hTrans
  rw [show W q=Z ⟨q,hq0⟩ from positiveCurveExtension_of_pos Z _ hq0,
    show W a=Z ⟨a,ha⟩ from positiveCurveExtension_of_pos Z _ ha] at hTrans
  have hNorm := norm_add_le (nativeReflectedPoleIntegral U (Z ⟨q,hq0⟩)-nativeReflectedPoleIntegral U (Z ⟨a,ha⟩))
    (nativeReflectedPoleIntegral U (Z ⟨a,ha⟩))
  rw [sub_add_cancel] at hNorm
  have hLP : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP,Real.exp_one_lt_d9])
  have hL2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hL32 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)
  have hL768 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<768)
  rw [Real.log_mul (by norm_num) hP0.ne'] at hTrans
  let L := Real.log P+q+d
  have hL : 1 ≤ L := by dsimp only [L]; linarith only [hLP,hq0,hd0]
  have hB₁ : 2*Real.log 768+14*Real.log P+Real.log 32+10*(d+a) ≤ 2000*L := by
    dsimp only [L]
    linarith only [hL32,hL768,hLP,hq0,hd0,haq]
  have hB₂ : 2*d+2*Real.log P ≤ 2*L := by dsimp only [L]; linarith only [hq0]
  have hB₃ : 2*Real.log 768+14*(Real.log 2+Real.log P)+Real.log 32+10*(q+d) ≤ 2000*L := by
    dsimp only [L]; linarith only [hL2,hL32,hL768,hLP,hq0,hd0]
  have hB₄ : 2*q+2*(Real.log 2+Real.log P) ≤ 4*L := by
    dsimp only [L]; linarith only [hL2,hLP,hq0,hd0]
  have hProduct₁ := mul_le_mul hB₁ hB₂ (by linarith only [hd0,hLP]) (by linarith only [hL])
  have hProduct₂ := mul_le_mul hB₃ hB₄ (by
    linarith only [hq0,hLP,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]) (by linarith only [hL])
  have hAnchorB : 4*(Real.log 768+7*Real.log P)+2*Real.log 2+2060 ≤ 6000*L := by
    dsimp only [L]; linarith only [hL768,hL2,hLP,hq0,hd0]
  have hLsq : L ≤ L^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (zero_le_one.trans hL)]
  change ‖nativeReflectedPoleIntegral U (Z ⟨q,hq0⟩)‖ ≤ (10^8:ℝ)*L^2
  linarith only [hNorm,hTrans,hAnchorU,hShort,hAnchor,hAnchorB,hProduct₁,hProduct₂,hLsq,hL,Real.pi_lt_four]

end
end AggarwalHuang

import AggarwalHuang.DysonCappedLeftSuffixCauchyBound
import AggarwalHuang.DysonRadialPhaseAllIntegrals
import AggarwalHuang.DysonVerticalReflectedPoleLogBound

/-! # A far incoming phase interval is controlled by its real-started tail and cap logs -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 4000000

theorem DysonDescentGraphPhaseData.incoming_phase_tail_reflected_pole_bound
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
    let R : ℝ → ℂ := fun s => S (-s)
    let hR := differentiable_negParameter S hS
    let Z := dysonRadialPhaseBranch R hR.continuous κ
    let hRU := fun s => hUpper (-s)
    let hRP : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u v) x (R s)=
        finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+((κ*s^2/2:ℝ):ℂ) :=
      fun s => by simpa only [R,neg_sq] using hPhase (-s)
    let hZ := dysonRadialPhaseBranch_properties x hv R hR.continuous hRU hRP
    let d := κ*p^2/2
    let Q := κ*T^2/2
    ∀ hd : 0 < d,∀ hdQ : d ≤ Q,∀ hq0 : 0 < q,dysonBandPhaseInverseRadius q/8 ≤ d-q →
    let V := dysonGlobalAscentArc x ht hv hMass Z hZ.1 hZ.2 hd hdQ
    let z := Z ⟨q,hq0⟩
    ‖nativeReflectedPoleIntegral V z‖ ≤ (10^8:ℝ)*(Real.log P+q+d)^2+
      ‖Complex.log (z-S (-T))-Complex.log (z-conj (S (-T)))‖+4*Real.pi := by
  intro κ R hR Z hRU hRP hZ d Q hd hdQ hq0 hGap V z
  let r := dysonResidueRadialCutoff x u v P
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  have hr : 0 < r := (dysonResidueRadialCutoff_properties x u hv (by linarith only [hP])).1
  have hp0 : 0 < p := hr.trans_le hrp
  have hStartOrder : -T-1 ≤ -T := by linarith
  have hRadOrder : -T ≤ -p := neg_le_neg hpT
  have hClip : -p ≤ -r := neg_le_neg hrp
  let U := C.leftArc.subarc le_rfl (hStartOrder.trans hRadOrder) hClip
  let B := U.subarc le_rfl hStartOrder hRadOrder
  let L := U.subarc hStartOrder hRadOrder le_rfl
  let K := c1DysonContourArc S hS hSD (-T) (-p)
  have hzU : 0 < z.im := hZ.1 ⟨q,hq0⟩
  have hqD : q < d := by linarith only [hGap,dysonBandPhaseInverseRadius_pos hq0]
  have hQPhase : (Φ z).re=(Φ (stieltjesSpectralPoint u v)).re+q := by
    have h := hZ.2 ⟨q,hq0⟩
    change Φ z=Φ (stieltjesSpectralPoint u v)+(q:ℂ) at h
    rw [h,Complex.add_re,Complex.ofReal_re]
  have hNo : z ∉ U.path '' Icc (-T-1) (-p) := by
    rintro ⟨s,hs,he⟩
    have h := C.left_suffix_real_phase x ht hX S hUpper hPhase hp0.le hrp hpT hFar s hs
    change (Φ (S (-p))).re ≤ (Φ (U.path s)).re at h
    rw [he,show Φ (S (-p))=Φ (stieltjesSpectralPoint u v)+(d:ℂ) from hRP p,
      Complex.add_re,Complex.ofReal_re,hQPhase] at h
    change (Φ (stieltjesSpectralPoint u v)).re+d ≤ (Φ (stieltjesSpectralPoint u v)).re+q at h
    linarith only [h,hqD]
  have hNoC : z ∉ U.conjugate.path '' Icc (-T-1) (-p) := by
    rintro ⟨s,hs,he⟩
    have h := congrArg Complex.im he
    change -(C.leftArc.path s).im=z.im at h
    linarith only [h,hzU,(C.left_data s ⟨hs.1,hs.2.trans hClip⟩).1]
  have hSplit := U.reflectedPoleIntegral_eq_add_subarcs hStartOrder hRadOrder hNo hNoC
  have hCap : ‖nativeReflectedPoleIntegral B z‖ ≤
      ‖Complex.log (z-S (-T))-Complex.log (z-conj (S (-T)))‖+4*Real.pi := by
    have hStart : conj (B.path (-T-1))=B.path (-T-1) := by
      change conj (C.leftArc.path (-T-1))=C.leftArc.path (-T-1)
      rw [C.left_start,Complex.conj_ofReal]
    have hRe (s : ℝ) (hs : s ∈ Icc (-T-1) (-T)) : (B.path s).re=(S (-T)).re := by
      change (C.leftArc.path s).re=(S (-T)).re
      rw [C.left_cap s hs,verticalLinePoint_re]
    have hBNo : z ∉ B.path '' Icc (-T-1) (-T) := by
      rintro ⟨s,hs,he⟩
      exact hNo ⟨s,⟨hs.1,hs.2.trans hRadOrder⟩,he⟩
    have hBNoC : z ∉ B.conjugate.path '' Icc (-T-1) (-T) := by
      rintro ⟨s,hs,he⟩
      exact hNoC ⟨s,⟨hs.1,hs.2.trans hRadOrder⟩,he⟩
    have h := B.norm_reflected_vertical_pole_le_endpoint_log hStartOrder hRe hStart hBNo hBNoC
    have hBe : B.path (-T)=S (-T) := C.left_radial (-T) ⟨le_rfl,hRadOrder.trans hClip⟩
    rwa [hBe] at h
  have hPath : EqOn L.path K.path (Icc (-T) (-p)) := fun s hs => C.left_radial s ⟨hs.1,hs.2.trans hClip⟩
  have hL := L.reflectedPoleIntegral_eq_of_path_eqOn K hRadOrder hPath z
  obtain ⟨hV₁,hV₂⟩ := dyson_negative_radial_integrals_eq_neg_phase x ht hv hMass S hS hSD
    hUpper hPhase hp0 hpT hd hdQ
  have hKV : nativeReflectedPoleIntegral K z= -nativeReflectedPoleIntegral V z := by
    unfold nativeReflectedPoleIntegral
    rw [show ∀ f,K.integral f= -V.integral f from hV₁,
      show ∀ f,K.conjugate.integral f= -V.conjugate.integral f from hV₂]
    ring
  have hU := D.capped_left_suffix_reflected_pole_bound k hBand hP hN hT hInv hA hAP hX hE
    S hS hSD hZero hUpper hPhase hOwn C hFar hRemote hpT hrp hq (hStartOrder.trans hRadOrder) hClip hq0 hGap
  change ‖nativeReflectedPoleIntegral U z‖ ≤ (10^8:ℝ)*(Real.log P+q+d)^2 at hU
  change nativeReflectedPoleIntegral U z=nativeReflectedPoleIntegral B z+nativeReflectedPoleIntegral L z at hSplit
  rw [hL,hKV] at hSplit
  have hTriangle := norm_sub_le (nativeReflectedPoleIntegral B z) (nativeReflectedPoleIntegral U z)
  have hEq : nativeReflectedPoleIntegral B z-nativeReflectedPoleIntegral U z = nativeReflectedPoleIntegral V z := by
    rw [hSplit]; ring
  rw [hEq] at hTriangle
  linarith only [hTriangle,hCap,hU]

end
end AggarwalHuang

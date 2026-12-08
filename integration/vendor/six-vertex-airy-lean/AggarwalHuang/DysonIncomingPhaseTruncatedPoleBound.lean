import AggarwalHuang.DysonIncomingPhaseTailPoleBound
import AggarwalHuang.DysonAscentPhasePrincipalValueLocal
import AggarwalHuang.DysonSeparatedPhaseReflectedPoleBound
import AggarwalHuang.NativeReflectedPolePartition
import AggarwalHuang.DysonClippedPhaseIntervalLogs

/-! # The actual incoming radial Cauchy slice has a uniform truncated estimate -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 5500000

theorem DysonDescentGraphPhaseData.incoming_phase_truncated_reflected_pole_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v A P T q η : ℝ}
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
    (hη : 0 < η) (hηCut : η < (P^2)⁻¹/16) :
    let κ := ‖dysonSaddleHessian x u v‖
    let R : ℝ → ℂ := fun s => S (-s)
    let hR := differentiable_negParameter S hS
    let Z := dysonRadialPhaseBranch R hR.continuous κ
    let hRU := fun s => hUpper (-s)
    let hRP : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u v) x (R s)=
        finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+((κ*s^2/2:ℝ):ℂ) :=
      fun s => by simpa only [R,neg_sq] using hPhase (-s)
    let hZ := dysonRadialPhaseBranch_properties x hv R hR.continuous hRU hRP
    let ε := (P^2)⁻¹
    let Q := κ*T^2/2
    ∀ hε : 0 < ε,∀ hεQ : ε ≤ Q,∀ hq : ε < q,∀ hqQ : q < Q,
      let U := dysonGlobalAscentArc x ht hv hMass Z hZ.1 hZ.2 hε hεQ
      let z := U.path q
      ‖U.truncatedReflectedPole q η z‖ ≤ (10^10:ℝ)*(Real.log P+q)^2+
        |Real.log (min 1 (q-ε))|+|Real.log (min 1 (Q-q))|+
        ‖Complex.log (z-S (-T))-Complex.log (z-conj (S (-T)))‖ := by
  intro κ R hR Z hRU hRP hZ ε Q hε hεQ hq hqQ U z
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let W := positiveCurveExtension Z (stieltjesSpectralPoint u v)
  let r := dysonResidueRadialCutoff x u v P
  let δ := dysonBandPhaseInverseRadius q/4
  let a := max ε (q-δ)
  let b := min Q (q+δ)
  let ALog := |Real.log (min 1 (q-ε))|
  let BLog := |Real.log (min 1 (Q-q))|
  let RLog := ‖Complex.log (z-S (-T))-Complex.log (z-conj (S (-T)))‖
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  obtain ⟨hr,hrPhase⟩ := dysonResidueRadialCutoff_properties x u hv hP0
  change 0 < r at hr
  change κ*r^2/2=ε at hrPhase
  have hT0 : 0 < T := hr.trans_le C.order
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hq0 := hε.trans hq
  have hδ : 0 < δ := div_pos (dysonBandPhaseInverseRadius_pos hq0) (by norm_num)
  have hδOne : δ ≤ 1 := by
    have h : dysonBandPhaseInverseRadius q ≤ 1/4 := min_le_right _ _
    dsimp only [δ]
    linarith only [h]
  have hεδ : ε/16 ≤ δ := by
    have hεOne : ε ≤ 1 := (inverse_square_phase_cutoff_mem hP1).2
    have hRho : ε/4 ≤ dysonBandPhaseInverseRadius q := le_min (by linarith only [hq,hε]) (by linarith only [hεOne])
    dsimp only [δ]
    linarith only [hRho]
  have hηδ : η < δ := hηCut.trans_le hεδ
  have hEa : ε ≤ a := le_max_left _ _
  have hAq : a < q := max_lt hq (sub_lt_self _ hδ)
  have hqB : q < b := lt_min hqQ (lt_add_of_pos_right _ hδ)
  have hBQ : b ≤ Q := min_le_left _ _
  have ha0 := hε.trans_le hEa
  have hb0 := hq0.trans hqB
  have hab := (hAq.trans hqB).le
  let L := dysonGlobalAscentArc x ht hv hMass Z hZ.1 hZ.2 hε hEa
  let M := dysonGlobalAscentArc x ht hv hMass Z hZ.1 hZ.2 ha0 hab
  let N := dysonGlobalAscentArc x ht hv hMass Z hZ.1 hZ.2 hb0 hBQ
  have hUW (p : ℝ) : U.path p = W p := rfl
  have hAt (p : ℝ) (hp : 0 < p) : U.path p=Z ⟨p,hp⟩ := (hUW p).trans (positiveCurveExtension_of_pos Z _ hp)
  have hz : z = Z ⟨q,hq0⟩ := hAt q hq0
  have hVel : ContinuousOn U.velocity (Icc ε Q) := by
    change ContinuousOn (fun p => (↑(1:ℝ):ℂ)*(deriv Φ (W p))⁻¹) (Icc ε Q)
    have hC := continuousOn_positiveCurveExtension_steep_velocity x ht hv hMass (σ:=1)
      (by norm_num) Z hZ.1 (fun p => by simpa only [Complex.ofReal_one,mul_one] using hZ.2 p)
    exact hC.mono (fun p hp => hε.trans_le hp.1)
  have hSourcePhase (p : Ioi (0:ℝ)) : Φ (Z p)=Φ (stieltjesSpectralPoint u v)+(p.val:ℂ) := hZ.2 p
  have hNo (p : ℝ) (hp : p ∈ Icc ε Q) (hNe : p ≠ q) : U.path p ≠ z := by
    rw [hAt p (hε.trans_le hp.1),hz]
    intro he
    have h := congrArg Φ he
    rw [hSourcePhase,hSourcePhase] at h
    exact hNe (Complex.ofReal_injective (add_left_cancel h))
  have hNoC (p : ℝ) (hp : p ∈ Icc ε Q) (_hNe : p ≠ q) : U.conjugate.path p ≠ z := by
    intro he
    have h := congrArg Complex.im he
    change -(U.path p).im=z.im at h
    rw [hAt p (hε.trans_le hp.1),hz] at h
    linarith only [h,hZ.1 ⟨p,hε.trans_le hp.1⟩,hZ.1 ⟨q,hq0⟩]
  have hLeftMask (p : ℝ) (hp : p ∈ Ioo ε a) : η < |p-q| := by
    have hpA : p < max ε (q-δ) := hp.2
    have hpδ := (lt_max_iff.mp hpA).resolve_left hp.1.not_gt
    rw [abs_of_neg (sub_neg.mpr (hp.2.trans hAq))]
    linarith only [hpδ,hηδ]
  have hRightMask (p : ℝ) (hp : p ∈ Ioo b Q) : η < |p-q| := by
    have hpB : min Q (q+δ) < p := hp.1
    have hpδ := (min_lt_iff.mp hpB).resolve_left hp.2.not_gt
    rw [abs_of_pos (sub_pos.mpr (hqB.trans hp.1))]
    linarith only [hpδ,hηδ]
  have hEq := U.truncatedReflectedPole_eq_tails_add_local hEa hAq hqB hBQ hη hVel hNo hNoC hLeftMask hRightMask
  change U.truncatedReflectedPole q η z=nativeReflectedPoleIntegral L z+
    M.truncatedReflectedPole q η z+nativeReflectedPoleIntegral N z at hEq
  have hLP : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr (by linarith only [hP,Real.exp_one_lt_d9])
  let J := Real.log P+q
  have hJ : 1 ≤ J := by dsimp only [J]; linarith only [hLP,hq0]
  have hJ0 : 0 ≤ J := zero_le_one.trans hJ
  have hJ2 : J ≤ J^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hJ) hJ0]
  have hLog4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have hLog2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hLog32 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)
  have hLog768 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<768)
  have hLBound : ‖nativeReflectedPoleIntegral L z‖ ≤ (10^6:ℝ)*J^2 := by
    rcases hEa.lt_or_eq with hlt | heq
    · have haEq : a=q-δ := by
        dsimp only [a] at hlt ⊢
        rcases le_total ε (q-δ) with h|h
        · exact max_eq_right h
        · rw [max_eq_left h] at hlt
          exact (lt_irrefl ε hlt).elim
      have hSep (p : ℝ) (hp : p ∈ Icc ε a) : dysonBandPhaseInverseRadius p/8 ≤ |p-q| := by
        have hPQ := hp.2.trans_lt hAq
        have hMono : dysonBandPhaseInverseRadius p ≤ dysonBandPhaseInverseRadius q :=
          min_le_min_right _ (div_le_div_of_nonneg_right hPQ.le (by norm_num))
        rw [abs_of_neg (sub_neg.mpr hPQ)]
        rw [haEq] at hp
        dsimp only [δ] at hδ hp
        linarith only [hMono,hδ,hp.2]
      have h := dyson_separated_phase_reflected_pole_bound x ht hv hMass k hBand hP1 hN hT hInv
        hA hAP hX hE Z hZ.1 hSourcePhase hε le_rfl hEa ⟨q,hq0⟩ hSep
      rw [hz]
      refine h.trans ?_
      have hC : 2*Real.log 768+14*Real.log P+Real.log 32+10*(a+q) ≤ 2000*J := by
        dsimp only [J]
        linarith only [hLog768,hLog32,hLP,hq0,hAq]
      have hD : 2*a+2*Real.log P ≤ 2*J := by dsimp only [J]; linarith only [hAq]
      have hProd := mul_le_mul hC hD (by linarith only [hLP,ha0]) (by positivity)
      linarith only [hProd,hJ2,hJ,Real.pi_lt_four]
    · have hZL : nativeReflectedPoleIntegral L z=0 := by
        unfold nativeReflectedPoleIntegral DysonContourArc.integral
        simp only [←heq,intervalIntegral.integral_same,sub_self]
      rw [hZL,norm_zero]
      positivity
  have hMBound : ‖M.truncatedReflectedPole q η z‖ ≤ (10^5:ℝ)*J+ALog+BLog := by
    have hM := dyson_ascent_phase_truncated_reflected_pole_local_bound x ht hv hMass k hBand hP1 hN hT hInv
      hA hAP hX hE Z hZ.1 hSourcePhase ha0 hAq hqB hη hq.le (le_max_right _ _) (min_le_right _ _)
    change ‖M.truncatedReflectedPole q η z‖ ≤ _ at hM
    have hCL := dyson_clipped_phase_interval_log_bound hP1 hq hqQ
    change |Real.log (b-q)-Real.log (q-a)| ≤ 2*(2*Real.log 4+2*Real.log P)+ALog+BLog at hCL
    have hB : 2*(2*Real.log 768+14*Real.log P+Real.log 2+Real.log 4+30*q)+
        2*(2*Real.log 4+2*Real.log P)+8*Real.pi ≤ (10^5:ℝ)*J := by
      dsimp only [J]
      linarith only [hLog768,hLog4,hLog2,hLP,hq0,Real.pi_lt_four]
    linarith only [hM,hCL,hB]
  have hNBound : ‖nativeReflectedPoleIntegral N z‖ ≤ (10^9:ℝ)*J^2+RLog := by
    rcases hBQ.lt_or_eq with hlt | heq
    · have hbEq : b=q+δ := by
        dsimp only [b] at hlt ⊢
        rcases le_total Q (q+δ) with h|h
        · rw [min_eq_left h] at hlt
          exact (lt_irrefl Q hlt).elim
        · exact min_eq_right h
      let p := Real.sqrt (2*b/κ)
      have hArg : 0 < 2*b/κ := by positivity
      have hp0 : 0 < p := Real.sqrt_pos.mpr hArg
      have hpEq : κ*p^2/2=b := by
        dsimp only [p]
        rw [Real.sq_sqrt hArg.le]
        field_simp
      have hSqu {l s : ℝ} (h : κ*l^2/2 ≤ κ*s^2/2) : l^2 ≤ s^2 :=
        (mul_le_mul_iff_right₀ hκ).mp (by nlinarith only [h])
      have hrp : r ≤ p := (sq_le_sq₀ hr.le hp0.le).mp (hSqu (by
        rw [hrPhase,hpEq]; exact hq.le.trans hqB.le))
      have hpT : p ≤ T := (sq_le_sq₀ hp0.le hT0.le).mp (hSqu (by rw [hpEq]; exact hBQ))
      have hGap : dysonBandPhaseInverseRadius q/8 ≤ κ*p^2/2-q := by
        rw [hpEq,hbEq]
        dsimp only [δ] at hδ ⊢
        linarith only [hδ]
      have hTail := D.incoming_phase_tail_reflected_pole_bound k hBand hP hN hT hInv hA hAP hX hE
        S hS hSD hZero hUpper hPhase hOwn C hFar hRemote hpT hrp hq.le
        (show 0 < κ*p^2/2 by rw [hpEq]; exact hb0) (by rw [hpEq]; exact hBQ) hq0 hGap
      have hArcEq {c : ℝ} (hc : c=b) (h₁ : 0 < c) (h₂ : c ≤ Q) :
          nativeReflectedPoleIntegral (dysonGlobalAscentArc x ht hv hMass Z hZ.1 hZ.2 h₁ h₂) z =
            nativeReflectedPoleIntegral N z := by
        subst c
        rfl
      change ‖nativeReflectedPoleIntegral (dysonGlobalAscentArc x ht hv hMass Z hZ.1 hZ.2 _ _) (Z ⟨q,hq0⟩)‖ ≤
        (10^8:ℝ)*(Real.log P+q+κ*p^2/2)^2+
          ‖Complex.log (Z ⟨q,hq0⟩-S (-T))-Complex.log (Z ⟨q,hq0⟩-conj (S (-T)))‖+4*Real.pi at hTail
      rw [←hz,hArcEq hpEq,hpEq] at hTail
      have hJb : Real.log P+q+b ≤ 3*J := by
        rw [hbEq]
        dsimp only [J]
        linarith only [hLP,hq0,hδOne]
      have hPow := pow_le_pow_left₀ (show 0 ≤ Real.log P+q+b by linarith only [hLP,hq0,hb0]) hJb 2
      change ‖nativeReflectedPoleIntegral N z‖ ≤ _+RLog+4*Real.pi at hTail
      linarith only [hTail,hPow,hJ2,hJ,Real.pi_lt_four]
    · have hZN : nativeReflectedPoleIntegral N z=0 := by
        unfold nativeReflectedPoleIntegral DysonContourArc.integral
        simp only [heq,intervalIntegral.integral_same,sub_self]
      rw [hZN,norm_zero]
      dsimp only [RLog]
      positivity
  rw [hEq]
  have hTri₁ := norm_add_le (nativeReflectedPoleIntegral L z+M.truncatedReflectedPole q η z) (nativeReflectedPoleIntegral N z)
  have hTri₂ := norm_add_le (nativeReflectedPoleIntegral L z) (M.truncatedReflectedPole q η z)
  change _ ≤ (10^10:ℝ)*J^2+ALog+BLog+RLog
  linarith only [hTri₁,hTri₂,hLBound,hMBound,hNBound,hJ2,hJ]

end
end AggarwalHuang

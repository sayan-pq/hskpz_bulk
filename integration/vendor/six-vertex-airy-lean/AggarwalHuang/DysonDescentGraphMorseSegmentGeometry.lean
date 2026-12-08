import AggarwalHuang.DysonDescentGraphLocalMorse
import AggarwalHuang.DysonMorseCoreScaleRange
import AggarwalHuang.DysonMorseRayRegularityBounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.Order.IntermediateValue

/-! # A genuine local descent-height interval with quantitative geometry -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

private theorem interval_images_of_continuous_injective {h : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hC : ContinuousOn h (Icc a b)) (hInj : InjOn h (Icc a b)) :
    let lo := min (h a) (h b)
    let hi := max (h a) (h b)
    lo < hi ∧ h '' Icc a b=Icc lo hi ∧ h '' Ioo a b=Ioo lo hi := by
  intro lo hi
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  rcases hC.strictMonoOn_of_injOn_Icc' hab.le hInj with hM|hM
  · have hAB := hM ha hb hab
    have hLo : lo=h a := min_eq_left hAB.le
    have hHi : hi=h b := max_eq_right hAB.le
    rw [hLo,hHi]
    refine ⟨hAB,Subset.antisymm hM.monotoneOn.image_Icc_subset (intermediate_value_Icc hab.le hC),?_⟩
    apply Subset.antisymm _ (intermediate_value_Ioo hab.le hC)
    rintro y ⟨p,hp,rfl⟩
    exact ⟨hM ha (Ioo_subset_Icc_self hp) hp.1,hM (Ioo_subset_Icc_self hp) hb hp.2⟩
  · have hAB := hM ha hb hab
    have hLo : lo=h b := min_eq_right hAB.le
    have hHi : hi=h a := max_eq_left hAB.le
    rw [hLo,hHi]
    refine ⟨hAB,Subset.antisymm hM.antitoneOn.image_Icc_subset (intermediate_value_Icc' hab.le hC),?_⟩
    apply Subset.antisymm _ (intermediate_value_Ioo' hab.le hC)
    rintro y ⟨p,hp,rfl⟩
    exact ⟨hM (Ioo_subset_Icc_self hp) hb hp.2,hM ha (Ioo_subset_Icc_self hp) hp.1⟩

theorem DysonDescentGraphPhaseData.exists_morse_height_interval_geometry
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v : ℝ} {ht : 0 < t} {hv : 0 < v}
    {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    {d z : ℂ} {K r : ℝ} (hK : 0 < K)
    (hDirection : dysonSaddleHessian x u v*d^2=(-K:ℂ)) (hd : ‖d‖=1)
    (hr : 0 < r) (hSmall : 16*r ≤ v/6400)
    (hz : z ∈ G.source) (hCoord : ‖dysonSaddleMorseCoordinate x t u v z‖ ≤ 5*r) :
    let h := fun p : ℝ => (dysonMorseRay G d p).im
    ∃ lo hi : ℝ, lo < hi ∧
      h '' Icc (-(16*r)) (16*r)=Icc lo hi ∧
      h '' Ioo (-(16*r)) (16*r)=Ioo lo hi ∧
      (∀ y ∈ Icc lo hi, ‖D.graph.path y-stieltjesSpectralPoint u v‖ ≤ 40*r) ∧
      r ≤ ‖D.graph.path lo-z‖ ∧ ‖D.graph.path lo-z‖ ≤ 100*r ∧
      r ≤ ‖D.graph.path hi-z‖ ∧ ‖D.graph.path hi-z‖ ≤ 100*r ∧
      (∫ y in Icc lo hi,‖D.graph.velocity y‖) ≤ 100*r := by
  intro h
  let ρ := 16*r
  let M := dysonMorseRay G d
  let J := Icc (-ρ) ρ
  let J₀ := Ioo (-ρ) ρ
  let C := dysonSaddleMorseCoordinate x t u v
  let s := stieltjesSpectralPoint u v
  have hZero : dysonSaddleMorseCoordinate x t u v s=0 := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1
  have hρ : 0 < ρ := by dsimp only [ρ];positivity
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hDer (p : ℝ) (hp : p ∈ J) : HasDerivAt M (deriv M p) p := by
    obtain ⟨V,hV,-⟩ := dysonMorseRay_derivative_bound x ht hv hMass G hG hSrc hTarget hdU hSmall (abs_le.mpr hp)
    exact hV.differentiableAt.hasDerivAt
  have hMC : ContinuousOn M J := continuousOn_dysonMorseRay_comp (S:=J) x ht hv hMass G hG hSrc hTarget
    hdU hSmall id continuous_id (fun _ hp => abs_le.mpr hp)
  have hHC : ContinuousOn h J := Complex.continuous_im.comp_continuousOn hMC
  have hInj : InjOn h J := D.injOn_morseRay_height k hBand hG hSrc hTarget hK hDirection hdU hρ hSmall
  obtain ⟨hLH,hClosed,hOpen⟩ := interval_images_of_continuous_injective (by linarith only [hρ] : -ρ < ρ) hHC hInj
  let lo := min (h (-ρ)) (h ρ)
  let hi := max (h (-ρ)) (h ρ)
  have hPath (p : ℝ) (hp : p ∈ J) : D.graph.path (h p)=M p :=
    D.graph_path_morseRay_height k hBand hG hSrc hTarget hK hDirection hdU hρ hSmall (abs_le.mpr hp)
  have hPoint (p : ℝ) (hp : p ∈ J) : ‖M p-s‖ ≤ 32*r := by
    have hs : s ∈ Metric.ball s (v/400) := Metric.mem_ball_self (by positivity)
    have hData := dysonMorseRay_point_data x hv G hG hSrc hTarget hdU hSmall (abs_le.mpr hp)
    have hInv := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hs hData.2.1).2
    rw [hZero,sub_zero,hData.2.2,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,hd,mul_one] at hInv
    have hpAbs := abs_le.mpr hp
    dsimp only [ρ,J] at hpAbs
    exact hInv.trans (by linarith only [hpAbs])
  have hZ : ‖z-s‖ ≤ 10*r := by
    have hs : s ∈ Metric.ball s (v/400) := Metric.mem_ball_self (by positivity)
    have hInv := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hs (hSrc ▸ hz)).2
    rw [hZero,sub_zero] at hInv
    exact hInv.trans (by linarith only [hCoord])
  have hEnd (p : ℝ) (hp : p ∈ J) (hpAbs : |p|=ρ) :
      r ≤ ‖D.graph.path (h p)-z‖ ∧ ‖D.graph.path (h p)-z‖ ≤ 100*r := by
    rw [hPath p hp]
    have hData := dysonMorseRay_point_data x hv G hG hSrc hTarget hdU hSmall (abs_le.mpr hp)
    have hForward := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass (hSrc ▸ hz) hData.2.1).1
    rw [hData.2.2] at hForward
    change ‖(p:ℂ)*d-C z‖ ≤ (9/8:ℝ)*‖M p-z‖ at hForward
    have hNorm : ‖(p:ℂ)*d‖=ρ := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,hd,mul_one,hpAbs]
    have hTri := norm_add_le ((p:ℂ)*d-C z) (C z)
    rw [sub_add_cancel] at hTri
    change ‖(p:ℂ)*d‖ ≤ ‖(p:ℂ)*d-C z‖+‖C z‖ at hTri
    rw [hNorm] at hTri
    have hUpper := norm_sub_le_norm_sub_add_norm_sub (M p) s z
    rw [norm_sub_rev s z] at hUpper
    constructor
    · dsimp only [ρ] at hTri
      linarith only [hForward,hTri,hCoord,hr]
    · linarith only [hUpper,hPoint p hp,hZ,hr]
  have hLeft := hEnd (-ρ) (left_mem_Icc.mpr (by linarith only [hρ])) (by rw [abs_neg,abs_of_pos hρ])
  have hRight := hEnd ρ (right_mem_Icc.mpr (by linarith only [hρ])) (abs_of_pos hρ)
  refine ⟨lo,hi,hLH,hClosed,hOpen,?_,?_,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := hClosed.symm ▸ hy
    rw [hPath p hp]
    exact (hPoint p hp).trans (by linarith only [hr] : 32*r ≤ 40*r)
  · dsimp only [lo];rcases le_total (h (-ρ)) (h ρ) with hle|hle
    · rw [min_eq_left hle];exact hLeft.1
    · rw [min_eq_right hle];exact hRight.1
  · dsimp only [lo];rcases le_total (h (-ρ)) (h ρ) with hle|hle
    · rw [min_eq_left hle];exact hLeft.2
    · rw [min_eq_right hle];exact hRight.2
  · dsimp only [hi];rcases le_total (h (-ρ)) (h ρ) with hle|hle
    · rw [max_eq_right hle];exact hRight.1
    · rw [max_eq_left hle];exact hLeft.1
  · dsimp only [hi];rcases le_total (h (-ρ)) (h ρ) with hle|hle
    · rw [max_eq_right hle];exact hRight.2
    · rw [max_eq_left hle];exact hLeft.2
  · have hHD (p : ℝ) (hp : p ∈ J₀) : HasDerivWithinAt h (deriv h p) J₀ p := by
      have hD := Complex.imCLM.hasFDerivAt.comp_hasDerivAt p (hDer p (Ioo_subset_Icc_self hp))
      exact hD.differentiableAt.hasDerivAt.hasDerivWithinAt
    have hJac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hHD
      (hInj.mono Ioo_subset_Icc_self) (fun y => ‖D.graph.velocity y‖)
    have hVelEq : (fun p : ℝ => |deriv h p| • ‖D.graph.velocity (h p)‖)=ᵐ[volume.restrict J₀]
        (fun p => ‖deriv M p‖) := by
      have hZero : ∀ᵐ p : ℝ ∂volume,p ≠ 0 := ae_iff.mpr (by simp)
      filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hZero] with p hp hp0
      have hV := D.graph_velocity_mul_morseRay_height_deriv k hBand hG hSrc hTarget hK hDirection
        hdU hρ hSmall (abs_lt.mpr hp) hp0
      have hN := congrArg norm hV
      simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,smul_eq_mul,mul_comm] using hN
    rw [hOpen] at hJac
    rw [integral_Icc_eq_integral_Ioo,hJac,integral_congr_ae hVelEq]
    have hInt : IntegrableOn (fun p => ‖deriv M p‖) J₀ :=
      (continuousOn_deriv_dysonMorseRay x ht hv hMass G hG hSrc hTarget hdU hSmall).norm.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hBound : ∀ᵐ p : ℝ ∂volume.restrict J₀,‖deriv M p‖ ≤ 3 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
      obtain ⟨V,hD,hV⟩ := dysonMorseRay_derivative_bound x ht hv hMass G hG hSrc hTarget hdU hSmall
        (abs_le.mpr (Ioo_subset_Icc_self hp))
      rwa [hD.deriv]
    have hFin : IsFiniteMeasure (volume.restrict J₀) := by dsimp only [J₀];infer_instance
    have hThree : IntegrableOn (fun _ : ℝ => (3:ℝ)) J₀ := integrable_const _
    have hCompare := integral_mono_ae hInt hThree hBound
    have hMass : (∫ _ in J₀,(3:ℝ))=96*r := by
      rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo_of_le (by linarith only [hρ])]
      dsimp only [J₀,ρ]
      ring
    exact hCompare.trans (hMass.le.trans (by linarith only [hr]))

end
end AggarwalHuang

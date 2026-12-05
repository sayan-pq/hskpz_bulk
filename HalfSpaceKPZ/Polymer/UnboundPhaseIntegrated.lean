module

public import HalfSpaceKPZ.Polymer.UnboundPhaseProfileControl
public import HalfSpaceKPZ.Polymer.BoundPhaseIntegrated
public import HalfSpaceKPZ.Polymer.FullSpaceAiryLimit

/-! # The integrated unbound-phase distributional limit -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The half-Brownian mass at `-x` has the shear factor
`exp (-x²/(2t))` and drift `b-x/t` at the origin. -/
theorem hasLaw_fullHalfBrownianMass_shear_origin {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (b x : ℝ) :
    HasLaw (fullHalfBrownianMass ht F b (-x))
      (brownianNoiseLaw.map (fun z ↦ exp (-(x^2/(2*t)))*fullHalfBrownianMass ht F (b-x/t) 0 z))
      brownianNoiseLaw := by
  let η := reindexWhiteNoise (measurePreserving_spatialAffineOnTime (show (1:ℝ)^2 = 1 by norm_num) (-(x/t)) 0)
  let R (z : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) := (z.1,η z.2)
  have hη : MeasurePreserving η whiteNoiseLaw whiteNoiseLaw := measurePreserving_reindexWhiteNoise _
  have hR : MeasurePreserving R brownianNoiseLaw brownianNoiseLaw := (MeasurePreserving.id _).prod hη
  let M := fullHalfBrownianMass ht F b (-x)
  have hM : HasLaw (M ∘ R) (brownianNoiseLaw.map M) brownianNoiseLaw :=
    (⟨(measurable_fullHalfBrownianMass ht F mF b (-x)).aemeasurable,rfl⟩ :
      HasLaw M (brownianNoiseLaw.map M) brownianNoiseLaw).fun_comp hR.hasLaw
  have h : M ∘ R =ᵐ[brownianNoiseLaw]
      (fun z ↦ exp (-(x^2/(2*t)))*fullHalfBrownianMass ht F (b-x/t) 0 z) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (F.ae_spatialAffineOnTime (show (1:ℝ)^2 = 1 by norm_num) (-(x/t)) 0)] with z hz
    dsimp only [M,R,fullHalfBrownianMass,fullSHEInitialMass,Function.comp_apply]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    let e : SHEEndpointDomain univ := ⟨((u,0),(0,t)),mem_univ _,mem_univ _,ht⟩
    have he : spatialAffineSHEEndpoint 1 (-(x/t)) 0 e =
        ⟨((u,0),(-x,t)),mem_univ _,mem_univ _,ht⟩ := by
      apply Subtype.ext
      have htx : -(x/t)*t = -x := by field_simp [ht.ne']
      simp [e,spatialAffineSHEEndpoint,spatialAffineOnTime,htx]
    have hK := hz e
    rw [he] at hK
    change F.kernel _ (η z.2) = exp (-1*(-(x/t))*(0-u)-(-(x/t))^2*(t-0)/2)*F.kernel e z.2 at hK
    rw [hK]
    change _ = exp (-(x^2/(2*t)))*(exp (z.1 u.toNNReal+(b-x/t)*u)*F.kernel e z.2)
    simp only [← mul_assoc,← exp_add]
    congr 2
    field_simp [ht.ne']
    ring
  refine ⟨(measurable_fullHalfBrownianMass ht F mF b (-x)).aemeasurable,?_⟩
  exact hM.map_eq.symm.trans (Measure.map_congr h)

private theorem ae_pos_fullHalfBrownianMass_unbound {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (b : ℝ) : ∀ᵐ z ∂brownianNoiseLaw, 0 < fullHalfBrownianMass ht F b 0 z := by
  filter_upwards [ae_integrableOn_fullHalfBrownianIntegrand ht F mF b 0,
    Measure.quasiMeasurePreserving_snd.ae F.ae_pos_full] with z hz hp
  change 0 < ∫ u in Ioi (0:ℝ), fullHalfBrownianIntegrand ht F b 0 u z
  have hPos (u : ℝ) : 0 < fullHalfBrownianIntegrand ht F b 0 u z := mul_pos (exp_pos _) (hp _)
  exact (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun u ↦ (hPos u).le) hz).mpr (by
    have h : Function.support (fun u ↦ fullHalfBrownianIntegrand ht F b 0 u z) = univ :=
      eq_univ_of_forall fun u ↦ (hPos u).ne'
    rw [h,univ_inter,Real.volume_Ioi]
    exact bot_lt_top)

/-- The integrated height in Lemma 3.4 with the `z²/2` correction added. -/
@[expose] def unboundIntegratedHeight {μ t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound μ) (Ici 0)) (x z : ℝ) (ω : NoiseTests → ℝ) : ℝ :=
  let p := t^(1/3:ℝ)
  (log ((x/p)*robinWallTail ht R ((x+z)*p^2) ω)+t/24)/p+(x+z)^2/2

/-- Lemma 3.4 under the exact finite-time crossover and integrated wall
laws. The physical Robin parameter is `-b`, so `b*t^(1/3)` is `-μ_t`. -/
theorem tendstoInDistribution_unboundIntegratedHeight
    {t b x z : ℕ → ℝ} (ht : ∀ n, 0 < t n) (hT : Tendsto t atTop atTop)
    (hx : ∀ n, 0 < x n) (hX : Tendsto x atTop atTop) (hb : ∀ᶠ n in atTop, 0 ≤ b n)
    {C : ℝ} (hC : C < 1) (hBound : ∀ᶠ n in atTop, b n*(t n)^(1/3:ℝ) ≤ C*x n)
    (hz : ∃ M : ℝ, ∀ n, |z n| ≤ M)
    (R : ∀ n, ContinuousSHEVersion (robinSHEKernelBound (-(b n))) (Ici 0))
    (mR : ∀ n, Measurable (Function.uncurry (R n).kernel))
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (hLaw : FullSHEAiryCrossoverLaw F)
    (hIntegrated : ∀ᶠ n in atTop, IntegratedRobinWallLaw (ht n) (R n) F ((x n+z n)*((t n)^(1/3:ℝ))^2)) :
    TendstoInDistribution (fun n ↦ unboundIntegratedHeight (ht n) (R n) (x n) (z n)) atTop
      (fun s : ℝ ↦ s/(2:ℝ)^(1/3:ℝ)) (fun _ ↦ whiteNoiseLaw) gueTracyWidomMeasure := by
  let p (n : ℕ) := (t n)^(1/3:ℝ)
  let a (n : ℕ) := x n+z n-b n*p n
  let α (n : ℕ) := a n/p n
  let X (n : ℕ) := (x n+z n)*p n^2
  have hp (n : ℕ) : 0 < p n := rpow_pos_of_pos (ht n) _
  have hPT : Tendsto p atTop atTop := (tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp hT
  have hCube (n : ℕ) : p n^3 = t n := by
    unfold p
    rw [← Real.rpow_natCast,← Real.rpow_mul (ht n).le]
    norm_num
  obtain ⟨M,hM⟩ := hz
  have hAT : Tendsto a atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-M)
      (hX.const_mul_atTop (sub_pos.mpr hC)))
    filter_upwards [hBound] with n hn
    change (1-C)*x n+-M ≤ a n
    have hl := (abs_le.mp (hM n)).1
    unfold a
    linarith
  have hApos : ∀ᶠ n in atTop, 0 < a n := ((tendsto_atTop.1 hAT) 1).mono fun _ h ↦ zero_lt_one.trans_le h
  have hSand : ∀ᶠ n in atTop, (1-C)*x n/2 ≤ a n ∧ a n ≤ 2*x n := by
    filter_upwards [hBound,hb,(tendsto_atTop.1 (hX.const_mul_atTop (sub_pos.mpr hC))) (2*M),
      (tendsto_atTop.1 hX) M] with n hn hb₀ hm hxM
    obtain ⟨hl,hu⟩ := abs_le.mp (hM n)
    have hb' := mul_nonneg hb₀ (hp n).le
    dsimp only [a,Function.comp_apply] at ⊢ hm
    constructor <;> linarith
  let d (n : ℕ) := log (2*x n/a n)/p n
  have hLog : Tendsto d atTop (𝓝 0) := by
    have hT₀ : Tendsto (fun n ↦ log (4/(1-C))/p n) atTop (𝓝 (0:ℝ)) := by
      simpa only [div_eq_mul_inv,Function.comp_apply,mul_zero] using
        (tendsto_inv_atTop_zero.comp hPT).const_mul (log (4/(1-C)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT₀ ?_ ?_
    · filter_upwards [hApos,hSand] with n hn hS
      exact div_nonneg (log_nonneg ((one_le_div hn).mpr hS.2)) (hp n).le
    · filter_upwards [hApos,hSand] with n hn hS
      refine div_le_div_of_nonneg_right (log_le_log (div_pos (mul_pos two_pos (hx n)) hn) ?_) (hp n).le
      apply (div_le_div_iff₀ hn (sub_pos.mpr hC)).mpr
      linarith [hS.1]
  have hαT : Tendsto (fun n ↦ α n*(t n)^(1/3:ℝ)) atTop atTop := by
    convert hAT using 1
    funext n
    exact div_mul_cancel₀ _ (hp n).ne'
  let K (n : ℕ) (ω : NoiseTests → ℝ) := F.kernel ⟨((0,0),(0,t n)),mem_univ _,mem_univ _,ht n⟩ ω
  let O (n : ℕ) (ω : NoiseTests → ℝ) := (log (K n ω)+t n/24)/p n
  let M (n : ℕ) := fullHalfBrownianMass (ht n) F (-(α n)) 0
  let E (n : ℕ) (w : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) := log (α n*M n w/K n w.2)/p n
  let Y (n : ℕ) (w : C(ℝ≥0,ℝ) × (NoiseTests → ℝ)) := (log ((2*x n/p n)*M n w)+t n/24)/p n
  let Z (u : ℝ) := u/(2:ℝ)^(1/3:ℝ)
  have mK (n : ℕ) : Measurable (K n) := mF.comp (measurable_const.prodMk measurable_id)
  have mO (n : ℕ) : Measurable (O n) := ((mK n).log.add_const _).div_const _
  have mM (n : ℕ) : Measurable (M n) := measurable_fullHalfBrownianMass (ht n) F mF _ _
  have mE (n : ℕ) : Measurable (E n) :=
    ((((mM n).const_mul _).div ((mK n).comp measurable_snd)).log).div_const _
  have mY (n : ℕ) : Measurable (Y n) := ((((mM n).const_mul _).log).add_const _).div_const _
  have hOrigin : TendstoInDistribution O atTop Z (fun _ ↦ whiteNoiseLaw) gueTracyWidomMeasure :=
    tendstoInDistribution_fullSHE_origin_of_crossoverLaw F mF hLaw t ht hT
  have hO : TendstoInDistribution (fun n ↦ O n ∘ Prod.snd) atTop Z (fun _ ↦ brownianNoiseLaw) gueTracyWidomMeasure := by
    have hm : MeasurePreserving Prod.snd brownianNoiseLaw whiteNoiseLaw := measurePreserving_snd
    refine ⟨fun n ↦ ((mO n).comp measurable_snd).aemeasurable,hOrigin.aemeasurable_limit,?_⟩
    refine hOrigin.tendsto.congr (fun n ↦ ?_)
    apply Subtype.ext
    change whiteNoiseLaw.map (O n) = brownianNoiseLaw.map (O n ∘ Prod.snd)
    rw [← Measure.map_map (mO n) measurable_snd,hm.map_eq]
  have hE : TendstoInMeasure brownianNoiseLaw E atTop (fun _ ↦ 0) :=
    tendstoInMeasure_unboundHalfBrownianMass_of_crossoverLaw F mF hLaw ht hT hαT
  have hD : TendstoInMeasure brownianNoiseLaw (fun n _ ↦ d n) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const) (Eventually.of_forall fun _ ↦ hLog)
  have hL := (hO.add_of_tendstoInMeasure_const hE (fun n ↦ (mE n).aemeasurable)).add_of_tendstoInMeasure_const hD
    (fun _ ↦ aemeasurable_const)
  have hY : TendstoInDistribution Y atTop Z (fun _ ↦ brownianNoiseLaw) gueTracyWidomMeasure := by
    refine ⟨fun n ↦ (mY n).aemeasurable,hOrigin.aemeasurable_limit,?_⟩
    have hlim : (fun ω ↦ Z ω+0+0) = Z := by funext ω; simp
    rw [← hlim]
    refine hL.tendsto.congr' ?_
    filter_upwards [hApos] with n ha₀
    apply Subtype.ext
    apply Measure.map_congr
    filter_upwards [ae_pos_fullHalfBrownianMass_unbound (ht n) F mF (-(α n)),
      Measure.quasiMeasurePreserving_snd.ae F.ae_pos_full] with w hM₀ hK₀
    have hKp : 0 < K n w.2 := hK₀ _
    have hMp : 0 < M n w := hM₀
    have hα : 0 < α n := div_pos ha₀ (hp n)
    have hd₀ : 0 < 2*x n/a n := div_pos (mul_pos two_pos (hx n)) ha₀
    have hq : 0 < α n*M n w/K n w.2 := div_pos (mul_pos hα hMp) hKp
    have hMul : (2*x n/p n)*M n w = (K n w.2*(α n*M n w/K n w.2))*(2*x n/a n) := by
      unfold α
      field_simp [(hp n).ne',ha₀.ne',hKp.ne']
    change O n w.2+E n w+d n = Y n w
    dsimp only [O,E,d,Y]
    rw [hMul,log_mul (mul_pos hKp hq).ne' hd₀.ne',log_mul hKp.ne' hq.ne']
    ring
  let U (n : ℕ) := unboundIntegratedHeight (ht n) (R n) (x n) (z n)
  let G (n : ℕ) (v : ℝ) := (log ((x n/p n)*v)+t n/24)/p n+(x n+z n)^2/2
  have mG (n : ℕ) : Measurable (G n) := by unfold G; fun_prop
  have mU (n : ℕ) : Measurable (U n) :=
    (mG n).comp (measurable_robinWallTail (ht n) (R n) (mR n) (X n))
  refine ⟨fun n ↦ (mU n).aemeasurable,hOrigin.aemeasurable_limit,hY.tendsto.congr' ?_⟩
  filter_upwards [hIntegrated] with n hWall
  let Z₀ := fullHalfBrownianMass (ht n) F (b n) (-X n)
  let f (u : ℝ) := G n (2*u)
  have mf : Measurable f := (mG n).comp (measurable_id.const_mul 2)
  have hShear : HasLaw Z₀ (brownianNoiseLaw.map (fun w ↦ exp (-(p n*(x n+z n)^2/2))*M n w)) brownianNoiseLaw := by
    have hD : b n-X n/t n = -(α n) := by
      unfold X α a
      rw [← hCube n]
      field_simp [(hp n).ne']
      ring
    have hC' : X n^2/(2*t n) = p n*(x n+z n)^2/2 := by
      unfold X
      rw [← hCube n]
      field_simp [(hp n).ne']
    simpa only [Z₀,M,hD,hC'] using hasLaw_fullHalfBrownianMass_shear_origin (ht n) F mF (b n) (X n)
  have he : f ∘ (fun w ↦ exp (-(p n*(x n+z n)^2/2))*M n w) =ᵐ[brownianNoiseLaw] Y n := by
    filter_upwards [ae_pos_fullHalfBrownianMass_unbound (ht n) F mF (-(α n))] with w hw
    have hMp : 0 < M n w := hw
    have hx₀ : 0 < 2*x n/p n := div_pos (mul_pos two_pos (hx n)) (hp n)
    unfold f G Y
    dsimp only [Function.comp_apply]
    rw [show (x n/p n)*(2*(exp (-(p n*(x n+z n)^2/2))*M n w)) =
        exp (-(p n*(x n+z n)^2/2))*((2*x n/p n)*M n w) by ring,
      log_mul (exp_ne_zero _) (mul_pos hx₀ hMp).ne',log_exp]
    field_simp [(hp n).ne']
    ring
  have hEq : whiteNoiseLaw.map (U n) = brownianNoiseLaw.map (Y n) := by
    have mZ := measurable_fullHalfBrownianMass (ht n) F mF (b n) (-X n)
    have mZ' := (mM n).const_mul (exp (-(p n*(x n+z n)^2/2)))
    have mW := measurable_robinWallTail (ht n) (R n) (mR n) (X n)
    change whiteNoiseLaw.map (G n ∘ robinWallTail (ht n) (R n) (X n)) = _
    rw [← Measure.map_map (mG n) mW,hWall.map_eq]
    have mTwo : Measurable (fun u : ℝ ↦ 2*u) := measurable_id.const_mul 2
    change (brownianNoiseLaw.map ((fun u : ℝ ↦ 2*u) ∘ Z₀)).map (G n) = _
    rw [← Measure.map_map mTwo mZ,Measure.map_map (mG n) mTwo]
    change (brownianNoiseLaw.map Z₀).map f = _
    rw [hShear.map_eq,Measure.map_map mf mZ',Measure.map_congr he]
  exact Subtype.ext hEq.symm

end HalfSpaceKPZ.Polymer

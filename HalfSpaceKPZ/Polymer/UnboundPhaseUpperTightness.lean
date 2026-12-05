module

public import HalfSpaceKPZ.Polymer.UnboundPhaseFiniteGridLimit
public import HalfSpaceKPZ.Polymer.BulkTouchingRatio

/-! # Upper tightness from the stopped-window bridge domination -/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The integrated consequence of the stopped-domain Gibbs resampling
used in (3.8), on the law of the actual rescaled Robin height. -/
@[expose] def RobinUnboundStoppedBridgeDomination : Prop :=
  ∀ {b t x : ℝ}, 0 ≤ b → 1 ≤ t → 0 < x → ∀ (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0))
    (W : (NoiseTests → ℝ) → C(ℝ,ℝ)), Measurable W →
    (∀ᵐ ω ∂whiteNoiseLaw, ∀ y, W ω y = unboundWindowProfile ht R x y ω) →
    ∀ {r : ℝ≥0}, r ≤ 1/6 → ∀ {K : ℝ}, 2 ≤ K →
      let μ := whiteNoiseLaw.map W
      let A := unboundRightWindowHit r K
      let B := {f : C(ℝ,ℝ) | 2*K ≤ f 0}
      (∫⁻ f in A∩B, brownianPathLaw {p | ∀ y ≤ r, K ≤
        brownianBridgePath (unboundWindowStoppingPoint r K f).toNNReal (2*K) (-K) p y} ∂μ) ≤
        μ (A∩B∩unboundLeftWindowAbove r K)

/-- The finite-grid comparison for the actual rescaled Robin height.
For the upper-tail argument the right hit can use a strict threshold. -/
@[expose] def RobinUnboundFiniteGridDomination : Prop :=
  ∀ {b t x : ℝ}, 0 ≤ b → 1 ≤ t → 0 < x → ∀ (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0))
    (W : (NoiseTests → ℝ) → C(ℝ,ℝ)), Measurable W →
    (∀ᵐ ω ∂whiteNoiseLaw, ∀ y, W ω y = unboundWindowProfile ht R x y ω) →
    ∀ {r : ℝ≥0}, r ≤ 1/6 → ∀ {K : ℝ}, 2 ≤ K →
      FiniteUnboundWindowComparison (whiteNoiseLaw.map W) r K

private def RobinUnboundWindowTailEstimate : Prop :=
  ∀ {b t x : ℝ}, 0 ≤ b → 1 ≤ t → 0 < x → ∀ (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0))
    (W : (NoiseTests → ℝ) → C(ℝ,ℝ)), Measurable W →
    (∀ᵐ ω ∂whiteNoiseLaw, ∀ y, W ω y = unboundWindowProfile ht R x y ω) →
    ∀ {r : ℝ≥0}, r ≤ 1/6 → ∀ {K : ℝ}, 2 ≤ K → ∀ δ : ℝ≥0∞,
      let μ := whiteNoiseLaw.map W
      μ (unboundRightWindowStrictHit r K)ᶜ ≤ δ →
      μ (unboundLeftWindowAbove r K) ≤ δ →
      μ {f | 2*K < f 0} ≤ δ+2*δ

private theorem robinKernel_reparam {a b : ℝ} (h : a = b)
    (R : ContinuousSHEVersion (robinSHEKernelBound a) (Ici 0)) :
    (h ▸ R : ContinuousSHEVersion (robinSHEKernelBound b) (Ici 0)).kernel = R.kernel := by
  subst b
  rfl

private theorem robinWallUpperTightness_of_windowTailEstimate
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (hLaw : FullSHEAiryCrossoverLaw F)
    (hWall : ∀ {b t : ℝ}, 1 ≤ t → ∀ (ht : 0 < t) (R : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0)),
      Measurable (Function.uncurry R.kernel) → ∀ z ≥ 0, IntegratedRobinWallLaw ht R F z)
    (hEstimate : RobinUnboundWindowTailEstimate) : RobinWallUpperTightness := by
  unfold RobinWallUpperTightness
  intro u X a hu hX hU ha hScale hBound R mR δ hδ
  let p (n : ℕ) := (u n)^(1/3:ℝ)
  let x (n : ℕ) := X n/(u n)^(2/3:ℝ)
  let b (n : ℕ) := -a n
  have hp (n : ℕ) : 0 < p n := rpow_pos_of_pos (hu n) _
  have hx (n : ℕ) : 0 < x n := div_pos (hX n) (rpow_pos_of_pos (hu n) _)
  have hb (n : ℕ) : 0 ≤ b n := neg_nonneg.mpr (ha n)
  have hp₂ (n : ℕ) : (p n)^2 = (u n)^(2/3:ℝ) := by
    unfold p
    rw [← Real.rpow_natCast,← Real.rpow_mul (hu n).le]
    norm_num
  have hp₃ (n : ℕ) : (p n)^3 = u n := by
    unfold p
    rw [← Real.rpow_natCast,← Real.rpow_mul (hu n).le]
    norm_num
  have hXp (n : ℕ) : x n*(p n)^2 = X n := by
    unfold x
    rw [← hp₂,div_mul_cancel₀ _ (sq_pos_of_pos (hp n)).ne']
  let S (n : ℕ) : ContinuousSHEVersion (robinSHEKernelBound (-(b n))) (Ici 0) :=
    (show a n = -(b n) by simp [b]) ▸ R n
  have hReparam (n : ℕ) : (S n).kernel = (R n).kernel := robinKernel_reparam _ _
  have hS (n : ℕ) : Measurable (Function.uncurry (S n).kernel) := by rw [hReparam]; exact mR n
  obtain ⟨C,hC,hB⟩ := hBound
  have hGrowth : ∀ᶠ n in atTop, b n*p n ≤ C*x n := by
    filter_upwards [hB] with n hn
    have hQ : b n*u n/X n ≤ C := by
      simpa only [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (ha n) (hu n).le) (hX n).le),neg_div,neg_mul,b] using hn
    apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos (hp n))).mp
    calc
      _ = b n*u n := by rw [← hp₃]; ring
      _ ≤ C*X n := (div_le_iff₀ (hX n)).mp hQ
      _ = _ := by rw [mul_assoc,hXp]
  let r (n : ℕ) : ℝ≥0 := ⟨(sqrt (x n))⁻¹,(inv_pos.mpr (sqrt_pos_of_pos (hx n))).le⟩
  have hr : ∀ᶠ n in atTop, r n ≤ 1/6 := by
    have hR : Tendsto (fun n ↦ (r n:ℝ)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp hScale)
    filter_upwards [hR.eventually_lt_const (by norm_num : (0:ℝ) < 1/6)] with n hn
    exact_mod_cast hn.le
  choose W mW hW using fun n ↦ exists_unboundWindowProfile_path (hu n) (S n) (hS n) (x n)
  have hIntegrated (z : ℝ) (hz : 0 ≤ z) : ∀ᶠ n in atTop,
      IntegratedRobinWallLaw (hu n) (S n) F ((x n+z)*(p n)^2) ∧
      IntegratedRobinWallLaw (hu n) (S n) F ((x n+(z+(sqrt (x n))⁻¹))*(p n)^2) := by
    filter_upwards [hU.eventually_ge_atTop (1:ℝ)] with n hn
    exact ⟨hWall hn (hu n) (S n) (hS n) _ (mul_nonneg (add_nonneg (hx n).le hz) (sq_nonneg _)),
      hWall hn (hu n) (S n) (hS n) _
        (mul_nonneg (add_nonneg (hx n).le (add_nonneg hz (r n).property)) (sq_nonneg _))⟩
  let ε := δ/3
  have hε : 0 < ε := ENNReal.div_pos hδ.ne' (by norm_num)
  obtain ⟨M₀,_,hL⟩ := unboundWindow_extrema_of_integratedLaw hu hU hx hScale
    (Eventually.of_forall hb) hC hGrowth 0 S hS F mF hLaw (hIntegrated 0 le_rfl) hε
  obtain ⟨M₁,_,hR⟩ := unboundWindow_extrema_of_integratedLaw hu hU hx hScale
    (Eventually.of_forall hb) hC hGrowth 1 S hS F mF hLaw (hIntegrated 1 zero_le_one) hε
  let K := max 2 (max M₀ M₁+1)
  have hK : 2 ≤ K := le_max_left _ _
  have hK₀ : M₀ < K := lt_of_lt_of_le (by linarith [le_max_left M₀ M₁]) (le_max_right _ _)
  have hK₁ : M₁+1/2 < K := (by linarith [le_max_right M₀ M₁] : M₁+1/2 < max M₀ M₁+1).trans_le (le_max_right _ _)
  refine ⟨2*K,?_⟩
  filter_upwards [hU.eventually_ge_atTop 1,hr,hL,hR] with n hu₁ hrn hLn hRn
  let μ := whiteNoiseLaw.map (W n)
  let A := unboundRightWindowStrictHit (r n) K
  let L := unboundLeftWindowAbove (r n) K
  have mA : MeasurableSet A := (isOpen_unboundRightWindowStrictHit _ _).measurableSet
  have mL : MeasurableSet L := (isClosed_unboundLeftWindowAbove _ _).measurableSet
  have hA : 1-ε ≤ μ A := hRn.trans (by
    rw [Measure.map_apply (mW n) mA]
    apply measure_mono_ae
    filter_upwards [hW n] with ω hw hg
    have hc : IsCompact ((W n ω) '' Icc 1 (1+(r n:ℝ))) := isCompact_Icc.image (W n ω).continuous
    have hne : ((W n ω) '' Icc 1 (1+(r n:ℝ))).Nonempty :=
      (nonempty_Icc.mpr (le_add_of_nonneg_right (r n).property)).image (W n ω)
    obtain ⟨y,hy,hev⟩ := hc.sSup_mem hne
    have he : (fun y ↦ unboundWindowProfile (hu n) (S n) (x n) y ω) = ⇑(W n ω) := funext fun y ↦ (hw y).symm
    have hlo := hg.1
    change -M₁ ≤ sSup ((fun y ↦ unboundWindowProfile (hu n) (S n) (x n) y ω) '' Icc 1 (1+(r n:ℝ)))+1^2/2 at hlo
    rw [he,← hev] at hlo
    norm_num at hlo
    exact ⟨y,hy,by linarith⟩)
  have hLc : 1-ε ≤ μ Lᶜ := hLn.trans (by
    rw [Measure.map_apply (mW n) mL.compl]
    apply measure_mono_ae
    filter_upwards [hW n] with ω hw hg hbad
    have hc : IsCompact ((W n ω) '' Icc 0 (r n:ℝ)) := isCompact_Icc.image (W n ω).continuous
    have hne := (nonempty_Icc.mpr (r n).property).image (W n ω)
    obtain ⟨y,hy,hev⟩ := hc.sInf_mem hne
    have he : (fun y ↦ unboundWindowProfile (hu n) (S n) (x n) y ω) = ⇑(W n ω) := funext fun y ↦ (hw y).symm
    have hhi := hg.2
    change sInf ((fun y ↦ unboundWindowProfile (hu n) (S n) (x n) y ω) '' Icc 0 (0+(r n:ℝ)))+0^2/2 ≤ M₀ at hhi
    simp only [zero_add,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_div,add_zero,he,← hev] at hhi
    exact (not_lt_of_ge (hbad y hy)) (hhi.trans_lt hK₀))
  have hRight : μ Aᶜ ≤ ε := by
    rw [prob_compl_eq_one_sub mA]
    exact tsub_le_iff_tsub_le.mpr hA
  have hLeft : μ L ≤ ε := by
    rw [← compl_compl L,prob_compl_eq_one_sub mL.compl]
    exact tsub_le_iff_tsub_le.mpr hLc
  have hTail := hEstimate (hb n) hu₁ (hx n) (hu n) (S n) (W n) (mW n) (hW n) hrn hK ε hRight hLeft
  have hεδ : ε+2*ε = δ := calc
    _ = (1+2)*ε := by rw [add_mul,one_mul]
    _ = δ/3*3 := by rw [show (1:ℝ≥0∞)+2 = 3 by norm_num,mul_comm]
    _ = δ := ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  change whiteNoiseLaw {ω | _} ≤ δ
  apply le_trans _ (hTail.trans_eq hεδ)
  have mEvent : MeasurableSet {f : C(ℝ,ℝ) | 2*K < f 0} :=
    measurableSet_lt measurable_const (ContinuousMap.measurable_eval _)
  change _ ≤ (whiteNoiseLaw.map (W n)) _
  rw [Measure.map_apply (mW n) mEvent]
  apply measure_mono_ae
  filter_upwards [hW n] with ω hw hTailω
  let e : SHEEndpointDomain (Ici 0) := ⟨((0,0),(X n,u n)),le_rfl,(hX n).le,hu n⟩
  change 2*K < W n ω 0
  rw [hw]
  have hKo : stationaryRobinSHEKernel (hu n) (S n) 0 ((p n)^2*(x n+0)).toNNReal ω = (R n).kernel e ω := by
    rw [add_zero,mul_comm,hXp]
    rw [stationaryRobinSHEKernel,hReparam]
    have he : (⟨((0,0),(((X n).toNNReal : ℝ),u n)),le_rfl,(X n).toNNReal.property,hu n⟩ :
        SHEEndpointDomain (Ici 0)) = e := Subtype.ext (by
      change ((0,0),(((X n).toNNReal : ℝ),u n)) = ((0,0),(X n,u n))
      rw [Real.coe_toNNReal _ (hX n).le])
    rw [← he]
    rfl
  change 2*K < (log (stationaryRobinSHEKernel (hu n) (S n) 0 ((p n)^2*(x n+0)).toNNReal ω)+u n/24)/p n+
    (x n)^2/2+x n*0
  rw [hKo,mul_zero,add_zero]
  have hPen : (X n)^2/(2*u n) = p n*(x n)^2/2 := by
    rw [← hXp,← hp₃]
    field_simp [(hp n).ne']
  have hLog := log_lt_log (exp_pos _) (show exp (-(u n)/24+2*K*p n-(X n)^2/(2*u n)) <
      (R n).kernel e ω from hTailω)
  rw [log_exp,hPen] at hLog
  have hNorm : 2*K-(x n)^2/2 < (log ((R n).kernel e ω)+u n/24)/p n :=
    (lt_div_iff₀ (hp n)).mpr (by linarith)
  linarith

/-- Proposition 3.2 in the normalization used for bulk comparison,
given the stopped-window domination (3.8). -/
theorem robinWallUpperTightness_of_stoppedBridgeDomination
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (hLaw : FullSHEAiryCrossoverLaw F)
    (hWall : ∀ {b t : ℝ}, 1 ≤ t → ∀ (ht : 0 < t) (R : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0)),
      Measurable (Function.uncurry R.kernel) → ∀ z ≥ 0, IntegratedRobinWallLaw ht R F z)
    (hGibbs : RobinUnboundStoppedBridgeDomination) : RobinWallUpperTightness := by
  apply robinWallUpperTightness_of_windowTailEstimate F mF hLaw hWall
  intro b t x hb ht₁ hx ht R W mW hW r hr K hK δ μ hRight hLeft
  have hSub : unboundRightWindowStrictHit r K ⊆ unboundRightWindowHit r K := by
    rintro f ⟨y,hy,hf⟩
    exact ⟨y,hy,hf.le⟩
  have hGe := measure_unboundHeight_ge_of_stoppedBridge hr hK μ δ
    ((measure_mono (compl_subset_compl.mpr hSub)).trans hRight) hLeft
    (hGibbs hb ht₁ hx ht R W mW hW hr hK)
  have hStart : {f : C(ℝ,ℝ) | 2*K < f 0} ⊆ {f | 2*K ≤ f 0} := by
    intro f hf
    exact (show 2*K < f 0 from hf).le
  exact (measure_mono hStart).trans hGe

/-- The finite-grid route to Proposition 3.2 needs only the numerical
comparison and the continuous top path. -/
theorem robinWallUpperTightness_of_finiteGridDomination
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (hLaw : FullSHEAiryCrossoverLaw F)
    (hWall : ∀ {b t : ℝ}, 1 ≤ t → ∀ (ht : 0 < t) (R : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0)),
      Measurable (Function.uncurry R.kernel) → ∀ z ≥ 0, IntegratedRobinWallLaw ht R F z)
    (hGrid : RobinUnboundFiniteGridDomination) : RobinWallUpperTightness := by
  apply robinWallUpperTightness_of_windowTailEstimate F mF hLaw hWall
  intro b t x hb ht₁ hx ht R W mW hW r hr K hK δ μ hRight hLeft
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff mW.aemeasurable).mpr inferInstance
  exact measure_unboundHeight_ge_of_finiteComparison r.property δ
    (hGrid hb ht₁ hx ht R W mW hW hr hK) hRight hLeft

end HalfSpaceKPZ.Polymer

module

public import HalfSpaceKPZ.Polymer.UnboundPhaseIntegrated
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # The short windows in the unbound-phase comparison -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Bounds at the two integrated cutoffs control the two short-window
extrema. The exponential tilt suppresses the mass beyond the second cutoff. -/
theorem tiltedProfileTail_window_extrema_of_pair {p a z r M : ℝ}
    (hp : 1 ≤ p) (ha : 0 < a) (hr : 0 < r) (hM : 0 ≤ M) (V : ℝ → ℝ)
    (hV : ContinuousOn V (Icc z (z+r))) (hi : IntegrableOn (tiltedProfile p a z V) (Ioi z))
    (h₀ : 0 < tiltedProfileTail p a z V) (h₁ : 0 < tiltedProfileTail p a (z+r) V)
    (hU₀ : |log (tiltedProfileTail p a z V)/p+z^2/2| ≤ M)
    (hU₁ : |log (tiltedProfileTail p a (z+r) V)/p+(z+r)^2/2| ≤ M)
    (hStep : p*(2*M+z^2/2+1) ≤ a*r) :
    -M-1 ≤ sSup (V '' Icc z (z+r))+z^2/2 ∧ sInf (V '' Icc z (z+r))+z^2/2 ≤ M+1 := by
  let J := tiltedProfileTail p a z V
  let L := tiltedProfileTail p a (z+r) V
  let c := 1-exp (-a*r)
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 from two_pos)]
  have hδ : 1 ≤ a*r := by
    have h' : 1 ≤ 2*M+z^2/2+1 := by nlinarith [sq_nonneg z]
    have h : p ≤ p*(2*M+z^2/2+1) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h' hp₀.le
    exact hp.trans (h.trans hStep)
  have hc : (1/2:ℝ) ≤ c := by
    have h := exp_le_exp.mpr (show -a*r ≤ -log 2 by rw [neg_mul]; linarith)
    rw [exp_neg,exp_log two_pos] at h
    unfold c
    linarith
  have hc₀ : 0 < c := (by norm_num : (0:ℝ) < 1/2).trans_le hc
  have hc₁ : c ≤ 1 := sub_le_self _ (exp_nonneg _)
  have hLeft : (-M-z^2/2)*p ≤ log J := (le_div_iff₀ hp₀).mp (by linarith [(abs_le.mp hU₀).1])
  have hRight : log L ≤ (M-(z+r)^2/2)*p := (div_le_iff₀ hp₀).mp (by linarith [(abs_le.mp hU₁).2])
  have hDiff : log L-log J ≤ p*(2*M+z^2/2) := by
    have h := sub_le_sub hRight hLeft
    nlinarith [mul_nonneg hp₀.le (sq_nonneg (z+r))]
  have hHalf : exp (-a*r)*L ≤ J/2 := by
    have h := exp_le_exp.mpr (show -a*r+log L-log J ≤ -log 2 by
      rw [neg_mul]; linarith)
    rw [exp_sub,exp_add,exp_log h₁,exp_log h₀,exp_neg,exp_log two_pos] at h
    simpa only [div_eq_mul_inv,mul_comm J] using (div_le_iff₀ h₀).mp h
  obtain ⟨hInf,hSup⟩ := tiltedProfileTail_window_bounds hp₀ ha hr V hV hi
  have hLo : -1 ≤ log c/p := by
    apply (le_div_iff₀ hp₀).mpr
    have h := log_le_log (by norm_num : (0:ℝ) < 1/2) hc
    rw [one_div,log_inv] at h
    linarith
  have hHi : log (2*c)/p ≤ 1 := by
    apply (div_le_iff₀ hp₀).mpr
    have h := log_le_log (mul_pos two_pos hc₀) (show 2*c ≤ 2 by linarith)
    linarith
  change _ ≤ _ ∧ _ ≤ _
  exact ⟨by linarith [hSup hHalf,(abs_le.mp hU₀).1],by linarith [(abs_le.mp hU₀).2]⟩

private theorem exists_uniform_measure_abs_gt {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ}
    (h : TendstoInDistribution X atTop Y (fun _ ↦ μ) ν) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, μ {ω | M < |X n ω|} ≤ ε := by
  let P (n : ℕ) : ProbabilityMeasure ℝ := (μ.map (X n)).toProbabilityMeasure
  have hCompact := h.tendsto.isCompact_insert_range
  have hClosure : IsCompact (closure (range P)) :=
    hCompact.of_isClosed_subset isClosed_closure (closure_minimal (subset_insert _ _) hCompact.isClosed)
  obtain ⟨K,hK,hKT⟩ := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_of_isCompact_closure hClosure)) ε hε
  obtain ⟨A,hA⟩ := (hK.bddAbove_image continuous_abs.continuousOn : BddAbove (abs '' K))
  refine ⟨max 0 A,le_max_left _ _,fun n ↦ ?_⟩
  have hSub : {v : ℝ | max 0 A < |v|} ⊆ Kᶜ := fun v hv hk ↦
    (not_lt_of_ge ((hA (mem_image_of_mem abs hk)).trans (le_max_right _ _))) hv
  change μ (X n ⁻¹' {v | max 0 A < |v|}) ≤ ε
  rw [← Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n)
    (measurableSet_lt (measurable_const (a := max 0 A)) continuous_abs.measurable)]
  exact (measure_mono hSub).trans (hKT (P n) ⟨P n,mem_range_self n,rfl⟩)

/-- The rescaled Robin height in (3.2). -/
@[expose] def unboundWindowProfile {b t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0)) (x y : ℝ) (ω : NoiseTests → ℝ) : ℝ :=
  upperWindowProfile (t^(1/3:ℝ)) x (t/24)
    (fun u ↦ stationaryRobinSHEKernel ht R 0 u.toNNReal ω) y

theorem ae_continuous_unboundWindowProfile {b t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0)) (x : ℝ) :
    ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun y ↦ unboundWindowProfile ht R x y ω) := by
  filter_upwards [R.ae_continuous_and_holder,ContinuousSHEVersion.ae_pos_robin (-b) R] with ω hc hPos
  let p := t^(1/3:ℝ)
  let e (y : ℝ) : SHEEndpointDomain (Ici 0) :=
    ⟨((0,0),((p^2*(x+y)).toNNReal,t)),le_rfl,(p^2*(x+y)).toNNReal.property,ht⟩
  have he : Continuous e := by unfold e; fun_prop
  let K (y : ℝ) := R.kernel (e y) ω
  have hK : Continuous K := hc.1.comp he
  have hLog : Continuous (fun y ↦ log (K y)) := continuous_iff_continuousAt.mpr fun y ↦ by
    change ContinuousAt (log ∘ K) y
    exact (continuousAt_log (show K y ≠ 0 from (hPos (e y)).ne')).comp hK.continuousAt
  change Continuous (fun y ↦ (log (K y)+t/24)/p+x^2/2+x*y)
  fun_prop

private theorem ae_unboundWindowProfile_tail_data {b t x z : ℝ} (ht : 0 < t) (hx : 0 < x)
    (R : ContinuousSHEVersion (robinSHEKernelBound (-b)) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel)) (hz : 0 ≤ x+z) :
    let p := t^(1/3:ℝ)
    ∀ᵐ ω ∂whiteNoiseLaw,
      let V := fun y ↦ unboundWindowProfile ht R x y ω
      let J := tiltedProfileTail p (x*p) z V
      IntegrableOn (tiltedProfile p (x*p) z V) (Ioi z) ∧ 0 < J ∧
        log J/p+z^2/2 = unboundIntegratedHeight ht R x z ω := by
  let p := t^(1/3:ℝ)
  have hp : 0 < p := rpow_pos_of_pos ht _
  have hCut : 0 ≤ (x+z)*p^2 := mul_nonneg hz (sq_nonneg _)
  dsimp only
  filter_upwards [ae_integrableOn_robinWallTerminal ht R mR,ae_robinWallTail_pos ht R mR hCut,
    ContinuousSHEVersion.ae_pos_robin (-b) R] with ω hInt hTail hPos
  let Z (u : ℝ) := stationaryRobinSHEKernel ht R 0 u.toNNReal ω
  let V := upperWindowProfile p x (t/24) Z
  let W := robinWallTail ht R ((x+z)*p^2) ω
  have hZ (u : ℝ) : 0 < Z u := hPos ⟨((0,0),((u.toNNReal : ℝ),t)),le_rfl,u.toNNReal.property,ht⟩
  change IntegrableOn (tiltedProfile p (x*p) z V) (Ioi z) ∧ 0 < tiltedProfileTail p (x*p) z V ∧ _
  have hTran : IntegrableOn (fun y ↦ Z (p^2*(x+y))) (Ioi z) := by
    have he := (Homeomorph.addRight x).isClosedEmbedding.measurableEmbedding
    have hpre : (fun y : ℝ ↦ y+x) ⁻¹' Ioi (x+z) = Ioi z := by
      ext y
      simp only [mem_preimage, mem_Ioi]
      constructor <;> intro h <;> linarith
    have hScale : IntegrableOn (fun y ↦ Z (p^2*y)) (Ioi (x+z)) :=
      (integrableOn_Ioi_comp_mul_left_iff Z _ (sq_pos_of_pos hp)).mpr
        (hInt.mono_set (Ioi_subset_Ioi (by rwa [mul_comm])))
    have hShift := ((measurePreserving_add_right (volume : Measure ℝ) x).integrableOn_comp_preimage he).mpr hScale
    rw [hpre] at hShift
    change IntegrableOn (fun y ↦ Z (p^2*(y+x))) (Ioi z) at hShift
    simpa only [add_comm x] using hShift
  have hJ : tiltedProfileTail p (x*p) z V = ((x/p)*W)*exp (t/24+p*(x^2/2+x*z)) := by
    rw [tiltedProfileTail_eq_partitionTail hp z (t/24) Z (fun y _ ↦ hZ y)]
    change (x/p)*exp (t/24+p*(x^2/2+x*z))*robinWallTail ht R (p^2*(x+z)) ω = _
    rw [mul_comm (p^2),mul_right_comm]
  have hW : 0 < (x/p)*W := mul_pos (div_pos hx hp) hTail
  refine ⟨?_,hJ ▸ mul_pos hW (exp_pos _),?_⟩
  · have he : tiltedProfile p (x*p) z V =
        (fun y ↦ ((x*p)*exp (t/24+p*(x^2/2+x*z)))*Z (p^2*(x+y))) :=
      funext fun y ↦ tiltedProfile_eq_partition hp Z (hZ _)
    rw [he]
    exact hTran.const_mul _
  · change log (tiltedProfileTail p (x*p) z V)/p+z^2/2 = (log ((x/p)*W)+t/24)/p+(x+z)^2/2
    rw [hJ,log_mul hW.ne' (exp_ne_zero _),log_exp]
    field_simp [hp.ne']
    ring

/-- Lemma 3.3 under the finite-time crossover and integrated wall laws.
The two short-window inequalities hold together on a set of mass at least `1-ε`. -/
theorem unboundWindow_extrema_of_integratedLaw
    {t b x : ℕ → ℝ} (ht : ∀ n, 0 < t n) (hT : Tendsto t atTop atTop)
    (hx : ∀ n, 0 < x n) (hX : Tendsto x atTop atTop) (hb : ∀ᶠ n in atTop, 0 ≤ b n)
    {C : ℝ} (hC : C < 1) (hBound : ∀ᶠ n in atTop, b n*(t n)^(1/3:ℝ) ≤ C*x n) (z : ℝ)
    (R : ∀ n, ContinuousSHEVersion (robinSHEKernelBound (-(b n))) (Ici 0))
    (mR : ∀ n, Measurable (Function.uncurry (R n).kernel))
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (mF : Measurable (Function.uncurry F.kernel))
    (hLaw : FullSHEAiryCrossoverLaw F)
    (hIntegrated : ∀ᶠ n in atTop,
      IntegratedRobinWallLaw (ht n) (R n) F ((x n+z)*((t n)^(1/3:ℝ))^2) ∧
      IntegratedRobinWallLaw (ht n) (R n) F ((x n+(z+(sqrt (x n))⁻¹))*((t n)^(1/3:ℝ))^2))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop,
      let r := (sqrt (x n))⁻¹
      1-ε ≤ whiteNoiseLaw {ω |
        -M ≤ sSup ((fun y ↦ unboundWindowProfile (ht n) (R n) (x n) y ω) '' Icc z (z+r))+z^2/2 ∧
        sInf ((fun y ↦ unboundWindowProfile (ht n) (R n) (x n) y ω) '' Icc z (z+r))+z^2/2 ≤ M} := by
  let r (n : ℕ) := (sqrt (x n))⁻¹
  let p (n : ℕ) := (t n)^(1/3:ℝ)
  have hp (n : ℕ) : 0 < p n := rpow_pos_of_pos (ht n) _
  have hr (n : ℕ) : 0 < r n := inv_pos.mpr (sqrt_pos_of_pos (hx n))
  have hSqrt : Tendsto (fun n ↦ sqrt (x n)) atTop atTop := tendsto_sqrt_atTop.comp hX
  obtain ⟨A,hA⟩ := (tendsto_inv_atTop_zero.comp hSqrt).bddAbove_range
  have hZ : ∃ B : ℝ, ∀ n, |z+r n| ≤ B := by
    refine ⟨|z|+A,fun n ↦ (abs_add_le z (r n)).trans ?_⟩
    rw [abs_of_pos (hr n)]
    exact add_le_add_right (show r n ≤ A from hA (mem_range_self n)) _
  have h₀ := tendstoInDistribution_unboundIntegratedHeight (z := fun _ ↦ z) ht hT hx hX hb hC hBound
    ⟨|z|,fun _ ↦ le_rfl⟩ R mR F mF hLaw (hIntegrated.mono fun _ h ↦ h.1)
  have h₁ := tendstoInDistribution_unboundIntegratedHeight (z := fun n ↦ z+r n) ht hT hx hX hb hC hBound
    hZ R mR F mF hLaw (hIntegrated.mono fun _ h ↦ h.2)
  have hε' : 0 < ε/2 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨M₀,hM₀,hB₀⟩ := exists_uniform_measure_abs_gt h₀ hε'
  obtain ⟨M₁,hM₁,hB₁⟩ := exists_uniform_measure_abs_gt h₁ hε'
  let M := max M₀ M₁
  have hM : 0 ≤ M := hM₀.trans (le_max_left _ _)
  refine ⟨M+1,by positivity,?_⟩
  have hpT : Tendsto p atTop atTop := (tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp hT
  filter_upwards [hpT.eventually_ge_atTop 1,hX.eventually_ge_atTop (-z),
    hSqrt.eventually_ge_atTop (2*M+z^2/2+1)] with n hp₁ hXz hSize
  have hXR : x n*r n = sqrt (x n) := by
    unfold r
    calc
      _ = (sqrt (x n))^2*(sqrt (x n))⁻¹ := by rw [sq_sqrt (hx n).le]
      _ = _ := by rw [pow_two,mul_assoc,mul_inv_cancel₀ (sqrt_pos_of_pos (hx n)).ne',mul_one]
  have hStep : p n*(2*M+z^2/2+1) ≤ (x n*p n)*r n := by
    rw [mul_comm (x n),mul_assoc,hXR]
    exact mul_le_mul_of_nonneg_left hSize (hp n).le
  let U₀ := unboundIntegratedHeight (ht n) (R n) (x n) z
  let U₁ := unboundIntegratedHeight (ht n) (R n) (x n) (z+r n)
  let D := {ω | M < |U₀ ω|} ∪ {ω | M < |U₁ ω|}
  have hm : NullMeasurableSet D whiteNoiseLaw :=
    (nullMeasurableSet_lt aemeasurable_const (continuous_abs.measurable.comp_aemeasurable
      (h₀.forall_aemeasurable n))).union
      (nullMeasurableSet_lt aemeasurable_const (continuous_abs.measurable.comp_aemeasurable
        (h₁.forall_aemeasurable n)))
  have hSub₀ : {ω | M < |U₀ ω|} ⊆ {ω | M₀ < |U₀ ω|} := fun _ h ↦
    lt_of_le_of_lt (le_max_left M₀ M₁) h
  have hSub₁ : {ω | M < |U₁ ω|} ⊆ {ω | M₁ < |U₁ ω|} := fun _ h ↦
    lt_of_le_of_lt (le_max_right M₀ M₁) h
  have hD : whiteNoiseLaw D ≤ ε := calc
    _ ≤ whiteNoiseLaw {ω | M₀ < |U₀ ω|}+whiteNoiseLaw {ω | M₁ < |U₁ ω|} :=
      (measure_union_le _ _).trans (add_le_add (measure_mono hSub₀) (measure_mono hSub₁))
    _ ≤ ε/2+ε/2 := add_le_add (hB₀ n) (hB₁ n)
    _ = ε := ENNReal.add_halves _
  dsimp only
  refine (tsub_le_tsub_left hD 1).trans (le_of_eq (prob_compl_eq_one_sub₀ hm).symm) |>.trans ?_
  apply measure_mono_ae
  have hz₀ : 0 ≤ x n+z := by linarith
  have hz₁ : 0 ≤ x n+(z+r n) := by linarith [hr n]
  filter_upwards [ae_continuous_unboundWindowProfile (ht n) (R n) (x n),
    ae_unboundWindowProfile_tail_data (ht n) (hx n) (R n) (mR n) hz₀,
    ae_unboundWindowProfile_tail_data (ht n) (hx n) (R n) (mR n) hz₁] with ω hCont hJ hL hGood
  let V (y : ℝ) := unboundWindowProfile (ht n) (R n) (x n) y ω
  obtain ⟨hi,hJ₀,hJu⟩ := hJ
  obtain ⟨_,hL₀,hLu⟩ := hL
  have hGood₀ : |U₀ ω| ≤ M := le_of_not_gt fun h ↦ hGood (Or.inl h)
  have hGood₁ : |U₁ ω| ≤ M := le_of_not_gt fun h ↦ hGood (Or.inr h)
  have hExt := tiltedProfileTail_window_extrema_of_pair hp₁ (mul_pos (hx n) (hp n)) (hr n) hM V
    hCont.continuousOn hi hJ₀ hL₀ (by rw [hJu]; exact hGood₀) (by rw [hLu]; exact hGood₁) hStep
  exact ⟨by linarith [hExt.1],hExt.2⟩

end HalfSpaceKPZ.Polymer

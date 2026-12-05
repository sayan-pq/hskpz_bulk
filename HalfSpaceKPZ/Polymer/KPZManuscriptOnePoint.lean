module

public import HalfSpaceKPZ.Polymer.KPZBlueprintTheorems
public import HalfSpaceKPZ.Polymer.ACQBackwardFredholmEquality
public import HalfSpaceKPZ.Polymer.HalfBrownianTightness
public import HalfSpaceKPZ.Polymer.BoundPhaseIntegrated
public import HalfSpaceKPZ.Polymer.CompactOpenDistribution

/-! # The one-point results in Section 3 -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Proposition 3.2 from the checked one-point laws and finite-grid domination. -/
theorem robinWallUpperTightness : RobinWallUpperTightness := by
  obtain ⟨F,mF,_,_⟩ := nonempty_continuousSHEVersion_full.some.exists_jointlyMeasurable
  exact robinWallUpperTightness_of_crossoverLaw F mF (fullSHEAiryCrossoverLaw F)

private theorem real_atTop_tail_of_sequential {P : ℝ → Ioi (0:ℝ) → Prop}
    (hMono : ∀ t, Monotone (fun M ↦ P M t))
    (hSeq : ∀ s : ℕ → Ioi (0:ℝ), Tendsto s atTop atTop → ∃ M : ℝ, ∀ᶠ n in atTop, P M (s n)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t in atTop, P M t := by
  by_contra! h
  have hFail (n : ℕ) : ∃ t : Ioi (0:ℝ), (n:ℝ)+1 ≤ (t:ℝ) ∧ ¬ P n t := by
    let t₀ : Ioi (0:ℝ) := ⟨(n:ℝ)+1,show (0:ℝ) < (n:ℝ)+1 by positivity⟩
    exact (frequently_atTop.mp (h n (Nat.cast_nonneg n))) t₀
  choose s hs hbad using hFail
  have hsTop : Tendsto (fun n ↦ (s n:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (le_add_of_nonneg_right zero_le_one).trans (hs n))
      tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := hSeq s (tendsto_Ioi_atTop.mpr hsTop)
  obtain ⟨n,hn,hNM⟩ := (hM.and ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop M)).exists
  exact hbad n (hMono _ hNM hn)

/-- Proposition 3.2 for the physical height at real times, with the
positive scaled displacement and the boundary parameter of Assumption 3.1. -/
theorem robinWallUpperTightness_atTop_manuscript
    (b x : Ioi (0:ℝ) → ℝ) (hx : ∀ t, 0 < x t) (hX : Tendsto x atTop atTop)
    (hb : ∀ t, 0 ≤ b t) {C : ℝ} (hC : C < 1)
    (hBound : ∀ᶠ t : Ioi (0:ℝ) in atTop, b t*(t:ℝ)^(1/3:ℝ) ≤ C*x t)
    (R : ∀ t, ContinuousSHEVersion (robinSHEKernelBound (-(b t))) (Ici 0))
    (mR : ∀ t, Measurable (Function.uncurry (R t).kernel)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t : Ioi (0:ℝ) in atTop,
      let y := x t*(t:ℝ)^(2/3:ℝ)
      let e : SHEEndpointDomain (Ici (0:ℝ)) :=
        ⟨((0,0),(y,t)),le_rfl,mul_nonneg (hx t).le (rpow_nonneg t.property.le _),t.property⟩
      1-ε ≤ whiteNoiseLaw {ω |
        log ((R t).kernel e ω)+(t:ℝ)/24+(x t)^2*(t:ℝ)^(1/3:ℝ)/2 ≤ M*(t:ℝ)^(1/3:ℝ)} := by
  let H (t : Ioi (0:ℝ)) (ω : NoiseTests → ℝ) :=
    let y := x t*(t:ℝ)^(2/3:ℝ)
    let e : SHEEndpointDomain (Ici (0:ℝ)) :=
      ⟨((0,0),(y,t)),le_rfl,mul_nonneg (hx t).le (rpow_nonneg t.property.le _),t.property⟩
    log ((R t).kernel e ω)+(t:ℝ)/24+(x t)^2*(t:ℝ)^(1/3:ℝ)/2
  change ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t : Ioi (0:ℝ) in atTop,
    1-ε ≤ whiteNoiseLaw {ω | H t ω ≤ M*(t:ℝ)^(1/3:ℝ)}
  apply real_atTop_tail_of_sequential
  · intro t M M' hM h
    exact h.trans (measure_mono fun _ hw ↦ hw.trans
      (mul_le_mul_of_nonneg_right hM (rpow_nonneg t.property.le _)))
  · intro s hs
    let u (n : ℕ) := (s n:ℝ)
    let y (n : ℕ) := x (s n)*(u n)^(2/3:ℝ)
    have hu (n : ℕ) : 0 < u n := (s n).property
    have hy (n : ℕ) : 0 < y n := mul_pos (hx (s n)) (rpow_pos_of_pos (hu n) _)
    have hP (n : ℕ) : (u n)^(2/3:ℝ)*(u n)^(1/3:ℝ) = u n := by
      rw [← rpow_add (hu n),show (2/3:ℝ)+1/3 = 1 by norm_num,rpow_one]
    have hX' : Tendsto (fun n ↦ y n/(u n)^(2/3:ℝ)) atTop atTop := by
      refine (hX.comp hs).congr fun n ↦ ?_
      exact (mul_div_cancel_right₀ _ (rpow_pos_of_pos (hu n) _).ne').symm
    have hB : ∀ᶠ n in atTop, |-(b (s n))*u n/y n| ≤ C := by
      filter_upwards [hs.eventually hBound] with n hn
      rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hb _)) (hu n).le) (hy n).le)]
      rw [show -(-b (s n)*u n/y n) = b (s n)*u n/y n by ring]
      apply (div_le_iff₀ (hy n)).2
      change b (s n)*(u n)^(1/3:ℝ) ≤ _ at hn
      calc
        _ = (b (s n)*(u n)^(1/3:ℝ))*(u n)^(2/3:ℝ) := by
          rw [mul_assoc,mul_comm ((u n)^(1/3:ℝ)),hP n]
        _ ≤ (C*x (s n))*(u n)^(2/3:ℝ) := mul_le_mul_of_nonneg_right hn (rpow_nonneg (hu n).le _)
        _ = _ := by ring
    obtain ⟨M,hM⟩ := robinWallUpperTightness u y (fun n ↦ -(b (s n))) hu hy
      (tendsto_Ioi_atTop.mp hs) (fun n ↦ neg_nonpos.mpr (hb _)) hX' ⟨C,hC,hB⟩
      (fun n ↦ R (s n)) (fun n ↦ mR (s n)) ε hε
    refine ⟨M,?_⟩
    filter_upwards [hM] with n hn
    let e : SHEEndpointDomain (Ici (0:ℝ)) := ⟨((0,0),(y n,u n)),le_rfl,(hy n).le,hu n⟩
    have he : (y n)^2/(2*u n) = (x (s n))^2*(u n)^(1/3:ℝ)/2 := by
      have hr : ((u n)^(2/3:ℝ))^2 = (u n)^(2/3:ℝ)*((u n)^(1/3:ℝ)*(u n)^(1/3:ℝ)) := by
        rw [pow_two]
        congr 1
        rw [← rpow_add (hu n)]
        norm_num
      calc
        _ = (x (s n))^2*((u n)^(2/3:ℝ)*(u n)^(1/3:ℝ))*(u n)^(1/3:ℝ)/(2*u n) := by
          unfold y
          rw [mul_pow,hr]
          ring
        _ = _ := by rw [hP n]; field_simp [(hu n).ne']
    have hOrd : ∀ᵐ ω ∂whiteNoiseLaw, 0 < (R (s n)).kernel e ω :=
      ((R (s n)).ae_pos_robin _).mono fun _ h ↦ h e
    let A := {ω | H (s n) ω ≤ M*((s n:ℝ)^(1/3:ℝ))}
    let B := {ω | exp (-u n/24+M*(u n)^(1/3:ℝ)-(y n)^2/(2*u n)) < (R (s n)).kernel e ω}
    have mB : MeasurableSet B := measurableSet_lt measurable_const
      ((mR (s n)).comp (measurable_const.prodMk measurable_id))
    have hAB : A =ᵐ[whiteNoiseLaw] Bᶜ := by
      filter_upwards [hOrd] with ω hp
      change (_ ≤ _) ↔ (¬ _ < _)
      rw [not_lt,← log_le_log_iff hp (exp_pos _),log_exp,he]
      change (log ((R (s n)).kernel e ω)+u n/24+(x (s n))^2*(u n)^(1/3:ℝ)/2 ≤ _) ↔ _
      constructor <;> intro h <;> linarith only [h]
    change 1-ε ≤ whiteNoiseLaw A
    rw [measure_congr hAB,prob_compl_eq_one_sub mB]
    exact tsub_le_tsub_left hn _

private theorem eventually_integrated_cutoff_nonneg {x z : ℕ → ℝ}
    (hx : Tendsto x atTop atTop) (hz : ∃ M : ℝ, ∀ n, |z n| ≤ M) :
    ∀ᶠ n in atTop, 0 ≤ x n+z n := by
  obtain ⟨M,hM⟩ := hz
  filter_upwards [hx.eventually_ge_atTop M] with n hn
  linarith only [hn,(abs_le.mp (hM n)).1]

/-- Lemma 3.4 for observation times tending to infinity. -/
theorem tendstoInDistribution_unboundIntegratedHeight_manuscript
    (b x z : Ioi (0:ℝ) → ℝ) (hx : ∀ t, 0 < x t)
    (hX : Tendsto x atTop atTop) (hb : ∀ᶠ t in atTop, 0 ≤ b t)
    {C : ℝ} (hC : C < 1) (hBound : ∀ᶠ t : Ioi (0:ℝ) in atTop, b t*(t:ℝ)^(1/3:ℝ) ≤ C*x t)
    (hz : ∃ M : ℝ, ∀ t, |z t| ≤ M)
    (R : ∀ t, ContinuousSHEVersion (robinSHEKernelBound (-(b t))) (Ici 0))
    (mR : ∀ t, Measurable (Function.uncurry (R t).kernel)) :
    TendstoInDistribution (fun t ↦ unboundIntegratedHeight t.property (R t) (x t) (z t)) atTop
      (fun s : ℝ ↦ s/(2:ℝ)^(1/3:ℝ)) (fun _ ↦ whiteNoiseLaw) gueTracyWidomMeasure := by
  obtain ⟨F,mF,_,_⟩ := nonempty_continuousSHEVersion_full.some.exists_jointlyMeasurable
  apply tendstoInDistribution_of_sequences
  · intro t
    unfold unboundIntegratedHeight
    have m := measurable_robinWallTail t.property (R t) (mR t)
      ((x t+z t)*((t:ℝ)^(1/3:ℝ))^2)
    fun_prop
  · fun_prop
  · intro s hs
    let : ∀ n : ℕ, IsProbabilityMeasure (((fun _ : Ioi (0:ℝ) ↦ whiteNoiseLaw) ∘ s) n) :=
      fun _ ↦ inferInstanceAs (IsProbabilityMeasure whiteNoiseLaw)
    have hTime : Tendsto (fun n ↦ ((s n : Ioi (0:ℝ)):ℝ)) atTop atTop :=
      tendsto_Ioi_atTop.mp hs
    have hZ : ∃ M : ℝ, ∀ n, |z (s n)| ≤ M := by
      obtain ⟨M,hM⟩ := hz
      exact ⟨M,fun n ↦ hM (s n)⟩
    change TendstoInDistribution (fun n ↦ unboundIntegratedHeight (s n).property (R (s n)) (x (s n)) (z (s n))) _ _ _ _
    refine tendstoInDistribution_unboundIntegratedHeight (fun n ↦ (s n).property) hTime
      (fun n ↦ hx (s n)) (hX.comp hs) (hs.eventually hb) hC (hs.eventually hBound) hZ
      (fun n ↦ R (s n)) (fun n ↦ mR (s n)) F mF (fullSHEAiryCrossoverLaw F) ?_
    filter_upwards [eventually_integrated_cutoff_nonneg (hX.comp hs) hZ] with n hn
    exact integratedRobinWallLaw (s n).property (mul_nonneg hn (sq_nonneg _)) (R (s n)) F

/-- The estimates of Lemma 3.3 along any sequence of observation times. -/
theorem unboundWindow_extrema_manuscript
    {t b x : ℕ → ℝ} (ht : ∀ n, 0 < t n) (hT : Tendsto t atTop atTop)
    (hx : ∀ n, 0 < x n) (hX : Tendsto x atTop atTop) (hb : ∀ᶠ n in atTop, 0 ≤ b n)
    {C : ℝ} (hC : C < 1) (hBound : ∀ᶠ n in atTop, b n*(t n)^(1/3:ℝ) ≤ C*x n) (z : ℝ)
    (R : ∀ n, ContinuousSHEVersion (robinSHEKernelBound (-(b n))) (Ici 0))
    (mR : ∀ n, Measurable (Function.uncurry (R n).kernel)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop,
      let r := (sqrt (x n))⁻¹
      1-ε ≤ whiteNoiseLaw {ω |
        -M ≤ sSup ((fun y ↦ unboundWindowProfile (ht n) (R n) (x n) y ω) '' Icc z (z+r))+z^2/2 ∧
        sInf ((fun y ↦ unboundWindowProfile (ht n) (R n) (x n) y ω) '' Icc z (z+r))+z^2/2 ≤ M} := by
  obtain ⟨F,mF,_,_⟩ := nonempty_continuousSHEVersion_full.some.exists_jointlyMeasurable
  apply unboundWindow_extrema_of_integratedLaw ht hT hx hX hb hC hBound z R mR F mF
    (fullSHEAiryCrossoverLaw F) _ hε
  filter_upwards [hX.eventually_ge_atTop (-z)] with n hn
  have hCut : 0 ≤ x n+z := by linarith
  have hR : 0 ≤ (sqrt (x n))⁻¹ := by positivity
  exact ⟨integratedRobinWallLaw (ht n) (mul_nonneg hCut (sq_nonneg _)) (R n) F,
    integratedRobinWallLaw (ht n) (mul_nonneg (by linarith only [hCut,hR]) (sq_nonneg _)) (R n) F⟩

/-- Lemma 3.3 with one bound for all sufficiently large real times. -/
theorem unboundWindow_extrema_atTop_manuscript
    (b x : Ioi (0:ℝ) → ℝ) (hx : ∀ t, 0 < x t) (hX : Tendsto x atTop atTop)
    (hb : ∀ᶠ t in atTop, 0 ≤ b t)
    {C : ℝ} (hC : C < 1) (hBound : ∀ᶠ t : Ioi (0:ℝ) in atTop, b t*(t:ℝ)^(1/3:ℝ) ≤ C*x t)
    (z : ℝ)
    (R : ∀ t, ContinuousSHEVersion (robinSHEKernelBound (-(b t))) (Ici 0))
    (mR : ∀ t, Measurable (Function.uncurry (R t).kernel)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t : Ioi (0:ℝ) in atTop,
      let r := (sqrt (x t))⁻¹
      1-ε ≤ whiteNoiseLaw {ω |
        -M ≤ sSup ((fun y ↦ unboundWindowProfile t.property (R t) (x t) y ω) '' Icc z (z+r))+z^2/2 ∧
        sInf ((fun y ↦ unboundWindowProfile t.property (R t) (x t) y ω) '' Icc z (z+r))+z^2/2 ≤ M} := by
  let G (M : ℝ) (t : Ioi (0:ℝ)) := {ω |
    -M ≤ sSup ((fun y ↦ unboundWindowProfile t.property (R t) (x t) y ω) '' Icc z (z+(sqrt (x t))⁻¹))+z^2/2 ∧
    sInf ((fun y ↦ unboundWindowProfile t.property (R t) (x t) y ω) '' Icc z (z+(sqrt (x t))⁻¹))+z^2/2 ≤ M}
  change ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t in atTop, 1-ε ≤ whiteNoiseLaw (G M t)
  by_contra! h
  have hFail (n : ℕ) :
      ∃ t : Ioi (0:ℝ), (n:ℝ)+1 ≤ (t:ℝ) ∧ whiteNoiseLaw (G n t) < 1-ε := by
    have hn := h (n:ℝ) (Nat.cast_nonneg n)
    let t₀ : Ioi (0:ℝ) := ⟨(n:ℝ)+1,show (0:ℝ) < (n:ℝ)+1 by positivity⟩
    exact (frequently_atTop.mp hn) t₀
  choose s hs hbad using hFail
  have hsTop : Tendsto (fun n ↦ (s n:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (le_add_of_nonneg_right zero_le_one).trans (hs n))
      tendsto_natCast_atTop_atTop
  have hS : Tendsto s atTop atTop := tendsto_Ioi_atTop.mpr hsTop
  obtain ⟨M,_,hM⟩ := unboundWindow_extrema_manuscript (fun n ↦ (s n).property) hsTop
    (fun n ↦ hx (s n)) (hX.comp hS) (hS.eventually hb) hC (hS.eventually hBound) z
    (fun n ↦ R (s n)) (fun n ↦ mR (s n)) hε
  have h' : ∀ᶠ n : ℕ in atTop, 1-ε ≤ whiteNoiseLaw (G M (s n)) := hM
  have hN := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop M
  obtain ⟨n,hn,hNM⟩ := (h'.and hN).exists
  apply (hbad n).not_ge
  refine hn.trans (measure_mono fun ω hω ↦ ?_)
  exact ⟨(neg_le_neg hNM).trans hω.1,hω.2.trans hNM⟩

/-- Proposition 3.5 at real observation times. The integrated wall law
and half-Brownian tightness are supplied by the existing proofs. -/
theorem tendstoInDistribution_boundPhase_manuscript
    (b : Ioi (0:ℝ) → ℝ) (x : Ioi (0:ℝ) → ℝ≥0) (hx : Tendsto x atTop atTop)
    (hb : ∀ᶠ t in atTop, 0 < b t)
    (hbt : Tendsto (fun t : Ioi (0:ℝ) ↦ b t*(t:ℝ)^(1/3:ℝ)) atTop atTop)
    {η : ℝ} (hη : 0 < η) (hgap : ∀ᶠ t : Ioi (0:ℝ) in atTop,
      η*(b t*(t:ℝ)) ≤ b t*(t:ℝ)-(x t:ℝ))
    (R : ∀ t, ContinuousSHEVersion (robinSHEKernelBound (-b t)) (Ici 0))
    (mR : ∀ t, Measurable (Function.uncurry (R t).kernel)) :
    TendstoInDistribution
      (fun t ω ↦ boundPhaseNormalize (b t) t (x t)
        (log (stationaryRobinSHEKernel t.property (R t) 0 (x t) ω)))
      atTop id (fun _ ↦ whiteNoiseLaw) (gaussianReal 0 1) := by
  obtain ⟨F,mF,_,_⟩ := nonempty_continuousSHEVersion_full.some.exists_jointlyMeasurable
  apply tendstoInDistribution_of_sequences
  · intro t
    have mm : Measurable (stationaryRobinSHEKernel t.property (R t) 0 (x t)) :=
      (mR t).comp (measurable_const.prodMk measurable_id)
    unfold boundPhaseNormalize
    fun_prop
  · exact measurable_id.aemeasurable
  · intro s hs
    let : ∀ n : ℕ, IsProbabilityMeasure (((fun _ : Ioi (0:ℝ) ↦ whiteNoiseLaw) ∘ s) n) :=
      fun _ ↦ inferInstanceAs (IsProbabilityMeasure whiteNoiseLaw)
    have hTime : Tendsto (fun n ↦ ((s n : Ioi (0:ℝ)):ℝ)) atTop atTop :=
      tendsto_Ioi_atTop.mp hs
    change TendstoInDistribution (fun n ω ↦ boundPhaseNormalize (b (s n)) (s n) (x (s n))
      (log (stationaryRobinSHEKernel (s n).property (R (s n)) 0 (x (s n)) ω))) _ _ _ _
    exact tendstoInDistribution_boundPhase_of_wallLaw_and_tightness (b ∘ s) _ (x ∘ s)
      (fun n ↦ (s n).property) hTime (hx.comp hs) (hs.eventually hb) (hbt.comp hs) hη (hs.eventually hgap)
      (fun n ↦ R (s n)) (fun n ↦ mR (s n))
      (fun n ↦ (R (s n)).ae_continuous_and_holder.mono fun _ h ↦ h.1) (fun _ ↦ F) (fun _ ↦ mF)
      (Eventually.of_forall fun n z hz ↦ integratedRobinWallLaw (s n).property hz (R (s n)) F)
      (isTightMeasureSet_halfBrownianHeightScale_of_crossoverLaw _ _ hTime F mF (fullSHEAiryCrossoverLaw F))

end HalfSpaceKPZ.Polymer

module

public import HalfSpaceKPZ.Polymer.MatsumotoYorUniformLikelihood
public import HalfSpaceKPZ.Polymer.MatsumotoYorBrownianHolder
public import HalfSpaceKPZ.Probability.BalancedDensityLimit

/-! # Brownian quasi-invariance and the actual OY rank-two full-past filter -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Topology Classical

namespace HalfSpaceKPZ.Polymer

private def readoutGuard (c : ℝ) (z : MatsumotoYorPathReadout) : ℝ≥0∞ :=
  ENNReal.ofReal (min 1 (max 0 (1-c*z.2.1)))

private theorem continuous_readoutGuard (c : ℝ) : Continuous (readoutGuard c) := by
  unfold readoutGuard
  exact ENNReal.continuous_ofReal.comp (by fun_prop)

private theorem readoutGuard_le_one (c : ℝ) (z : MatsumotoYorPathReadout) : readoutGuard c z ≤ 1 := by
  unfold readoutGuard
  rw [←ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (min_le_left _ _)

private theorem readoutGuard_pos (c : ℝ) (z : MatsumotoYorPathReadout)
    (hz : 0 < 1-c*z.2.1) : 0 < readoutGuard c z :=
  ENNReal.ofReal_pos.mpr (lt_min one_pos (hz.trans_le (le_max_right _ _)))

private theorem readoutGuard_eq_zero (c : ℝ) (z : MatsumotoYorPathReadout)
    (hz : ¬ 0 < 1-c*z.2.1) : readoutGuard c z = 0 := by
  unfold readoutGuard
  rw [max_eq_left (le_of_not_gt hz),min_eq_right zero_le_one,ENNReal.ofReal_zero]

private theorem add_one_ne_zero_ennreal (a : ℝ≥0∞) : 1+a ≠ 0 :=
  ((show (0:ℝ≥0∞) < 1 by simp).trans_le le_self_add).ne'

private theorem ennreal_div_add_one_le (a b : ℝ≥0∞) : a/(1+b) ≤ a := by
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_right' (ENNReal.inv_le_one.mpr le_self_add)

private theorem ennreal_mul_div_add_one_le (a b : ℝ≥0∞) : b*(a/(1+b)) ≤ a := by
  rw [div_eq_mul_inv,mul_comm a,←mul_assoc]
  have hb : b*(1+b)⁻¹ ≤ 1 := (mul_le_mul' (le_add_self : b ≤ 1+b) le_rfl).trans (ENNReal.mul_inv_le_one _)
  exact (mul_le_mul' hb (le_refl a)).trans_eq (one_mul a)

private theorem matsumotoYorReadoutLikelihood_ne_top (c : ℝ) (z : MatsumotoYorPathReadout) :
    matsumotoYorReadoutLikelihood c z ≠ ∞ := by
  unfold matsumotoYorReadoutLikelihood
  dsimp only
  split_ifs <;> simp

private theorem ae_matsumotoYorBrownianLaw_zero :
    ∀ᵐ p : C(ℝ≥0,ℝ) ∂matsumotoYorBrownianLaw, p 0 = 0 := by
  rw [←map_brownianPathLaw_halfTime_eq_matsumotoYorBrownianLaw]
  let E (p : C(ℝ≥0,ℝ)) := p.comp ⟨fun t ↦ t/2,continuous_id.div_const 2⟩
  have mE : Measurable E := ContinuousMap.measurable_iff_eval.mpr
    fun _ ↦ ContinuousMap.measurable_eval _
  change ∀ᵐ p ∂brownianPathLaw.map E, p 0 = 0
  rw [ae_map_iff mE.aemeasurable (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const)]
  exact (isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.eval_zero_ae_eq_zero).mono
    fun p hp ↦ by
      change p ((0:ℝ≥0)/2) = 0
      simpa only [zero_div] using hp

private theorem matsumotoYorReadoutDomain_shift_pos {T : ℝ≥0} (c : ℝ) (hc : 0 ≤ c) (p : C(ℝ≥0,ℝ)) :
    0 < 1-c*(matsumotoYorPathReadout T (matsumotoYorStop T (matsumotoYorShift c hc p))).2.1 := by
  let A := matsumotoYorPrimitive p T
  have hA : 0 < 1+c*A := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg hc (matsumotoYorPrimitive_nonneg p T.coe_nonneg))
  change 0 < 1-c*matsumotoYorPrimitive (matsumotoYorStop T (matsumotoYorShift c hc p)) T
  rw [matsumotoYorPrimitive_stop_end, matsumotoYorPrimitive_shift c hc p T.coe_nonneg]
  change 0 < 1-c*(A/(1+c*A))
  rw [show 1-c*(A/(1+c*A)) = (1+c*A)⁻¹ by field_simp; ring]
  exact inv_pos.mpr hA

private theorem lintegral_matsumotoYor_uniform_shift {T : ℝ≥0} (hT : 0 < T) (n : ℕ) (c : ℝ)
    (hc : 0 ≤ c) {f : (Fin (n+1) → ℝ) → ℝ≥0∞} (mf : Measurable f) :
    let d := fun _ : ℕ ↦ matsumotoYorUniformMesh T n
    let V := matsumotoYorUniformValues T n
    (∫⁻ p, f (matsumotoYorMidpointVectorShift d c (V p)) ∂matsumotoYorBrownianLaw) =
      ∫⁻ p, matsumotoYorMidpointLikelihood d c (V p) * f (V p) ∂matsumotoYorBrownianLaw := by
  intro d V
  let τ (i : Fin (n+2)) := matsumotoYorUniformGrid T n i.val
  have hτ := strictMono_matsumotoYorUniformGrid hT n
  have hd (i : Fin (n+1)) : d i.val = ((τ i.succ-τ i.castSucc : ℝ≥0):ℝ) := by
    rw [NNReal.coe_sub (hτ Fin.castSucc_lt_succ).le]
    exact (matsumotoYorUniformGrid_step T n i.isLt).symm
  exact lintegral_matsumotoYorMidpointFiniteLaw τ hτ (matsumotoYorUniformGrid_zero T n)
    d (fun _ ↦ div_nonneg T.coe_nonneg (by positivity)) hd c hc mf

/-- The adapted Matsumoto–Yor shift has the exact terminal likelihood
on the complete stopped Brownian path. -/
theorem matsumotoYorAdaptedQuasiInvariance : MatsumotoYorAdaptedQuasiInvariance := by
  intro t ht c hc
  let T := t.toNNReal
  have hT : 0 < T := Real.toNNReal_pos.mpr ht
  let M := matsumotoYorBrownianLaw
  let S := matsumotoYorStop T
  let D := matsumotoYorShift c hc.le
  let E := matsumotoYorPathReadout T
  let F (p : C(ℝ≥0,ℝ)) := E (S (D p))
  let G (p : C(ℝ≥0,ℝ)) := E (S p)
  let d (n : ℕ) := fun _ : ℕ ↦ matsumotoYorUniformMesh T n
  let V (n : ℕ) := matsumotoYorUniformValues T n
  let U (n : ℕ) := matsumotoYorUniformReadout T n
  let B (n : ℕ) := matsumotoYorMidpointVectorShift (n := n+1) (d n) c
  let Fₙ (n : ℕ) (p : C(ℝ≥0,ℝ)) := U n (B n (V n p))
  let Gₙ (n : ℕ) (p : C(ℝ≥0,ℝ)) := U n (V n p)
  let R := matsumotoYorReadoutLikelihood c
  let Rₙ (n : ℕ) := matsumotoYorMidpointLikelihood (n := n+1) (d n) c
  let g := readoutGuard c
  let a (z : MatsumotoYorPathReadout) := g z/(1+R z)
  let b (n : ℕ) (v : Fin (n+1) → ℝ) := g (U n v)/(1+Rₙ n v)
  let pₙ (n : ℕ) (p : C(ℝ≥0,ℝ)) := b n (B n (V n p))
  let qₙ (n : ℕ) (p : C(ℝ≥0,ℝ)) := Rₙ n (V n p)*b n (V n p)
  have mS := measurable_matsumotoYorStop T
  have mD := measurable_matsumotoYorShift c hc.le
  have mE := measurable_matsumotoYorPathReadout T
  have mF : Measurable F := mE.comp (mS.comp mD)
  have mG : Measurable G := mE.comp mS
  have mV := measurable_matsumotoYorUniformValues T
  have mU := measurable_matsumotoYorUniformReadout T
  have mB (n : ℕ) : Measurable (B n) := measurable_matsumotoYorMidpointVectorShift _ _
  have mFn (n : ℕ) : Measurable (Fₙ n) := (mU n).comp ((mB n).comp (mV n))
  have mGn (n : ℕ) : Measurable (Gₙ n) := (mU n).comp (mV n)
  have mR := measurable_matsumotoYorReadoutLikelihood c
  have mRn (n : ℕ) : Measurable (Rₙ n) := measurable_matsumotoYorMidpointLikelihood _ _
  have mg := (continuous_readoutGuard c).measurable
  have ma : Measurable a := mg.div (mR.const_add 1)
  have mb (n : ℕ) : Measurable (b n) := (mg.comp (mU n)).div ((mRn n).const_add 1)
  have mp (n : ℕ) : Measurable (pₙ n) := (mb n).comp ((mB n).comp (mV n))
  have mq (n : ℕ) : Measurable (qₙ n) := ((mRn n).comp (mV n)).mul ((mb n).comp (mV n))
  have hGb (z : MatsumotoYorPathReadout) : g z ≤ 1 := readoutGuard_le_one c z
  have hpB (n : ℕ) (p : C(ℝ≥0,ℝ)) : pₙ n p ≤ 1 :=
    (ennreal_div_add_one_le _ _).trans (hGb _)
  have hqb (n : ℕ) (p : C(ℝ≥0,ℝ)) : qₙ n p ≤ g (Gₙ n p) :=
    ennreal_mul_div_add_one_le _ _
  have hqB (n : ℕ) (p : C(ℝ≥0,ℝ)) : qₙ n p ≤ 1 := (hqb n p).trans (hGb _)
  have cF : ∀ᵐ p ∂M, Tendsto (fun n ↦ Fₙ n p) atTop (𝓝 (F p)) :=
    ae_matsumotoYorBrownianLaw_zero.mono fun p hp ↦ tendsto_matsumotoYorUniformReadout_shift hT c hc.le p hp
  have cG : ∀ᵐ p ∂M, Tendsto (fun n ↦ Gₙ n p) atTop (𝓝 (G p)) :=
    ae_matsumotoYorBrownianLaw_zero.mono fun p hp ↦ tendsto_matsumotoYorUniformReadout hT p hp
  have cBal (L A : ℕ → ℝ≥0∞) {l a : ℝ≥0∞}
      (hL : Tendsto L atTop (𝓝 l)) (hA : Tendsto A atTop (𝓝 a)) (ha : a ≠ ∞) :
      Tendsto (fun n ↦ A n/(1+L n)) atTop (𝓝 (a/(1+l))) :=
    ENNReal.Tendsto.div hA (Or.inr (add_one_ne_zero_ennreal l))
      (tendsto_const_nhds.add hL) (Or.inr ha)
  have cp : ∀ᵐ p ∂M, Tendsto (fun n ↦ pₙ n p) atTop (𝓝 (a (F p))) := by
    filter_upwards [ae_matsumotoYorBrownianLaw_zero,ae_matsumotoYorBrownianLaw_holder T,cF] with p hp hH hpF
    obtain ⟨K,hK,hHolder⟩ := hH
    have h := tendsto_matsumotoYorUniformLikelihood_shift hT p hp c hc.le hK hHolder
    exact cBal _ _ h ((continuous_readoutGuard c).tendsto _ |>.comp hpF)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hGb _))
  have cq : ∀ᵐ p ∂M, Tendsto (fun n ↦ qₙ n p) atTop (𝓝 (a (G p)*R (G p))) := by
    filter_upwards [ae_matsumotoYorBrownianLaw_zero,ae_matsumotoYorBrownianLaw_holder T,cG] with p hp hH hpG
    obtain ⟨K,hK,hHolder⟩ := hH
    have hg : Tendsto (fun n ↦ g (Gₙ n p)) atTop (𝓝 (g (G p))) :=
      (continuous_readoutGuard c).tendsto _ |>.comp hpG
    by_cases hPos : 0 < 1-c*matsumotoYorPrimitive p T
    · have hR := tendsto_matsumotoYorUniformLikelihood_of_pos hT p hp c hPos hK hHolder
      have hb := cBal _ _ hR hg (ne_top_of_le_ne_top ENNReal.one_ne_top (hGb _))
      have hA : a (G p) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
        ((ennreal_div_add_one_le _ _).trans (hGb _))
      have h : Tendsto (fun n ↦ qₙ n p) atTop (𝓝 (R (G p)*a (G p))) :=
        ENNReal.Tendsto.mul hR (Or.inr hA) hb (Or.inr (matsumotoYorReadoutLikelihood_ne_top _ _))
      rwa [mul_comm (R (G p))] at h
    · have hA : ¬ 0 < 1-c*(G p).2.1 := by
        change ¬ 0 < 1-c*matsumotoYorPrimitive (matsumotoYorStop T p) T
        rwa [matsumotoYorPrimitive_stop_end]
      have h0 : g (G p) = 0 := readoutGuard_eq_zero c _ hA
      have h00 : a (G p)*R (G p) = 0 := by simp [a,h0]
      rw [h00]
      rw [h0] at hg
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
        (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun n ↦ hqb n p)
  have hIdentity (n : ℕ) (f : BoundedContinuousFunction MatsumotoYorPathReadout ℝ≥0) :
      (∫⁻ p, pₙ n p*(f (Fₙ n p) : ℝ≥0∞) ∂M) =
        ∫⁻ p, qₙ n p*(f (Gₙ n p) : ℝ≥0∞) ∂M := by
    let f' (z : Fin (n+1) → ℝ) := b n z*(f (U n z) : ℝ≥0∞)
    have mf' : Measurable f' := (mb n).mul (f.continuous.measurable.coe_nnreal_ennreal.comp (mU n))
    refine (lintegral_matsumotoYor_uniform_shift hT n c hc.le mf').trans (lintegral_congr fun p ↦ ?_)
    change Rₙ n (V n p)*(b n (V n p)*(f (Gₙ n p) : ℝ≥0∞)) = _
    rw [←mul_assoc]
  have haPos {z : MatsumotoYorPathReadout} (hz : 0 < 1-c*z.2.1) : a z ≠ 0 := by
    have h := readoutGuard_pos c z hz
    exact (ENNReal.div_pos h.ne'
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,matsumotoYorReadoutLikelihood_ne_top c z⟩)).ne'
  have haTop (z : MatsumotoYorPathReadout) : a z ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((ennreal_div_add_one_le _ _).trans (hGb _))
  have haF : ∀ᵐ z ∂M.map F, a z ≠ 0 := by
    have hs : MeasurableSet {z | a z ≠ 0} := (measurableSet_eq_fun ma measurable_const).compl
    exact (ae_map_iff mF.aemeasurable hs).mpr
      (ae_of_all _ fun p ↦ haPos (matsumotoYorReadoutDomain_shift_pos c hc.le p))
  have haG : ∀ᵐ z ∂(M.map G).withDensity R, a z ≠ 0 := by
    rw [ae_withDensity_iff mR]
    filter_upwards with z
    intro hz
    apply haPos
    by_contra h
    apply hz
    exact ite_eq_right h
  let : IsFiniteMeasure M := inferInstanceAs (IsFiniteMeasure matsumotoYorBrownianLaw)
  have hMap := map_eq_withDensity_map_of_balanced_limits M mF mG mFn mGn cF cG ma mR mp mq
    hpB hqB cp cq hIdentity haF (ae_of_all _ haTop) haG (ae_of_all _ haTop)
  apply (measurableEmbedding_matsumotoYorPathReadout T).map_injective
  change (M.map (S ∘ D)).map E = ((M.withDensity (matsumotoYorShiftLikelihood c t)).map S).map E
  rw [Measure.map_map mE (mS.comp mD),Measure.map_map mE mS]
  change M.map F = (M.withDensity (matsumotoYorShiftLikelihood c t)).map G
  rw [hMap]
  have mL := measurable_matsumotoYorShiftLikelihood c t
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply mG hs,withDensity_apply _ (mG hs),←lintegral_indicator (mG hs),
    withDensity_apply _ hs,←lintegral_indicator hs,lintegral_map (mR.indicator hs) mG]
  apply lintegral_congr
  intro p
  change (s.indicator R) (G p) = (G ⁻¹' s).indicator (matsumotoYorShiftLikelihood c t) p
  by_cases hp : G p ∈ s
  · rw [indicator_of_mem hp,indicator_of_mem (show p ∈ G ⁻¹' s from hp)]
    exact matsumotoYorReadoutLikelihood_stop_eq c t ht p
  · rw [indicator_of_notMem hp,indicator_of_notMem (show p ∉ G ⁻¹' s from hp)]

end HalfSpaceKPZ.Polymer

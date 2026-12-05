module

public import HalfSpaceKPZ.Probability.BrownianSoftBridgeAcceptance
import HalfSpaceKPZ.Probability.BrownianUniformSupport
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.ContinuousMap.Compact

/-! # A uniform lower bound on soft acceptance from a common barrier envelope -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- The affine interpolation of the pinned endpoints. -/
@[expose] def brownianBridgeAffineCenter (T : ℝ≥0) (a b : ℝ) (s : ℝ≥0) : ℝ :=
  (1-(s:ℝ)/(T:ℝ))*a+(s:ℝ)/(T:ℝ)*b

private theorem bridgeAffineCenter_separation {T : ℝ≥0} (hT : 0 < T) {s : ℝ≥0} (hs : s ≤ T)
    {a b a' b' e : ℝ} (ha : e ≤ a-a') (hb : e ≤ b-b') :
    e ≤ brownianBridgeAffineCenter T a b s-brownianBridgeAffineCenter T a' b' s := by
  have hT' : 0 < (T:ℝ) := hT
  have hθ₀ : 0 ≤ (s:ℝ)/(T:ℝ) := div_nonneg s.property hT'.le
  have hθ₁ : (s:ℝ)/(T:ℝ) ≤ 1 := (div_le_one hT').mpr hs
  have h := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ₁))
    (mul_le_mul_of_nonneg_left hb hθ₀)
  unfold brownianBridgeAffineCenter
  nlinarith only [h]

private theorem scaledBrownianBridgePath_eq_center_add {σ : ℝ} (hσ : σ ≠ 0)
    (T : ℝ≥0) (a b : ℝ) (z : C(ℝ≥0,ℝ)) (s : ℝ≥0) :
    scaledBrownianBridgePath σ T a b z s = brownianBridgeAffineCenter T a b s +
      σ*brownianBridgePath T 0 0 z s := by
  simp only [scaledBrownianBridgePath,smul_apply,smul_eq_mul,brownianBridgePath,ContinuousMap.coe_mk,
    bridge,sub_self,mul_zero,add_zero,brownianBridgeAffineCenter]
  field_simp
  ring

private theorem measurableSet_brownianBridge_tube {T : ℝ≥0} (g : C(ℝ≥0,ℝ))
    {ε : ℝ} (hε : 0 < ε) : MeasurableSet {z | ∀ s ≤ T, |brownianBridgePath T 0 0 z s-g s| < ε} := by
  let _ : CompactSpace (Iic T) := isCompact_iff_compactSpace.mp (by
    simpa only [Set.Icc_bot] using (isCompact_Icc (a := (⊥ : ℝ≥0)) (b := T)))
  let D : C(ℝ≥0,ℝ) → C(Iic T,ℝ) := fun z ↦
    ((brownianBridgePath T 0 0 z).restrict (Iic T)) - g.restrict (Iic T)
  have mD : Measurable D := ((ContinuousMap.continuous_precomp (⟨Subtype.val,continuous_subtypeVal⟩ :
    C(Iic T,ℝ≥0))).measurable.comp (measurable_brownianBridgePath _ _ _)).sub_const _
  have hE : {z | ∀ s ≤ T, |brownianBridgePath T 0 0 z s-g s| < ε} = D ⁻¹' Metric.ball 0 ε := by
    ext z
    change (∀ s ≤ T, |brownianBridgePath T 0 0 z s-g s| < ε) ↔ dist (D z) 0 < ε
    rw [dist_zero_right,ContinuousMap.norm_lt_iff _ hε]
    exact ⟨fun h s ↦ h s.val s.property,fun h s hs ↦ h ⟨s,hs⟩⟩
  rw [hE]
  exact Metric.isOpen_ball.measurableSet.preimage mD

private theorem eventually_bridgeSoftInteraction_ge_exp_neg_one {T : ℝ≥0} {κ e : ℝ}
    (hκ : 0 ≤ κ) (he : 0 < e) :
    ∀ᶠ c : ℝ≥0 in atTop, ∀ (upper lower : C(ℝ≥0,ℝ)), (∀ s ≤ T, e ≤ upper s-lower s) →
      ENNReal.ofReal (exp (-1)) ≤ brownianSoftBridgeInteraction T (scaledPrefactorExponentialBridgeHamiltonian κ c) upper lower := by
  have hc : Tendsto (fun c : ℝ≥0 ↦ (c:ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  have hDecay := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 e he).comp hc
  have hF : Tendsto (fun c : ℝ≥0 ↦ (T:ℝ)*(κ*((c:ℝ)^2*exp (-(c:ℝ)*e)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_two,neg_mul,mul_comm e, mul_zero] using (hDecay.const_mul κ).const_mul (T:ℝ)
  filter_upwards [hF.eventually_le_const zero_lt_one] with c hSmall
  intro upper lower hGap
  unfold brownianSoftBridgeInteraction bridgeSoftWeight
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  apply neg_le_neg
  let f (s : ℝ) := scaledPrefactorExponentialBridgeHamiltonian κ c (lower s.toNNReal-upper s.toNNReal)
  let M := κ*((c:ℝ)^2*exp (-(c:ℝ)*e))
  have hf : Continuous f := by unfold f; fun_prop
  calc
    (∫ s in Icc (0:ℝ) (T:ℝ), f s) ≤ ∫ s in Icc (0:ℝ) (T:ℝ), M := by
      apply setIntegral_mono_on hf.integrableOn_Icc (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      intro s hs
      have h := hGap s.toNNReal ((Real.toNNReal_le_iff_le_coe).2 hs.2)
      change κ*((c:ℝ)^2*exp ((c:ℝ)*(lower s.toNNReal-upper s.toNNReal))) ≤ M
      apply mul_le_mul_of_nonneg_left _ hκ
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply exp_le_exp.mpr
      rw [neg_mul,← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith only [h]) c.property
    _ = (T:ℝ)*M := by
      have hVol : (volume : Measure ℝ).real (Icc (0:ℝ) (T:ℝ)) = (T:ℝ) := by
        simpa only [sub_zero] using (Real.volume_real_Icc_of_le (a := (0:ℝ)) (b := (T:ℝ)) T.property)
      rw [setIntegral_const,hVol,smul_eq_mul]
    _ ≤ 1 := hSmall

/-- A deterministic envelope for the nearest lower wall above the affine
lowest bridge, together with ordered endpoint margins, yields a uniform
positive contribution to the exact conditional acceptance. The envelope
is a single centered template and may be used for varying endpoint data. -/
theorem exists_eventually_brownianSoftNearestLowerAcceptance_le_of_commonTemplate
    (m : ℕ) {σ κ e : ℝ} (hσ : 0 < σ) (hκ : 0 ≤ κ) (he : 0 < e) {T : ℝ≥0} (hT : 0 < T)
    (g : C(ℝ≥0,ℝ)) (hg₀ : g 0 = 0) (hg₁ : g T = 0) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ δ ≠ ∞ ∧ ∀ᶠ c : ℝ≥0 in atTop, ∀ p : BrownianCompactOneLowerParameters m T,
      (∀ j : Fin m, e ≤ p.1.1 j.castSucc-p.1.1 j.succ) →
      (∀ j : Fin m, e ≤ p.1.2 j.castSucc-p.1.2 j.succ) →
      (∀ s : Iic T, p.2 s+e ≤ brownianBridgeAffineCenter T (p.1.1 (Fin.last m)) (p.1.2 (Fin.last m)) s.val+g s.val) →
      δ ≤ brownianSoftNearestLowerAcceptance m σ hT (scaledPrefactorExponentialBridgeHamiltonian κ c) p := by
  let U := BrownianBridgeFamily (m+1)
  let ν : Measure U := Measure.pi (fun _ : Fin (m+1) ↦ brownianPathLaw)
  let E := {z : C(ℝ≥0,ℝ) | ∀ s ≤ T, |brownianBridgePath T 0 0 z s-(σ⁻¹ • g) s| < e/(4*σ)}
  have hε : 0 < e/(4*σ) := div_pos he (by positivity)
  have mE : MeasurableSet E := measurableSet_brownianBridge_tube _ hε
  have hE : 0 < brownianPathLaw E := brownianBridge_compact_tube_pos hT 0 0 (σ⁻¹ • g)
    (by simp only [smul_apply,smul_eq_mul,hg₀,mul_zero]) (by simp only [smul_apply,smul_eq_mul,hg₁,mul_zero]) hε
  let A : Set U := univ.pi (fun _ ↦ E)
  have mA : MeasurableSet A := MeasurableSet.pi Set.countable_univ (fun _ _ ↦ mE)
  have hA : 0 < ν A := by
    rw [show ν A = (brownianPathLaw E)^(m+1) by
      unfold ν A
      rw [Measure.pi_pi]
      simp only [Finset.prod_const,Fintype.card_fin,Finset.card_univ]]
    exact pos_iff_ne_zero.mpr (pow_ne_zero _ hE.ne')
  let w := ENNReal.ofReal (exp (-1))
  have hw : 0 < w := ENNReal.ofReal_pos.mpr (exp_pos _)
  let δ := (w^(m+1))*ν A
  have hδ : 0 < δ := ENNReal.mul_pos (pow_ne_zero _ hw.ne') hA.ne'
  have hw₁ : w ≤ 1 := ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr (by norm_num))
  have hδ₁ : δ ≠ ∞ := ENNReal.mul_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (pow_le_one₀ zero_le hw₁)) (measure_ne_top ν A)
  refine ⟨δ,hδ,hδ₁,?_⟩
  filter_upwards [eventually_bridgeSoftInteraction_ge_exp_neg_one (T := T) hκ (half_pos he)] with c hW
  intro p hA₀ hA₁ hWall
  let P := brownianCompactOneLowerBandParameters m T p
  let F (z : U) := continuousBridgeFamilyReferenceMap σ hT (P,z)
  let H := scaledPrefactorExponentialBridgeHamiltonian κ c
  let W (f : U) := brownianSoftBridgeTopBlockWeight T H (P.2.2.1,f)
  have mF : Measurable F := (continuous_continuousBridgeFamilyReferenceMap σ hT).measurable.comp (measurable_const.prodMk measurable_id)
  have mW : Measurable W := (measurable_brownianSoftBridgeTopBlockWeight _ _).comp (measurable_const.prodMk measurable_id)
  have hMap : brownianCompactOneLowerReference m σ hT p = ν.map F := by
    rw [brownianCompactOneLowerReference_apply,brownianBridgeFamilyReferenceKernel_apply]
    rfl
  rw [brownianSoftNearestLowerAcceptance_eq,hMap,lintegral_map mW mF]
  have hGain (z : U) (hz : z ∈ A) : w^(m+1) ≤ W (F z) := by
    have hClose (i : Fin (m+1)) (s : ℝ≥0) (hs : s ≤ T) :
        |F z i s - (brownianBridgeAffineCenter T (p.1.1 i) (p.1.2 i) s+g s)| < e/4 := by
      have h := (mem_univ_pi.mp hz i) s hs
      change |scaledBrownianBridgePath σ T (p.1.1 i) (p.1.2 i) (z i) s - _| < _
      rw [scaledBrownianBridgePath_eq_center_add hσ.ne']
      have hEq : brownianBridgeAffineCenter T (p.1.1 i) (p.1.2 i) s+σ*brownianBridgePath T 0 0 (z i) s-
          (brownianBridgeAffineCenter T (p.1.1 i) (p.1.2 i) s+g s) =
          σ*(brownianBridgePath T 0 0 (z i) s-(σ⁻¹ • g) s) := by
        simp only [smul_apply,smul_eq_mul]
        field_simp [hσ.ne']
        ring
      rw [hEq,abs_mul,abs_of_nonneg hσ.le,mul_comm σ]
      apply (lt_div_iff₀ hσ).mp
      have h₁ : e/(4*σ) = (e/4)/σ := by rw [div_div]
      rwa [← h₁]
    have hAdj (j : Fin m) : w ≤ brownianSoftBridgeInteraction T H (F z j.castSucc) (F z j.succ) := by
      refine hW _ _ (fun s hs ↦ ?_)
      have hi := (abs_lt.mp (hClose j.castSucc s hs)).1
      have hj := (abs_lt.mp (hClose j.succ s hs)).2
      have hG := bridgeAffineCenter_separation hT hs (hA₀ j) (hA₁ j)
      linarith only [hi,hj,hG]
    have hLower : w ≤ brownianSoftBridgeInteraction T H (F z (Fin.last m)) (P.2.2.1 0) := by
      refine hW _ _ (fun s hs ↦ ?_)
      have h := (abs_lt.mp (hClose (Fin.last m) s hs)).1
      have hLow := hWall ⟨s,hs⟩
      have hEq : P.2.2.1 0 s = p.2 ⟨s,hs⟩ := by
        change p.2 ⟨min s T,min_le_right _ _⟩ = _
        exact congrArg p.2 (Subtype.ext (min_eq_left hs))
      rw [hEq]
      linarith only [h,hLow,he]
    unfold W brownianSoftBridgeTopBlockWeight brownianSoftBridgeChainWeight consecutiveGridProduct
    rw [pow_succ]
    have hP : w^m ≤ ∏ j : Fin m, brownianSoftBridgeInteraction T H (F z j.castSucc) (F z j.succ) := by
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin m ↦ w) (fun j _ ↦ hAdj j)
    exact mul_le_mul' hP hLower
  change δ ≤ ∫⁻ z, W (F z) ∂ν
  rw [show δ = ∫⁻ z, A.indicator (fun _ ↦ w^(m+1)) z ∂ν from (lintegral_indicator_const mA _).symm]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz]
    exact hGain z hz
  · rw [indicator_of_notMem hz]
    exact zero_le

/-- A global upper bound for the lower wall and its upper bounds on two
end shoulders provide a common envelope. Only the bottom pinned values
need a size bound here, in addition to margins between adjacent endpoints. -/
theorem exists_eventually_brownianSoftNearestLowerAcceptance_le_of_shoulders
    (m : ℕ) {σ κ e A M r : ℝ} (hσ : 0 < σ) (hκ : 0 ≤ κ) (he : 0 < e)
    (hA : 0 ≤ A) (hr : 0 < r) {T : ℝ≥0} (hT : 0 < T) (hR : 2*A*r ≤ e*(T:ℝ)) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ δ ≠ ∞ ∧ ∀ᶠ c : ℝ≥0 in atTop, ∀ p : BrownianCompactOneLowerParameters m T,
      (∀ j : Fin m, e ≤ p.1.1 j.castSucc-p.1.1 j.succ) →
      (∀ j : Fin m, e ≤ p.1.2 j.castSucc-p.1.2 j.succ) →
      |p.1.1 (Fin.last m)| ≤ A → |p.1.2 (Fin.last m)| ≤ A →
      (∀ s : Iic T, p.2 s ≤ M) →
      (∀ s : Iic T, (s.val:ℝ) ≤ r → p.2 s ≤ p.1.1 (Fin.last m)-2*e) →
      (∀ s : Iic T, (T:ℝ)-r ≤ (s.val:ℝ) → p.2 s ≤ p.1.2 (Fin.last m)-2*e) →
      δ ≤ brownianSoftNearestLowerAcceptance m σ hT (scaledPrefactorExponentialBridgeHamiltonian κ c) p := by
  let B := max 0 (M+A+e)
  let g : C(ℝ≥0,ℝ) := ⟨fun s ↦ B*min 1 (max 0 (min ((s:ℝ)/r) (((T:ℝ)-(s:ℝ))/r))),by fun_prop⟩
  have hT' : 0 < (T:ℝ) := hT
  have g₀ : g 0 = 0 := by
    change B*min 1 (max 0 (min ((0:ℝ)/r) (((T:ℝ)-0)/r))) = 0
    rw [zero_div,sub_zero,min_eq_left (div_nonneg hT'.le hr.le),max_self,min_eq_right zero_le_one,mul_zero]
  have g₁ : g T = 0 := by
    change B*min 1 (max 0 (min ((T:ℝ)/r) (((T:ℝ)-(T:ℝ))/r))) = 0
    rw [sub_self,zero_div,min_eq_right (div_nonneg hT'.le hr.le),max_self,min_eq_right zero_le_one,mul_zero]
  have gPos (s : ℝ≥0) : 0 ≤ g s := mul_nonneg (le_max_left _ _) (le_min zero_le_one (le_max_left _ _))
  have gMid (s : ℝ≥0) (h₀ : r ≤ (s:ℝ)) (h₁ : (s:ℝ) ≤ (T:ℝ)-r) : g s = B := by
    change B*min 1 (max 0 (min ((s:ℝ)/r) (((T:ℝ)-(s:ℝ))/r))) = B
    rw [min_eq_left ((le_min ((le_div_iff₀ hr).2 (by simpa only [one_mul] using h₀))
      ((le_div_iff₀ hr).2 (by linarith only [h₁] : 1*r ≤ (T:ℝ)-(s:ℝ)))).trans (le_max_right _ _)),mul_one]
  obtain ⟨δ,hδ,hδ₁,hδc⟩ := exists_eventually_brownianSoftNearestLowerAcceptance_le_of_commonTemplate
    m hσ hκ he hT g g₀ g₁
  refine ⟨δ,hδ,hδ₁,hδc.mono fun c hc p hp₀ hp₁ hX hY hM hLeft hRight ↦ hc p hp₀ hp₁ ?_⟩
  intro s
  let x := p.1.1 (Fin.last m)
  let y := p.1.2 (Fin.last m)
  let q := (s.val:ℝ)/(T:ℝ)
  have hs₀ : 0 ≤ (s.val:ℝ) := s.val.property
  have hs₁ : (s.val:ℝ) ≤ T := s.property
  have hq₀ : 0 ≤ q := div_nonneg hs₀ hT'.le
  have hq₁ : q ≤ 1 := (div_le_one hT').2 hs₁
  have hX' : -A ≤ x ∧ x ≤ A := abs_le.mp hX
  have hY' : -A ≤ y ∧ y ≤ A := abs_le.mp hY
  have hAff : brownianBridgeAffineCenter T x y s.val = (1-q)*x+q*y := rfl
  change p.2 s+e ≤ brownianBridgeAffineCenter T x y s.val+g s.val
  rw [hAff]
  by_cases hsL : (s.val:ℝ) ≤ r
  · have hLoss : (x-y)*q ≤ e := by
      calc
        _ ≤ (2*A)*q := mul_le_mul_of_nonneg_right (by linarith only [hX'.2,hY'.1]) hq₀
        _ ≤ (2*A)*(r/(T:ℝ)) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsL hT'.le) (by positivity)
        _ = (2*A*r)/(T:ℝ) := by ring
        _ ≤ e := (div_le_iff₀ hT').2 hR
    nlinarith only [hLoss,hLeft s hsL,gPos s]
  by_cases hsR : (T:ℝ)-r ≤ (s.val:ℝ)
  · have hRatio : 1-q ≤ r/(T:ℝ) := by
      unfold q
      rw [sub_div' hT'.ne']
      exact div_le_div_of_nonneg_right (by linarith only [hsR]) hT'.le
    have hLoss : (y-x)*(1-q) ≤ e := by
      calc
        _ ≤ (2*A)*(1-q) := mul_le_mul_of_nonneg_right (by linarith only [hX'.1,hY'.2]) (sub_nonneg.mpr hq₁)
        _ ≤ (2*A)*(r/(T:ℝ)) := mul_le_mul_of_nonneg_left hRatio (by positivity)
        _ = (2*A*r)/(T:ℝ) := by ring
        _ ≤ e := (div_le_iff₀ hT').2 hR
    nlinarith only [hLoss,hRight s hsR,gPos s]
  have hAffine : -A ≤ (1-q)*x+q*y := by
    have h := add_le_add (mul_le_mul_of_nonneg_left hX'.1 (sub_nonneg.mpr hq₁))
      (mul_le_mul_of_nonneg_left hY'.1 hq₀)
    nlinarith only [h]
  rw [gMid s.val (lt_of_not_ge hsL).le (lt_of_not_ge hsR).le]
  linarith only [hAffine,hM s,le_max_right 0 (M+A+e)]

end HalfSpaceKPZ

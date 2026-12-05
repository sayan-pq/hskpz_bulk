module

public import HalfSpaceKPZ.Probability.BrownianBridgeGapSmallBall
public import HalfSpaceKPZ.Probability.BrownianPinnedResidual
public import HalfSpaceKPZ.Probability.BrownianBridgeBlockResampling

/-! # Independent midpoint noise in a pinned Brownian bridge -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace HalfSpaceKPZ

/-- The normalized tent supported on the bridge's time interval. -/
@[expose] def brownianBridgeMidpointTent (T : ℝ≥0) : C(ℝ≥0,ℝ) :=
  ⟨fun t ↦ 2*min (((min t T:ℝ≥0):ℝ)/(T:ℝ)) (1-((min t T:ℝ≥0):ℝ)/(T:ℝ)),by fun_prop⟩

theorem brownianBridgeMidpointTent_nonneg {T : ℝ≥0} (hT : 0 < T) (t : ℝ≥0) :
    0 ≤ brownianBridgeMidpointTent T t := by
  have hT' : 0 < (T:ℝ) := hT
  have hmin : ((min t T:ℝ≥0):ℝ) ≤ (T:ℝ) := min_le_right t T
  exact mul_nonneg two_pos.le (le_min (div_nonneg (min t T).property hT'.le)
    (sub_nonneg.mpr ((div_le_one hT').2 hmin)))

theorem brownianBridgeMidpointTent_at_midpoint {T : ℝ≥0} (hT : 0 < T) :
    brownianBridgeMidpointTent T (T/2) = 1 := by
  have hT' : 0 < (T:ℝ) := hT
  have hh : T/2 ≤ T := div_le_self (by exact_mod_cast T.property) (by norm_num)
  change 2*min (((min (T/2) T:ℝ≥0):ℝ)/(T:ℝ)) (1-((min (T/2) T:ℝ≥0):ℝ)/(T:ℝ)) = 1
  rw [min_eq_left hh]
  have h : ((T/2:ℝ≥0):ℝ)/(T:ℝ) = 1/2 := by push_cast; field_simp
  rw [h]
  norm_num

theorem brownianBridgeMidpointTent_ge_half {T : ℝ≥0} (hT : 0 < T) {t : ℝ≥0}
    (h₀ : (T:ℝ)/4 ≤ (t:ℝ)) (h₁ : (t:ℝ) ≤ 3*(T:ℝ)/4) :
    1/2 ≤ brownianBridgeMidpointTent T t := by
  have hT' : 0 < (T:ℝ) := hT
  have ht : t ≤ T := by change (t:ℝ) ≤ T; linarith only [h₁,hT']
  change 1/2 ≤ 2*min (((min t T:ℝ≥0):ℝ)/(T:ℝ)) (1-((min t T:ℝ≥0):ℝ)/(T:ℝ))
  rw [min_eq_left ht]
  have ha : 1/4 ≤ (t:ℝ)/(T:ℝ) := (le_div_iff₀ hT').2 (by linarith only [h₀])
  have hb : (t:ℝ)/(T:ℝ) ≤ 3/4 := (div_le_iff₀ hT').2 (by linarith only [h₁])
  have h := le_min ha (show 1/4 ≤ 1-(t:ℝ)/(T:ℝ) by linarith only [hb])
  linarith only [h]

@[expose] def brownianBridgeMidpointNoise (T : ℝ≥0) (p : C(ℝ≥0,ℝ)) : ℝ :=
  centeredBridge T (fun s (z : C(ℝ≥0,ℝ)) ↦ z s) (T/2) p

@[expose] def brownianBridgeMidpointResidual (T : ℝ≥0) (x y : ℝ) (p : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  (brownianBridgePath T x y p).comp ⟨fun t ↦ min t T,continuous_id.min continuous_const⟩ -
    brownianBridgeMidpointNoise T p • brownianBridgeMidpointTent T

/-- Subtracting the tent component makes the remaining bridge independent
of its centered midpoint. -/
theorem indepFun_brownianBridgeMidpointResidual_noise {T : ℝ≥0} (hT : 0 < T) (x y : ℝ) :
    IndepFun (brownianBridgeMidpointResidual T x y) (brownianBridgeMidpointNoise T) brownianPathLaw := by
  let m : ℝ≥0 := T/2
  have hm₀ : 0 < m := by unfold m; positivity
  have hmT : m < T := by unfold m; exact div_lt_self hT one_lt_two
  have hT₀ : 0 < (T:ℝ) := by exact_mod_cast hT
  let τ (i : Fin 3) : ℝ≥0 := T*i.val/2
  have hτ : StrictMono τ := by
    intro i j hij
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by exact_mod_cast hij) hT) (by norm_num)
  have hτ₀ : τ 0 = 0 := by simp [τ]
  have hτ₁ : τ 1 = m := by simp [τ,m]
  have hτ₂ : τ 2 = T := by simp [τ,div_eq_mul_inv]
  let c : C(ℝ≥0,ℝ≥0) := ⟨fun t ↦ min t T,continuous_id.min continuous_const⟩
  let j (t : ℝ≥0) : Fin 2 := if c t ≤ m then 0 else 1
  have hLo (t : ℝ≥0) : τ (j t).castSucc ≤ c t := by
    by_cases ht : c t ≤ m
    · simp [j,ht,hτ₀]
    · have h : (1:Fin 2).castSucc = (1:Fin 3) := by decide
      simpa only [j,ht,ite_false,h,hτ₁] using (le_of_not_ge ht)
  have hHi (t : ℝ≥0) : c t ≤ τ (j t).succ := by
    by_cases ht : c t ≤ m
    · have h : (0:Fin 2).succ = (1:Fin 3) := by decide
      simp only [j,ht,ite_true,h,hτ₁]
    · have h : (1:Fin 2).succ = (2:Fin 3) := by decide
      simp only [j,ht,ite_false,h,hτ₂]
      exact min_le_right t T
  let G (p : C(ℝ≥0,ℝ)) := centeredBridge T (fun t (p : C(ℝ≥0,ℝ)) ↦ p t) m p
  have mG : Measurable G := (ContinuousMap.measurable_eval m).sub
    ((ContinuousMap.measurable_eval T).const_mul _)
  let w := brownianBridgeMidpointTent T
  have hwEval (t : ℝ≥0) : w t = 2*min ((c t:ℝ)/(T:ℝ)) (1-(c t:ℝ)/(T:ℝ)) := rfl
  let R (p : C(ℝ≥0,ℝ)) := (brownianBridgePath T x y p).comp c-G p • w
  have mR : Measurable R := by
    have hD : Continuous (fun p : C(ℝ≥0,ℝ) ↦ ((⟨T,hT⟩ : {t : ℝ≥0 // 0 < t}),x,y,p)) :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hBr : Continuous (brownianBridgePath T x y) := continuous_brownianBridgePath_positive.comp hD
    exact ((ContinuousMap.continuous_precomp c).measurable.comp hBr.measurable).sub (mG.smul_const _)
  let X (p : C(ℝ≥0,ℝ)) (t : ℝ≥0) := brownianAffineResidual (τ (j t).castSucc) (τ (j t).succ) (c t) p
  let V (p : C(ℝ≥0,ℝ)) (i : Fin 3) := p (τ i)
  let F (p : ℝ≥0 → ℝ) (t : ℝ≥0) := p t+(x+(c t:ℝ)/(T:ℝ)*(y-x))
  let H (p : Fin 3 → ℝ) := p 1-(m:ℝ)/(T:ℝ)*p 2
  have mF : Measurable F := Measurable.of_eval fun t ↦ (measurable_pi_apply t).add_const _
  have mH : Measurable H := (measurable_pi_apply 1).sub ((measurable_pi_apply 2).const_mul _)
  have hI := (indepFun_brownianAffineResidual_grid τ hτ c j hLo hHi).comp mF mH
  have hX : F ∘ X =ᵐ[brownianPathLaw] fun p ↦ (R p : ℝ≥0 → ℝ) := by
    filter_upwards [isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.eval_zero_ae_eq_zero] with p hp
    funext t
    have hMid : (m:ℝ) = (T:ℝ)/2 := by simp [m,NNReal.coe_div]
    have hC : (c t:ℝ) ≤ T := by exact_mod_cast (min_le_right t T)
    by_cases ht : c t ≤ m
    · have h₁ : (c t:ℝ) ≤ (T:ℝ)/2 := by rw [← hMid]; exact_mod_cast ht
      have hh : (c t:ℝ)/(T:ℝ) ≤ 1-(c t:ℝ)/(T:ℝ) := by
        have h := (div_le_iff₀ hT₀).mpr (show (c t:ℝ) ≤ 1/2*(T:ℝ) by linarith)
        linarith
      have hC₀ : (j t).castSucc = (0:Fin 3) := by simp [j,ht]
      have hC₁ : (j t).succ = (1:Fin 3) := by simp [j,ht]
      simp only [Function.comp_apply,F,X,hC₀,hC₁,hτ₀,hτ₁,brownianAffineResidual,R,
        sub_apply,ContinuousMap.comp_apply,smul_apply,smul_eq_mul,
        brownianBridgePath,ContinuousMap.coe_mk,bridge,G,centeredBridge,NNReal.coe_zero,sub_zero,hp,
        hwEval,min_eq_left hh,hMid]
      field_simp
      ring
    · have h₁ : (T:ℝ)/2 ≤ (c t:ℝ) := by rw [← hMid]; exact_mod_cast (le_of_not_ge ht)
      have hh : 1-(c t:ℝ)/(T:ℝ) ≤ (c t:ℝ)/(T:ℝ) := by
        have h := (le_div_iff₀ hT₀).mpr (show 1/2*(T:ℝ) ≤ (c t:ℝ) by linarith)
        linarith
      have hC₀ : (j t).castSucc = (1:Fin 3) := by simp [j,ht]
      have hC₁ : (j t).succ = (2:Fin 3) := by simp [j,ht]
      simp only [Function.comp_apply,F,X,hC₀,hC₁,hτ₁,hτ₂,brownianAffineResidual,R,
        sub_apply,ContinuousMap.comp_apply,smul_apply,smul_eq_mul,
        brownianBridgePath,ContinuousMap.coe_mk,bridge,G,centeredBridge,hwEval,min_eq_right hh,hMid]
      field_simp
      ring
  have hG : H ∘ V = G := by
    funext p
    simp [H,V,G,centeredBridge,hτ₁,hτ₂]
  have hI' : IndepFun (fun p ↦ (R p : ℝ≥0 → ℝ)) G brownianPathLaw :=
    hI.congr hX (EventuallyEq.of_eq hG)
  let e : C(ℝ≥0,ℝ) → ℝ≥0 → ℝ := fun f ↦ f
  have hComap : MeasurableSpace.comap e (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)) =
      (inferInstance : MeasurableSpace C(ℝ≥0,ℝ)) := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    change MeasurableSpace.comap e (⨆ t : ℝ≥0, MeasurableSpace.comap (fun f : ℝ≥0 → ℝ ↦ f t) inferInstance) = _
    simp only [MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp]
    rfl
  have hInd : IndepFun R G brownianPathLaw := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul] at hI' ⊢
    intro A B mA mB
    have mA' : MeasurableSet[MeasurableSpace.comap e (inferInstance : MeasurableSpace (ℝ≥0 → ℝ))] A :=
      hComap ▸ mA
    obtain ⟨U,mU,rfl⟩ := (MeasurableSpace.measurableSet_comap (f := e)).mp mA'
    exact hI' U B mU mB
  exact hInd

theorem measurable_brownianBridgeMidpointNoise (T : ℝ≥0) : Measurable (brownianBridgeMidpointNoise T) :=
  (ContinuousMap.measurable_eval (T/2)).sub ((ContinuousMap.measurable_eval T).const_mul _)

theorem measurable_brownianBridgeMidpointResidual (T : ℝ≥0) (x y : ℝ) :
    Measurable (brownianBridgeMidpointResidual T x y) := by
  apply Measurable.sub
  · exact (ContinuousMap.continuous_precomp _).measurable.comp (measurable_brownianBridgePath T x y)
  · exact (measurable_brownianBridgeMidpointNoise T).smul_const _

theorem hasLaw_brownianBridgeMidpointNoise {T : ℝ≥0} (hT : 0 < T) :
    HasLaw (brownianBridgeMidpointNoise T) (gaussianReal 0 (T/4)) brownianPathLaw := by
  have h := hasLaw_centeredBridge_eval hT (show T/2 ≤ T from div_le_self (by exact_mod_cast T.property) (by norm_num))
  have hV : brownianBridgeInteriorVariance T (T/2) = T/4 := by
    have hT' : (T:ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    have hr : ((T/2:ℝ≥0):ℝ) - ((T/2:ℝ≥0):ℝ)*((T/2:ℝ≥0):ℝ)/(T:ℝ) = ((T/4:ℝ≥0):ℝ) := by
      push_cast
      field_simp
      ring
    unfold brownianBridgeInteriorVariance
    rw [hr,Real.toNNReal_coe]
  rwa [hV] at h

theorem map_brownianBridgeMidpointResidual_noise {T : ℝ≥0} (hT : 0 < T) (x y : ℝ) :
    brownianPathLaw.map (fun p ↦ (brownianBridgeMidpointResidual T x y p,brownianBridgeMidpointNoise T p)) =
      (brownianPathLaw.map (brownianBridgeMidpointResidual T x y)).prod (gaussianReal 0 (T/4)) := by
  rw [(indepFun_brownianBridgeMidpointResidual_noise hT x y).map_prod_eq_prod_map_map
    (measurable_brownianBridgeMidpointResidual _ _ _).aemeasurable (measurable_brownianBridgeMidpointNoise _).aemeasurable,
    (hasLaw_brownianBridgeMidpointNoise hT).map_eq]

theorem brownianBridgeMidpointResidual_at_midpoint {T : ℝ≥0} (hT : 0 < T) (x y : ℝ) (p : C(ℝ≥0,ℝ)) :
    brownianBridgeMidpointResidual T x y p (T/2) = (x+y)/2 := by
  have hle : T/2 ≤ T := (div_lt_self hT (by norm_num)).le
  unfold brownianBridgeMidpointResidual
  simp only [sub_apply,ContinuousMap.comp_apply,ContinuousMap.coe_mk,min_eq_left hle,smul_apply,smul_eq_mul,
    brownianBridgeMidpointTent_at_midpoint hT,mul_one,brownianBridgeMidpointNoise,brownianBridgePath,bridge]
  have hRatio : ((T/2:ℝ≥0):ℝ)/(T:ℝ) = 1/2 := by
    have hn : (T:ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    push_cast
    field_simp
  rw [hRatio]
  ring

/-- Reconstruct the pinned bridge from its independent midpoint and
residual, with the requested diffusion scale. -/
@[expose] def brownianBridgeFromMidpoint (σ : ℝ) (T : ℝ≥0) (p : C(ℝ≥0,ℝ) × ℝ) : C(ℝ≥0,ℝ) :=
  σ • (p.1+p.2 • brownianBridgeMidpointTent T)

theorem measurable_brownianBridgeFromMidpoint (σ : ℝ) (T : ℝ≥0) : Measurable (brownianBridgeFromMidpoint σ T) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  exact (((ContinuousMap.measurable_eval s).comp measurable_fst).add
    (measurable_snd.mul_const (brownianBridgeMidpointTent T s))).const_mul σ

theorem map_scaledBrownianBridgeReferenceMeasure_restrict_midpoint {T : ℝ≥0} (hT : 0 < T) (σ a b : ℝ) :
    (scaledBrownianBridgeReferenceMeasure σ T a b).map (fun f ↦ f.restrict (Iic T)) =
      ((brownianPathLaw.map (brownianBridgeMidpointResidual T (a/σ) (b/σ))).prod (gaussianReal 0 (T/4))).map
        (fun p ↦ (brownianBridgeFromMidpoint σ T p).restrict (Iic T)) := by
  let R (f : C(ℝ≥0,ℝ)) := f.restrict (Iic T)
  let D (p : C(ℝ≥0,ℝ)) := (brownianBridgeMidpointResidual T (a/σ) (b/σ) p,brownianBridgeMidpointNoise T p)
  let A := brownianBridgeFromMidpoint σ T
  have mR : Measurable R := (ContinuousMap.continuous_precomp ⟨Subtype.val,continuous_subtypeVal⟩).measurable
  have mA : Measurable A := measurable_brownianBridgeFromMidpoint σ T
  have mD : Measurable D := (measurable_brownianBridgeMidpointResidual _ _ _).prodMk (measurable_brownianBridgeMidpointNoise _)
  have mB : Measurable (scaledBrownianBridgePath σ T a b) := (measurable_brownianBridgePath T (a/σ) (b/σ)).const_smul σ
  have hEq : R ∘ scaledBrownianBridgePath σ T a b = R ∘ A ∘ D := by
    funext p
    ext s
    change σ*brownianBridgePath T (a/σ) (b/σ) p s.val =
      σ*((brownianBridgeMidpointResidual T (a/σ) (b/σ) p) s.val +
        brownianBridgeMidpointNoise T p * brownianBridgeMidpointTent T s.val)
    simp only [brownianBridgeMidpointResidual,sub_apply,ContinuousMap.comp_apply,smul_apply,smul_eq_mul,ContinuousMap.coe_mk,
      sub_add_cancel]
    rw [min_eq_left (show s.val ≤ T from s.property)]
  change (brownianPathLaw.map (scaledBrownianBridgePath σ T a b)).map R = _
  rw [Measure.map_map mR mB,hEq,← Function.comp_assoc,← Measure.map_map (mR.comp mA) mD]
  rw [map_brownianBridgeMidpointResidual_noise hT]
  rfl

end HalfSpaceKPZ

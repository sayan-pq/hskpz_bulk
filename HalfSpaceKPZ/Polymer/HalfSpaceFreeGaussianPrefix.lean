module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaPinnedTilt
public import HalfSpaceKPZ.Probability.BrownianBridgeDensity
import HalfSpaceKPZ.Polymer.GeometricRSKAnchorDensity
import HalfSpaceKPZ.Probability.PathLaws

/-! # Gaussian endpoint tilts are Brownian bridge prefixes -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

/-- The Brownian bridge prefix at a grid of interior times and at its right
endpoint is the Brownian prefix reweighted by the remaining heat kernel. -/
theorem map_brownianBridge_prefix_end_and_positions {n : ℕ} (T L : ℝ≥0) (hL : 0 < L) (hLT : L < T)
    (b : ℝ) (τ : Fin n → ℝ≥0) (hτ : StrictMono τ) (hbetween : ∀ i, τ i ∈ Ioo 0 L) :
    brownianPathLaw.map (fun p : C(ℝ≥0,ℝ) =>
      (brownianBridgePath T 0 b p L,fun i => brownianBridgePath T 0 b p (τ i))) =
      (brownianPathLaw.map (fun p : C(ℝ≥0,ℝ) => (p L,fun i => p (τ i)))).withDensity
        (fun z => ENNReal.ofReal (heatKernel (T-L) (b-z.1)/heatKernel T b)) := by
  let ξ := Fin.snoc (α := fun _ => ℝ≥0) τ L
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)
  let f (z : ℝ × (Fin n → ℝ)) := ENNReal.ofReal
    (bridgePositionDensity fullChainKernel (0,0) (z.1,L) (fun i => (τ i:ℝ)) z.2 *
      heatKernel (T-L) (b-z.1) / heatKernel T b)
  have hT : 0 < T := hL.trans hLT
  have hξ : StrictMono ξ := by
    intro i j
    refine Fin.lastCases (motive := fun j => i < j → ξ i < ξ j) ?_ (fun j' => ?_) j
    · intro hij
      have hi : i.val < n := hij
      rw [← Fin.castSucc_castLT i hi]
      simp only [ξ,Fin.snoc_castSucc,Fin.snoc_last]
      exact (hbetween _).2
    · intro hij
      have hi : i.val < n := (show i.val < j'.val from hij).trans j'.isLt
      rw [← Fin.castSucc_castLT i hi]
      simp only [ξ,Fin.snoc_castSucc]
      exact hτ (show (i.castLT hi).val < j'.val from hij)
  have hξb (i : Fin (n+1)) : ξ i ∈ Ioo 0 T := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [ξ] using (show L ∈ Ioo 0 T from ⟨hL,hLT⟩)
    · simpa [ξ] using (show τ j ∈ Ioo 0 T from ⟨(hbetween j).1,(hbetween j).2.trans hLT⟩)
  let P (p : C(ℝ≥0,ℝ)) (i : Fin (n+1)) := brownianBridgePath T 0 b p (ξ i)
  have hP : Measurable P := Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval _).comp (measurable_brownianBridgePath _ _ _)
  have hEval : (fun p : C(ℝ≥0,ℝ) =>
      (brownianBridgePath T 0 b p L,fun i => brownianBridgePath T 0 b p (τ i))) = E ∘ P := by
    funext p
    exact Prod.ext (by simp [E,P,ξ,MeasurableEquiv.piFinSuccAbove_apply])
      (by funext i; simp [E,P,ξ,MeasurableEquiv.piFinSuccAbove_apply,Fin.init])
  rw [hEval,←Measure.map_map E.measurable hP,show brownianPathLaw.map P = _ from
    map_brownianBridge_positions T hT 0 b ξ hξ hξb,
    map_brownianPath_end_and_positions L hL τ hτ hbetween]
  have hVol := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)
  have hFn : Measurable f := by
    have hChain : Measurable fun z : ℝ × (Fin n → ℝ) =>
        bridgePositionDensity fullChainKernel (0,0) (z.1,L) (fun i => (τ i:ℝ)) z.2 := by
      exact (measurable_kernelChain (fullSHEKernelBound 0).measurable n).comp
        (measurable_const.prodMk ((measurable_fst.prodMk measurable_const).prodMk
          (Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_snd).prodMk measurable_const)))
    have hK : Measurable fun z : ℝ × (Fin n → ℝ) => heatKernel (T-L) (b-z.1) :=
      (continuous_heatKernel _).measurable.comp (measurable_const.sub measurable_fst)
    exact ((hChain.mul hK).div_const _).ennreal_ofReal
  have hProd (z : Fin (n+1) → ℝ) :
      bridgePositionDensity fullChainKernel (0,0) (b,T) (fun i => (ξ i:ℝ)) z =
        bridgePositionDensity fullChainKernel (0,0) ((E z).1,L) (fun i => (τ i:ℝ)) (E z).2 *
          heatKernel (T-L) (b-(E z).1) := by
    have hVec : (fun i => (z i,(ξ i:ℝ))) = Fin.snoc (α := fun _ => ℝ×ℝ)
        (fun i => ((E z).2 i,(τ i:ℝ))) ((E z).1,(L:ℝ)) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [ξ,E,MeasurableEquiv.piFinSuccAbove_apply]
      · simp [ξ,E,MeasurableEquiv.piFinSuccAbove_apply,Fin.init]
    unfold bridgePositionDensity
    rw [hVec,kernelChain_snoc,ite_eq_left (show (L:ℝ) ∈ Ioo 0 (T:ℝ) from ⟨hL,hLT⟩)]
    have hd : (0:ℝ) < (T:ℝ)-(L:ℝ) := sub_pos.mpr (show (L:ℝ)<(T:ℝ) from hLT)
    have he : ((T:ℝ)-(L:ℝ)).toNNReal = T-L := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ hd.le,NNReal.coe_sub hLT.le]
    simp [fullChainKernel,he]
  have hDen : fullChainKernel ((T:ℝ)-0) 0 b = heatKernel T b := by
    simp [fullChainKernel]
  unfold bridgeSkeletonLaw
  rw [hDen]
  have hVolF : (fun z : Fin (n+1) → ℝ => ENNReal.ofReal (bridgePositionDensity fullChainKernel (0,0)
      (b,T) (fun i => (ξ i:ℝ)) z/heatKernel T b)) = f ∘ E := by
    funext z
    unfold f
    rw [hProd]
    rfl
  rw [hVolF,map_withDensity_of_comp hVol f hFn,←withDensity_mul]
  · congr 1
    funext z
    have h₀ : 0 ≤ bridgePositionDensity fullChainKernel (0,0) (z.1,L) (fun i => (τ i:ℝ)) z.2 :=
      kernelChain_nonneg (fun t x y => (fullSHEKernelBound 0).nonneg t x y) (show (0:ℝ)<(L:ℝ) from hL) _
    unfold f
    rw [mul_div_assoc,ENNReal.ofReal_mul h₀]
    rfl
  · exact (((measurable_kernelChain (fullSHEKernelBound 0).measurable n).comp
        (measurable_const.prodMk ((measurable_fst.prodMk measurable_const).prodMk
          (Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_snd).prodMk measurable_const))))).ennreal_ofReal
  · exact (((continuous_heatKernel _).measurable.comp (measurable_const.sub measurable_fst)).div_const _).ennreal_ofReal

/-- The full continuous prefix of a Brownian bridge, rescaled to the unit
interval, is the free Brownian path with the Gaussian endpoint tilt. -/
theorem map_brownianBridge_unitPrefix_eq_probabilityTilt (T L : ℝ≥0) (hL : 0 < L) (hLT : L < T) (b : ℝ) :
    let u₁ : Set.Icc (0:ℝ) 1 := ⟨1,zero_le_one,le_rfl⟩
    let endpoint : C(UnitIntervalRealPath,ℝ) := ⟨fun p => p u₁,continuous_eval_const u₁⟩
    let F := scaledUnitBrownianPath L
    let μ : ProbabilityMeasure UnitIntervalRealPath := brownianPathLaw.toProbabilityMeasure.map F
    let w := gaussianBridgeEndpointWeight endpoint (T-L:ℝ≥0) (show (0:ℝ)<((T-L:ℝ≥0):ℝ) from tsub_pos_of_lt hLT) b
    brownianPathLaw.map (F ∘ brownianBridgePath T 0 b) =
      (probabilityTilt μ w (gaussianBridgeEndpointWeight_pos _ _ _ _) : Measure UnitIntervalRealPath) := by
  classical
  intro u₁ endpoint F μ w
  let U := Set.Icc (0:ℝ) 1
  let u₀ : U := ⟨0,le_rfl,zero_le_one⟩
  let B := brownianBridgePath T 0 b
  let Q := brownianPathLaw.map (F ∘ B)
  let D (x : UnitIntervalRealPath) := ENNReal.ofReal (heatKernel (T-L) (b-x u₁)/heatKernel T b)
  let ν := (μ : Measure UnitIntervalRealPath).withDensity D
  have mB : Measurable B := measurable_brownianBridgePath _ _ _
  have mF : Measurable F := (ContinuousMap.continuous_precomp _).measurable
  have inst : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff (mF.comp mB).aemeasurable).2 inferInstance
  have F_apply (p : C(ℝ≥0,ℝ)) (u : U) : F p u = p (L*u.val.toNNReal) := rfl
  have F₀ (p : C(ℝ≥0,ℝ)) : F p u₀ = p 0 := by rw [F_apply]; simp [u₀]
  have F₁ (p : C(ℝ≥0,ℝ)) : F p u₁ = p L := by rw [F_apply]; simp [u₁]
  have hB₀ (p : C(ℝ≥0,ℝ)) : B p 0 = p 0 := by simp [B,brownianBridgePath,bridge,centeredBridge]
  have hQ : Q = ν := by
    apply measure_eq_of_map_finset_eval_eq
    intro s
    let I := s.filter fun u => u.val ≠ 0 ∧ u.val ≠ 1
    let e := I.orderIsoOfFin rfl
    let τ (i : Fin I.card) := L*(e i).val.val.toNNReal
    have hI (i : Fin I.card) : 0 < (e i).val.val ∧ (e i).val.val < 1 := by
      obtain ⟨_,h₀,h₁⟩ := Finset.mem_filter.mp (e i).property
      exact ⟨lt_of_le_of_ne (e i).val.property.1 h₀.symm,lt_of_le_of_ne (e i).val.property.2 h₁⟩
    have hτ : StrictMono τ := by
      intro i j hij
      apply mul_lt_mul_of_pos_left _ hL
      exact (Real.toNNReal_lt_toNNReal_iff (hI j).1).2 (e.strictMono hij)
    have hτb (i : Fin I.card) : τ i ∈ Ioo 0 L := by
      refine ⟨mul_pos hL (Real.toNNReal_pos.mpr (hI i).1),?_⟩
      rw [←mul_one L]
      exact mul_lt_mul_of_pos_left (by simpa using
        (Real.toNNReal_lt_toNNReal_iff (by norm_num : (0:ℝ)<1)).2 (hI i).2) hL
    let Γ (f : UnitIntervalRealPath) := (f u₁,fun i : Fin I.card => f (e i).val)
    have mΓ : Measurable Γ := (ContinuousMap.measurable_eval _).prodMk
      (Measurable.of_eval fun _ => ContinuousMap.measurable_eval _)
    let r (f : UnitIntervalRealPath) := s.restrict (⇑f)
    have mr : Measurable r := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
    let G (z : ℝ × (Fin I.card → ℝ)) (i : s) : ℝ :=
      if h₀ : i.val.val=0 then 0 else if h₁ : i.val.val=1 then z.1 else
        z.2 (e.symm ⟨i.val,Finset.mem_filter.mpr ⟨i.property,h₀,h₁⟩⟩)
    have mG : Measurable G := by
      apply Measurable.of_eval
      intro i
      dsimp only [G]
      split
      · exact measurable_const
      · split
        · exact measurable_fst
        · exact (measurable_pi_apply _).comp measurable_snd
    have hDecode (f : UnitIntervalRealPath) (hf : f u₀ = 0) : r f = G (Γ f) := by
      funext i
      change f i.val = _
      dsimp only [G]
      split
      · rename_i h₀
        rw [show i.val = u₀ from Subtype.ext h₀,hf]
      · split
        · rename_i h₁
          rw [show i.val = u₁ from Subtype.ext h₁]
        · simp [Γ]
    have hZero : ∀ᵐ p ∂brownianPathLaw, p 0 = 0 :=
      isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.eval_zero_ae_eq_zero
    have hQDec : Q.map r = (Q.map Γ).map G := by
      rw [Measure.map_map mG mΓ]
      apply Measure.map_congr
      change ∀ᵐ f ∂brownianPathLaw.map (F ∘ B), r f = (G ∘ Γ) f
      rw [ae_map_iff (mF.comp mB).aemeasurable (measurableSet_eq_fun mr (mG.comp mΓ))]
      exact hZero.mono fun p hp => hDecode (F (B p)) (by rw [F₀,hB₀,hp])
    have hνDec : ν.map r = (ν.map Γ).map G := by
      rw [Measure.map_map mG mΓ]
      apply Measure.map_congr
      apply (withDensity_absolutelyContinuous _ _).ae_le
      change ∀ᵐ f ∂brownianPathLaw.map F, r f = (G ∘ Γ) f
      rw [ae_map_iff mF.aemeasurable (measurableSet_eq_fun mr (mG.comp mΓ))]
      exact hZero.mono fun p hp => hDecode (F p) (by rw [F₀,hp])
    have hQΓ : Q.map Γ = brownianPathLaw.map (fun p : C(ℝ≥0,ℝ) => (B p L,fun i => B p (τ i))) := by
      rw [Measure.map_map mΓ (mF.comp mB)]
      congr 1
      funext p
      exact Prod.ext (F₁ _) rfl
    have hμΓ : (μ : Measure UnitIntervalRealPath).map Γ = brownianPathLaw.map (fun p : C(ℝ≥0,ℝ) => (p L,fun i => p (τ i))) := by
      change (brownianPathLaw.map F).map Γ = _
      rw [Measure.map_map mΓ mF]
      congr 1
      funext p
      exact Prod.ext (F₁ _) rfl
    let d (z : ℝ × (Fin I.card → ℝ)) := ENNReal.ofReal (heatKernel (T-L) (b-z.1)/heatKernel T b)
    have md : Measurable d := ((continuous_heatKernel _).measurable.comp
      (measurable_const.sub measurable_fst) |>.div_const _).ennreal_ofReal
    have hνΓ : ν.map Γ = ((μ : Measure UnitIntervalRealPath).map Γ).withDensity d :=
      map_withDensity_of_comp ⟨mΓ,rfl⟩ d md
    rw [hQDec,hνDec,hQΓ,hνΓ,hμΓ]
    rw [map_brownianBridge_prefix_end_and_positions T L hL hLT b τ hτ hτb]
  have hPos : 0 < heatKernel T b := heatKernel_pos (hL.trans hLT).ne' _
  have hw : ∀ p, 0 < w p := gaussianBridgeEndpointWeight_pos _ _ _ _
  have hwEq (p : UnitIntervalRealPath) : w p = heatKernel (T-L) (b-p u₁) := by
    rw [gaussianBridgeEndpointWeight_apply]
    congr 2
  have hD : D = fun p => ENNReal.ofReal (w p)/ENNReal.ofReal (heatKernel T b) := by
    funext p
    unfold D
    rw [←hwEq,ENNReal.ofReal_div_of_pos hPos]
  have mw : Measurable (fun p : UnitIntervalRealPath => ENNReal.ofReal (w p)) := w.measurable.ennreal_ofReal
  have hNorm : (∫⁻ p, ENNReal.ofReal (w p) ∂(μ : Measure UnitIntervalRealPath))/
      ENNReal.ofReal (heatKernel T b) = 1 := by
    have he := inst.measure_univ
    rw [hQ,show ν = (μ : Measure UnitIntervalRealPath).withDensity D from rfl,
      hD,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at he
    simpa only [div_eq_mul_inv,lintegral_mul_const _ mw] using he
  have hDen : ENNReal.ofReal (∫ p,w p ∂(μ : Measure UnitIntervalRealPath)) =
      ENNReal.ofReal (heatKernel T b) := by
    rw [ofReal_integral_eq_lintegral_ofReal (w.integrable _) (Eventually.of_forall fun p => (hw p).le)]
    calc
      _ = _ := (ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hPos).ne' ENNReal.ofReal_ne_top).symm
      _ = _ := by rw [hNorm,one_mul]
  change Q = _
  rw [hQ]
  change (μ : Measure UnitIntervalRealPath).withDensity D =
    (ENNReal.ofReal (∫ p,w p ∂(μ : Measure UnitIntervalRealPath)))⁻¹ •
      (μ : Measure UnitIntervalRealPath).withDensity (fun p => ENNReal.ofReal (w p))
  rw [hD,hDen]
  ext s hs
  rw [withDensity_apply _ hs,smul_apply,smul_eq_mul,withDensity_apply _ hs]
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ mw,mul_comm]

end HalfSpaceKPZ.Polymer

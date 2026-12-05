module

public import HalfSpaceKPZ.Polymer.KPZRankedHardGibbsLimit
public import HalfSpaceKPZ.Polymer.KPZRankedLargeDuration
public import HalfSpaceKPZ.Probability.BrownianSoftBridgeCompactDilation

/-! # Transport of the actual continuum KPZ soft Gibbs law under physical scaling -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private theorem scale_outside_mem (u : ℝ≥0) (a : ℝ) (T : ℝ≥0) (x : OYSpatialOutsideTime a T) :
    (u:ℝ)^2*x.val ∈ OYSpatialOutsideTime ((u:ℝ)^2*a) (u^2*T) := by
  rcases x.property with ha | hb
  · exact Or.inl (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
  · apply Or.inr
    change (u:ℝ)^2*a+((u^2*T:ℝ≥0):ℝ) ≤ (u:ℝ)^2*x.val
    rw [NNReal.coe_mul,NNReal.coe_pow,← mul_add]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

private def scale_outside_time (u : ℝ≥0) (a : ℝ) (T : ℝ≥0) :
    C(OYSpatialOutsideTime a T,OYSpatialOutsideTime ((u:ℝ)^2*a) (u^2*T)) :=
  ⟨fun x ↦ ⟨(u:ℝ)^2*x.val,scale_outside_mem u a T x⟩,
    (continuous_subtypeVal.const_mul _).subtype_mk _⟩

private def scale_outside_path (u c : ℝ≥0) (d a : ℝ) (T : ℝ≥0)
    (f : C(OYSpatialOutsideTime ((u:ℝ)^2*a) (u^2*T),ℝ)) : C(OYSpatialOutsideTime a T,ℝ) :=
  (c:ℝ)⁻¹ • f.comp (scale_outside_time u a T)+ContinuousMap.const _ d

private theorem measurable_scale_outside_path (u c : ℝ≥0) (d a : ℝ) (T : ℝ≥0) :
    Measurable (scale_outside_path u c d a T) := by
  unfold scale_outside_path
  exact ((ContinuousMap.continuous_precomp (scale_outside_time u a T)).const_smul ((c:ℝ)⁻¹)).measurable.add_const
    (ContinuousMap.const (OYSpatialOutsideTime a T) d)

private def scale_prefix_exterior (m k : ℕ) (u c : ℝ≥0) (d a : ℝ) (T : ℝ≥0)
    (p : OYSpatialTopBlockPrefixExterior m k ((u:ℝ)^2*a) (u^2*T)) : OYSpatialTopBlockPrefixExterior m k a T :=
  (fun i ↦ (scale_outside_path u c d a T (p.1 i).1,diffusiveAffineBridgeWindow u c T d 0 (p.1 i).2),
    fun i ↦ scale_outside_path u c d a T (p.2 i))

private theorem measurable_scale_prefix_exterior (m k : ℕ) (u c : ℝ≥0) (d a : ℝ) (T : ℝ≥0) :
    Measurable (scale_prefix_exterior m k u c d a T) := by
  refine (Measurable.of_eval fun i ↦ ?_).prodMk (Measurable.of_eval fun i ↦ ?_)
  · exact ((measurable_scale_outside_path u c d a T).comp
      (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst))).prodMk
        ((measurable_diffusiveAffineBridgeWindow u c T d 0).comp
          (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)))
  · exact (measurable_scale_outside_path u c d a T).comp ((measurable_pi_apply i).comp measurable_snd)

private def scale_ranked_paths (u c : ℝ≥0) (d : ℝ) (f : ℕ → C(ℝ,ℝ)) : ℕ → C(ℝ,ℝ) :=
  fun i ↦ ⟨fun x ↦ (c:ℝ)⁻¹*f i ((u:ℝ)^2*x)+d,by fun_prop⟩

private theorem measurable_scale_ranked_paths (u c : ℝ≥0) (d : ℝ) : Measurable (scale_ranked_paths u c d) :=
  Measurable.of_eval fun i ↦ ContinuousMap.measurable_iff_eval.mpr fun x ↦
    (((ContinuousMap.measurable_eval ((u:ℝ)^2*x)).comp (measurable_pi_apply i)).const_mul _).add_const _

private theorem scale_prefix_exterior_parameters (m k : ℕ) (u c : ℝ≥0) (d a : ℝ) (T : ℝ≥0)
    (p : OYSpatialTopBlockPrefixExterior m k ((u:ℝ)^2*a) (u^2*T)) :
    let Q := oySpatialPrefixParameters m k ((u:ℝ)^2*a) (u^2*T) p
    oySpatialPrefixParameters m k a T (scale_prefix_exterior m k u c d a T p) =
      ((fun i ↦ Q.1.1 i/(c:ℝ)+d,fun i ↦ Q.1.2 i/(c:ℝ)+d+0*(T:ℝ)),diffusiveAffineBridgeWindow u c T d 0 Q.2) := by
  intro Q
  apply Prod.ext
  · apply Prod.ext
    · funext i
      change (c:ℝ)⁻¹*(p.2 i) ⟨(u:ℝ)^2*a,_⟩+d = (p.2 i) ⟨(u:ℝ)^2*a,_⟩/(c:ℝ)+d
      rw [div_eq_mul_inv,mul_comm]
    · funext i
      change (c:ℝ)⁻¹*(p.2 i) ⟨(u:ℝ)^2*(a+(T:ℝ)),_⟩+d =
        (p.2 i) ⟨(u:ℝ)^2*a+((u^2*T:ℝ≥0):ℝ),_⟩/(c:ℝ)+d+0*(T:ℝ)
      have h : (⟨(u:ℝ)^2*(a+(T:ℝ)),scale_outside_mem u a T ⟨a+(T:ℝ),Or.inr le_rfl⟩⟩ :
          OYSpatialOutsideTime ((u:ℝ)^2*a) (u^2*T)) = ⟨(u:ℝ)^2*a+((u^2*T:ℝ≥0):ℝ),Or.inr le_rfl⟩ := by
        apply Subtype.ext
        simp only [NNReal.coe_mul,NNReal.coe_pow,mul_add]
      rw [h,zero_mul,add_zero,div_eq_mul_inv,mul_comm]
  · rfl

private theorem oySpatialTopBlockPrefixExterior_scale_ranked_paths (m k : ℕ) (u c : ℝ≥0)
    (d a : ℝ) (T : ℝ≥0) (f : ℕ → C(ℝ,ℝ)) :
    oySpatialTopBlockPrefixExterior m k a T (scale_ranked_paths u c d f) =
      scale_prefix_exterior m k u c d a T (oySpatialTopBlockPrefixExterior m k ((u:ℝ)^2*a) (u^2*T) f) := by
  apply Prod.ext
  · funext i
    apply Prod.ext
    · rfl
    · apply ContinuousMap.ext
      intro y
      change (c:ℝ)⁻¹*f (m+1+i.val) ((u:ℝ)^2*(a+(y.val:ℝ)))+d =
        (c:ℝ)⁻¹*f (m+1+i.val) ((u:ℝ)^2*a+((u^2*y.val:ℝ≥0):ℝ))+d+0*(y.val:ℝ)
      rw [NNReal.coe_mul,NNReal.coe_pow,← mul_add,zero_mul,add_zero]
  · rfl

private theorem oySpatialTopBlockWindow_scale_ranked_paths (m : ℕ) (u c : ℝ≥0)
    (d a : ℝ) (T : ℝ≥0) (f : ℕ → C(ℝ,ℝ)) :
    oySpatialTopBlockWindow m a T (scale_ranked_paths u c d f) =
      diffusiveAffineBridgeWindowFamily (m+1) u c T d 0 (oySpatialTopBlockWindow m ((u:ℝ)^2*a) (u^2*T) f) := by
  funext i
  apply ContinuousMap.ext
  intro y
  change (c:ℝ)⁻¹*f i.val ((u:ℝ)^2*(a+(y.val:ℝ)))+d =
    (c:ℝ)⁻¹*f i.val ((u:ℝ)^2*a+((u^2*y.val:ℝ≥0):ℝ))+d+0*(y.val:ℝ)
  rw [NNReal.coe_mul,NNReal.coe_pow,← mul_add,zero_mul,add_zero]

private theorem map_compProd_of_transport {E₀ E Y₀ Y : Type*}
    [MeasurableSpace E₀] [MeasurableSpace E] [MeasurableSpace Y₀] [MeasurableSpace Y]
    (ν : Measure E₀) [IsFiniteMeasure ν] {D : E₀ → E} {S : Y₀ → Y}
    (mD : Measurable D) (mS : Measurable S) (K₀ : Kernel E₀ Y₀) (K : Kernel E Y)
    [IsMarkovKernel K₀] [IsMarkovKernel K] (hK : ∀ p, (K₀ p).map S = K (D p)) :
    (ν.compProd K₀).map (Prod.map D S) = (ν.map D).compProd K := by
  let _: IsMarkovKernel (K₀.map S) := Kernel.IsMarkovKernel.map _ mS
  let W (p : E₀ × Y) := (D p.1,p.2)
  have mW : Measurable W := (mD.comp measurable_fst).prodMk measurable_snd
  rw [show Prod.map D S = W ∘ Prod.map id S from rfl,
    ← Measure.map_map mW (measurable_id.prodMap mS),
    ← Measure.compProd_map mS]
  exact map_compProd_keep_interior_of_factor ν mD (K₀.map S) K (fun p ↦ by rw [Kernel.map_apply _ mS,hK])

private theorem map_rankedPathsDiffusive_prefixScaledSoftGibbs
    (μ : Measure (ℕ → C(ℝ,ℝ))) [IsProbabilityMeasure μ] (hG : OYContinuumTopBlockSoftGibbs μ)
    {u c : ℝ≥0} (hu : 0 < u) (hc : 0 < c) (hClock : (u:ℝ)^2 = 2*(c:ℝ)^2)
    (hσ : (u:ℝ)/(c:ℝ) = √2) (d : ℝ) (m k : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    let ν := μ.map (scale_ranked_paths u c d)
    let E := oySpatialTopBlockPrefixExterior m k a T
    let I := oySpatialTopBlockWindow m a T
    ν.map (fun f ↦ (E f,I f)) = (ν.map E).compProd (kpzScaledSoftPrefixKernel m k a hT c) := by
  let a₀ := (u:ℝ)^2*a
  let T₀ := u^2*T
  let hT₀ : 0 < T₀ := mul_pos (pow_pos hu _) hT
  let E₀ := oySpatialTopBlockExterior m a₀ T₀
  let P₀ : OYSpatialTopBlockExterior m a₀ T₀ → OYSpatialTopBlockPrefixExterior m k a₀ T₀ :=
    prefixProductProjection (k+1)
  let D := scale_prefix_exterior m k u c d a T ∘ P₀
  let I₀ := oySpatialTopBlockWindow m a₀ T₀
  let S := diffusiveAffineBridgeWindowFamily (m+1) u c T d 0
  let A := scale_ranked_paths u c d
  let E := oySpatialTopBlockPrefixExterior m k a T
  let I := oySpatialTopBlockWindow m a T
  let K₀ := oySpatialSoftKernel m a₀ hT₀
  let K := kpzScaledSoftPrefixKernel m k a hT c
  have mE₀ := measurable_oySpatialTopBlockExterior m a₀ T₀
  have mI₀ := (continuous_oySpatialTopBlockWindow m a₀ T₀).measurable
  have mD : Measurable D := (measurable_scale_prefix_exterior m k u c d a T).comp (measurable_prefixProductProjection _)
  have mS : Measurable S := measurable_diffusiveAffineBridgeWindowFamily _ _ _ _ _ _
  have mA : Measurable A := measurable_scale_ranked_paths _ _ _
  have mE : Measurable E := (continuous_oySpatialTopBlockPrefixExterior m k a T).measurable
  have mI : Measurable I := (continuous_oySpatialTopBlockWindow m a T).measurable
  have hK (p : OYSpatialTopBlockExterior m a₀ T₀) : (K₀ p).map S = K (D p) := by
    unfold K₀ K D
    rw [oySpatialSoftKernel_apply_eq_prefix m k a₀ hT₀,oySpatialPrefixSoftKernel_apply]
    change ((brownianSoftNearestLowerCompactKernel m 1 hT₀ exponentialBridgeHamiltonian
      (oySpatialPrefixParameters m k a₀ T₀ (P₀ p))).map S) = _
    unfold S
    rw [map_diffusiveAffineBridgeWindowFamily_brownianSoftNearestLowerCompactKernel hu hc hT hClock,hσ]
    rw [kpzScaledSoftPrefixKernel_apply,Function.comp_apply,scale_prefix_exterior_parameters]
  have hE : E ∘ A = D ∘ E₀ := funext (oySpatialTopBlockPrefixExterior_scale_ranked_paths m k u c d a T)
  have hI : I ∘ A = S ∘ I₀ := funext (oySpatialTopBlockWindow_scale_ranked_paths m u c d a T)
  have hJoint : Prod.map D S ∘ (fun f ↦ (E₀ f,I₀ f)) = (fun f ↦ (E f,I f)) ∘ A := by
    funext f
    exact Prod.ext (congrFun hE f).symm (congrFun hI f).symm
  change (μ.map A).map (fun f ↦ (E f,I f)) = ((μ.map A).map E).compProd K
  calc
    _ = (μ.map (fun f ↦ (E₀ f,I₀ f))).map (Prod.map D S) := by
      rw [Measure.map_map (mE.prodMk mI) mA,Measure.map_map (mD.prodMap mS) (mE₀.prodMk mI₀),hJoint]
    _ = ((μ.map E₀).compProd K₀).map (Prod.map D S) :=
      congrArg (fun ν : Measure _ ↦ ν.map (Prod.map D S)) (hG m a₀ T₀ hT₀)
    _ = ((μ.map E₀).map D).compProd K := map_compProd_of_transport (μ.map E₀) mD mS K₀ K hK
    _ = _ := by rw [Measure.map_map mD mE₀,Measure.map_map mE mA,hE]

/-- The actual large-duration ranked profiles inherit the variance-two KPZ
soft Gibbs identity for every finite exterior prefix. -/
theorem oyLargeDurationRankedPaths_prefixScaledSoftGibbs {t : ℝ} {ht : 0 < t}
    (G : OYGaussianRankedPathVersion t ht) (hG : OYContinuumTopBlockSoftGibbs (whiteNoiseLaw.map G.paths))
    (m k : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T) :
    let c := (landscapeSHEInverseTemperature t).toNNReal
    let ν := whiteNoiseLaw.map (oyLargeDurationRankedPaths G)
    let E := oySpatialTopBlockPrefixExterior m k a T
    let I := oySpatialTopBlockWindow m a T
    ν.map (fun f ↦ (E f,I f)) = (ν.map E).compProd (kpzScaledSoftPrefixKernel m k a hT c) := by
  intro c ν E I
  let u := (√2*landscapeSHEInverseTemperature t).toNNReal
  let d := (t/24)/(c:ℝ)
  let μ := whiteNoiseLaw.map G.paths
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff G.measurable_paths.aemeasurable).2 inferInstance
  have hb := landscapeSHEInverseTemperature_pos ht
  have h₂ : (0:ℝ) < √2 := sqrt_pos.mpr (by norm_num)
  have hcEq : (c:ℝ) = landscapeSHEInverseTemperature t := Real.coe_toNNReal _ hb.le
  have huEq : (u:ℝ) = √2*landscapeSHEInverseTemperature t := Real.coe_toNNReal _ (mul_pos h₂ hb).le
  have hc : 0 < c := by change (0:ℝ) < (c:ℝ); rw [hcEq]; exact hb
  have hu : 0 < u := by change (0:ℝ) < (u:ℝ); rw [huEq]; exact mul_pos h₂ hb
  have hClock : (u:ℝ)^2 = 2*(c:ℝ)^2 := by
    rw [huEq,hcEq,mul_pow,sq_sqrt (by norm_num)]
  have hσ : (u:ℝ)/(c:ℝ) = √2 := by rw [huEq,hcEq,mul_div_cancel_right₀ _ hb.ne']
  have hScale : (u:ℝ)^2 = landscapeSHESpatialScale t := hClock.trans (by
    rw [hcEq,landscapeSHESpatialScale_eq_two_inverseTemperature_sq ht])
  have hA : scale_ranked_paths u c d ∘ G.paths = oyLargeDurationRankedPaths G := by
    funext ω m
    apply ContinuousMap.ext
    intro x
    change (c:ℝ)⁻¹*G.paths ω m ((u:ℝ)^2*x)+(t/24)/(c:ℝ) =
      (G.paths ω m (landscapeSHESpatialScale t*x)+t/24)/landscapeSHEInverseTemperature t
    rw [hcEq,hScale,add_div,div_eq_mul_inv (G.paths ω m _),mul_comm (G.paths ω m _)]
  have hLaw : μ.map (scale_ranked_paths u c d) = ν := by
    unfold μ ν
    rw [Measure.map_map (measurable_scale_ranked_paths _ _ _) G.measurable_paths,hA]
  have h := map_rankedPathsDiffusive_prefixScaledSoftGibbs μ hG hu hc hClock hσ d m k a hT
  rwa [hLaw] at h

end HalfSpaceKPZ.Polymer

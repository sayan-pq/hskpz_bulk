module

public import HalfSpaceKPZ.Polymer.AiryRankedModulusFromSlabs
public import HalfSpaceKPZ.Polymer.OrderedBridgeCriticalModulus

/-! # Almost-sure critical moduli for each fixed Airy rank -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private def bridgeNoFiniteModulus (T : ℝ≥0) : Set C(Iic T,ℝ) :=
  ⋂ b : ℕ, airyBridgeLocalModulusBad T b

private theorem measurableSet_bridgeNoFiniteModulus (T : ℝ≥0) :
    MeasurableSet (bridgeNoFiniteModulus T) :=
  MeasurableSet.iInter fun b ↦ (isOpen_airyBridgeLocalModulusBad T b).measurableSet

private theorem map_brownianBridgeFamilyReferenceKernel_restrict_rank {n : ℕ}
    {T : ℝ≥0} (hT : 0 < T) (p : BrownianBridgeBandParameters n 0 0)
    (i : Fin n) :
    (brownianBridgeFamilyReferenceKernel (sqrt 2) hT p).map (fun f ↦ (f i).restrict (Iic T)) =
      brownianPathLaw.map (fun f ↦ ((sqrt 2) • brownianBridgePath T
        (p.1 i/(sqrt 2)) (p.2.1 i/(sqrt 2)) f).restrict (Iic T)) := by
  let F (f : BrownianBridgeFamily n) (j : Fin n) :=
    sqrt 2 • brownianBridgePath T (p.1 j/(sqrt 2)) (p.2.1 j/(sqrt 2)) (f j)
  let G (f : C(ℝ≥0,ℝ)) :=
    sqrt 2 • brownianBridgePath T (p.1 i/(sqrt 2)) (p.2.1 i/(sqrt 2)) f
  let R (f : C(ℝ≥0,ℝ)) := f.restrict (Iic T)
  have mF : Measurable F := Measurable.of_eval fun j ↦
    ((measurable_brownianBridgePath T (p.1 j/(sqrt 2)) (p.2.1 j/(sqrt 2))).const_smul
      (sqrt 2)).comp (measurable_pi_apply j)
  have mG : Measurable G :=
    (measurable_brownianBridgePath T (p.1 i/(sqrt 2)) (p.2.1 i/(sqrt 2))).const_smul (sqrt 2)
  have mR : Measurable R := measurable_airyBridgeLocalRestrict
  rw [brownianBridgeFamilyReferenceKernel_apply]
  change ((Measure.pi _).map F).map (R ∘ Function.eval i) = _
  rw [Measure.map_map (mR.comp (measurable_pi_apply i)) mF]
  change (Measure.pi (fun _ : Fin n ↦ brownianPathLaw)).map ((R ∘ G) ∘ Function.eval i) = _
  rw [← Measure.map_map (mR.comp mG) (measurable_pi_apply i),(measurePreserving_eval (fun _ : Fin n ↦ brownianPathLaw) i).map_eq]
  rfl

private theorem map_airyBridgeReferenceKernel_restrict_rank {n m : ℕ}
    {T : ℝ≥0} (hT : 0 < T) (z : AiryBridgeExterior n m)
    (r : Fin m) (i : Fin (n+1)) :
    (airyBridgeReferenceKernel n m (sqrt 2) hT z).map
      (fun f ↦ (f r i).restrict (Iic T)) =
      brownianPathLaw.map (fun f ↦ ((sqrt 2) • brownianBridgePath T
        (z.1 r.castSucc i/(sqrt 2)) (z.1 r.succ i/(sqrt 2)) f).restrict (Iic T)) := by
  let p : BrownianBridgeBandParameters (n+1) 0 0 :=
    (z.1 r.castSucc,z.1 r.succ,Fin.elim0,Fin.elim0)
  let R (f : BrownianBridgeFamily (n+1)) := (f i).restrict (Iic T)
  let V (f : AiryBridgeSlabs n m) := f r
  have mR : Measurable R := measurable_airyBridgeLocalRestrict.comp (measurable_pi_apply i)
  have mV : Measurable V := measurable_pi_apply r
  rw [airyBridgeReferenceKernel_apply_pi]
  change (Measure.pi _).map (R ∘ V) = _
  rw [← Measure.map_map mR mV, (measurePreserving_eval _ r).map_eq]
  exact map_brownianBridgeFamilyReferenceKernel_restrict_rank hT p i

private theorem ae_airyBridgeAiry_singleSlab_finite_modulus {T : ℝ≥0} (hT : 0 < T)
    (n : ℕ)
    (hFree : ∀ a b : ℝ, ∀ᵐ f ∂brownianPathLaw, ∃ B : ℕ,
      ((sqrt 2) • brownianBridgePath T (a/(sqrt 2)) (b/(sqrt 2)) f).restrict (Iic T) ∉
        airyBridgeLocalModulusBad T B) :
    ∀ᵐ f ∂parabolicAiryRankedPathLaw, ∃ B : ℕ,
      airyBridgeTopReadout (n := n) (m := 1) (le_refl (n+1)) T (airyBridgeSlabPaths n 1 0 T f)
        0 (Fin.last n) ∉ airyBridgeLocalModulusBad T B := by
  let μ := parabolicAiryRankedPathLaw
  let ν := airyBridgeAiryExteriorLaw n 1 0 T
  let K := airyFullBridgeKernel n 1 hT
  let R := airyBridgeTopReadout (n := n) (m := 1) (le_refl (n+1)) T
  let H (f : ℕ → C(ℝ,ℝ)) := (airyBridgeAiryExterior n 1 0 T f,R (airyBridgeSlabPaths n 1 0 T f))
  let F (p : Fin 1 → Fin (n+1) → C(Iic T,ℝ)) := p 0 (Fin.last n)
  let E := bridgeNoFiniteModulus T
  have mR : Measurable R := measurable_airyBridgeTopReadout _ _
  have mF : Measurable F := (measurable_pi_apply _).comp (measurable_pi_apply _)
  have mH : Measurable H := (continuous_airyBridgeAiryExterior n 1 0 T).measurable.prodMk
    (mR.comp (continuous_airyBridgeSlabPaths n 1 0 T).measurable)
  have mE : MeasurableSet E := measurableSet_bridgeNoFiniteModulus T
  have hMap : μ.map H = ν ⊗ₘ K.map R :=
    map_airyBridgeAiryLaw_eq_full (m := 0) (le_refl (n+1)) 0 hT
  have hPoint (z : AiryBridgeExterior n 1) :
      K z ((F ∘ R) ⁻¹' E) = 0 := by
    let W := airyBridgeReferenceKernel n 1 (sqrt 2) hT z
    have hW : W ((F ∘ R) ⁻¹' E) = 0 := by
      rw [← Measure.map_apply (mF.comp mR) mE]
      change (W.map (fun f ↦ (f 0 (Fin.last n)).restrict (Iic T))) E = 0
      rw [show W.map (fun f ↦ (f 0 (Fin.last n)).restrict (Iic T)) = _ from
        map_airyBridgeReferenceKernel_restrict_rank hT z 0 (Fin.last n)]
      rw [Measure.map_apply]
      · exact measure_eq_zero_iff_ae_notMem.mpr ((hFree _ _).mono fun f hf ↦ by
          obtain ⟨B,hB⟩ := hf
          simpa only [mem_preimage,E,bridgeNoFiniteModulus,mem_iInter] using
            (show ¬ ∀ b : ℕ, ((sqrt 2) • brownianBridgePath T
              (z.1 (0 : Fin 1).castSucc (Fin.last n)/(sqrt 2))
              (z.1 (0 : Fin 1).succ (Fin.last n)/(sqrt 2)) f).restrict (Iic T) ∈
                airyBridgeLocalModulusBad T b from fun h ↦ hB (h B)))
      · exact measurable_airyBridgeLocalRestrict.comp ((measurable_brownianBridgePath T
          (z.1 (0 : Fin 1).castSucc (Fin.last n)/(sqrt 2))
          (z.1 (0 : Fin 1).succ (Fin.last n)/(sqrt 2))).const_smul (sqrt 2))
      · exact mE
    let Q := Prod.mk z ⁻¹' airyBridgeFullEvent n 1 T
    have hK : K z ≪ W := by
      change (if W Q = 0 then W else W[|Q]) ≪ W
      split_ifs
      · exact Measure.AbsolutelyContinuous.rfl
      · exact cond_absolutelyContinuous
    exact hK hW
  let J : Set (AiryBridgeExterior n 1 × (Fin 1 → Fin (n+1) → C(Iic T,ℝ))) :=
    (F ∘ Prod.snd) ⁻¹' E
  have mJ : MeasurableSet J := mE.preimage (mF.comp measurable_snd)
  let _ : IsMarkovKernel (K.map R) := Kernel.IsMarkovKernel.map _ mR
  have hJ : μ (H ⁻¹' J) = 0 := by
    rw [← Measure.map_apply mH mJ,hMap,Measure.compProd_apply mJ]
    have h (z : AiryBridgeExterior n 1) : K.map R z (Prod.mk z ⁻¹' J) = 0 := by
      rw [Kernel.map_apply _ mR,Measure.map_apply mR (mJ.preimage measurable_prodMk_left)]
      exact hPoint z
    simp_rw [h,lintegral_zero]
  exact (measure_eq_zero_iff_ae_notMem.mp hJ).mono fun f hf ↦ by
    simpa only [J,H,F,E,mem_preimage,Function.comp_apply,bridgeNoFiniteModulus,mem_iInter,
      not_forall] using hf


/-- A single exact Gibbs slab transfers the almost-sure critical
modulus of the free bridge to any fixed Airy rank. -/
theorem ae_parabolicAiryRankedPathLaw_fixed_criticalModulus_of_free (rank : ℕ) {t : ℝ}
    (ht : 0 < t)
    (hFree : ∀ a b : ℝ, ∀ᵐ f ∂brownianPathLaw, ∃ B : ℕ,
      ((sqrt 2) • brownianBridgePath t.toNNReal (a/(sqrt 2)) (b/(sqrt 2)) f).restrict (Iic t.toNNReal) ∉
        airyBridgeLocalModulusBad t.toNNReal B) :
    ∀ᵐ f ∂parabolicAiryRankedPathLaw, ∃ b : ℝ, 0 ≤ b ∧ f ∉ airyRankedModulusBad rank t b := by
  let T := t.toNNReal
  have hT₀ : (T:ℝ) = t := Real.coe_toNNReal _ ht.le
  have hT : 0 < T := NNReal.coe_pos.mp (hT₀ ▸ ht)
  let H := max 1 t
  obtain ⟨G,hG,hGauge⟩ := exists_airyWindowModulus_le_dv (le_max_left 1 t)
  have hTH : (T:ℝ) ≤ H := hT₀ ▸ le_max_right 1 t
  filter_upwards [ae_airyBridgeAiry_singleSlab_finite_modulus hT rank hFree] with f hf
  obtain ⟨b,hb⟩ := hf
  let B := (b:ℝ)/sqrt (T:ℝ)
  have hB : 0 ≤ B := by unfold B; positivity
  have hB' : B*sqrt (T:ℝ) = b :=
    div_mul_cancel₀ _ (ne_of_gt (sqrt_pos.2 (NNReal.coe_pos.2 hT)))
  let g := airySlabChord t (f rank 0) (f rank t)
  let L := |(f rank t-f rank 0)/t|
  have hL : 0 ≤ L := abs_nonneg _
  let c := 3*(L*sqrt H+2*(0:ℝ)/sqrt t+B)
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨c*G,mul_nonneg hc hG.le,?_⟩
  rintro ⟨s,hs,u,hu,hBad⟩
  have hSlab (r : Fin (0+1)) (v w : ℝ) (hv : v ∈ Icc 0 t) (hw : w ∈ Icc 0 t) :
      let a := (r.val:ℝ)*t
      let z := ((r.val:ℝ)+1)*t
      dist (f rank (a+v)-airySlabChord t (f rank a) (f rank z) v)
        (f rank (a+w)-airySlabChord t (f rank a) (f rank z) w) ≤
        B*airyWindowModulus H (dist v w) := by
    have hr : r = 0 := Fin.eq_zero r
    subst r
    have h := airySlab_dist_sub_chord_le_of_good hT hTH hB (hB' ▸ hb) v w
      (hT₀ ▸ hv) (hT₀ ▸ hw)
    simp only [airyBridgeTopReadout,airyBridgeSlabPaths,ContinuousMap.restrict_apply,ContinuousMap.comp_apply,
      ContinuousMap.coe_mk,Fin.val_castLE,Fin.val_last,Fin.val_zero,zero_add,NNReal.coe_zero,
      Nat.cast_zero,zero_mul,add_zero,Real.coe_toNNReal _ hv.1,Real.coe_toNNReal _ hw.1,hT₀] at h
    simpa using h
  have hPin (j : Fin (0+2)) : |f rank ((j.val:ℝ)*t)-g ((j.val:ℝ)*t)| ≤ 0 := by
    fin_cases j <;> simp [g,airySlabChord,ht.ne']
  have hLip (x : ℝ) (_ : x ∈ Icc (0:ℝ) (((0+1:ℕ):ℝ)*t))
      (y : ℝ) (_ : y ∈ Icc (0:ℝ) (((0+1:ℕ):ℝ)*t)) : dist (g x) (g y) ≤ L*dist x y := by
    rw [Real.dist_eq,Real.dist_eq]
    have he : g x-g y = ((f rank t-f rank 0)/t)*(x-y) := by unfold g airySlabChord; ring
    rw [he,abs_mul]
  have hdu : dist s u ≤ H := by
    rw [Real.dist_eq,abs_le]
    exact ⟨by linarith only [hs.1,hu.2,le_max_right 1 t],by linarith only [hs.2,hu.1,le_max_right 1 t]⟩
  by_cases he : s = u
  · subst u
    simp [dvCriticalModulus] at hBad
  have h := airyWindow_dist_le_of_slab_moduli 0 ht (by simpa using (show t ≤ H from le_max_right 1 t))
    (show (0:ℝ) ≤ 0 from le_rfl) hL hB (f rank) g hPin hLip hSlab s (by simpa using hs) u (by simpa using hu)
  have hg := mul_le_mul_of_nonneg_left (hGauge (dist s u) ⟨dist_pos.mpr he,hdu⟩) hc
  exact hBad.not_ge (h.trans (hg.trans_eq (mul_assoc _ _ _).symm))

private theorem ae_freeBridge_finite_localModulus {C : ℝ} {T : ℝ≥0} (hT : 0 < T)
    (a b : ℝ)
    (hTail : ∀ S : ℝ, 0 ≤ S → log 4 ≤ S^2/4 →
      brownianAvoidingBridgeFamilyKernel (sqrt 2) hT
        ((fun _ ↦ a,fun _ ↦ b,Fin.elim0,Fin.elim0) : BrownianBridgeBandParameters 1 0 0)
        ((fun f ↦ (f 0).restrict (Iic T)) ⁻¹' airyBridgeLocalModulusBad T (2*C*S*sqrt (T:ℝ))) ≤
          ENNReal.ofReal (8*exp (-(S^2)/4))) :
    ∀ᵐ f ∂brownianPathLaw, ∃ B : ℕ,
      ((sqrt 2) • brownianBridgePath T (a/(sqrt 2)) (b/(sqrt 2)) f).restrict (Iic T) ∉
        airyBridgeLocalModulusBad T B := by
  let p : BrownianBridgeBandParameters 1 0 0 := (fun _ ↦ a,fun _ ↦ b,Fin.elim0,Fin.elim0)
  let μ := brownianBridgeFamilyReferenceKernel (sqrt 2) hT p
  let ν := brownianAvoidingBridgeFamilyKernel (sqrt 2) hT p
  let F (f : BrownianBridgeFamily 1) := (f 0).restrict (Iic T)
  let R (f : C(ℝ≥0,ℝ)) :=
    ((sqrt 2) • brownianBridgePath T (a/(sqrt 2)) (b/(sqrt 2)) f).restrict (Iic T)
  let E := bridgeNoFiniteModulus T
  have hE : MeasurableSet E := measurableSet_bridgeNoFiniteModulus T
  have mF : Measurable F := measurable_airyBridgeLocalRestrict.comp (measurable_pi_apply 0)
  have mR : Measurable R :=
    measurable_airyBridgeLocalRestrict.comp
      ((measurable_brownianBridgePath T (a/(sqrt 2)) (b/(sqrt 2))).const_smul (sqrt 2))
  have hn : ν = μ := by
    have hA : brownianBridgeBandEvent (n := 1) T p.2.2.1 p.2.2.2 = univ := by
      ext f
      refine ⟨fun _ ↦ mem_univ _,fun _ ↦ ?_⟩
      exact ⟨fun i j hij ↦ (hij.ne (Subsingleton.elim _ _)).elim,
        fun _ j ↦ j.elim0,fun _ j ↦ j.elim0⟩
    change (if μ _ = 0 then μ else (μ _)⁻¹ • μ.restrict _) = μ
    rw [hA,measure_univ,Measure.restrict_univ,inv_one,one_smul,ite_self]
  have hMeasure : μ (F ⁻¹' E) = 0 := by
    apply le_antisymm _ zero_le
    let S (n : ℕ) := (n:ℝ)+4
    have hS : Tendsto S atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hSq : Tendsto (fun n ↦ (S n)^2/4) atTop atTop :=
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hS).atTop_div_const (by norm_num)
    have hLimit : Tendsto (fun n ↦ ENNReal.ofReal (8*exp (-(S n)^2/4))) atTop (𝓝 0) := by
      have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hSq)
      simpa only [Function.comp_def,neg_div,mul_zero,ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (he.const_mul (8:ℝ))
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds hLimit
    intro n
    let k := 2*C*S n*sqrt (T:ℝ)
    have hSub : E ⊆ airyBridgeLocalModulusBad T k := by
      intro f hf
      obtain ⟨s,hs,u,hu,h⟩ := mem_iInter.mp hf ⌈k⌉₊
      exact ⟨s,hs,u,hu,(mul_le_mul_of_nonneg_right (Nat.le_ceil k) (sqrt_nonneg _)).trans_lt h⟩
    have hS₀ : 0 ≤ S n := by unfold S; positivity
    have hS₄ : 4 ≤ S n := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hS₂ : (4:ℝ)^2 ≤ (S n)^2 := pow_le_pow_left₀ (by norm_num) hS₄ _
    have hLog : log 4 ≤ (S n)^2/4 := by
      linarith only [hS₂,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
    exact (measure_mono (preimage_mono hSub)).trans (hn ▸ hTail (S n) hS₀ hLog)
  have hMap : μ.map F = brownianPathLaw.map R :=
    map_brownianBridgeFamilyReferenceKernel_restrict_rank hT p 0
  rw [← Measure.map_apply mF hE,hMap,Measure.map_apply mR hE] at hMeasure
  exact (measure_eq_zero_iff_ae_notMem.mp hMeasure).mono fun f hf ↦ by
    simpa only [mem_preimage,E,bridgeNoFiniteModulus,mem_iInter,not_forall,R] using hf


/-- Almost surely every individual Airy rank has a finite critical
modulus on the specified time window. -/
theorem ae_parabolicAiryRankedPathLaw_fixed_criticalModulus {t : ℝ} (ht : 0 < t) :
    ∀ᵐ f ∂parabolicAiryRankedPathLaw, ∀ rank : ℕ, ∃ b : ℝ, 0 ≤ b ∧ f ∉ airyRankedModulusBad rank t b := by
  obtain ⟨C,_,hBridge⟩ := exists_orderedBridgeCriticalTail
  apply ae_all_iff.mpr
  intro rank
  apply ae_parabolicAiryRankedPathLaw_fixed_criticalModulus_of_free rank ht
  intro a b
  have hT : 0 < t.toNNReal := NNReal.coe_pos.mp (by rwa [Real.coe_toNNReal _ ht.le])
  apply ae_freeBridge_finite_localModulus (C := C) hT a b
  intro S hS hLog
  let p : BrownianBridgeBandParameters (0+1) 0 0 := (fun _ ↦ a,fun _ ↦ b,Fin.elim0,Fin.elim0)
  have hp (x : Fin (0+1) → ℝ) : StrictAnti x :=
    fun i j hij ↦ (hij.ne ((Fin.eq_zero i).trans (Fin.eq_zero j).symm)).elim
  simpa only [p,mul_one] using hBridge hT p (hp _) (hp _) 0 1 S (by norm_num) hS hLog

end HalfSpaceKPZ.Polymer

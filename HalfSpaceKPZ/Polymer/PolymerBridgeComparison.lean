module

public import HalfSpaceKPZ.Polymer.DirichletBridgeCylinders
public import HalfSpaceKPZ.Polymer.PolymerCrossing

/-! # Comparing kernels through two cuts of a reference bridge -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem measurable_bridgeChain_section {K : SpaceTime → SpaceTime → ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) {n : ℕ} (a b : SpaceTime) (τ : Fin n → ℝ) :
    Measurable (fun z : Fin n → ℝ ↦ bridgeChain K n a b (fun i ↦ (z i,τ i))) :=
  (measurable_bridgeChain (Ω := Unit) (K := fun _ ↦ K) (hK.comp measurable_snd) n).comp
    ((measurable_const (a := ())).prodMk (measurable_const.prodMk (measurable_const.prodMk
      (Measurable.of_eval fun i ↦ (measurable_pi_apply i).prodMk measurable_const))))

/-- The unnormalized bridge chain integrates to the reference endpoint kernel. -/
theorem lintegral_bridgeChain_eq_endpoint {K : SpaceTime → SpaceTime → ℝ≥0∞}
    (hp : ComposesInSpace K) (hK : Measurable (Function.uncurry K)) {n : ℕ}
    (a b : SpaceTime) (τ : Fin n → ℝ) (hτ : StrictMono τ)
    (hbetween : ∀ i, τ i ∈ Ioo a.2 b.2) (h₀ : K a b ≠ 0) (hTop : K a b ≠ ⊤) :
    (∫⁻ z : Fin n → ℝ, bridgeChain K n a b (fun i ↦ (z i,τ i))) = K a b := by
  let f (z : Fin n → ℝ) := bridgeChain K n a b (fun i ↦ (z i,τ i))
  have hf : Measurable f := measurable_bridgeChain_section hK a b τ
  let _ := isProbabilityMeasure_inhomogeneousBridgeSkeletonLaw hp hK a b τ hτ hbetween h₀ hTop
  have hm : (inhomogeneousBridgeSkeletonLaw K a b τ) univ = 1 := measure_univ
  rw [inhomogeneousBridgeSkeletonLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hm
  change (∫⁻ z, f z / K a b) = 1 at hm
  simp_rw [div_eq_mul_inv] at hm
  rw [lintegral_mul_const _ hf] at hm
  calc
    (∫⁻ z, f z) = ((∫⁻ z, f z) / K a b) * K a b := (ENNReal.div_mul_cancel h₀ hTop).symm
    _ = K a b := by rw [div_eq_mul_inv,hm,one_mul]

/-- Compare the three-factor chain under a middle-factor improvement on a
restricted set of cut locations. The endpoint bounds follow by integration. -/
theorem bridge_two_cut_compare {D O : SpaceTime → SpaceTime → ℝ≥0∞}
    (mD : Measurable (Function.uncurry D)) (mO : Measurable (Function.uncurry O))
    (cD : ComposesInSpace D) (cO : ComposesInSpace O) (a b : SpaceTime) (s t : ℝ)
    (has : a.2 < s) (hst : s < t) (htb : t < b.2)
    (hDa : D a b ≠ 0) (hDt : D a b ≠ ⊤) (hOa : O a b ≠ 0) (hOt : O a b ≠ ⊤)
    (hOrder : ∀ a b, D a b ≤ O a b)
    (A : Set (Fin 2 → ℝ)) (hA : MeasurableSet A) (k : ℝ≥0∞)
    (hM : ∀ z ∈ A, (1+k)*D (z 0,s) (z 1,t) ≤ O (z 0,s) (z 1,t)) :
    D a b + k * (∫⁻ z : Fin 2 → ℝ in A, D a (z 0,s) * D (z 0,s) (z 1,t) * D (z 1,t) b) ≤ O a b := by
  let τ : Fin 2 → ℝ := ![s,t]
  have hτ : StrictMono τ := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have he : i = 0 := Fin.eq_zero i
    subst i
    exact hst
  have htimes (i : Fin 2) : τ i ∈ Ioo a.2 b.2 := by
    fin_cases i
    · exact ⟨has,hst.trans htb⟩
    · exact ⟨has.trans hst,htb⟩
  let H (K : SpaceTime → SpaceTime → ℝ≥0∞) (z : Fin 2 → ℝ) :=
    K a (z 0,s) * K (z 0,s) (z 1,t) * K (z 1,t) b
  have hchain (K : SpaceTime → SpaceTime → ℝ≥0∞) (z : Fin 2 → ℝ) :
      H K z = bridgeChain K 2 a b (fun i ↦ (z i,τ i)) := by simp [H,bridgeChain,τ,mul_assoc]
  have hD : Measurable (H D) := by
    rw [show H D = _ from funext (hchain D)]
    exact measurable_bridgeChain_section mD a b τ
  have hIntD : (∫⁻ z, H D z) = D a b := by
    simp_rw [hchain]
    exact lintegral_bridgeChain_eq_endpoint cD mD a b τ hτ htimes hDa hDt
  have hIntO : (∫⁻ z, H O z) = O a b := by
    simp_rw [hchain]
    exact lintegral_bridgeChain_eq_endpoint cO mO a b τ hτ htimes hOa hOt
  change D a b + k * (∫⁻ z in A, H D z) ≤ O a b
  rw [← hIntD,← hIntO,← lintegral_indicator hA,← lintegral_const_mul k (hD.indicator hA),
    ← lintegral_add_left hD]
  apply lintegral_mono
  intro z
  change H D z + k*A.indicator (H D) z ≤ H O z
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz]
    calc
      _ = D a (z 0,s) * ((1+k)*D (z 0,s) (z 1,t)) * D (z 1,t) b := by unfold H; ring
      _ ≤ _ := mul_le_mul' (mul_le_mul' (hOrder _ _) (hM z hz)) (hOrder _ _)
  · rw [indicator_of_notMem hz,mul_zero,add_zero]
    exact mul_le_mul' (mul_le_mul' (hOrder _ _) (hOrder _ _)) (hOrder _ _)

/-- Continuous paths confined to the open strip between zero and `c`. -/
@[expose] def bridgeInStrip (a b : SpaceTime) (c : ℝ) : Set C(Icc a.2 b.2, ℝ) :=
  {f | ∀ v, 0 < f v ∧ f v < c}

theorem measurableSet_bridgeInStrip (a b : SpaceTime) (hab : a.2 < b.2) (c : ℝ) :
    MeasurableSet (bridgeInStrip a b c) := by
  let S (f : C(Icc a.2 b.2, ℝ)) := ContinuousMap.const _ c - f
  have hS : Continuous S := continuous_const.sub continuous_id
  have he : bridgeInStrip a b c = bridgeStrictlyPositive a b ∩ S ⁻¹' bridgeStrictlyPositive a b := by
    ext f
    simp only [bridgeInStrip,mem_ofPred_eq,bridgeStrictlyPositive,mem_inter_iff,mem_preimage,S,
      sub_apply,ContinuousMap.const_apply,sub_pos,forall_and]
  rw [he]
  exact (measurableSet_bridgeStrictlyPositive a b hab).inter
    ((measurableSet_bridgeStrictlyPositive a b hab).preimage hS.measurable)

/-- The numerical bounds in Corollary 4.4 follow from the two bridge
comparisons and the positive mass of the strip event. -/
theorem log_abs_sub_le_of_bridge_comparison {p F₀ D₀ H₀ F D H : ℝ}
    (hp : 0 < p) (hF₀ : 0 < F₀) (hD : 0 < D) (hDF : D ≤ F) (hDH : D ≤ H)
    (href : p*F₀ ≤ D₀)
    (hFcmp : p*((F-D)/D) ≤ (F₀-D₀)/F₀) (hHcmp : p*((H-D)/D) ≤ (H₀-D₀)/F₀) :
    |Real.log H-Real.log F| ≤ Real.log (1+((H₀-D₀)/F₀)/p) - Real.log p := by
  have hF := hD.trans_le hDF
  have hH := hD.trans_le hDH
  have hbd : (F₀-D₀)/F₀ ≤ 1-p := (div_le_iff₀ hF₀).2 (by nlinarith)
  have hF' : F/D ≤ 1/p := by
    apply (le_div_iff₀ hp).2
    have h := hFcmp.trans hbd
    rw [sub_div,div_self hD.ne',mul_sub,mul_one] at h
    linarith [mul_comm p (F/D)]
  have hH' : H/D ≤ 1+((H₀-D₀)/F₀)/p := by
    have h := (le_div_iff₀ hp).2 ((mul_comm ((H-D)/D) p).trans_le hHcmp)
    rwa [sub_div,div_self hD.ne',sub_le_iff_le_add'] at h
  have hf := Real.log_le_log (div_pos hF hD) hF'
  have hh := Real.log_le_log (div_pos hH hD) hH'
  rw [Real.log_div hF.ne' hD.ne',Real.log_div one_ne_zero hp.ne',Real.log_one,zero_sub] at hf
  rw [Real.log_div hH.ne' hD.ne'] at hh
  have hdf := Real.log_le_log hD hDF
  have hdh := Real.log_le_log hD hDH
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The quenched probability of the strip event as a real number. -/
@[expose] noncomputable def bridgeStripProbability {a b : SpaceTime}
    (P : Kernel (NoiseTests → ℝ) C(Icc a.2 b.2,ℝ)) (c : ℝ) (ω : NoiseTests → ℝ) : ℝ :=
  (P ω (bridgeInStrip a b c)).toReal

theorem measurable_bridgeStripProbability {a b : SpaceTime} (hab : a.2 < b.2)
    (P : Kernel (NoiseTests → ℝ) C(Icc a.2 b.2,ℝ)) (c : ℝ) :
    Measurable (bridgeStripProbability P c) :=
  (Kernel.measurable_coe P (measurableSet_bridgeInStrip a b hab c)).ennreal_toReal

/-- Taking the supremum in the pointwise comparison, with (0 \cdot \infty=0). -/
theorem bridge_comparison_sup {E : Type*} {p C : ℝ} (hp : 0 ≤ p) (f : E → ℝ)
    (h : ∀ e, p*f e ≤ C) :
    ENNReal.ofReal p * (⨆ e, ENNReal.ofReal (f e)) ≤ ENNReal.ofReal C := by
  rw [ENNReal.mul_iSup]
  exact iSup_le fun e ↦ by rw [← ENNReal.ofReal_mul hp]; exact ENNReal.ofReal_le_ofReal (h e)

/-- The endpoint chamber in the comparison proposition. -/
abbrev bridgeComparisonDomain (a b : SpaceTime) (c : ℝ) :=
  {e : SHEEndpointDomain (Ici (0:ℝ)) //
    c ≤ e.val.1.1 ∧ c ≤ e.val.2.1 ∧ a.2 < e.val.1.2 ∧ e.val.2.2 < b.2}

private theorem ae_bridge_comparison_of_order_and_cross
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mD : Measurable (Function.uncurry D.kernel)) (mF : Measurable (Function.uncurry F.kernel))
    (O : SHEEndpointDomain (Ici (0:ℝ)) → (NoiseTests → ℝ) → ℝ)
    (cO : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun e ↦ O e ω))
    (K : (NoiseTests → ℝ) → SpaceTime → SpaceTime → ℝ≥0∞)
    (mK : Measurable (fun q : (NoiseTests → ℝ) × (SpaceTime × SpaceTime) ↦ K q.1 q.2.1 q.2.2))
    (hK : ∀ᵐ ω ∂whiteNoiseLaw, ComposesInSpace (K ω))
    (hEval : ∀ (ω : NoiseTests → ℝ) (e : SHEEndpointDomain (Ici (0:ℝ))),
      0 < e.val.1.1 → 0 < e.val.2.1 → K ω e.val.1 e.val.2 = ENNReal.ofReal (O e ω))
    (hOrder : ∀ᵐ ω ∂whiteNoiseLaw, ∀ e, D.kernel e ω ≤ O e ω)
    (hCross : ∀ᵐ ω ∂whiteNoiseLaw, ∀ (e₁ e₂ : SHEEndpointDomain (Ici (0:ℝ))),
      0 < e₁.val.1.1 → 0 < e₁.val.2.1 → e₁.val.1.2 = e₂.val.1.2 → e₁.val.2.2 = e₂.val.2.2 →
      e₁.val.1.1 ≤ e₂.val.1.1 → e₁.val.2.1 ≤ e₂.val.2.1 →
      D.kernel e₁ ω * O e₂ ω ≤ O e₁ ω * D.kernel e₂ ω)
    (a b : SpaceTime) (ha : 0 < a.1) (hb : 0 < b.1) (hab : a.2 < b.2)
    (P : Kernel (NoiseTests → ℝ) C(Icc a.2 b.2,ℝ)) [IsMarkovKernel P]
    (hLaw : (bridgeWeightedNoise F a b).bind P =
      heatBridgeSpaceTimeKernel a b • brownianClosedBridgeLaw a b)
    (hP : ∀ {n : ℕ} (τ : Fin n → Ioo a.2 b.2), StrictMono τ → ∀ᵐ ω ∂whiteNoiseLaw,
      (P ω).map (fun f i ↦ f (bridgeInteriorTime (τ i))) =
        quenchedBridgeSkeletonLaw F ω a b (Subtype.val ∘ τ))
    {c : ℝ} (hc : 0 < c) :
    let u : SHEEndpointDomain (Ici (0:ℝ)) := ⟨(a,b),ha.le,hb.le,hab⟩
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ e : bridgeComparisonDomain a b c,
      bridgeStripProbability P c ω * ((O e.val ω-D.kernel e.val ω)/D.kernel e.val ω) ≤
        (O u ω-D.kernel u ω)/F.kernel (fullSHEEndpointOfHalfLine u) ω := by
  intro u
  let evalD (e : bridgeComparisonDomain a b c) (ω : NoiseTests → ℝ) := D.kernel e.val ω
  let evalO (e : bridgeComparisonDomain a b c) (ω : NoiseTests → ℝ) := O e.val ω
  have hposD : ∀ᵐ ω ∂whiteNoiseLaw, ∀ e : bridgeComparisonDomain a b c, 0 < evalD e ω :=
    D.ae_pos_dirichlet.mono fun ω hd e ↦ hd e.val (hc.trans_le e.property.1) (hc.trans_le e.property.2.1)
  have hcontL : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun e : bridgeComparisonDomain a b c ↦
      bridgeStripProbability P c ω * ((evalO e ω-evalD e ω)/evalD e ω)) := by
    filter_upwards [cO,D.ae_continuous_and_holder,hposD] with ω ho hd hp
    have hoc : Continuous (fun e : bridgeComparisonDomain a b c ↦ evalO e ω) :=
      ho.comp continuous_subtypeVal
    have hdc : Continuous (fun e : bridgeComparisonDomain a b c ↦ evalD e ω) :=
      hd.1.comp continuous_subtypeVal
    exact ((hoc.sub hdc).div hdc (fun e ↦ (hp e).ne')).const_mul _
  refine ae_forall_le_of_ae_continuous hcontL (Eventually.of_forall fun _ ↦ continuous_const) fun e ↦ ?_
  let s : Ioo a.2 b.2 := ⟨e.val.val.1.2,e.property.2.2.1,e.val.property.2.2.trans e.property.2.2.2⟩
  let t : Ioo a.2 b.2 := ⟨e.val.val.2.2,e.property.2.2.1.trans e.val.property.2.2,e.property.2.2.2⟩
  have hst : s < t := e.val.property.2.2
  let A : Set (Fin 2 → ℝ) := {z | z 0 ∈ Ioo 0 c ∧ z 1 ∈ Ioo 0 c}
  have hA : MeasurableSet A := (measurableSet_Ioo.preimage (measurable_pi_apply 0)).inter
    (measurableSet_Ioo.preimage (measurable_pi_apply 1))
  filter_upwards [ae_quenchedBridge_two_cut_restriction D F mD mF a b ha hb hab P hLaw hP s t hst c,
    ae_killedSpaceTimeKernel_composes D, D.ae_pos_dirichlet, F.ae_pos_full, hK, hOrder, hCross]
    with ω hcut hDcomp hDpos hFpos hOcomp horder hcross
  let d := killedSpaceTimeKernel D ω
  let o := K ω
  have hdEval (v : SHEEndpointDomain (Ici (0:ℝ))) (hx : 0 < v.val.1.1) (hy : 0 < v.val.2.1) :
      d v.val.1 v.val.2 = ENNReal.ofReal (D.kernel v ω) := by
    unfold d killedSpaceTimeKernel
    rw [dite_eq_left (show 0 < v.val.1.1 ∧ 0 < v.val.2.1 ∧ v.val.1.2 < v.val.2.2 from
      ⟨hx,hy,v.property.2.2⟩)]
  have hOD (x y : SpaceTime) : d x y ≤ o x y := by
    by_cases h : 0 < x.1 ∧ 0 < y.1 ∧ x.2 < y.2
    · let v : SHEEndpointDomain (Ici (0:ℝ)) := ⟨(x,y),h.1.le,h.2.1.le,h.2.2⟩
      rw [show d x y = ENNReal.ofReal (D.kernel v ω) from hdEval v h.1 h.2.1,
        show o x y = ENNReal.ofReal (O v ω) from hEval ω v h.1 h.2.1]
      exact ENNReal.ofReal_le_ofReal (horder v)
    · simp [d,killedSpaceTimeKernel,h]
  let k := (O e.val ω-D.kernel e.val ω)/D.kernel e.val ω
  have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr (horder e.val)) (hDpos e.val
    (hc.trans_le e.property.1) (hc.trans_le e.property.2.1)).le
  have hmid (z : Fin 2 → ℝ) (hz : z ∈ A) : (1+ENNReal.ofReal k)*d (z 0,s.val) (z 1,t.val) ≤
      o (z 0,s.val) (z 1,t.val) := by
    let v : SHEEndpointDomain (Ici (0:ℝ)) := ⟨((z 0,s.val),(z 1,t.val)),hz.1.1.le,hz.2.1.le,hst⟩
    have hx := hz.1.1
    have hy := hz.2.1
    have hcross' := hcross v e.val hx hy rfl rfl
      (hz.1.2.le.trans e.property.1) (hz.2.2.le.trans e.property.2.1)
    have hDnear := hDpos v hx hy
    have hDfar := hDpos e.val (hc.trans_le e.property.1) (hc.trans_le e.property.2.1)
    have hratio := touchingToAvoiding_le_of_cross hDnear hDfar hcross'
    have hm : (1+k)*D.kernel v ω ≤ O v ω := by
      have h := (le_div_iff₀ hDnear).mp hratio
      change k*D.kernel v ω ≤ O v ω-D.kernel v ω at h
      rw [add_mul,one_mul]
      linarith
    rw [show d (z 0,s.val) (z 1,t.val) = ENNReal.ofReal (D.kernel v ω) from hdEval v hx hy,
      show o (z 0,s.val) (z 1,t.val) = ENNReal.ofReal (O v ω) from hEval ω v hx hy,
      ← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one hk,← ENNReal.ofReal_mul (by positivity : 0 ≤ 1+k)]
    exact ENNReal.ofReal_le_ofReal hm
  have hdRef : d a b = ENNReal.ofReal (D.kernel u ω) := hdEval u ha hb
  have hoRef : o a b = ENNReal.ofReal (O u ω) := hEval ω u ha hb
  have hfRef : quenchedSpaceTimeKernel F ω a b = ENNReal.ofReal (F.kernel (fullSHEEndpointOfHalfLine u) ω) := by
    rw [quenchedSpaceTimeKernel,dite_eq_left hab]
    rfl
  have hDO := hDcomp.2 a b ha hb hab
  have hDt : d a b ≠ ⊤ := by rw [hdRef]; exact ENNReal.ofReal_ne_top
  have hOt : o a b ≠ ⊤ := by rw [hoRef]; exact ENNReal.ofReal_ne_top
  have hOo : o a b ≠ 0 := by
    rw [hoRef]
    exact (ENNReal.ofReal_pos.mpr ((hDpos u ha hb).trans_le (horder u))).ne'
  have hmd : Measurable (Function.uncurry d) :=
    (measurable_killedSpaceTimeKernel D mD).comp ((measurable_const (a := ω)).prodMk measurable_id)
  have hmo : Measurable (Function.uncurry o) :=
    mK.comp ((measurable_const (a := ω)).prodMk measurable_id)
  have hcomp := bridge_two_cut_compare hmd hmo hDcomp.1 hOcomp a b s t s.property.1 hst t.property.2
    hDO hDt hOo hOt hOD A hA (ENNReal.ofReal k) hmid
  let p := P ω (bridgeInStrip a b c)
  have hp : p ≤ P ω (bridgeStrictlyPositive a b ∩
      {f | f (bridgeInteriorTime s) < c ∧ f (bridgeInteriorTime t) < c}) :=
    measure_mono fun _ hf ↦ ⟨fun v ↦ (hf v).1,(hf _).2,(hf _).2⟩
  have hx : d a b + ENNReal.ofReal k * (quenchedSpaceTimeKernel F ω a b*p) ≤ o a b := by
    apply le_trans _ hcomp
    rw [← hcut]
    exact add_le_add_right (mul_le_mul' le_rfl (mul_le_mul' le_rfl hp)) _
  have hf := hFpos (fullSHEEndpointOfHalfLine u)
  have hdu := hDpos u ha hb
  have hAnnot := ENNReal.toReal_mono hOt hx
  rw [ENNReal.toReal_add hDt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
    (quenchedSpaceTimeKernel_ne_top F ω a b) (measure_ne_top _ _))),ENNReal.toReal_mul,ENNReal.toReal_mul,
    hdRef,hfRef,hoRef,ENNReal.toReal_ofReal hk,ENNReal.toReal_ofReal hdu.le,
    ENNReal.toReal_ofReal hf.le,ENNReal.toReal_ofReal (hdu.le.trans (horder u))] at hAnnot
  change p.toReal*k ≤ _
  apply (le_div_iff₀ hf).mpr
  nlinarith only [hAnnot]

private theorem ae_bridge_cross_of_common_times
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (O : SHEEndpointDomain (Ici (0:ℝ)) → (NoiseTests → ℝ) → ℝ)
    (h : ∀ᵐ ω ∂whiteNoiseLaw, ∀ (s t : ℝ) (hst : s < t) (x₁ x₂ y₁ y₂ : ℝ≥0),
      0 < x₁ → 0 < y₁ → x₁ ≤ x₂ → y₁ ≤ y₂ →
      D.kernel ⟨((x₁,s),(y₁,t)),x₁.property,y₁.property,hst⟩ ω *
        O ⟨((x₂,s),(y₂,t)),x₂.property,y₂.property,hst⟩ ω ≤
      O ⟨((x₁,s),(y₁,t)),x₁.property,y₁.property,hst⟩ ω *
        D.kernel ⟨((x₂,s),(y₂,t)),x₂.property,y₂.property,hst⟩ ω) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ (e₁ e₂ : SHEEndpointDomain (Ici (0:ℝ))),
      0 < e₁.val.1.1 → 0 < e₁.val.2.1 → e₁.val.1.2 = e₂.val.1.2 → e₁.val.2.2 = e₂.val.2.2 →
      e₁.val.1.1 ≤ e₂.val.1.1 → e₁.val.2.1 ≤ e₂.val.2.1 →
      D.kernel e₁ ω * O e₂ ω ≤ O e₁ ω * D.kernel e₂ ω := by
  filter_upwards [h] with ω hw e₁ e₂ hx hy hs ht hxo hyo
  rcases e₁ with ⟨⟨⟨x₁,s⟩,⟨y₁,t⟩⟩,hx₁,hy₁,hst⟩
  rcases e₂ with ⟨⟨⟨x₂,s'⟩,⟨y₂,t'⟩⟩,hx₂,hy₂,hst'⟩
  change s = s' at hs
  change t = t' at ht
  subst s'
  subst t'
  exact hw s t hst ⟨x₁,hx₁⟩ ⟨x₂,hx₂⟩ ⟨y₁,hy₁⟩ ⟨y₂,hy₂⟩ hx hy hxo hyo

/-- The simultaneous endpoint inequalities of Proposition 4.2 for full
and Robin polymers, and the reference-bridge bound (4.18). -/
theorem ae_quenchedBridge_comparison (α : ℝ)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mD : Measurable (Function.uncurry D.kernel)) (mF : Measurable (Function.uncurry F.kernel))
    (mR : Measurable (Function.uncurry R.kernel))
    (a b : SpaceTime) (ha : 0 < a.1) (hb : 0 < b.1) (hab : a.2 < b.2)
    (P : Kernel (NoiseTests → ℝ) C(Icc a.2 b.2,ℝ)) [IsMarkovKernel P]
    (hLaw : (bridgeWeightedNoise F a b).bind P =
      heatBridgeSpaceTimeKernel a b • brownianClosedBridgeLaw a b)
    (hP : ∀ {n : ℕ} (τ : Fin n → Ioo a.2 b.2), StrictMono τ → ∀ᵐ ω ∂whiteNoiseLaw,
      (P ω).map (fun f i ↦ f (bridgeInteriorTime (τ i))) =
        quenchedBridgeSkeletonLaw F ω a b (Subtype.val ∘ τ))
    {c : ℝ} (hc : 0 < c) :
    let u : SHEEndpointDomain (Ici (0:ℝ)) := ⟨(a,b),ha.le,hb.le,hab⟩
    let F₁ (e : SHEEndpointDomain (Ici (0:ℝ))) := F.kernel (fullSHEEndpointOfHalfLine e)
    ∀ᵐ ω ∂whiteNoiseLaw,
      bridgeStripProbability P c ω * F₁ u ω ≤ D.kernel u ω ∧
      ∀ e : bridgeComparisonDomain a b c,
        bridgeStripProbability P c ω * ((F₁ e.val ω-D.kernel e.val ω)/D.kernel e.val ω) ≤
          (F₁ u ω-D.kernel u ω)/F₁ u ω ∧
        bridgeStripProbability P c ω * ((R.kernel e.val ω-D.kernel e.val ω)/D.kernel e.val ω) ≤
          (R.kernel u ω-D.kernel u ω)/F₁ u ω := by
  intro u F₁
  have horder := ae_continuousSHEVersion_order (le_refl α) D F R R
  have hFcross := ae_bridge_cross_of_common_times D F₁ (ae_continuousSHEVersion_full_cross D F)
  have hRcross := ae_bridge_cross_of_common_times D R.kernel (ae_continuousSHEVersion_robin_cross α D R)
  have hcontF : ∀ᵐ ω ∂whiteNoiseLaw, Continuous (fun e ↦ F₁ e ω) :=
    F.ae_continuous_and_holder.mono fun _ h ↦ h.1.comp (continuous_subtypeVal.subtype_mk _)
  have hFcmp := ae_bridge_comparison_of_order_and_cross D F mD mF F₁ hcontF
    (quenchedSpaceTimeKernel F) (measurable_quenchedSpaceTimeKernel F mF)
    ((ae_quenchedSpaceTimeKernel_composes F).mono fun _ h ↦ h.1)
    (fun ω e _ _ ↦ by
      unfold quenchedSpaceTimeKernel F₁
      rw [dite_eq_left e.property.2.2]
      rfl)
    (horder.mono fun _ h e ↦ (h e).2.1) hFcross a b ha hb hab P hLaw hP hc
  have hRcmp := ae_bridge_comparison_of_order_and_cross D F mD mF R.kernel
    (R.ae_continuous_and_holder.mono fun _ h ↦ h.1) (killedSpaceTimeKernel R)
    (measurable_killedSpaceTimeKernel R mR)
    ((ae_robinSpaceTimeKernel_composes α R).mono fun _ h ↦ h.1)
    (fun ω e hx hy ↦ by
      unfold killedSpaceTimeKernel
      rw [dite_eq_left (show 0 < e.val.1.1 ∧ 0 < e.val.2.1 ∧ e.val.1.2 < e.val.2.2 from
        ⟨hx,hy,e.property.2.2⟩)])
    (horder.mono fun _ h e ↦ (h e).2.2.1) hRcross a b ha hb hab P hLaw hP hc
  filter_upwards [hFcmp,hRcmp,D.ae_pos_dirichlet,F.ae_pos_full,
    ae_killedSpaceTimeKernel_eq_quenchedBridgeStrictlyPositive D F mD mF a b ha hb hab P hLaw hP]
    with ω hf hr hd hp hkill
  refine ⟨?_, fun e ↦ ⟨hf e,hr e⟩⟩
  have hs : P ω (bridgeInStrip a b c) ≤ P ω (bridgeStrictlyPositive a b) :=
    measure_mono fun _ h v ↦ (h v).1
  have hMat : P ω (bridgeInStrip a b c) * quenchedSpaceTimeKernel F ω a b ≤ killedSpaceTimeKernel D ω a b := by
    rw [hkill, mul_comm (P ω (bridgeInStrip a b c))]
    exact mul_le_mul' le_rfl hs
  have hh := ENNReal.toReal_mono (killedSpaceTimeKernel_ne_top D ω a b) hMat
  have hfRef : quenchedSpaceTimeKernel F ω a b = ENNReal.ofReal (F₁ u ω) := by
    rw [quenchedSpaceTimeKernel,dite_eq_left hab]
    rfl
  have hdRef : killedSpaceTimeKernel D ω a b = ENNReal.ofReal (D.kernel u ω) := by
    rw [killedSpaceTimeKernel,dite_eq_left (show 0 < a.1 ∧ 0 < b.1 ∧ a.2 < b.2 from ⟨ha,hb,hab⟩)]
  rw [ENNReal.toReal_mul,hfRef,hdRef,
    ENNReal.toReal_ofReal (show 0 ≤ F₁ u ω from (hp (fullSHEEndpointOfHalfLine u)).le),
    ENNReal.toReal_ofReal (hd u ha hb).le] at hh
  exact hh

end HalfSpaceKPZ.Polymer

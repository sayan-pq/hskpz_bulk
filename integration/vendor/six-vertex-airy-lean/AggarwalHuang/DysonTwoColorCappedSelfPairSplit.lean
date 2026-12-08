import AggarwalHuang.DysonTwoColorSelfPairSplit
import AggarwalHuang.DysonGaussianLogDerivativeOffNodes

/-! # Exact two-color splitting of the finite signed self combination

Only the color-difference terms are replaced by the common exterior transform.
The same-color left-minus-right terms remain present without an estimate.
-/
namespace AggarwalHuang
open Complex Set Metric Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

private theorem nativePair_const_mul (c : ℂ) {a b j k : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc j k) (f : ℂ → ℂ) :
    nativeDividedDifferencePair U V (fun z => c*f z)=c*nativeDividedDifferencePair U V f := by
  have hSlope (z w : ℂ) : dslope (fun z => c*f z) z w=c*dslope f z w := by
    by_cases he : z=w
    · subst w
      rw [dslope_same,dslope_same,deriv_const_mul_field]
    · rw [dslope_of_ne _ (Ne.symm he),dslope_of_ne _ (Ne.symm he),slope_def_field,slope_def_field]
      ring
  have hInner (v : ℂ) : U.integral (fun u => dslope (fun z => c*f z) u v)=
      c*U.integral (fun u => dslope f u v) := by
    unfold DysonContourArc.integral
    simp_rw [hSlope,mul_left_comm (U.velocity _) c]
    exact intervalIntegral.integral_const_mul _ _
  unfold nativeDividedDifferencePair
  simp_rw [hInner]
  unfold DysonContourArc.integral
  simp_rw [mul_left_comm (V.velocity _) c]
  exact intervalIntegral.integral_const_mul _ _

private theorem nativeRefPair_const_mul (c : ℂ) {a b j k : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc j k) (f : ℂ → ℂ) :
    nativeReflectedDividedDifferencePair U V (fun z => c*f z)=
      c*nativeReflectedDividedDifferencePair U V f := by
  unfold nativeReflectedDividedDifferencePair
  rw [nativePair_const_mul,nativePair_const_mul,nativePair_const_mul,nativePair_const_mul]
  ring

private theorem nativeRefPair_sub {a b j k : ℝ} (hab : a ≤ b) (hjk : j ≤ k)
    (U : DysonContourArc a b) (V : DysonContourArc j k) (f g : ℂ → ℂ) {S : Set ℂ}
    (hS : IsOpen S) (hf : DifferentiableOn ℂ f S) (hg : DifferentiableOn ℂ g S)
    (hU : U.path '' Icc a b ⊆ S) (hV : V.path '' Icc j k ⊆ S)
    (hUC : U.conjugate.path '' Icc a b ⊆ S) (hVC : V.conjugate.path '' Icc j k ⊆ S) :
    nativeReflectedDividedDifferencePair U V (fun z => f z-g z)=
      nativeReflectedDividedDifferencePair U V f-nativeReflectedDividedDifferencePair U V g := by
  have hPair {l r p q : ℝ} (hlr : l ≤ r) (hpq : p ≤ q)
      (A : DysonContourArc l r) (B : DysonContourArc p q)
      (hA : A.path '' Icc l r ⊆ S) (hB : B.path '' Icc p q ⊆ S) :
      nativeDividedDifferencePair A B (fun z => f z-g z)=
        nativeDividedDifferencePair A B f-nativeDividedDifferencePair A B g := by
    have h := nativeDividedDifferencePair_add_on_open hlr hpq A B hS hf
      (hg.const_mul (-1)) hA hB
    have hEq : (fun z => f z+(-1:ℂ)*g z)=(fun z => f z-g z) := by funext z;ring
    rw [hEq,nativePair_const_mul] at h
    convert h using 1
    ring
  unfold nativeReflectedDividedDifferencePair
  rw [hPair hab hjk U V hU hV,hPair hab hjk U V.conjugate hU hVC,
    hPair hab hjk U.conjugate V hUC hV,hPair hab hjk U.conjugate V.conjugate hUC hVC]
  ring

private theorem nativeRefPair_congr_eventually {a b j k : ℝ} (hab : a ≤ b) (hjk : j ≤ k)
    (U : DysonContourArc a b) (V : DysonContourArc j k) {f g : ℂ → ℂ}
    (hEq : ∀ z ∈ (U.path '' Icc a b ∪ U.conjugate.path '' Icc a b) ∪
      (V.path '' Icc j k ∪ V.conjugate.path '' Icc j k),f =ᶠ[𝓝 z] g) :
    nativeReflectedDividedDifferencePair U V f=nativeReflectedDividedDifferencePair U V g := by
  have hPair {l r p q : ℝ} (hlr : l ≤ r) (hpq : p ≤ q)
      (A : DysonContourArc l r) (B : DysonContourArc p q)
      (hA : ∀ z ∈ A.path '' Icc l r,f =ᶠ[𝓝 z] g)
      (hB : ∀ z ∈ B.path '' Icc p q,f =ᶠ[𝓝 z] g) :
      nativeDividedDifferencePair A B f=nativeDividedDifferencePair A B g :=
    nativeDividedDifferencePair_congr_on_paths hlr hpq A B
      (fun z hz w hw => dslope_congr_of_eventuallyEq (hA z hz) (hB w hw))
  unfold nativeReflectedDividedDifferencePair
  rw [hPair hab hjk U V (fun z hz => hEq z (Or.inl (Or.inl hz))) (fun z hz => hEq z (Or.inr (Or.inl hz))),
    hPair hab hjk U V.conjugate (fun z hz => hEq z (Or.inl (Or.inl hz))) (fun z hz => hEq z (Or.inr (Or.inr hz))),
    hPair hab hjk U.conjugate V (fun z hz => hEq z (Or.inl (Or.inr hz))) (fun z hz => hEq z (Or.inr (Or.inl hz))),
    hPair hab hjk U.conjugate V.conjugate (fun z hz => hEq z (Or.inl (Or.inr hz))) (fun z hz => hEq z (Or.inr (Or.inr hz)))]

private theorem differentiableOn_phaseGradient_nonreal {n : ℕ} (x : Fin n → ℝ) (t E : ℝ) :
    DifferentiableOn ℂ (finiteDysonPhaseGradient x t E) {z : ℂ | ∀ i,z ≠ (x i:ℂ)} := by
  apply DifferentiableOn.add
  · exact ((differentiable_id.sub_const (E:ℂ)).div_const (t:ℂ)).differentiableOn
  · apply DifferentiableOn.fun_sum
    intro i _ z hz
    exact ((differentiableAt_id.sub_const (x i:ℂ)).inv (sub_ne_zero.mpr (hz i))).differentiableWithinAt

private theorem sourceFree_exterior_diff {n : ℕ} (x : Fin n → ℝ) {t : ℝ}
    (ht : 0 < t) (E c : ℝ) :
    DifferentiableOn ℂ (fun z => I*dysonVerticalCountKernel x t E c z)
      {z : ℂ | (∀ i,z ≠ (x i:ℂ)) ∧ z.re < c} := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  have hNZ : ∀ z ∈ {z : ℂ | (∀ i,z ≠ (x i:ℂ)) ∧ z.re < c},F z ≠ 0 := by
    intro z hz
    exact gaussianInverseHeatIntegrand_ne_zero_of_not_start x t E z hz.1
  exact ((((differentiable_gaussianInverseHeatIntegrand _ _ _).differentiableOn.inv hNZ).mul
    ((differentiableOn_verticalGaussianDoublePole_left (dysonStartingPolynomial x) ht E c).mono
      (fun _ hz => hz.2))).const_mul I)

private theorem sourceFree_open {n : ℕ} (x : Fin n → ℝ) (c : ℝ) :
    IsOpen {z : ℂ | (∀ i,z ≠ (x i:ℂ)) ∧ z.re < c} := by
  change IsOpen ({z : ℂ | ∀ i, z ≠ (x i : ℂ)} ∩ {z : ℂ | z.re < c})
  refine IsOpen.inter ?_ (isOpen_lt (g := fun _ : ℂ => c) Complex.continuous_re continuous_const)
  simpa only [Set.iInter_setOf,id_eq] using isOpen_iInter_of_finite (fun i : Fin n =>
    isOpen_ne_fun continuous_id (continuous_const : Continuous (fun _ : ℂ => (x i:ℂ))))

private theorem graphCount_eventuallyEq_exterior {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E c : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hB : ∀ y,|(G.path y).re| ≤ B) (hV : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) {z : ℂ} (hz : ∀ i,z ≠ (x i:ℂ)) (hcz : z.re < c)
    (hSep : (G.path z.im).re ≠ z.re) :
    dysonGraphCountIntegrand x t E G =ᶠ[𝓝 z]
      (fun w => I*dysonVerticalCountKernel x t E c w-
        if (G.path z.im).re < z.re then (2*Real.pi*I:ℂ)*finiteDysonPhaseGradient x t E w else 0) := by
  have hSide : IsOpen {w : ℂ | (G.path w.im).re < w.re} :=
    isOpen_lt (Complex.continuous_re.comp (G.continuous_path.comp Complex.continuous_im)) Complex.continuous_re
  have hOther : IsOpen {w : ℂ | w.re < (G.path w.im).re} :=
    isOpen_lt Complex.continuous_re (Complex.continuous_re.comp (G.continuous_path.comp Complex.continuous_im))
  have hNC : ∀ᶠ w in 𝓝 z,(∀ i,w ≠ (x i:ℂ)) ∧ w.re < c :=
    (sourceFree_open x c).mem_nhds ⟨hz,hcz⟩
  by_cases hRight : (G.path z.im).re < z.re
  · simp only [if_pos hRight]
    filter_upwards [hSide.mem_nhds hRight,hNC] with w hw hN
    rw [dysonGraphCountIntegrand_eq_extension_of_separated x ht E c G hB hV hM (ne_of_lt hw) hN.2]
    simp only [dysonGraphCountExtension,dysonGraphCutLogDerivative,if_pos hw]
    congr 1
    have h := gaussianInverseHeat_log_derivative_off_nodes x ht E hN.1
    dsimp only at h
    exact congrArg (fun v => (2*Real.pi*I:ℂ)*v) h
  · have hLeft : z.re < (G.path z.im).re := lt_of_le_of_ne (le_of_not_gt hRight) hSep.symm
    simp only [if_neg hRight]
    filter_upwards [hOther.mem_nhds hLeft,hNC] with w hw hN
    rw [sub_zero]
    exact dysonGraphCountIntegrand_eq_verticalKernel_of_left x ht E c G hB hV hM hw hN.2

private theorem nativeRefPair_phaseGradient_observation {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    {l r : ℝ} (U : DysonContourArc l r) :
    nativeReflectedDividedDifferencePair U U (finiteDysonPhaseGradient x t a)=
      nativeReflectedDividedDifferencePair U U (finiteDysonPhaseGradient x t b) := by
  have hShift : finiteDysonPhaseGradient x t a=(fun z => finiteDysonPhaseGradient x t b z-((a-b:ℝ):ℂ)/(t:ℂ)) := by
    funext z
    unfold finiteDysonPhaseGradient
    push_cast
    ring
  have hSlope (z w : ℂ) : dslope (finiteDysonPhaseGradient x t a) z w=
      dslope (finiteDysonPhaseGradient x t b) z w := by
    rw [hShift]
    by_cases he : z=w
    · subst w
      rw [dslope_same,dslope_same,deriv_sub_const]
    · rw [dslope_of_ne _ (Ne.symm he),dslope_of_ne _ (Ne.symm he),slope_def_field,slope_def_field]
      ring
  unfold nativeReflectedDividedDifferencePair nativeDividedDifferencePair
  simp_rw [hSlope]

private theorem nativeRefPair_count_exterior_side {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E c : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hB : ∀ y,|(G.path y).re| ≤ B) (hV : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (hReflect : ∀ y,G.path (-y)=conj (G.path y))
    {l r : ℝ} (hlr : l ≤ r) (U : DysonContourArc l r) (right : Bool)
    (hAvoid : ∀ z ∈ U.path '' Icc l r,∀ i,z ≠ (x i:ℂ))
    (hC : ∀ z ∈ U.path '' Icc l r,z.re < c)
    (hSide : ∀ z ∈ U.path '' Icc l r,
      if right then (G.path z.im).re < z.re else z.re < (G.path z.im).re) :
    nativeReflectedDividedDifferencePair U U (dysonGraphCountIntegrand x t E G)=
      nativeReflectedDividedDifferencePair U U (fun z => I*dysonVerticalCountKernel x t E c z)-
      if right then (2*Real.pi*I:ℂ)*nativeReflectedDividedDifferencePair U U (finiteDysonPhaseGradient x t E) else 0 := by
  let S := {z : ℂ | (∀ i,z ≠ (x i:ℂ)) ∧ z.re < c}
  have hS : IsOpen S := sourceFree_open x c
  have hQ := sourceFree_exterior_diff x ht E c
  have hGrad := (differentiableOn_phaseGradient_nonreal x t E).mono (fun z (hz : z ∈ S) => hz.1)
  have hU : U.path '' Icc l r ⊆ S := fun z hz => ⟨hAvoid z hz,hC z hz⟩
  have hUS : U.conjugate.path '' Icc l r ⊆ S := by
    rintro z ⟨q,hq,rfl⟩
    refine ⟨?_,by simpa only [DysonContourArc.conjugate,Complex.conj_re] using hC _ (mem_image_of_mem _ hq)⟩
    intro i he
    apply hAvoid _ (mem_image_of_mem _ hq) i
    have h := congrArg (starRingEnd ℂ) he
    simpa only [DysonContourArc.conjugate,Complex.conj_conj,Complex.conj_ofReal] using h
  have hEach (z : ℂ) (hz : z ∈ U.path '' Icc l r ∪ U.conjugate.path '' Icc l r) :
      dysonGraphCountIntegrand x t E G =ᶠ[𝓝 z]
        (fun w => I*dysonVerticalCountKernel x t E c w-
          if right then (2*Real.pi*I:ℂ)*finiteDysonPhaseGradient x t E w else 0) := by
    have hzData : z ∈ S ∧ (if right then (G.path z.im).re < z.re else z.re < (G.path z.im).re) := by
      rcases hz with hz|⟨q,hq,rfl⟩
      · exact ⟨hU hz,hSide z hz⟩
      · refine ⟨hUS (mem_image_of_mem _ hq),?_⟩
        simpa only [DysonContourArc.conjugate,Complex.conj_re,Complex.conj_im,hReflect] using
          hSide _ (mem_image_of_mem _ hq)
    have hSep : (G.path z.im).re ≠ z.re := by
      cases right
      · exact ne_of_gt hzData.2
      · exact ne_of_lt hzData.2
    have hEq := graphCount_eventuallyEq_exterior x ht E c G hB hV hM hzData.1.1 hzData.1.2 hSep
    cases right
    · simpa only [Bool.false_eq_true,if_false,if_neg (not_lt.mpr hzData.2.le)] using hEq
    · simp only [if_true] at hzData
      simpa only [if_true,if_pos hzData.2] using hEq
  have hEq := nativeRefPair_congr_eventually hlr hlr U U (fun z hz =>
    hEach z (by rcases hz with hz|hz <;> exact hz))
  cases right
  · simpa only [Bool.false_eq_true,if_false,sub_zero] using hEq
  · simp only [if_true] at hEq ⊢
    rw [hEq,nativeRefPair_sub hlr hlr U U (fun z => I*dysonVerticalCountKernel x t E c z)
        (fun z => (2*Real.pi*I:ℂ)*finiteDysonPhaseGradient x t E z) hS hQ (hGrad.const_mul (2*Real.pi*I)) hU hU hUS hUS,
      nativeRefPair_const_mul]
    rw [nativeRefPair_const_mul (2*Real.pi*I) U U (finiteDysonPhaseGradient x t E)]

theorem dyson_two_color_far_self_pair_split_of_source_avoidance {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (a b c : ℝ) (GA GB : VerticalGraph) {BA BB MA MB : ℝ}
    (hBA : ∀ y,|(GA.path y).re| ≤ BA) (hVA : AEStronglyMeasurable GA.velocity volume)
    (hMA : ∀ y,‖GA.velocity y‖ ≤ MA) (hReflectA : ∀ y,GA.path (-y)=conj (GA.path y))
    (hBB : ∀ y,|(GB.path y).re| ≤ BB) (hVB : AEStronglyMeasurable GB.velocity volume)
    (hMB : ∀ y,‖GB.velocity y‖ ≤ MB) (hReflectB : ∀ y,GB.path (-y)=conj (GB.path y))
    {la ra lb rb ua va ub vb : ℝ}
    (LA : DysonContourArc la ra) (LB : DysonContourArc lb rb)
    (RA : DysonContourArc ua va) (RB : DysonContourArc ub vb)
    (hLB : lb ≤ rb) (hRA : ua ≤ va)
    (hLeft : ∀ z ∈ LB.path '' Icc lb rb,(∀ i,z ≠ (x i:ℂ)) ∧ z.re < c ∧
      z.re < (GA.path z.im).re ∧ z.re < (GB.path z.im).re)
    (hRight : ∀ z ∈ RA.path '' Icc ua va,(∀ i,z ≠ (x i:ℂ)) ∧ z.re < c ∧
      (GA.path z.im).re < z.re ∧ (GB.path z.im).re < z.re) :
    let HA := dysonGraphCountIntegrand x t a GA
    let HB := dysonGraphCountIntegrand x t b GB
    let ΔQ := fun z => I*dysonVerticalCountKernel x t a c z-I*dysonVerticalCountKernel x t b c z
    nativeReflectedDividedDifferencePair LA LA HA+nativeReflectedDividedDifferencePair LB LB HA-
      nativeReflectedDividedDifferencePair RA RA HB-nativeReflectedDividedDifferencePair RB RB HB=
      (nativeReflectedDividedDifferencePair LA LA HA-nativeReflectedDividedDifferencePair RA RA HA)+
      (nativeReflectedDividedDifferencePair LB LB HB-nativeReflectedDividedDifferencePair RB RB HB)+
      nativeReflectedDividedDifferencePair LB LB ΔQ+nativeReflectedDividedDifferencePair RA RA ΔQ := by
  intro HA HB ΔQ
  let S := {z : ℂ | (∀ i,z ≠ (x i:ℂ)) ∧ z.re < c}
  have hS : IsOpen S := sourceFree_open x c
  have hQA := sourceFree_exterior_diff x ht a c
  have hQB := sourceFree_exterior_diff x ht b c
  have hDifference {l r : ℝ} (hlr : l ≤ r) (U : DysonContourArc l r)
      (hU : U.path '' Icc l r ⊆ S) :
      nativeReflectedDividedDifferencePair U U ΔQ=
        nativeReflectedDividedDifferencePair U U (fun z => I*dysonVerticalCountKernel x t a c z)-
        nativeReflectedDividedDifferencePair U U (fun z => I*dysonVerticalCountKernel x t b c z) := by
    have hUS : U.conjugate.path '' Icc l r ⊆ S := by
      rintro z ⟨q,hq,rfl⟩
      have h := hU (mem_image_of_mem _ hq)
      refine ⟨?_,by simpa only [DysonContourArc.conjugate,Complex.conj_re] using h.2⟩
      intro i he
      apply h.1 i
      have h' := congrArg (starRingEnd ℂ) he
      simpa only [DysonContourArc.conjugate,Complex.conj_conj,Complex.conj_ofReal] using h' 
    exact nativeRefPair_sub hlr hlr U U (fun z => I*dysonVerticalCountKernel x t a c z)
      (fun z => I*dysonVerticalCountKernel x t b c z) hS hQA hQB hU hU hUS hUS
  have hLA := nativeRefPair_count_exterior_side x ht a c GA hBA hVA hMA hReflectA hLB LB false
    (fun z hz => (hLeft z hz).1) (fun z hz => (hLeft z hz).2.1) (fun z hz => (hLeft z hz).2.2.1)
  have hLB' := nativeRefPair_count_exterior_side x ht b c GB hBB hVB hMB hReflectB hLB LB false
    (fun z hz => (hLeft z hz).1) (fun z hz => (hLeft z hz).2.1) (fun z hz => (hLeft z hz).2.2.2)
  have hRA' := nativeRefPair_count_exterior_side x ht a c GA hBA hVA hMA hReflectA hRA RA true
    (fun z hz => (hRight z hz).1) (fun z hz => (hRight z hz).2.1) (fun z hz => (hRight z hz).2.2.1)
  have hRB := nativeRefPair_count_exterior_side x ht b c GB hBB hVB hMB hReflectB hRA RA true
    (fun z hz => (hRight z hz).1) (fun z hz => (hRight z hz).2.1) (fun z hz => (hRight z hz).2.2.2)
  simp only [Bool.false_eq_true,if_false,if_true,sub_zero] at hLA hLB' hRA' hRB
  have hΔL := hDifference hLB LB (fun z hz => ⟨(hLeft z hz).1,(hLeft z hz).2.1⟩)
  have hΔR := hDifference hRA RA (fun z hz => ⟨(hRight z hz).1,(hRight z hz).2.1⟩)
  have hGrad := nativeRefPair_phaseGradient_observation x t a b RA
  dsimp only [HA,HB]
  linear_combination hLA-hLB'+hRA'-hRB-hΔL-hΔR-(2*Real.pi*I)*hGrad

end
end AggarwalHuang

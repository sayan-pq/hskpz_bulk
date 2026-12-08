import AggarwalHuang.DysonEnclosingDividedDifferenceResidues
import AggarwalHuang.DysonSeparateBallDividedDifferencePair
import AggarwalHuang.DysonMorseComplementGradientInfinity

/-! # The coupled count self-pairs reduce in the nonreal domains

The actual exterior Gaussian transform contains the complete analytic remainder
and all signed source poles.  Both half-plane deformations are performed before
any estimate.  The observation difference and the full right phase jump remain
explicit; no cancellation or remainder rate is an input.
-/
namespace AggarwalHuang
open Complex Set Metric Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000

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

theorem differentiableOn_dysonExteriorCount_nonreal_left {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E c : ℝ) :
    DifferentiableOn ℂ (fun z => I*dysonVerticalCountKernel x t E c z)
      {z : ℂ | z.im ≠ 0 ∧ z.re < c} := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  have hNZ : ∀ z ∈ {z : ℂ | z.im ≠ 0 ∧ z.re < c},F z ≠ 0 := by
    intro z hz
    apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
    intro i he
    exact hz.1 (by rw [he];simp only [Complex.ofReal_im])
  exact ((((differentiable_gaussianInverseHeatIntegrand _ _ _).differentiableOn.inv hNZ).mul
    ((differentiableOn_verticalGaussianDoublePole_left (dysonStartingPolynomial x) ht E c).mono
      (fun _ hz => hz.2))).const_mul I)

private theorem differentiableOn_phaseGradient_nonreal {n : ℕ} (x : Fin n → ℝ) (t E : ℝ) :
    DifferentiableOn ℂ (finiteDysonPhaseGradient x t E) {z : ℂ | z.im ≠ 0} := by
  apply DifferentiableOn.add
  · exact ((differentiable_id.sub_const (E:ℂ)).div_const (t:ℂ)).differentiableOn
  · apply DifferentiableOn.fun_sum
    intro i _ z hz
    exact ((differentiableAt_id.sub_const (x i:ℂ)).inv (sub_ne_zero.mpr (by
      intro he
      change z=(x i:ℂ) at he
      exact hz (by rw [he];simp only [Complex.ofReal_im])))).differentiableWithinAt

private theorem graphCount_eventuallyEq_exterior {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E c : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hB : ∀ y,|(G.path y).re| ≤ B) (hV : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) {z : ℂ} (hz : z.im ≠ 0) (hcz : z.re < c)
    (hSep : (G.path z.im).re ≠ z.re) :
    dysonGraphCountIntegrand x t E G =ᶠ[𝓝 z]
      (fun w => I*dysonVerticalCountKernel x t E c w-
        if (G.path z.im).re < z.re then (2*Real.pi*I:ℂ)*finiteDysonPhaseGradient x t E w else 0) := by
  have hSide : IsOpen {w : ℂ | (G.path w.im).re < w.re} :=
    isOpen_lt (Complex.continuous_re.comp (G.continuous_path.comp Complex.continuous_im)) Complex.continuous_re
  have hOther : IsOpen {w : ℂ | w.re < (G.path w.im).re} :=
    isOpen_lt Complex.continuous_re (Complex.continuous_re.comp (G.continuous_path.comp Complex.continuous_im))
  have hNC : ∀ᶠ w in 𝓝 z,w.im ≠ 0 ∧ w.re < c :=
    ((isOpen_ne.preimage Complex.continuous_im).inter (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds ⟨hz,hcz⟩
  by_cases hRight : (G.path z.im).re < z.re
  · simp only [if_pos hRight]
    filter_upwards [hSide.mem_nhds hRight,hNC] with w hw hN
    rw [dysonGraphCountIntegrand_eq_extension_of_separated x ht E c G hB hV hM (ne_of_lt hw) hN.2]
    simp only [dysonGraphCountExtension,dysonGraphCutLogDerivative,if_pos hw]
    congr 1
    have h := deriv_gaussianInverseHeatIntegrand_div_eq_phaseDeriv x ht E w
      (fun i => Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hN.1)))
    exact congrArg (fun v => (2*Real.pi*I:ℂ)*v) h
  · have hLeft : z.re < (G.path z.im).re := lt_of_le_of_ne (le_of_not_gt hRight) hSep.symm
    simp only [if_neg hRight]
    filter_upwards [hOther.mem_nhds hLeft,hNC] with w hw hN
    rw [sub_zero]
    exact dysonGraphCountIntegrand_eq_verticalKernel_of_left x ht E c G hB hV hM hw hN.2

theorem dyson_mixed_count_self_pairs_eq_exterior_connector_and_jump
    {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E₁ E₂ : ℝ)
    (G₁ G₂ : VerticalGraph) {B₁ B₂ M₁ M₂ : ℝ}
    (hB₁ : ∀ y,|(G₁.path y).re| ≤ B₁) (hV₁ : AEStronglyMeasurable G₁.velocity volume)
    (hM₁ : ∀ y,‖G₁.velocity y‖ ≤ M₁) (hReflect₁ : ∀ y,G₁.path (-y)=conj (G₁.path y))
    (hB₂ : ∀ y,|(G₂.path y).re| ≤ B₂) (hV₂ : AEStronglyMeasurable G₂.velocity volume)
    (hM₂ : ∀ y,‖G₂.velocity y‖ ≤ M₂) (hReflect₂ : ∀ y,G₂.path (-y)=conj (G₂.path y))
    {a b j k l r p q : ℝ} (hab : a ≤ b) (hjk : j ≤ k) (hlr : l ≤ r) (hpq : p ≤ q)
    (L : DysonContourArc a b) (R : DysonContourArc j k)
    (C : DysonContourArc l r) (T : DysonContourArc p q)
    (hUpper : ∀ z ∈ (L.path '' Icc a b ∪ R.path '' Icc j k) ∪
      (C.path '' Icc l r ∪ T.path '' Icc p q),0 < z.im)
    (hLeft : ∀ z ∈ L.path '' Icc a b,z.re < (G₁.path z.im).re)
    (hRight : ∀ z ∈ R.path '' Icc j k,(G₂.path z.im).re < z.re)
    (hCS : C.path l=L.path a) (hCE : C.path r=R.path j)
    (hTS : T.path p=L.path b) (hTE : T.path q=R.path k) :
    ∃ c : ℝ,(∀ i,x i < c) ∧
      let Q₁ := fun z => I*dysonVerticalCountKernel x t E₁ c z
      let Q₂ := fun z => I*dysonVerticalCountKernel x t E₂ c z
      nativeReflectedDividedDifferencePair L L (dysonGraphCountIntegrand x t E₁ G₁)-
        nativeReflectedDividedDifferencePair R R (dysonGraphCountIntegrand x t E₂ G₂)=
      nativeReflectedDividedDifferencePair C L Q₁+nativeReflectedDividedDifferencePair C R Q₁-
        nativeReflectedDividedDifferencePair T L Q₁-nativeReflectedDividedDifferencePair T R Q₁+
        nativeReflectedDividedDifferencePair R R (fun z => Q₁ z-Q₂ z)+
        (2*Real.pi*I:ℂ)*nativeReflectedDividedDifferencePair R R (finiteDysonPhaseGradient x t E₂) := by
  let K := (L.path '' Icc a b ∪ R.path '' Icc j k) ∪ (C.path '' Icc l r ∪ T.path '' Icc p q)
  have hK : IsCompact K := ((isCompact_Icc.image_of_continuousOn L.continuousOn_path).union
    (isCompact_Icc.image_of_continuousOn R.continuousOn_path)).union
    ((isCompact_Icc.image_of_continuousOn C.continuousOn_path).union
      (isCompact_Icc.image_of_continuousOn T.continuousOn_path))
  obtain ⟨ρ,hρ,hBall⟩ := AggarwalHuang.IsCompact.exists_upper_tangent_ball hK hUpper
  let c := max (ρ+1) (1+∑ i : Fin n,|x i|)
  have hcρ : ρ < c := (lt_add_one ρ).trans_le (le_max_left _ _)
  have hcX (i : Fin n) : x i < c := by
    have hXi : |x i| ≤ ∑ j : Fin n,|x j| := Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
    exact (le_abs_self (x i)).trans hXi |>.trans_lt (lt_add_one _ |>.trans_le (by simpa only [add_comm] using le_max_right (ρ+1) (1+∑ j : Fin n,|x j|)))
  let S := ball ((ρ:ℂ)*I) ρ ∪ ball (conj ((ρ:ℂ)*I)) ρ
  have hS : IsOpen S := isOpen_ball.union isOpen_ball
  have hSMap : S ⊆ {z : ℂ | z.im ≠ 0 ∧ z.re < c} := by
    intro z hz
    rcases hz with hz|hz
    · have h := upper_tangent_ball_subset_upper_left ρ hz
      exact ⟨h.1.ne',h.2.trans_le (by dsimp only [c];exact le_max_left _ _)⟩
    · have hConj : conj z ∈ ball ((ρ:ℂ)*I) ρ := by
        rw [mem_ball] at hz ⊢
        have hDist := Complex.dist_conj_conj z (conj ((ρ:ℂ)*I))
        rw [Complex.conj_conj] at hDist
        rwa [hDist]
      have h := upper_tangent_ball_subset_upper_left ρ hConj
      have hIm : z.im ≠ 0 := by simpa only [Complex.conj_im,neg_ne_zero] using h.1.ne'
      exact ⟨hIm,by simpa only [Complex.conj_re] using h.2.trans_le (by dsimp only [c];exact le_max_left _ _)⟩
  let Q₁ := fun z => I*dysonVerticalCountKernel x t E₁ c z
  let Q₂ := fun z => I*dysonVerticalCountKernel x t E₂ c z
  have hQ₁ : DifferentiableOn ℂ Q₁ S := (differentiableOn_dysonExteriorCount_nonreal_left x ht E₁ c).mono hSMap
  have hQ₂ : DifferentiableOn ℂ Q₂ S := (differentiableOn_dysonExteriorCount_nonreal_left x ht E₂ c).mono hSMap
  have hD : DifferentiableOn ℂ (finiteDysonPhaseGradient x t E₂) S :=
    (differentiableOn_phaseGradient_nonreal x t E₂).mono (fun z hz => (hSMap hz).1)
  have hLB : L.path '' Icc a b ⊆ ball ((ρ:ℂ)*I) ρ := fun z hz => hBall (Or.inl (Or.inl hz))
  have hRB : R.path '' Icc j k ⊆ ball ((ρ:ℂ)*I) ρ := fun z hz => hBall (Or.inl (Or.inr hz))
  have hCB : C.path '' Icc l r ⊆ ball ((ρ:ℂ)*I) ρ := fun z hz => hBall (Or.inr (Or.inl hz))
  have hTB : T.path '' Icc p q ⊆ ball ((ρ:ℂ)*I) ρ := fun z hz => hBall (Or.inr (Or.inr hz))
  have hLC := L.conjugate_image_subset_conjugate_ball hLB
  have hRC := R.conjugate_image_subset_conjugate_ball hRB
  have hLMeta (z : ℂ) (hz : z ∈ L.path '' Icc a b ∪ L.conjugate.path '' Icc a b) :
      z.im ≠ 0 ∧ z.re < c ∧ z.re < (G₁.path z.im).re := by
    rcases hz with hz|hz
    · have hN := hSMap (Or.inl (hLB hz))
      exact ⟨hN.1,hN.2,hLeft z hz⟩
    · obtain ⟨s,hs,rfl⟩ := hz
      have hN := hSMap (Or.inr (hLC (mem_image_of_mem _ hs)))
      refine ⟨hN.1,hN.2,?_⟩
      change (conj (L.path s)).re < (G₁.path (conj (L.path s)).im).re
      simpa only [Complex.conj_re,Complex.conj_im,hReflect₁] using hLeft _ (mem_image_of_mem _ hs)
  have hRMeta (z : ℂ) (hz : z ∈ R.path '' Icc j k ∪ R.conjugate.path '' Icc j k) :
      z.im ≠ 0 ∧ z.re < c ∧ (G₂.path z.im).re < z.re := by
    rcases hz with hz|hz
    · have hN := hSMap (Or.inl (hRB hz))
      exact ⟨hN.1,hN.2,hRight z hz⟩
    · obtain ⟨s,hs,rfl⟩ := hz
      have hN := hSMap (Or.inr (hRC (mem_image_of_mem _ hs)))
      refine ⟨hN.1,hN.2,?_⟩
      change (G₂.path (conj (R.path s)).im).re < (conj (R.path s)).re
      simpa only [Complex.conj_re,Complex.conj_im,hReflect₂] using hRight _ (mem_image_of_mem _ hs)
  have hLEq : nativeReflectedDividedDifferencePair L L (dysonGraphCountIntegrand x t E₁ G₁)=
      nativeReflectedDividedDifferencePair L L Q₁ := by
    apply nativeRefPair_congr_eventually hab hab L L
    rintro z (hz|hz)
    all_goals
      have h := hLMeta z hz
      have hCut : ¬(G₁.path z.im).re < z.re := not_lt_of_ge h.2.2.le
      simpa only [if_neg hCut,sub_zero,Q₁] using
        graphCount_eventuallyEq_exterior x ht E₁ c G₁ hB₁ hV₁ hM₁ h.1 h.2.1 (ne_of_gt h.2.2)
  have hREq : nativeReflectedDividedDifferencePair R R (dysonGraphCountIntegrand x t E₂ G₂)=
      nativeReflectedDividedDifferencePair R R (fun z => Q₂ z-(2*Real.pi*I:ℂ)*finiteDysonPhaseGradient x t E₂ z) := by
    apply nativeRefPair_congr_eventually hjk hjk R R
    rintro z (hz|hz)
    all_goals
      have h := hRMeta z hz
      simpa only [if_pos h.2.2,Q₂] using
        graphCount_eventuallyEq_exterior x ht E₂ c G₂ hB₂ hV₂ hM₂ h.1 h.2.1 (ne_of_lt h.2.2)
  have hRSub := nativeRefPair_sub hjk hjk R R Q₂
    (fun z => (2*Real.pi*I:ℂ)*finiteDysonPhaseGradient x t E₂ z) hS hQ₂
      (hD.const_mul _) (hRB.trans subset_union_left) (hRB.trans subset_union_left)
      (hRC.trans subset_union_right) (hRC.trans subset_union_right)
  rw [nativeRefPair_const_mul (2*Real.pi*I:ℂ) R R (finiteDysonPhaseGradient x t E₂)] at hRSub
  have hObs := nativeRefPair_sub hjk hjk R R Q₁ Q₂ hS hQ₁ hQ₂
    (hRB.trans subset_union_left) (hRB.trans subset_union_left)
    (hRC.trans subset_union_right) (hRC.trans subset_union_right)
  have hChainL := nativeReflectedDividedDifferencePair_four_endpoint_chain hab hjk hlr hpq hab
    L R C T L hQ₁ hLB hRB hCB hTB hLB hCS hCE hTS hTE
  have hChainR := nativeReflectedDividedDifferencePair_four_endpoint_chain hab hjk hlr hpq hjk
    L R C T R hQ₁ hLB hRB hCB hTB hRB hCS hCE hTS hTE
  rw [nativeReflectedDividedDifferencePair_swap_on_conjugate_balls hjk hab R L hQ₁ hRB hLB] at hChainL
  refine ⟨c,hcX,?_⟩
  dsimp only
  rw [hLEq,hREq,hRSub]
  linear_combination hChainL+hChainR-hObs

end
end AggarwalHuang

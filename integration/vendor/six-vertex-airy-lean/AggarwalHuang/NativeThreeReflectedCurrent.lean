import AggarwalHuang.DysonExteriorCountClosedDifference
import AggarwalHuang.DysonHolomorphicDividedDifferencePolarization

/-! # Exact reflected currents of three joined native pieces -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory Filter
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2800000

def nativeThreeReflectedDividedDifferenceSelfCurrent {a b c d e f : ℝ}
    (L : DysonContourArc a b) (K : DysonContourArc c d) (R : DysonContourArc e f) (H : ℂ → ℂ) : ℂ :=
  nativeReflectedDividedDifferencePair L L H+nativeReflectedDividedDifferencePair L K H+
    nativeReflectedDividedDifferencePair L R H+nativeReflectedDividedDifferencePair K L H+
    nativeReflectedDividedDifferencePair K K H+nativeReflectedDividedDifferencePair K R H+
    nativeReflectedDividedDifferencePair R L H+nativeReflectedDividedDifferencePair R K H+
    nativeReflectedDividedDifferencePair R R H

private def currentStraightArc (z w : ℂ) : DysonContourArc 0 1 where
  path := fun q => z+(q:ℂ)*(w-z)
  velocity := fun _ => w-z
  continuousOn_path := by fun_prop
  hasDerivWithinAt_path := fun q _ => by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := q)).mul_const (w-z)).const_add z
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using h.hasDerivWithinAt
  intervalIntegrable_velocity := continuous_const.intervalIntegrable 0 1

@[simp] private theorem currentStraightArc_start (z w : ℂ) : (currentStraightArc z w).path 0=z := by
  simp only [currentStraightArc,Complex.ofReal_zero,zero_mul,add_zero]

@[simp] private theorem currentStraightArc_finish (z w : ℂ) : (currentStraightArc z w).path 1=w := by
  change z+(1:ℂ)*(w-z)=w
  ring

private theorem currentStraightArc_image_ball {z w center : ℂ} {radius : ℝ}
    (hz : z ∈ ball center radius) (hw : w ∈ ball center radius) :
    (currentStraightArc z w).path '' Icc 0 1 ⊆ ball center radius := by
  rintro v ⟨q,hq,rfl⟩
  simpa only [currentStraightArc,Complex.real_smul] using
    (convex_ball center radius).add_smul_sub_mem hz hw hq

private theorem three_joined_pair_eq_straight {a b c d e f g h : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f) (hgh : g ≤ h)
    (L : DysonContourArc a b) (K : DysonContourArc c d) (R : DysonContourArc e f) (T : DysonContourArc g h)
    {H : ℂ → ℂ} {center : ℂ} {radius : ℝ} {A B : ℂ}
    (hH : DifferentiableOn ℂ H (ball center radius))
    (hL : L.path '' Icc a b ⊆ ball center radius) (hK : K.path '' Icc c d ⊆ ball center radius)
    (hR : R.path '' Icc e f ⊆ ball center radius) (hT : T.path '' Icc g h ⊆ ball center radius)
    (hStart : L.path a=A) (hJoin₁ : L.path b=K.path c) (hJoin₂ : K.path d=R.path e) (hFinish : R.path f=B) :
    nativeDividedDifferencePair L T H+nativeDividedDifferencePair K T H+nativeDividedDifferencePair R T H=
      nativeDividedDifferencePair (currentStraightArc A B) T H := by
  let M := currentStraightArc A (K.path d)
  let C := currentStraightArc A B
  have hA : A ∈ ball center radius := hStart ▸ hL (mem_image_of_mem _ (left_mem_Icc.mpr hab))
  have hB : B ∈ ball center radius := hFinish ▸ hR (mem_image_of_mem _ (right_mem_Icc.mpr hef))
  have hM : M.path '' Icc 0 1 ⊆ ball center radius :=
    currentStraightArc_image_ball hA (hK (mem_image_of_mem _ (right_mem_Icc.mpr hcd)))
  have hC : C.path '' Icc 0 1 ⊆ ball center radius := currentStraightArc_image_ball hA hB
  have h₁ := nativeDividedDifferencePair_endpoint_chain_on_ball (by norm_num : (0:ℝ)≤1) hcd hab hgh
    M K L T hH hM hK hL hT (by simp only [M,currentStraightArc_finish])
    (by simpa only [M,currentStraightArc_start] using hStart) hJoin₁
  have h₂ := nativeDividedDifferencePair_endpoint_chain_on_ball (by norm_num : (0:ℝ)≤1) hef (by norm_num : (0:ℝ)≤1) hgh
    C R M T hH hC hR hM hT (by simpa only [C,currentStraightArc_finish] using hFinish.symm)
    (by simp only [M,C,currentStraightArc_start]) (by simpa only [M,currentStraightArc_finish] using hJoin₂)
  change nativeDividedDifferencePair L T H+nativeDividedDifferencePair K T H+nativeDividedDifferencePair R T H=
    nativeDividedDifferencePair C T H
  linear_combination -h₁-h₂

theorem nativeThreeReflectedCurrent_eq_zero_of_left_holomorphic
    {a b c d e f C A B : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f)
    (L : DysonContourArc a b) (K : DysonContourArc c d) (R : DysonContourArc e f)
    (hStart : L.path a=(A:ℂ)) (hJoin₁ : L.path b=K.path c) (hJoin₂ : K.path d=R.path e) (hFinish : R.path f=(B:ℂ))
    (hLeftL : ∀ z ∈ L.path '' Icc a b,z.re<C) (hLeftK : ∀ z ∈ K.path '' Icc c d,z.re<C)
    (hLeftR : ∀ z ∈ R.path '' Icc e f,z.re<C)
    (H : ℂ → ℂ) (hH : DifferentiableOn ℂ H {z : ℂ | z.re<C}) :
    nativeThreeReflectedDividedDifferenceSelfCurrent L K R H=0 := by
  let S := (L.path '' Icc a b ∪ K.path '' Icc c d) ∪ R.path '' Icc e f
  have hS : IsCompact S := ((isCompact_Icc.image_of_continuousOn L.continuousOn_path).union
    (isCompact_Icc.image_of_continuousOn K.continuousOn_path)).union
      (isCompact_Icc.image_of_continuousOn R.continuousOn_path)
  have hLeft : ∀ z ∈ S,z.re<C := by
    rintro z ((hz|hz)|hz)
    · exact hLeftL z hz
    · exact hLeftK z hz
    · exact hLeftR z hz
  obtain ⟨ρ,-,hBall,hBallLeft⟩ := AggarwalHuang.IsCompact.exists_left_halfPlane_ball hS hLeft
  let center : ℂ := ((C-ρ:ℝ):ℂ)
  have hL : L.path '' Icc a b ⊆ ball center ρ := fun _ hz => hBall (Or.inl (Or.inl hz))
  have hK : K.path '' Icc c d ⊆ ball center ρ := fun _ hz => hBall (Or.inl (Or.inr hz))
  have hR : R.path '' Icc e f ⊆ ball center ρ := fun _ hz => hBall (Or.inr hz)
  have hLC : L.conjugate.path '' Icc a b ⊆ ball center ρ := by
    simpa only [center,Complex.conj_ofReal] using L.conjugate_image_subset_conjugate_ball hL
  have hKC : K.conjugate.path '' Icc c d ⊆ ball center ρ := by
    simpa only [center,Complex.conj_ofReal] using K.conjugate_image_subset_conjugate_ball hK
  have hRC : R.conjugate.path '' Icc e f ⊆ ball center ρ := by
    simpa only [center,Complex.conj_ofReal] using R.conjugate_image_subset_conjugate_ball hR
  have hD : DifferentiableOn ℂ H (ball center ρ) := hH.mono hBallLeft
  have hStartC : L.conjugate.path a=(A:ℂ) := by change conj (L.path a)=(A:ℂ);rw [hStart,Complex.conj_ofReal]
  have hFinishC : R.conjugate.path f=(B:ℂ) := by change conj (R.path f)=(B:ℂ);rw [hFinish,Complex.conj_ofReal]
  have hJoin₁C : L.conjugate.path b=K.conjugate.path c := congrArg conj hJoin₁
  have hJoin₂C : K.conjugate.path d=R.conjugate.path e := congrArg conj hJoin₂
  have hRow {j k : ℝ} (hjk : j ≤ k) (T : DysonContourArc j k)
      (hT : T.path '' Icc j k ⊆ ball center ρ) (hTC : T.conjugate.path '' Icc j k ⊆ ball center ρ) :
      nativeReflectedDividedDifferencePair L T H+nativeReflectedDividedDifferencePair K T H+
        nativeReflectedDividedDifferencePair R T H=0 := by
    have h₀₀ := three_joined_pair_eq_straight hab hcd hef hjk L K R T hD hL hK hR hT hStart hJoin₁ hJoin₂ hFinish
    have h₀₁ := three_joined_pair_eq_straight hab hcd hef hjk L K R T.conjugate hD hL hK hR hTC hStart hJoin₁ hJoin₂ hFinish
    have h₁₀ := three_joined_pair_eq_straight hab hcd hef hjk L.conjugate K.conjugate R.conjugate T hD hLC hKC hRC hT
      hStartC hJoin₁C hJoin₂C hFinishC
    have h₁₁ := three_joined_pair_eq_straight hab hcd hef hjk L.conjugate K.conjugate R.conjugate T.conjugate hD hLC hKC hRC hTC
      hStartC hJoin₁C hJoin₂C hFinishC
    unfold nativeReflectedDividedDifferencePair
    linear_combination h₀₀-h₀₁-h₁₀+h₁₁
  have h₁ := hRow hab L hL hLC
  have h₂ := hRow hcd K hK hKC
  have h₃ := hRow hef R hR hRC
  unfold nativeThreeReflectedDividedDifferenceSelfCurrent
  linear_combination h₁+h₂+h₃

private theorem slitPlane_of_nonnegative_re_ne_zero {z : ℂ} (hRe : 0 ≤ z.re) (hN : z ≠ 0) : z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  rcases lt_or_eq_of_le hRe with h|h
  · exact Or.inl h
  · right
    intro hi
    apply hN
    exact Complex.ext h.symm hi

private theorem weak_upper_rotated_pole_slit {z : ℂ} {s : ℝ} (hz : 0 ≤ z.im) (hN : z ≠ (s:ℂ)) :
    (-I)*(z-(s:ℂ)) ∈ Complex.slitPlane := by
  apply slitPlane_of_nonnegative_re_ne_zero
  · simpa only [neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg,Complex.sub_im,Complex.ofReal_im,sub_zero] using hz
  · exact mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (sub_ne_zero.mpr hN)

private theorem weak_upper_conjugate_rotated_pole_slit {z : ℂ} {s : ℝ} (hz : 0 ≤ z.im) (hN : z ≠ (s:ℂ)) :
    I*(conj z-(s:ℂ)) ∈ Complex.slitPlane := by
  apply slitPlane_of_nonnegative_re_ne_zero
  · simpa only [Complex.I_mul_re,Complex.sub_im,Complex.conj_im,Complex.ofReal_im,sub_zero,neg_neg] using hz
  · apply mul_ne_zero I_ne_zero
    apply sub_ne_zero.mpr
    intro h
    apply hN
    have hh := congrArg conj h
    simpa only [Complex.conj_conj,Complex.conj_ofReal] using hh

private def reflectedPoleEndpoint (s : ℝ) (z : ℂ) : ℂ :=
  Complex.log ((-I)*(z-(s:ℂ)))-Complex.log (I*(conj z-(s:ℂ)))

private theorem nativeReflectedPoleIntegral_eq_rotated_endpoints_of_nonnegative
    {a b s : ℝ} (hab : a ≤ b) (U : DysonContourArc a b)
    (hUpper : ∀ q ∈ Icc a b,0 ≤ (U.path q).im)
    (hAvoid : (s:ℂ) ∉ U.path '' Icc a b) :
    nativeReflectedPoleIntegral U (s:ℂ)=reflectedPoleEndpoint s (U.path b)-reflectedPoleEndpoint s (U.path a) := by
  have hSlit : ∀ q ∈ Icc a b,(-I)*(U.path q-(s:ℂ)) ∈ Complex.slitPlane := fun q hq =>
    weak_upper_rotated_pole_slit (hUpper q hq) (fun he => hAvoid ⟨q,hq,he⟩)
  have hSlitC : ∀ q ∈ Icc a b,I*(U.conjugate.path q-(s:ℂ)) ∈ Complex.slitPlane := fun q hq =>
    weak_upper_conjugate_rotated_pole_slit (hUpper q hq) (fun he => hAvoid ⟨q,hq,he⟩)
  unfold nativeReflectedPoleIntegral
  rw [U.integral_simplePole_of_slit hab (s:ℂ) (-I) (neg_ne_zero.mpr I_ne_zero) hSlit,
    U.conjugate.integral_simplePole_of_slit hab (s:ℂ) I I_ne_zero hSlitC]
  change _=reflectedPoleEndpoint s (U.path b)-reflectedPoleEndpoint s (U.path a)
  dsimp only [reflectedPoleEndpoint,DysonContourArc.conjugate]
  ring

theorem three_native_reflected_pole_integrals_eq_neg_two_pi_I
    {a b c d e f A B s : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f)
    (L : DysonContourArc a b) (K : DysonContourArc c d) (R : DysonContourArc e f)
    (hStart : L.path a=(A:ℂ)) (hJoin₁ : L.path b=K.path c) (hJoin₂ : K.path d=R.path e) (hFinish : R.path f=(B:ℂ))
    (hUL : ∀ q ∈ Icc a b,0 ≤ (L.path q).im) (hUK : ∀ q ∈ Icc c d,0 ≤ (K.path q).im)
    (hUR : ∀ q ∈ Icc e f,0 ≤ (R.path q).im)
    (hNL : (s:ℂ) ∉ L.path '' Icc a b) (hNK : (s:ℂ) ∉ K.path '' Icc c d) (hNR : (s:ℂ) ∉ R.path '' Icc e f)
    (hAs : A < s) (hsB : s < B) :
    nativeReflectedPoleIntegral L (s:ℂ)+nativeReflectedPoleIntegral K (s:ℂ)+nativeReflectedPoleIntegral R (s:ℂ)= -(2*Real.pi*I:ℂ) := by
  calc
    _=reflectedPoleEndpoint s (B:ℂ)-reflectedPoleEndpoint s (A:ℂ) := by
      rw [nativeReflectedPoleIntegral_eq_rotated_endpoints_of_nonnegative hab L hUL hNL,
        nativeReflectedPoleIntegral_eq_rotated_endpoints_of_nonnegative hcd K hUK hNK,
        nativeReflectedPoleIntegral_eq_rotated_endpoints_of_nonnegative hef R hUR hNR,
        hJoin₁,hJoin₂,hStart,hFinish]
      ring
    _=_ := by
      dsimp only [reflectedPoleEndpoint]
      simp only [Complex.conj_ofReal]
      have hBr (r : ℂ) : r*((B:ℂ)-(s:ℂ))=((B-s:ℝ):ℂ)*r := by push_cast;ring
      have hAr (r : ℂ) : r*((A:ℂ)-(s:ℂ))=((s-A:ℝ):ℂ)*(-r) := by push_cast;ring
      rw [hBr (-I),hBr I,hAr (-I),hAr I,neg_neg,
        Complex.log_ofReal_mul (sub_pos.mpr hsB) I_ne_zero,
        Complex.log_ofReal_mul (sub_pos.mpr hsB) (neg_ne_zero.mpr I_ne_zero),
        Complex.log_ofReal_mul (sub_pos.mpr hAs) I_ne_zero,
        Complex.log_ofReal_mul (sub_pos.mpr hAs) (neg_ne_zero.mpr I_ne_zero),Complex.log_I,Complex.log_neg_I]
      ring

theorem nativeThreeReflectedCurrent_simplePole
    {a b c d e f A B s : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f)
    (L : DysonContourArc a b) (K : DysonContourArc c d) (R : DysonContourArc e f)
    (hStart : L.path a=(A:ℂ)) (hJoin₁ : L.path b=K.path c) (hJoin₂ : K.path d=R.path e) (hFinish : R.path f=(B:ℂ))
    (hUL : ∀ q ∈ Icc a b,0 ≤ (L.path q).im) (hUK : ∀ q ∈ Icc c d,0 ≤ (K.path q).im)
    (hUR : ∀ q ∈ Icc e f,0 ≤ (R.path q).im)
    (hNL : (s:ℂ) ∉ L.path '' Icc a b) (hNK : (s:ℂ) ∉ K.path '' Icc c d) (hNR : (s:ℂ) ∉ R.path '' Icc e f)
    (hAs : A < s) (hsB : s < B) (coef : ℂ) :
    nativeThreeReflectedDividedDifferenceSelfCurrent L K R (fun z => coef/(z-(s:ℂ)))= -(2*Real.pi*I:ℂ)^2*coef := by
  have hConj {j k : ℝ} (U : DysonContourArc j k) (hN : (s:ℂ) ∉ U.path '' Icc j k) :
      (s:ℂ) ∉ U.conjugate.path '' Icc j k := by
    rintro ⟨q,hq,he⟩
    apply hN
    refine ⟨q,hq,?_⟩
    have h := congrArg conj he
    simpa only [DysonContourArc.conjugate,Complex.conj_conj,Complex.conj_ofReal] using h
  have hNLC := hConj L hNL
  have hNKC := hConj K hNK
  have hNRC := hConj R hNR
  have hIndex := three_native_reflected_pole_integrals_eq_neg_two_pi_I hab hcd hef L K R
    hStart hJoin₁ hJoin₂ hFinish hUL hUK hUR hNL hNK hNR hAs hsB
  unfold nativeThreeReflectedDividedDifferenceSelfCurrent
  rw [
    nativeReflectedDividedDifferencePair_simplePole hab hab L L coef (s:ℂ) hNL hNL hNLC hNLC,
    nativeReflectedDividedDifferencePair_simplePole hab hcd L K coef (s:ℂ) hNL hNK hNLC hNKC,
    nativeReflectedDividedDifferencePair_simplePole hab hef L R coef (s:ℂ) hNL hNR hNLC hNRC,
    nativeReflectedDividedDifferencePair_simplePole hcd hab K L coef (s:ℂ) hNK hNL hNKC hNLC,
    nativeReflectedDividedDifferencePair_simplePole hcd hcd K K coef (s:ℂ) hNK hNK hNKC hNKC,
    nativeReflectedDividedDifferencePair_simplePole hcd hef K R coef (s:ℂ) hNK hNR hNKC hNRC,
    nativeReflectedDividedDifferencePair_simplePole hef hab R L coef (s:ℂ) hNR hNL hNRC hNLC,
    nativeReflectedDividedDifferencePair_simplePole hef hcd R K coef (s:ℂ) hNR hNK hNRC hNKC,
    nativeReflectedDividedDifferencePair_simplePole hef hef R R coef (s:ℂ) hNR hNR hNRC hNRC]
  calc
    _= -coef*(nativeReflectedPoleIntegral L (s:ℂ)+nativeReflectedPoleIntegral K (s:ℂ)+nativeReflectedPoleIntegral R (s:ℂ))^2 := by ring
    _=_ := by rw [hIndex];ring

end
end AggarwalHuang

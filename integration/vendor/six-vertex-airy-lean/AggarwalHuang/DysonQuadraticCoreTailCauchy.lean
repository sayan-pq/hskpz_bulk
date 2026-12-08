import AggarwalHuang.DysonFiniteCauchyPhaseCoordinate
import AggarwalHuang.SimplePoleBoxIntegral
import AggarwalHuang.DysonSignedSteepPolePair
import AggarwalHuang.DysonReflectedCauchyReciprocityFromL1
import AggarwalHuang.DysonReflectedDividedDifferenceChain

/-! # Genuine finite Cauchy L1 at a shared quadratic cutoff endpoint

The same-observation core and tail may meet at the cutoff.  The two corner
poles are integrable in the parameter rectangle.  Compact phase estimates
supply every comparison constant internally.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2800000

private theorem quadratic_corner_planar_bound {κ r p q L D : ℝ}
    (hκ : 0 < κ) (hr : 0 < r) (hp : |p| ≤ r) (hq : κ*r^2/2 < q)
    (hLD : q-κ*p^2/2 ≤ L*D) :
    (if 0 ≤ p then Real.sqrt ((p-r)^2+(q-κ*r^2/2)^2)
      else Real.sqrt ((p+r)^2+(q-κ*r^2/2)^2)) ≤ (1+(κ*r/2)⁻¹)*L*D := by
  let β := κ*r/2
  have hβ : 0 < β := by dsimp only [β];positivity
  have h₁ : 0 ≤ r-|p| := sub_nonneg.mpr hp
  have h₂ : 0 ≤ q-κ*r^2/2 := (sub_pos.mpr hq).le
  have hGap : β*(r-|p|)+(q-κ*r^2/2) ≤ q-κ*p^2/2 := by
    have hProd := mul_nonneg (mul_nonneg (div_nonneg hκ.le (by norm_num : (0:ℝ) ≤ 2)) h₁) (abs_nonneg p)
    have hId : (q-κ*p^2/2)-(β*(r-|p|)+(q-κ*r^2/2))=(κ/2)*(r-|p|)*|p| := by
      dsimp only [β]
      rw [←sq_abs p]
      ring
    linarith only [hId,hProd]
  have hScale : (r-|p|)+(q-κ*r^2/2) ≤ (1+β⁻¹)*(q-κ*p^2/2) := by
    have hMul := mul_le_mul_of_nonneg_left hGap (by positivity : 0 ≤ 1+β⁻¹)
    have hId : (1+β⁻¹)*(β*(r-|p|)+(q-κ*r^2/2))=
        ((r-|p|)+(q-κ*r^2/2))+β*(r-|p|)+β⁻¹*(q-κ*r^2/2) := by
      field_simp
      ring
    rw [hId] at hMul
    nlinarith only [hMul,mul_nonneg hβ.le h₁,mul_nonneg (inv_nonneg.mpr hβ.le) h₂]
  have hSqrt : (if 0 ≤ p then Real.sqrt ((p-r)^2+(q-κ*r^2/2)^2)
      else Real.sqrt ((p+r)^2+(q-κ*r^2/2)^2)) ≤ (r-|p|)+(q-κ*r^2/2) := by
    split_ifs with hP
    · rw [abs_of_nonneg hP] at h₁ ⊢
      apply (Real.sqrt_le_iff).mpr
      refine ⟨add_nonneg h₁ h₂,?_⟩
      nlinarith only [mul_nonneg h₁ h₂]
    · rw [abs_of_neg (lt_of_not_ge hP)] at h₁ ⊢
      apply (Real.sqrt_le_iff).mpr
      refine ⟨add_nonneg h₁ h₂,?_⟩
      nlinarith only [mul_nonneg h₁ h₂]
  have hScaled := mul_le_mul_of_nonneg_left hLD (show 0 ≤ 1+β⁻¹ by positivity)
  exact hSqrt.trans (hScale.trans (by simpa only [β,mul_assoc] using hScaled))

private theorem inv_norm_le_planar {z : ℂ} {a b C : ℝ} (hb : b ≠ 0)
    (hPlanar : Real.sqrt (a^2+b^2) ≤ C*‖z‖) :
    ‖z‖⁻¹ ≤ C*verticalPoleSlice a b := by
  have hS : 0 < Real.sqrt (a^2+b^2) := Real.sqrt_pos.mpr (by positivity)
  have hZ : 0 < ‖z‖ := by
    by_contra! he
    have hz : ‖z‖=0 := le_antisymm he (norm_nonneg _)
    rw [hz,mul_zero] at hPlanar
    exact hS.not_ge hPlanar
  have h : (1:ℝ)/‖z‖ ≤ C/Real.sqrt (a^2+b^2) :=
    (div_le_div_iff₀ hZ hS).mpr (by simpa only [one_mul] using hPlanar)
  simpa only [one_mul,one_div,div_eq_mul_inv,verticalPoleSlice] using h

theorem quadratic_core_tail_cauchy_integrable_of_coordinate
    {κ r T L : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hL : 0 ≤ L)
    (U V : ℝ → ℂ) (hU : Measurable U) (hV : Measurable V)
    (hCoordinate : ∀ p ∈ Icc (-r) r,∀ q ∈ Icc (κ*r^2/2) T,
      q-κ*p^2/2 ≤ L*‖U p-V q‖) :
    Integrable (fun p : ℝ×ℝ => (U p.1-V p.2)⁻¹)
      ((volume.restrict (Icc (-r) r)).prod (volume.restrict (Icc (κ*r^2/2) T))) := by
  let ε := κ*r^2/2
  let J := (Icc (-r) r) ×ˢ (Icc ε T)
  let ν := (volume.restrict (Icc (-r) r)).prod (volume.restrict (Icc ε T))
  let R := r+|ε|+|T|+1
  have hR : 0 < R := by dsimp only [R];positivity
  let μ := (volume : Measure ℝ).restrict (Icc (-R) R)
  have hSub : J ⊆ (Icc (-R) R) ×ˢ (Icc (-R) R) := by
    intro p hp
    dsimp only [J] at hp
    constructor
    · constructor <;> dsimp only [R] <;> linarith only [hp.1.1,hp.1.2,abs_nonneg ε,abs_nonneg T]
    · constructor
      · dsimp only [R]
        linarith only [hp.2.1,neg_abs_le ε,abs_nonneg T,hr]
      · dsimp only [R]
        linarith only [hp.2.2,le_abs_self T,abs_nonneg ε,hr]
  have hPole (a : ℝ) : Integrable (simplePoleBoxKernel a ε) ν := by
    have hI := (integrable_simplePoleBoxKernel_and_integral_le hR a ε).1
    have hBig : IntegrableOn (simplePoleBoxKernel a ε) ((Icc (-R) R) ×ˢ (Icc (-R) R))
        ((volume:Measure ℝ).prod volume) := by
      rw [IntegrableOn,←Measure.prod_restrict]
      exact hI
    have hSmall := hBig.mono_set hSub
    rwa [IntegrableOn,←Measure.prod_restrict] at hSmall
  let C := (1+(κ*r/2)⁻¹)*L
  have hCN : 0 ≤ C := by dsimp only [C];positivity
  have hEnvelope : Integrable (fun p => C*(simplePoleBoxKernel r ε p+simplePoleBoxKernel (-r) ε p)) ν :=
    ((hPole r).add (hPole (-r))).const_mul C
  have hMem : ∀ᵐ p : ℝ×ℝ ∂ν,p.1 ∈ Icc (-r) r ∧ p.2 ∈ Icc ε T :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))
  have hNe : ∀ᵐ p : ℝ×ℝ ∂ν,p.2 ≠ ε := Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_of_ae (by simpa only [Set.mem_singleton_iff] using
      (Set.countable_singleton ε).ae_notMem (volume : Measure ℝ)))
  apply hEnvelope.mono' (((hU.comp measurable_fst).sub (hV.comp measurable_snd)).inv.aestronglyMeasurable)
  filter_upwards [hMem,hNe] with p hp hNe
  change ‖(U p.1 - V p.2)⁻¹‖ ≤ _
  rw [norm_inv]
  have hq : κ*r^2/2 < p.2 := lt_of_le_of_ne hp.2.1 hNe.symm
  have hPlanar := quadratic_corner_planar_bound hκ hr
    (abs_le.mpr hp.1) hq (hCoordinate p.1 hp.1 p.2 hp.2)
  have hPoleN (a : ℝ) : 0 ≤ simplePoleBoxKernel a ε p := by
    unfold simplePoleBoxKernel verticalPoleSlice
    positivity
  by_cases hP : 0 ≤ p.1
  · rw [if_pos hP] at hPlanar
    have h := inv_norm_le_planar (z:=U p.1-V p.2) (sub_ne_zero.mpr hNe) hPlanar
    exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hPoleN (-r))) hCN)
  · rw [if_neg hP] at hPlanar
    have h := inv_norm_le_planar (z:=U p.1-V p.2) (sub_ne_zero.mpr hNe) hPlanar
    have hEq : simplePoleBoxKernel (-r) ε p=verticalPoleSlice (p.1+r) (p.2-ε) := by
      unfold simplePoleBoxKernel
      rw [sub_neg_eq_add]
    rw [←hEq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hPoleN r)) hCN)

theorem dyson_quadratic_core_phase_tail_cauchy_integrable
    {n : ℕ} (x : Fin n → ℝ) {t κ r T : ℝ} (ht : 0 < t) (E : ℝ)
    (hκ : 0 < κ) (hr : 0 < r)
    (U V : ℝ → ℂ) (hU : Measurable U) (hV : Measurable V)
    (hUC : ContinuousOn U (Icc (-r) r)) (hVC : ContinuousOn V (Icc (κ*r^2/2) T))
    (hUU : ∀ p ∈ Icc (-r) r,0 < (U p).im)
    (hVU : ∀ q ∈ Icc (κ*r^2/2) T,0 < (V q).im) (offset : ℂ)
    (hCore : ∀ p ∈ Icc (-r) r,finiteDysonPhase t E x (U p)=offset+((κ*p^2/2:ℝ):ℂ))
    (hPhase : ∀ q ∈ Icc (κ*r^2/2) T,finiteDysonPhase t E x (V q)=offset+(q:ℂ)) :
    Integrable (fun p : ℝ×ℝ => (U p.1-V p.2)⁻¹)
      ((volume.restrict (Icc (-r) r)).prod (volume.restrict (Icc (κ*r^2/2) T))) := by
  let K := U '' Icc (-r) r ∪ V '' Icc (κ*r^2/2) T
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hUC).union
    (isCompact_Icc.image_of_continuousOn hVC)
  have hKN : K.Nonempty := ⟨U 0,Or.inl (mem_image_of_mem _ ⟨by linarith only [hr],hr.le⟩)⟩
  have hUpper (z : ℂ) (hz : z ∈ K) : 0 < z.im := by
    rcases hz with ⟨p,hp,rfl⟩|⟨q,hq,rfl⟩
    · exact hUU p hp
    · exact hVU q hq
  obtain ⟨z₀,hz₀,hMin⟩ := hK.exists_isMinOn hKN Complex.continuous_im.continuousOn
  let h := z₀.im
  have hh : 0 < h := hUpper z₀ hz₀
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn continuous_norm.continuousOn
  let R := max B 0+|E|+1
  have hR : 0 ≤ R := by dsimp only [R];positivity
  have hER : |E| ≤ R := by dsimp only [R];linarith only [le_max_right B 0]
  have hNorm (z : ℂ) (hz : z ∈ K) : ‖z‖ ≤ R := by
    have hZ : ‖z‖ ≤ B := by simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)] using hB z hz
    exact hZ.trans (by dsimp only [R];linarith only [le_max_left B 0,abs_nonneg E])
  have hHeight (z : ℂ) (hz : z ∈ K) : h ≤ z.im := hMin hz
  let L := 2*R/t+(n:ℝ)/h
  have hL : 0 ≤ L := add_nonneg (div_nonneg (mul_nonneg (by norm_num) hR) ht.le)
    (div_nonneg (Nat.cast_nonneg n) hh.le)
  apply quadratic_core_tail_cauchy_integrable_of_coordinate hκ hr hL U V hU hV
  intro p hp q hq
  have hpMem : U p ∈ K := Or.inl (mem_image_of_mem _ hp)
  have hqMem : V q ∈ K := Or.inr (mem_image_of_mem _ hq)
  have hDist := norm_finiteDysonPhase_sub_le_on_upper_ball x ht hh hER
    (hNorm _ hqMem) (hNorm _ hpMem) (hHeight _ hqMem) (hHeight _ hpMem)
  rw [hPhase q hq,hCore p hp] at hDist
  have hpSq : p^2 ≤ r^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg p) hr.le).mpr (abs_le.mpr hp)
  have hGap : 0 ≤ q-κ*p^2/2 := by
    have hMul := mul_le_mul_of_nonneg_left hpSq hκ.le
    linarith only [hq.1,hMul]
  have hEq : offset+(q:ℂ)-(offset+((κ*p^2/2:ℝ):ℂ))=((q-κ*p^2/2:ℝ):ℂ) := by push_cast;ring
  rw [hEq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hGap,norm_sub_rev] at hDist
  exact hDist

theorem dyson_quadratic_core_phase_tail_signed_cauchy_integrable
    {n : ℕ} (x : Fin n → ℝ) {t κ r T : ℝ} (ht : 0 < t) (E : ℝ)
    (hκ : 0 < κ) (hr : 0 < r)
    (U V : ℝ → ℂ) (hU : Measurable U) (hV : Measurable V)
    (hUC : ContinuousOn U (Icc (-r) r)) (hVC : ContinuousOn V (Icc (κ*r^2/2) T))
    (hUU : ∀ p ∈ Icc (-r) r,0 < (U p).im)
    (hVU : ∀ q ∈ Icc (κ*r^2/2) T,0 < (V q).im) (offset : ℂ)
    (hCore : ∀ p ∈ Icc (-r) r,finiteDysonPhase t E x (U p)=offset+((κ*p^2/2:ℝ):ℂ))
    (hPhase : ∀ q ∈ Icc (κ*r^2/2) T,finiteDysonPhase t E x (V q)=offset+(q:ℂ))
    (e f : Bool) :
    Integrable (fun p : ℝ×ℝ => (dysonConjugateIf e (U p.1)-dysonConjugateIf f (V p.2))⁻¹)
      ((volume.restrict (Icc (-r) r)).prod (volume.restrict (Icc (κ*r^2/2) T))) := by
  by_cases hEq : e=f
  · subst f
    have hBase := dyson_quadratic_core_phase_tail_cauchy_integrable x ht E hκ hr U V hU hV hUC hVC hUU hVU offset hCore hPhase
    cases e
    · simpa only [dysonConjugateIf,Bool.false_eq_true,if_false] using hBase
    · have hConj := Complex.conjCLE.toContinuousLinearMap.integrable_comp hBase
      apply hConj.congr
      exact ae_of_all _ fun p => by
        change conj ((U p.1-V p.2)⁻¹)=(conj (U p.1)-conj (V p.2))⁻¹
        rw [map_inv₀,map_sub]
  · let J := (Icc (-r) r) ×ˢ (Icc (κ*r^2/2) T)
    have hCU : ContinuousOn (fun p : ℝ×ℝ => dysonConjugateIf e (U p.1)) J :=
      (continuous_dysonConjugateIf e).comp_continuousOn
        (hUC.comp continuousOn_fst (fun _ hp => hp.1))
    have hCV : ContinuousOn (fun p : ℝ×ℝ => dysonConjugateIf f (V p.2)) J :=
      (continuous_dysonConjugateIf f).comp_continuousOn
        (hVC.comp continuousOn_snd (fun _ hp => hp.2))
    have hNo (p : ℝ×ℝ) (hp : p ∈ J) : dysonConjugateIf e (U p.1)-dysonConjugateIf f (V p.2) ≠ 0 := by
      have hA := hUU p.1 hp.1
      have hB := hVU p.2 hp.2
      intro he
      have hI := congrArg Complex.im (sub_eq_zero.mp he)
      cases e <;> cases f <;> simp only [dysonConjugateIf,if_true,if_false,Bool.false_eq_true,Complex.conj_im] at hI hEq
      all_goals first | exact hEq trivial | linarith only [hA,hB,hI]
    have hI : IntegrableOn (fun p : ℝ×ℝ => (dysonConjugateIf e (U p.1)-dysonConjugateIf f (V p.2))⁻¹) J
        ((volume:Measure ℝ).prod volume) :=
      ((hCU.sub hCV).inv₀ hNo).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rwa [IntegrableOn,←Measure.prod_restrict] at hI

theorem dyson_quadratic_core_phase_tail_signed_ae_ne
    {n : ℕ} (x : Fin n → ℝ) {t κ r T : ℝ} (E : ℝ)
    (hκ : 0 < κ) (hr : 0 < r) (U V : ℝ → ℂ)
    (hUU : ∀ p ∈ Icc (-r) r,0 < (U p).im)
    (hVU : ∀ q ∈ Icc (κ*r^2/2) T,0 < (V q).im) (offset : ℂ)
    (hCore : ∀ p ∈ Icc (-r) r,finiteDysonPhase t E x (U p)=offset+((κ*p^2/2:ℝ):ℂ))
    (hPhase : ∀ q ∈ Icc (κ*r^2/2) T,finiteDysonPhase t E x (V q)=offset+(q:ℂ))
    (e f : Bool) :
    ∀ᵐ p : ℝ×ℝ ∂((volume.restrict (Icc (-r) r)).prod (volume.restrict (Icc (κ*r^2/2) T))),
      dysonConjugateIf e (U p.1) ≠ dysonConjugateIf f (V p.2) := by
  let ε := κ*r^2/2
  let ν := (volume.restrict (Icc (-r) r)).prod (volume.restrict (Icc ε T))
  have hMem : ∀ᵐ p : ℝ×ℝ ∂ν,p.1 ∈ Icc (-r) r ∧ p.2 ∈ Icc ε T :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))
  have hNe : ∀ᵐ p : ℝ×ℝ ∂ν,p.2 ≠ ε := Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_of_ae (by simpa only [Set.mem_singleton_iff] using
      (Set.countable_singleton ε).ae_notMem (volume : Measure ℝ)))
  filter_upwards [hMem,hNe] with p hp hNe
  have hq : κ*r^2/2 < p.2 := lt_of_le_of_ne hp.2.1 hNe.symm
  have hOrd : U p.1 ≠ V p.2 := by
    intro he
    have hA := congrArg Complex.re (hCore p.1 hp.1)
    have hB := congrArg Complex.re (hPhase p.2 hp.2)
    rw [he] at hA
    simp only [Complex.add_re,Complex.ofReal_re] at hA hB
    have hSq : p.1^2 ≤ r^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg p.1) hr.le).mpr (abs_le.mpr hp.1)
    have hMul := mul_le_mul_of_nonneg_left hSq hκ.le
    linarith only [hq,hA,hB,hMul]
  have hA := hUU p.1 hp.1
  have hB := hVU p.2 hp.2
  cases e <;> cases f
  · exact hOrd
  · intro he
    have hI := congrArg Complex.im he
    simp only [dysonConjugateIf,if_false,if_true,Bool.false_eq_true,Complex.conj_im] at hI
    linarith only [hA,hB,hI]
  · intro he
    have hI := congrArg Complex.im he
    simp only [dysonConjugateIf,if_false,if_true,Bool.false_eq_true,Complex.conj_im] at hI
    linarith only [hA,hB,hI]
  · intro he
    apply hOrd
    have h := congrArg (starRingEnd ℂ) he
    simpa only [dysonConjugateIf,if_true,Complex.conj_conj] using h

theorem dyson_quadratic_core_phase_tail_native_reflected_reciprocity
    {n : ℕ} (x : Fin n → ℝ) {t κ r T : ℝ} (ht : 0 < t) (E : ℝ)
    (hκ : 0 < κ) (hr : 0 < r) (hTail : κ*r^2/2 ≤ T)
    (U : DysonContourArc (-r) r) (V : DysonContourArc (κ*r^2/2) T)
    (hU : Measurable U.path) (hV : Measurable V.path)
    (hUV : ContinuousOn U.velocity (Icc (-r) r))
    (hVV : ContinuousOn V.velocity (Icc (κ*r^2/2) T))
    (hUU : ∀ p ∈ Icc (-r) r,0 < (U.path p).im)
    (hVU : ∀ q ∈ Icc (κ*r^2/2) T,0 < (V.path q).im) (offset : ℂ)
    (hCore : ∀ p ∈ Icc (-r) r,finiteDysonPhase t E x (U.path p)=offset+((κ*p^2/2:ℝ):ℂ))
    (hPhase : ∀ q ∈ Icc (κ*r^2/2) T,finiteDysonPhase t E x (V.path q)=offset+(q:ℂ))
    (H : ℂ → ℂ) (hH : Measurable H)
    (hHU : ContinuousOn H (U.path '' Icc (-r) r))
    (hHV : ContinuousOn H (V.path '' Icc (κ*r^2/2) T))
    (hHUS : ContinuousOn H (U.conjugate.path '' Icc (-r) r))
    (hHVS : ContinuousOn H (V.conjugate.path '' Icc (κ*r^2/2) T)) :
    nativeCauchyReciprocityPair U V H-nativeCauchyReciprocityPair U V.conjugate H-
      nativeCauchyReciprocityPair U.conjugate V H+nativeCauchyReciprocityPair U.conjugate V.conjugate H=
      -nativeReflectedDividedDifferencePair U V H := by
  have hBase := dyson_quadratic_core_phase_tail_cauchy_integrable x ht E hκ hr U.path V.path hU hV
    U.continuousOn_path V.continuousOn_path hUU hVU offset hCore hPhase
  have hNo := dyson_quadratic_core_phase_tail_signed_ae_ne x E hκ hr U.path V.path hUU hVU offset hCore hPhase false false
  simp only [dysonConjugateIf,Bool.false_eq_true,if_false] at hNo
  exact native_reflected_cauchy_reciprocity_finite_of_cauchy_integrable (by linarith only [hr]) hTail U V
    hUV hVV H hH hHU hHV hHUS hHVS hUU hVU hBase hNo

end
end AggarwalHuang

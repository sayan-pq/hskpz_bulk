import AggarwalHuang.DysonQuadraticLeftRadialCoreTailCauchy
import AggarwalHuang.DysonCappedFarRectangleBounds
import AggarwalHuang.DysonRadialCoreVerticalCountBound
import AggarwalHuang.DysonDescentGraphPhaseDataAvoidance

/-! # True inverse-pole L1 for the small core and its actual capped left arm -/
namespace AggarwalHuang
open Complex Set MeasureTheory Filter
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

theorem DysonRealCappedFarArcPair.core_left_signed_cauchy_integrable
    {n : ℕ} (x : Fin n → ℝ) {t κ r T : ℝ} (ht : 0 < t) (E : ℝ)
    (hκ : 0 < κ) (hr : 0 < r) (S : ℝ → ℂ) (hS : Continuous S)
    (hUpper : ∀ p,0 < (S p).im) (offset : ℂ)
    (hPhase : ∀ p,finiteDysonPhase t E x (S p)=offset+((κ*p^2/2:ℝ):ℂ))
    {GA GB : VerticalGraph} (C : DysonRealCappedFarArcPair S GA GB r T)
    (hRemote : ∀ p ∈ Icc (-r) r,(S (-T)).re<(S p).re) (e f : Bool) :
    Integrable (fun p : ℝ × ℝ => (dysonConjugateIf e (S p.1)-dysonConjugateIf f (C.leftArc.path p.2))⁻¹)
      ((volume.restrict (Icc (-r) r)).prod (volume.restrict (Icc (-T-1) (-r)))) := by
  let F := fun p : ℝ × ℝ => (dysonConjugateIf e (S p.1)-dysonConjugateIf f (C.leftArc.path p.2))⁻¹
  have hRad := dyson_quadratic_core_left_radial_tail_signed_cauchy_integrable (T := T) x ht E hκ hr
    S S hS.measurable hS.measurable hS.continuousOn hS.continuousOn
    (fun p _ => hUpper p) (fun p _ => hUpper p) offset
    (fun p _ => hPhase p) (fun p _ => hPhase p) e f
  have hMem : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc (-r) r)).prod (volume.restrict (Icc (-T) (-r))),
      p.2 ∈ Icc (-T) (-r) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  have hRad' : Integrable F ((volume.restrict (Icc (-r) r)).prod (volume.restrict (Icc (-T) (-r)))) :=
    hRad.congr (hMem.mono (fun p hp => by dsimp only [F];rw [C.left_radial p.2 hp]))
  let J := (Icc (-r) r) ×ˢ (Icc (-T-1) (-T))
  have hC : ContinuousOn C.leftArc.path (Icc (-T-1) (-T)) :=
    C.leftArc.continuousOn_path.mono (Icc_subset_Icc le_rfl (by linarith only [C.order]))
  have h₁ : ContinuousOn (fun p : ℝ × ℝ => dysonConjugateIf e (S p.1)) J :=
    (continuous_dysonConjugateIf e).comp_continuousOn (hS.continuousOn.comp continuousOn_fst (fun _ hp => hp.1))
  have h₂ : ContinuousOn (fun p : ℝ × ℝ => dysonConjugateIf f (C.leftArc.path p.2)) J :=
    (continuous_dysonConjugateIf f).comp_continuousOn (hC.comp continuousOn_snd (fun _ hp => hp.2))
  have hNo (p : ℝ × ℝ) (hp : p ∈ J) : dysonConjugateIf e (S p.1)-dysonConjugateIf f (C.leftArc.path p.2) ≠ 0 := by
    intro he
    have hRe := congrArg Complex.re (sub_eq_zero.mp he)
    simp only [re_dysonConjugateIf] at hRe
    rw [C.left_cap p.2 hp.2,verticalLinePoint_re] at hRe
    exact (hRemote p.1 hp.1).ne' hRe
  have hCap : IntegrableOn F J ((volume : Measure ℝ).prod volume) :=
    ((h₁.sub h₂).inv₀ hNo).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hRadOn : IntegrableOn F ((Icc (-r) r) ×ˢ (Icc (-T) (-r))) ((volume : Measure ℝ).prod volume) := by
    rw [IntegrableOn,←Measure.prod_restrict]
    exact hRad'
  have hUnion := hCap.union hRadOn
  have hJ : J ∪ ((Icc (-r) r) ×ˢ (Icc (-T) (-r)))=
      (Icc (-r) r) ×ˢ (Icc (-T-1) (-r)) := by
    dsimp only [J]
    rw [←prod_union,Icc_union_Icc_eq_Icc (by linarith : -T-1 ≤ -T) (by linarith only [C.order])]
  rw [hJ,IntegrableOn,←Measure.prod_restrict] at hUnion
  exact hUnion

theorem DysonRealCappedFarArcPair.core_left_signed_ae_ne
    {n : ℕ} (x : Fin n → ℝ) {t κ r T : ℝ} (E : ℝ)
    (hκ : 0 < κ) (hr : 0 < r) (S : ℝ → ℂ)
    (hUpper : ∀ p,0 < (S p).im) (offset : ℂ)
    (hPhase : ∀ p,finiteDysonPhase t E x (S p)=offset+((κ*p^2/2:ℝ):ℂ))
    {GA GB : VerticalGraph} (C : DysonRealCappedFarArcPair S GA GB r T)
    (hRemote : ∀ p ∈ Icc (-r) r,(S (-T)).re<(S p).re) (e f : Bool) :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Icc (-r) r)).prod (volume.restrict (Icc (-T-1) (-r))),
      dysonConjugateIf e (S p.1) ≠ dysonConjugateIf f (C.leftArc.path p.2) := by
  let μ := (volume.restrict (Icc (-r) r)).prod (volume.restrict (Icc (-T-1) (-r)))
  have hMem : ∀ᵐ p : ℝ × ℝ ∂μ,p.1 ∈ Icc (-r) r ∧ p.2 ∈ Icc (-T-1) (-r) :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))
  have hNoEnd : ∀ᵐ p : ℝ × ℝ ∂μ,p.2 ≠ -r := Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_of_ae (by simpa only [Set.mem_singleton_iff] using
      (Set.countable_singleton (-r)).ae_notMem (volume : Measure ℝ)))
  filter_upwards [hMem,hNoEnd] with p hp hNoEnd
  by_cases hCap : p.2 ≤ -T
  · intro he
    have hRe := congrArg Complex.re he
    simp only [re_dysonConjugateIf] at hRe
    rw [C.left_cap p.2 ⟨hp.2.1,hCap⟩,verticalLinePoint_re] at hRe
    exact (hRemote p.1 hp.1).ne' hRe
  · rw [C.left_radial p.2 ⟨(lt_of_not_ge hCap).le,hp.2.2⟩]
    have hq : p.2 < -r := lt_of_le_of_ne hp.2.2 hNoEnd
    have hOrd : S p.1 ≠ S p.2 := by
      intro he
      have hA := congrArg Complex.re (hPhase p.1)
      have hB := congrArg Complex.re (hPhase p.2)
      rw [he] at hA
      simp only [Complex.add_re,Complex.ofReal_re] at hA hB
      have hSq : p.1^2 ≤ r^2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg p.1) hr.le).mpr (abs_le.mpr hp.1)
      have hqSq : r^2 < p.2^2 := by nlinarith only [hq,hr]
      have hMul := mul_lt_mul_of_pos_left (hSq.trans_lt hqSq) hκ
      nlinarith only [hA,hB,hMul]
    have hA := hUpper p.1
    have hB := hUpper p.2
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

theorem DysonRealCappedFarArcPair.core_left_signed_ne_before_cutoff
    {n : ℕ} (x : Fin n → ℝ) {t κ r T : ℝ} (E : ℝ)
    (hκ : 0 < κ) (hr : 0 < r) (S : ℝ → ℂ)
    (hUpper : ∀ p,0 < (S p).im) (offset : ℂ)
    (hPhase : ∀ p,finiteDysonPhase t E x (S p)=offset+((κ*p^2/2:ℝ):ℂ))
    {GA GB : VerticalGraph} (C : DysonRealCappedFarArcPair S GA GB r T)
    (hRemote : ∀ p ∈ Icc (-r) r,(S (-T)).re<(S p).re) (e f : Bool) :
    ∀ p ∈ Icc (-r) r,∀ q ∈ Icc (-T-1) (-r),q < -r →
      dysonConjugateIf e (S p) ≠ dysonConjugateIf f (C.leftArc.path q) := by
  intro p hp q hq hqLt
  by_cases hCap : q ≤ -T
  · intro he
    have hRe := congrArg Complex.re he
    simp only [re_dysonConjugateIf] at hRe
    rw [C.left_cap q ⟨hq.1,hCap⟩,verticalLinePoint_re] at hRe
    exact (hRemote p hp).ne' hRe
  · rw [C.left_radial q ⟨(lt_of_not_ge hCap).le,hq.2⟩]
    have hOrd : S p ≠ S q := by
      intro he
      have hA := congrArg Complex.re (hPhase p)
      have hB := congrArg Complex.re (hPhase q)
      rw [he] at hA
      simp only [Complex.add_re,Complex.ofReal_re] at hA hB
      have hSq : p^2 ≤ r^2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg p) hr.le).mpr (abs_le.mpr hp)
      have hqSq : r^2 < q^2 := by nlinarith only [hqLt,hr]
      have hMul := mul_lt_mul_of_pos_left (hSq.trans_lt hqSq) hκ
      nlinarith only [hA,hB,hMul]
    have hA := hUpper p
    have hB := hUpper q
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

end
end AggarwalHuang

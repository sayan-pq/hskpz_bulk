import AggarwalHuang.DysonQuadraticRadialCoreTailCauchy

/-! # Genuine inverse-pole integrability at the negative radial cutoff -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

theorem dyson_quadratic_core_left_radial_tail_signed_cauchy_integrable
    {n : ℕ} (x : Fin n → ℝ) {t κ r T : ℝ} (ht : 0 < t) (E : ℝ)
    (hκ : 0 < κ) (hr : 0 < r)
    (U V : ℝ → ℂ) (hU : Measurable U) (hV : Measurable V)
    (hUC : ContinuousOn U (Icc (-r) r)) (hVC : ContinuousOn V (Icc (-T) (-r)))
    (hUU : ∀ p ∈ Icc (-r) r,0 < (U p).im)
    (hVU : ∀ q ∈ Icc (-T) (-r),0 < (V q).im) (offset : ℂ)
    (hCore : ∀ p ∈ Icc (-r) r,finiteDysonPhase t E x (U p)=offset+((κ*p^2/2:ℝ):ℂ))
    (hPhase : ∀ q ∈ Icc (-T) (-r),finiteDysonPhase t E x (V q)=offset+((κ*q^2/2:ℝ):ℂ))
    (e f : Bool) :
    Integrable (fun p : ℝ×ℝ => (dysonConjugateIf e (U p.1)-dysonConjugateIf f (V p.2))⁻¹)
      ((volume.restrict (Icc (-r) r)).prod (volume.restrict (Icc (-T) (-r)))) := by
  let Vpos := fun q : ℝ => V (-q)
  have hPre : (fun q : ℝ => -q) ⁻¹' Icc r T=Icc (-T) (-r) := by
    ext q
    simp only [mem_preimage,mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]
  have hMaps : MapsTo (fun q : ℝ => -q) (Icc r T) (Icc (-T) (-r)) := by
    intro q hq
    exact ⟨by linarith only [hq.2],by linarith only [hq.1]⟩
  have hVpos : Measurable Vpos := hV.comp measurable_neg
  have hVCpos : ContinuousOn Vpos (Icc r T) := hVC.comp continuous_neg.continuousOn hMaps
  have hVUpos : ∀ q ∈ Icc r T,0 < (Vpos q).im := fun q hq => hVU (-q) (hMaps hq)
  have hPhasepos : ∀ q ∈ Icc r T,finiteDysonPhase t E x (Vpos q)=offset+((κ*q^2/2:ℝ):ℂ) := by
    intro q hq
    simpa only [Vpos,neg_sq] using hPhase (-q) (hMaps hq)
  have hBase := dyson_quadratic_core_radial_tail_signed_cauchy_integrable x ht E hκ hr
    U Vpos hU hVpos hUC hVCpos hUU hVUpos offset hCore hPhasepos e f
  let η := (volume : Measure ℝ).restrict (Icc (-r) r)
  have hId : MeasurePreserving (id : ℝ → ℝ) η η := ⟨measurable_id,by simp⟩
  have hNeg := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage (measurableSet_Icc (a:=r) (b:=T))
  have hMP := hId.prod hNeg
  have hComp := hMP.integrable_comp_of_integrable hBase
  simpa only [Function.comp_def,id_eq,Vpos,neg_neg,hPre,Prod.map_fst,Prod.map_snd,η] using hComp

theorem dyson_quadratic_core_left_radial_tail_signed_ae_ne
    {n : ℕ} (x : Fin n → ℝ) {t κ r T : ℝ} (E : ℝ)
    (hκ : 0 < κ) (hr : 0 < r) (U V : ℝ → ℂ)
    (hUU : ∀ p ∈ Icc (-r) r,0 < (U p).im)
    (hVU : ∀ q ∈ Icc (-T) (-r),0 < (V q).im) (offset : ℂ)
    (hCore : ∀ p ∈ Icc (-r) r,finiteDysonPhase t E x (U p)=offset+((κ*p^2/2:ℝ):ℂ))
    (hPhase : ∀ q ∈ Icc (-T) (-r),finiteDysonPhase t E x (V q)=offset+((κ*q^2/2:ℝ):ℂ))
    (e f : Bool) :
    ∀ᵐ p : ℝ×ℝ ∂((volume.restrict (Icc (-r) r)).prod (volume.restrict (Icc (-T) (-r)))),
      dysonConjugateIf e (U p.1) ≠ dysonConjugateIf f (V p.2) := by
  let ε := -r
  let ν := (volume.restrict (Icc (-r) r)).prod (volume.restrict (Icc (-T) ε))
  have hMem : ∀ᵐ p : ℝ×ℝ ∂ν,p.1 ∈ Icc (-r) r ∧ p.2 ∈ Icc (-T) ε :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))
  have hNe : ∀ᵐ p : ℝ×ℝ ∂ν,p.2 ≠ ε := Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_of_ae (by simpa only [Set.mem_singleton_iff] using
      (Set.countable_singleton ε).ae_notMem (volume : Measure ℝ)))
  filter_upwards [hMem,hNe] with p hp hNe
  have hq : p.2 < -r := lt_of_le_of_ne hp.2.2 hNe
  have hOrd : U p.1 ≠ V p.2 := by
    intro he
    have hA := congrArg Complex.re (hCore p.1 hp.1)
    have hB := congrArg Complex.re (hPhase p.2 hp.2)
    rw [he] at hA
    simp only [Complex.add_re,Complex.ofReal_re] at hA hB
    have hSq : p.1^2 ≤ r^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg p.1) hr.le).mpr (abs_le.mpr hp.1)
    have hMul := mul_le_mul_of_nonneg_left hSq hκ.le
    have hqSq : r^2 < p.2^2 := by nlinarith only [hq,hr]
    have hStrict := mul_lt_mul_of_pos_left hqSq hκ
    nlinarith only [hA,hB,hMul,hStrict]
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


end
end AggarwalHuang

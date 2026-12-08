import AggarwalHuang.DysonAiryCorrelationLimit
import AggarwalHuang.DeformedDysonGridBounds
import AggarwalHuang.OneTimeTopRankConvergence

/-!
# Exact changes of scale for deformed Dyson counting observables
-/

namespace AggarwalHuang

open Function MeasureTheory Set SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

def dysonAiryObservation {n : ℕ} (E s : ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (y i-E)/s

theorem measurable_dysonAiryObservation (n : ℕ) (E s : ℝ) :
    Measurable (dysonAiryObservation (n := n) E s) := by
  unfold dysonAiryObservation
  fun_prop

theorem oneTimeCorrelationIntegral_dysonAiryNormalizedKernel {n : ℕ} (x : Fin n → ℝ)
    (T b E h ell : ℝ) (hRight : ∀ i, x i < b)
    (hs : 0 < T/h*ell) (S : Set ℝ) (k : ℕ) :
    oneTimeCorrelationIntegral (dysonAiryNormalizedKernel x T b E h ell) S k =
      dysonRegionCorrelationIntegral T x ((fun y : ℝ => (y-E)/(T/h*ell)) ⁻¹' S) k := by
  let s := T/h*ell
  let F := Fin k → ℝ
  let E₀ : F := fun _ => E
  let e := ((Homeomorph.smul (Units.mk0 s hs.ne') : F ≃ₜ F).trans
    (Homeomorph.addLeft E₀)).toMeasurableEquiv
  let A := univ.pi (fun _ : Fin k => S)
  let B := univ.pi (fun _ : Fin k => (fun y : ℝ => (y-E)/s) ⁻¹' S)
  let g : F → ℝ := oneTimeCorrelationDensity (dysonDeformedKernel T x) k
  have he (z : F) : e z = fun i => E+s*z i := rfl
  have hPre : e ⁻¹' B = A := by
    ext z
    change (∀ i : Fin k, i ∈ univ → (e z i - E)/s ∈ S) ↔
      ∀ i : Fin k, i ∈ univ → z i ∈ S
    have hId (i : Fin k) : (e z i-E)/s = z i := by
      rw [he,add_sub_cancel_left,mul_div_cancel_left₀ _ (show s ≠ 0 from hs.ne')]
    simp only [hId]
  have hMap : (volume : Measure F).map e = ENNReal.ofReal ((s^k)⁻¹) • volume := by
    let p : F → F := fun z => s • z
    have hp : Measurable p := by unfold p; fun_prop
    have hQ : Measurable (fun z : F => E₀+z) := measurable_const.add measurable_id
    change (volume : Measure F).map ((fun z : F => E₀+z) ∘ p) = _
    rw [← Measure.map_map hQ hp,Measure.map_addHaar_smul volume (show s ≠ 0 from hs.ne'),
      Module.finrank_fintype_fun_eq_card,Fintype.card_fin,abs_of_nonneg (by positivity),
      Measure.map_smul _ hQ.aemeasurable, map_add_left_eq_self]
  have hJac :
      (∫ z in A, g (e z) ∂(volume : Measure F)) = (s^k)⁻¹*∫ z in B, g z ∂(volume : Measure F) := by
    have H := setIntegral_map_equiv (μ := (volume : Measure F)) e g B
    rw [hMap,hPre,Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul] at H
    exact H.symm
  rw [dysonRegionCorrelationIntegral_eq_setIntegral]
  unfold oneTimeCorrelationIntegral
  rw [← volume_pi]
  change (∫ z in A, oneTimeCorrelationDensity (dysonAiryNormalizedKernel x T b E h ell) k z) =
    ∫ z in B, g z
  have hDet (z : F) :
      oneTimeCorrelationDensity (dysonAiryNormalizedKernel x T b E h ell) k z = s^k*g (e z) := by
    simpa only [oneTimeCorrelationDensity,g,he] using
      det_dysonAiryNormalizedKernel_eq x T b E h ell hRight z
  simp_rw [hDet]
  rw [integral_const_mul,hJac,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hs.ne'),one_mul]

def dysonAiryNormalizedLaw {n : ℕ} {T : ℝ} (hT : 0 < T) (x : strictChamber n)
    (E s : ℝ) : ProbabilityMeasure (Fin n → ℝ) :=
  ProbabilityMeasure.map
    (⟨dysonMotionMeasure T ⟨x.val,x.property.monotone⟩,dysonMotionMeasure_isProbability hT _⟩ :
      ProbabilityMeasure (Fin n → ℝ))
    (dysonAiryObservation (n := n) E s)

theorem ae_monotone_dysonAiryNormalizedLaw {n : ℕ} {T : ℝ} (hT : 0 < T)
    (x : strictChamber n) (E : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᵐ y ∂(dysonAiryNormalizedLaw hT x E s : Measure (Fin n → ℝ)), Monotone y := by
  change ∀ᵐ y ∂(dysonMotionMeasure T ⟨x.val,x.property.monotone⟩).map
    (dysonAiryObservation E s), Monotone y
  apply (ae_map_iff (measurable_dysonAiryObservation n E s).aemeasurable
    isClosed_monotone.measurableSet).mpr
  filter_upwards [ae_mem_strictChamber_dysonMotionMeasure T ⟨x.val,x.property.monotone⟩]
    with y hy i j hij
  exact div_le_div_of_nonneg_right (sub_le_sub_right ((show StrictMono y from hy).monotone hij) E) hs.le

theorem dysonCountIn_observation {n : ℕ} (S : Set ℝ) (y : Fin n → ℝ) (E s : ℝ) :
    dysonCountIn S (dysonAiryObservation E s y) =
      dysonCountIn ((fun y : ℝ => (y-E)/s) ⁻¹' S) y := rfl

theorem dysonAiryNormalizedLaw_void_eq_series {n : ℕ} {T : ℝ} (hT : 0 < T)
    (x : strictChamber n) (b E h ell : ℝ) (hRight : ∀ i, x.val i < b)
    (hs : 0 < T/h*ell) {S : Set ℝ} (hS : MeasurableSet S) :
    (dysonAiryNormalizedLaw hT x E (T/h*ell) : Measure (Fin n → ℝ)).real {y | ∀ i, y i ∉ S} =
      ∑' k : ℕ, (-1:ℝ)^k*(oneTimeCorrelationIntegral
        (dysonAiryNormalizedKernel x.val T b E h ell) S k/(k.factorial:ℝ)) := by
  let s := T/h*ell
  let P := (fun y : ℝ => (y-E)/s) ⁻¹' S
  have hP : MeasurableSet P := hS.preimage (show Measurable (fun y : ℝ => (y-E)/s) by fun_prop)
  change ((dysonMotionMeasure T ⟨x.val,x.property.monotone⟩).map
    (dysonAiryObservation E s)).real {y | ∀ i, y i ∉ S} = _
  rw [measureReal_def,Measure.map_apply (measurable_dysonAiryObservation n E s)
    (measurableSet_void measurable_pi_apply hS),← measureReal_def]
  have he : dysonAiryObservation (n := n) E s ⁻¹' {y | ∀ i, y i ∉ S} =
      {y | dysonCountIn P y = 0} := by
    ext y
    change (∀ i, dysonAiryObservation E s y i ∉ S) ↔ dysonCountIn P y = 0
    rw [dysonCountIn_eq_zero_iff]
    rfl
  rw [he,dysonMotionMeasure_void_eq_regionFredholm hT x hP]
  simp_rw [oneTimeCorrelationIntegral_dysonAiryNormalizedKernel x.val T b E h ell hRight hs,P,s]

theorem integral_choose_dysonAiryNormalizedLaw {n : ℕ} {T : ℝ} (hT : 0 < T)
    (x : strictChamber n) (b E h ell : ℝ) (hRight : ∀ i, x.val i < b)
    (hs : 0 < T/h*ell) {S : Set ℝ} (hS : MeasurableSet S) (k : ℕ) :
    (∫ y, ((dysonCountIn S y).choose k : ℝ)
      ∂(dysonAiryNormalizedLaw hT x E (T/h*ell) : Measure (Fin n → ℝ))) =
        oneTimeCorrelationIntegral (dysonAiryNormalizedKernel x.val T b E h ell) S k /
          (k.factorial:ℝ) := by
  let s := T/h*ell
  let P := (fun y : ℝ => (y-E)/s) ⁻¹' S
  have hP : MeasurableSet P := hS.preimage (show Measurable (fun y : ℝ => (y-E)/s) by fun_prop)
  have hm : Measurable (fun y : Fin n → ℝ => ((dysonCountIn S y).choose k : ℝ)) :=
    (Measurable.of_discrete (f := fun a : ℕ => (a.choose k : ℝ))).comp (measurable_dysonCountIn hS)
  change (∫ y, ((dysonCountIn S y).choose k : ℝ) ∂((dysonMotionMeasure T
    ⟨x.val,x.property.monotone⟩).map (dysonAiryObservation E s))) = _
  rw [integral_map (measurable_dysonAiryObservation n E s).aemeasurable hm.aestronglyMeasurable]
  simp_rw [dysonCountIn_observation S _ E s]
  rw [integral_choose_dysonCountIn_deformed hT x hP,
    oneTimeCorrelationIntegral_dysonAiryNormalizedKernel x.val T b E h ell hRight hs]

end

end AggarwalHuang

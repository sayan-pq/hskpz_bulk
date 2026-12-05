module

public import HalfSpaceKPZ.Polymer.OConnellYorRescaledWick

/-! # Duration compression on the shared diffusive white noise -/

noncomputable section

public section

open Filter MeasureTheory Real
open scoped ENNReal InnerProductSpace

namespace HalfSpaceKPZ.Polymer

/-- Compress duration by α while keeping the raw line index fixed. -/
@[expose] def oyDurationPoint (N : ℕ) (α : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1-√(N:ℝ)*(α-1)*(p.2/α),p.2/α)

theorem measurable_oyDurationPoint (N : ℕ) (α : ℝ) : Measurable (oyDurationPoint N α) := by
  unfold oyDurationPoint
  fun_prop

theorem oyDiffusivePoint_oyDurationPoint (N : ℕ)
    {α : ℝ} (hα : 0 < α) (p : ℝ × ℝ) :
    oyDiffusivePoint N (oyDurationPoint N α p) = ((oyDiffusivePoint N p).1,p.2/α) := by
  apply Prod.ext
  · simp only [oyDiffusivePoint,oyDurationPoint]
    have hR := Real.sq_sqrt (Nat.cast_nonneg N : (0:ℝ) ≤ N)
    field_simp [hα.ne']
    nlinarith only [congrArg (fun v : ℝ ↦ v*(p.2*α-p.2)) hR]
  · rfl

theorem map_volume_oyDurationPoint (N : ℕ) {α : ℝ} (hα : 0 < α) :
    (volume : Measure (ℝ × ℝ)).map (oyDurationPoint N α) = ENNReal.ofReal α • volume := by
  let D (p : ℝ × ℝ) : ℝ × ℝ := (p.1,α⁻¹*p.2)
  let S (p : ℝ × ℝ) : ℝ × ℝ := (p.1+(-√(N:ℝ)*(α-1)*p.2),p.2)
  have hS : MeasurePreserving S volume volume := measurePreserving_spaceShear (by fun_prop)
  have hD : Measurable D := by unfold D; fun_prop
  have hEq : oyDurationPoint N α = S ∘ D := by
    funext p
    simp only [oyDurationPoint,S,D,Function.comp_apply,Prod.mk.injEq]
    constructor <;> ring
  have hMap : (volume : Measure (ℝ × ℝ)).map D = ENNReal.ofReal α • volume := by
    change ((volume : Measure ℝ).prod volume).map (Prod.map id (fun s ↦ α⁻¹*s)) = _
    rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop),Measure.map_id,
      Real.map_volume_mul_left (inv_ne_zero hα.ne'),inv_inv,abs_of_pos hα,Measure.prod_smul_right]
    rfl
  rw [hEq,← Measure.map_map hS.measurable hD,hMap,Measure.map_smul _ hS.measurable.aemeasurable,hS.map_eq]

theorem quasiMeasurePreserving_oyDurationPoint (N : ℕ) {α : ℝ} (hα : 0 < α) :
    QuasiMeasurePreserving (oyDurationPoint N α) volume volume :=
  ⟨(measurable_oyDurationPoint N α).aemeasurable,
    (map_volume_oyDurationPoint N hα).symm ▸ Measure.smul_absolutelyContinuous⟩

theorem memLp_oyDurationNoisePullback (N : ℕ) {α : ℝ} (hα : 0 < α) (f : NoiseTests) :
    MemLp (fun p ↦ (√α)⁻¹ * f (oyDurationPoint N α p)) 2 (volume : Measure (ℝ × ℝ)) := by
  have hm : MeasurePreserving (oyDurationPoint N α) volume (ENNReal.ofReal α • volume) :=
    ⟨measurable_oyDurationPoint N α,map_volume_oyDurationPoint N hα⟩
  exact (((Lp.memLp f).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving hm).const_smul ((√α)⁻¹)

/-- The physical compression reindexes noise tests with the square-root
Jacobian factor. -/
@[expose] def oyDurationNoisePullback (N : ℕ) {α : ℝ} (hα : 0 < α) (f : NoiseTests) : NoiseTests :=
  (memLp_oyDurationNoisePullback N hα f).toLp (fun p ↦ (√α)⁻¹ * f (oyDurationPoint N α p))

theorem coeFn_oyDurationNoisePullback (N : ℕ) {α : ℝ} (hα : 0 < α) (f : NoiseTests) :
    ⇑(oyDurationNoisePullback N hα f) =ᵐ[volume] fun p ↦ (√α)⁻¹ * f (oyDurationPoint N α p) :=
  (memLp_oyDurationNoisePullback N hα f).coeFn_toLp

theorem inner_oyDurationNoisePullback (N : ℕ) {α : ℝ} (hα : 0 < α) (f g : NoiseTests) :
    ⟪oyDurationNoisePullback N hα f,oyDurationNoisePullback N hα g⟫_ℝ = ⟪f,g⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  calc
    _ = ((√α)⁻¹)^2 * (∫ p : ℝ × ℝ, ⟪f (oyDurationPoint N α p),g (oyDurationPoint N α p)⟫_ℝ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [coeFn_oyDurationNoisePullback N hα f,coeFn_oyDurationNoisePullback N hα g]
        with z hf hg
      simp only [Real.inner_apply,hf,hg]
      ring
    _ = _ := by
      have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ⟪f p,g p⟫_ℝ)
          (volume.map (oyDurationPoint N α)) := by
        simp only [Real.inner_apply]
        exact ((Lp.stronglyMeasurable f).measurable.mul
          (Lp.stronglyMeasurable g).measurable).aestronglyMeasurable
      rw [← integral_map (measurable_oyDurationPoint N α).aemeasurable hm,
        map_volume_oyDurationPoint N hα,integral_smul_measure,ENNReal.toReal_ofReal hα.le,smul_eq_mul,
        ← mul_assoc,inv_pow,sq_sqrt hα.le,inv_mul_cancel₀ hα.ne',one_mul]

/-- The duration compression acts linearly and isometrically on physical
noise tests. -/
@[expose] def oyDurationNoiseLinearIsometry (N : ℕ) {α : ℝ} (hα : 0 < α) :
    NoiseTests →ₗᵢ[ℝ] NoiseTests where
  toFun := oyDurationNoisePullback N hα
  map_add' f g := by
    apply Lp.ext
    let hQ := quasiMeasurePreserving_oyDurationPoint N hα
    filter_upwards [coeFn_oyDurationNoisePullback N hα (f+g),coeFn_oyDurationNoisePullback N hα f,
      coeFn_oyDurationNoisePullback N hα g,Lp.coeFn_add (oyDurationNoisePullback N hα f)
        (oyDurationNoisePullback N hα g),hQ.ae_eq_comp (Lp.coeFn_add f g)] with p hA hF hG hB hC
    simp only [Function.comp_apply] at hC
    rw [hA,hB,hC,Pi.add_apply,Pi.add_apply,hF,hG,mul_add]
  map_smul' c f := by
    apply Lp.ext
    let hQ := quasiMeasurePreserving_oyDurationPoint N hα
    filter_upwards [coeFn_oyDurationNoisePullback N hα (c • f),coeFn_oyDurationNoisePullback N hα f,
      Lp.coeFn_smul c (oyDurationNoisePullback N hα f),hQ.ae_eq_comp (Lp.coeFn_smul c f)] with p hA hF hB hC
    simp only [Function.comp_apply] at hC
    change oyDurationNoisePullback N hα (c • f) p = (c • oyDurationNoisePullback N hα f) p
    rw [hA,hB,hC,Pi.smul_apply,Pi.smul_apply,hF,smul_eq_mul,smul_eq_mul]
    ring
  norm_map' f := by
    change ‖oyDurationNoisePullback N hα f‖ = ‖f‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,inner_oyDurationNoisePullback]

/-- Apply duration compression simultaneously to every white-noise
coordinate. -/
@[expose] def oyDurationNoiseReindex (N : ℕ) {α : ℝ} (hα : 0 < α)
    (ω : NoiseTests → ℝ) : NoiseTests → ℝ :=
  fun f ↦ ω (oyDurationNoisePullback N hα f)

theorem measurePreserving_oyDurationNoiseReindex (N : ℕ) {α : ℝ} (hα : 0 < α) :
    MeasurePreserving (oyDurationNoiseReindex N hα) whiteNoiseLaw whiteNoiseLaw :=
  ⟨Measurable.of_eval fun _ ↦ measurable_pi_apply _,
    GaussianField.map_coordinates (id : NoiseTests → NoiseTests) id (oyDurationNoisePullback N hα)
      (inner_oyDurationNoisePullback N hα)⟩

theorem compMeasurePreserving_oyDurationWickExp (N : ℕ) {α : ℝ} (hα : 0 < α) (f : NoiseTests) :
    Lp.compMeasurePreserving (oyDurationNoiseReindex N hα) (measurePreserving_oyDurationNoiseReindex N hα)
      (whiteNoiseWickExpL2 f) = whiteNoiseWickExpL2 (oyDurationNoisePullback N hα f) := by
  let e := oyDurationNoiseReindex N hα
  have he := measurePreserving_oyDurationNoiseReindex N hα
  have hNorm : ‖f‖^2 = ‖oyDurationNoisePullback N hα f‖^2 := by
    rw [← real_inner_self_eq_norm_sq f,← real_inner_self_eq_norm_sq,inner_oyDurationNoisePullback]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (whiteNoiseWickExpL2 f) he,
    he.quasiMeasurePreserving.ae_eq_comp (coeFn_whiteNoiseWickExpL2 f),
    coeFn_whiteNoiseWickExpL2 (oyDurationNoisePullback N hα f),
    he.quasiMeasurePreserving.ae_eq_comp (coeFn_whiteNoiseIntegral f),
    coeFn_whiteNoiseIntegral (oyDurationNoisePullback N hα f)] with ω hA hB hC hD hE
  rw [hA,hB,hC]
  change whiteNoiseIntegral f (e ω) = e ω f at hD
  change exp (whiteNoiseIntegral f (e ω)-‖f‖^2/2) =
    exp (whiteNoiseIntegral (oyDurationNoisePullback N hα f) ω-‖oyDurationNoisePullback N hα f‖^2/2)
  rw [hD,hE,hNorm]
  rfl

end HalfSpaceKPZ.Polymer

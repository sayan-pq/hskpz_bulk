module

public import HalfSpaceKPZ.Probability.WienerSymmetry
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The parabolic white-noise change of variables -/

noncomputable section

public section

open Finset MeasureTheory Real Set
open scoped ENNReal NNReal InnerProductSpace

namespace HalfSpaceKPZ.Polymer

section WeightedL2

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  {e : X → X} (he : Measurable e) {b : ℝ} (hb : 0 < b)
  (hMap : μ.map e = ENNReal.ofReal ((b^2)⁻¹) • μ)

include he hMap in
private theorem weightedPullback_quasiMeasurePreserving : QuasiMeasurePreserving e μ μ :=
  ⟨he.aemeasurable,hMap.symm ▸ Measure.smul_absolutelyContinuous⟩

include he hMap in
private theorem memLp_weightedPullback (f : Lp ℝ 2 μ) : MemLp (fun x ↦ b*f (e x)) 2 μ :=
  (((Lp.memLp f).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving ⟨he,hMap⟩).const_smul b

private def weightedPullback (f : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (memLp_weightedPullback μ he hMap f).toLp (fun x ↦ b*f (e x))

private theorem coeFn_weightedPullback (f : Lp ℝ 2 μ) :
    ⇑(weightedPullback μ he hMap f) =ᵐ[μ] fun x ↦ b*f (e x) :=
  (memLp_weightedPullback μ he hMap f).coeFn_toLp

include hb in
private theorem inner_weightedPullback (f g : Lp ℝ 2 μ) :
    ⟪weightedPullback μ he hMap f,weightedPullback μ he hMap g⟫_ℝ = ⟪f,g⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  calc
    _ = b^2*(∫ x, ⟪f (e x),g (e x)⟫_ℝ ∂μ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [coeFn_weightedPullback μ he hMap f,coeFn_weightedPullback μ he hMap g]
        with x hf hg
      simp only [Real.inner_apply,hf,hg]
      ring
    _ = _ := by
      have hm : AEStronglyMeasurable (fun x ↦ ⟪f x,g x⟫_ℝ) (μ.map e) := by
        simp only [Real.inner_apply]
        exact ((Lp.stronglyMeasurable f).measurable.mul (Lp.stronglyMeasurable g).measurable).aestronglyMeasurable
      rw [← integral_map he.aemeasurable hm,hMap,integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _)),smul_eq_mul,
        ← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hb.ne'),one_mul]

include he hb hMap in
/-- A weighted pullback is an L² isometry when the map multiplies the
control measure by the inverse square of the weight. -/
def gaussianWeightedPullback : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ where
  toFun := weightedPullback μ he hMap
  map_add' f g := by
    apply Lp.ext
    let hQ := weightedPullback_quasiMeasurePreserving μ he hMap
    filter_upwards [coeFn_weightedPullback μ he hMap (f+g),coeFn_weightedPullback μ he hMap f,
      coeFn_weightedPullback μ he hMap g,Lp.coeFn_add (weightedPullback μ he hMap f)
        (weightedPullback μ he hMap g),hQ.ae_eq_comp (Lp.coeFn_add f g)] with x hA hF hG hB hC
    simp only [Function.comp_apply] at hC
    rw [hA,hB,hC,Pi.add_apply,Pi.add_apply,hF,hG,mul_add]
  map_smul' c f := by
    apply Lp.ext
    let hQ := weightedPullback_quasiMeasurePreserving μ he hMap
    filter_upwards [coeFn_weightedPullback μ he hMap (c • f),coeFn_weightedPullback μ he hMap f,
      Lp.coeFn_smul c (weightedPullback μ he hMap f),hQ.ae_eq_comp (Lp.coeFn_smul c f)] with x hA hF hB hC
    simp only [Function.comp_apply] at hC
    change weightedPullback μ he hMap (c • f) x = (c • weightedPullback μ he hMap f) x
    rw [hA,hB,hC,Pi.smul_apply,Pi.smul_apply,hF,smul_eq_mul,smul_eq_mul]
    ring
  norm_map' f := by
    change ‖weightedPullback μ he hMap f‖ = ‖f‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,inner_weightedPullback μ he hb hMap]

theorem coeFn_gaussianWeightedPullback (f : Lp ℝ 2 μ) :
    ⇑(gaussianWeightedPullback μ he hb hMap f) =ᵐ[μ] fun x ↦ b*f (e x) :=
  coeFn_weightedPullback μ he hMap f

end WeightedL2

/-- Scale space by γ and time by γ² in physical coordinates. -/
@[expose] def oyParabolicSpaceTimeScale (γ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (γ*z.1,γ^2*z.2)

/-- The square root of the space-time Jacobian. -/
@[expose] def oyParabolicNoiseWeight (γ : ℝ) : ℝ := γ*√γ

theorem oyParabolicNoiseWeight_pos {γ : ℝ} (hγ : 0 < γ) : 0 < oyParabolicNoiseWeight γ :=
  mul_pos hγ (sqrt_pos.mpr hγ)

theorem measurable_oyParabolicSpaceTimeScale (γ : ℝ) : Measurable (oyParabolicSpaceTimeScale γ) := by
  unfold oyParabolicSpaceTimeScale
  fun_prop

theorem map_volume_oyParabolicSpaceTimeScale {γ : ℝ} (hγ : 0 < γ) :
    (volume : Measure (ℝ × ℝ)).map (oyParabolicSpaceTimeScale γ) =
      ENNReal.ofReal (((oyParabolicNoiseWeight γ)^2)⁻¹) • volume := by
  have hγ₂ : 0 < γ^2 := pow_pos hγ 2
  change ((volume : Measure ℝ).prod volume).map (Prod.map (γ*·) (γ^2*·)) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Real.map_volume_mul_left hγ.ne',Real.map_volume_mul_left hγ₂.ne',
    abs_of_pos (inv_pos.mpr hγ),abs_of_pos (inv_pos.mpr hγ₂),
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hγ.le),← mul_inv]
  have hW : (oyParabolicNoiseWeight γ)^2 = γ*γ^2 := by
    rw [oyParabolicNoiseWeight,mul_pow,sq_sqrt hγ.le]
    ring
  rw [hW]
  rfl

/-- Parabolic scaling is unitary on physical white-noise test functions. -/
def oyParabolicNoiseLinearIsometry {γ : ℝ} (hγ : 0 < γ) : NoiseTests →ₗᵢ[ℝ] NoiseTests :=
  gaussianWeightedPullback volume (measurable_oyParabolicSpaceTimeScale γ) (oyParabolicNoiseWeight_pos hγ)
    (map_volume_oyParabolicSpaceTimeScale hγ)

theorem coeFn_oyParabolicNoiseLinearIsometry {γ : ℝ} (hγ : 0 < γ) (f : NoiseTests) :
    ⇑(oyParabolicNoiseLinearIsometry hγ f) =ᵐ[volume]
      fun p ↦ oyParabolicNoiseWeight γ*f (oyParabolicSpaceTimeScale γ p) :=
  coeFn_gaussianWeightedPullback _ _ _ _ f

/-- Reindex all the canonical noise coordinates by the parabolic isometry. -/
@[expose] def oyParabolicWhiteNoiseReindex {γ : ℝ} (hγ : 0 < γ) (ω : NoiseTests → ℝ) : NoiseTests → ℝ :=
  fun f ↦ ω (oyParabolicNoiseLinearIsometry hγ f)

theorem map_volume_oyParabolicOrderScale (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    (volume : Measure (Fin n → ℝ × ℝ)).map (reindexOrderedPoints (oyParabolicSpaceTimeScale γ) n) =
      ENNReal.ofReal ((((oyParabolicNoiseWeight γ)^n)^2)⁻¹) • volume := by
  let b := oyParabolicNoiseWeight γ
  let c := ENNReal.ofReal ((b^2)⁻¹)
  let μ : Measure (ℝ × ℝ) := volume
  have hMap : μ.map (oyParabolicSpaceTimeScale γ) = c • μ := map_volume_oyParabolicSpaceTimeScale hγ
  have hSig : SigmaFinite (c • μ) := by
    have hC : (↑c.toNNReal:ℝ≥0∞) = c := ENNReal.coe_toNNReal ENNReal.ofReal_ne_top
    rw [← hC]
    exact SMul.sigmaFinite c.toNNReal
  let : SigmaFinite (μ.map (oyParabolicSpaceTimeScale γ)) := hMap ▸ hSig
  change (Measure.pi (fun _ : Fin n ↦ μ)).map
    (fun z i ↦ oyParabolicSpaceTimeScale γ (z i)) = _
  rw [Measure.pi_map_pi (fun _ ↦ (measurable_oyParabolicSpaceTimeScale γ).aemeasurable)]
  simp_rw [hMap]
  have hPi : Measure.pi (fun _ : Fin n ↦ c • μ) = c^n • (volume : Measure (Fin n → ℝ × ℝ)) := by
    let : SigmaFinite (c • μ) := hSig
    apply Measure.pi_eq
    intro s hs
    change (c^n • Measure.pi (fun _ : Fin n ↦ μ)) (univ.pi s) = _
    rw [smul_apply,Measure.pi_pi]
    simp only [smul_apply,smul_eq_mul,prod_mul_distrib,Fin.prod_const]
  rw [hPi]
  have hPow : c^n = ENNReal.ofReal ((b^n)^2)⁻¹ := by
    unfold c
    rw [← ENNReal.ofReal_pow (inv_nonneg.mpr (sq_nonneg b)),inv_pow,pow_right_comm]
  rw [hPow]

theorem quasiMeasurePreserving_oyParabolicOrderScale (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    QuasiMeasurePreserving (reindexOrderedPoints (oyParabolicSpaceTimeScale γ) n) volume volume :=
  weightedPullback_quasiMeasurePreserving volume
    (Measurable.of_eval fun _ ↦ (measurable_oyParabolicSpaceTimeScale γ).comp (measurable_pi_apply _))
    (map_volume_oyParabolicOrderScale n hγ)

/-- The unitary parabolic pullback on ordered (n)-point tests. -/
def oyParabolicOrderedWienerLinearIsometry (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    OrderedWienerTests n →ₗᵢ[ℝ] OrderedWienerTests n := by
  let e := reindexOrderedPoints (oyParabolicSpaceTimeScale γ) n
  have he : Measurable e := Measurable.of_eval fun _ ↦ (measurable_oyParabolicSpaceTimeScale γ).comp
    (measurable_pi_apply _)
  have hMap := map_volume_oyParabolicOrderScale n hγ
  have hQ := weightedPullback_quasiMeasurePreserving volume he hMap
  let T := gaussianWeightedPullback volume he (pow_pos (oyParabolicNoiseWeight_pos hγ) n) hMap
  have hT (f : OrderedWienerTests n) : T f.val ∈ OrderedWienerTests n := by
    have hz := (ae_restrict_iff' (measurableSet_orderedSimplex n).compl).mp
      ((mem_supportedL2_iff volume).mp f.property)
    apply (mem_supportedL2_iff volume).mpr
    apply (ae_restrict_iff' (measurableSet_orderedSimplex n).compl).mpr
    filter_upwards [coeFn_gaussianWeightedPullback _ _ _ _ f.val,hQ.ae hz] with z hF hZ hnot
    have hOut : e z ∉ orderedSimplex n := by
      intro hz'
      apply hnot
      change StrictMono (fun j ↦ γ^2*(z j).2) at hz'
      intro i j hij
      exact (mul_lt_mul_iff_of_pos_left (pow_pos hγ 2)).mp (hz' hij)
    rw [hF,hZ hOut,Pi.zero_apply,mul_zero]
    rfl
  exact { toFun := fun f ↦ ⟨T f.val,hT f⟩
          map_add' := fun f g ↦ Subtype.ext (T.map_add f.val g.val)
          map_smul' := fun c f ↦ Subtype.ext (T.map_smul c f.val)
          norm_map' := fun f ↦ T.norm_map f.val }

theorem coeFn_oyParabolicOrderedWienerLinearIsometry (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (f : OrderedWienerTests n) :
    ⇑(oyParabolicOrderedWienerLinearIsometry n hγ f).val =ᵐ[volume]
      fun z ↦ (oyParabolicNoiseWeight γ)^n*f.val (reindexOrderedPoints (oyParabolicSpaceTimeScale γ) n z) :=
  coeFn_gaussianWeightedPullback _ _ _ _ f.val

private def oyParabolicOrderedIntervals {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (F : OrderedIntervalTests n) : OrderedIntervalTests n where
  lower i := F.lower i/γ^2
  upper i := F.upper i/γ^2
  ordered := by
    intro i j hij
    exact div_le_div_of_nonneg_right (F.ordered hij) (sq_nonneg γ)
  test i := by
    refine ⟨oyParabolicNoiseLinearIsometry hγ (F.test i).val,?_⟩
    let hQ := weightedPullback_quasiMeasurePreserving volume (measurable_oyParabolicSpaceTimeScale γ)
      (map_volume_oyParabolicSpaceTimeScale hγ)
    filter_upwards [coeFn_oyParabolicNoiseLinearIsometry hγ (F.test i).val,hQ.ae (F.test i).property]
      with z hF hz hnot
    have hOut : oyParabolicSpaceTimeScale γ z ∉ F.slab i := by
      intro hIn
      apply hnot
      change F.lower i < γ^2*z.2 ∧ γ^2*z.2 < F.upper i at hIn
      exact ⟨(div_lt_iff₀ (pow_pos hγ 2)).mpr (by simpa only [mul_comm] using hIn.1),
        (lt_div_iff₀ (pow_pos hγ 2)).mpr (by simpa only [mul_comm] using hIn.2)⟩
    rw [hF,hz hOut,mul_zero]

end HalfSpaceKPZ.Polymer

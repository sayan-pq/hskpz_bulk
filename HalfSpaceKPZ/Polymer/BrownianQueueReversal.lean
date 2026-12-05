module

public import HalfSpaceKPZ.Polymer.BrownianDriftEndpointMaximum
public import HalfSpaceKPZ.Polymer.BrownianQueueStationary
import HalfSpaceKPZ.Polymer.GeometricRSKAnchorDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # A one-window stationary Brownian queue reversal -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Matrix

namespace HalfSpaceKPZ.Polymer

/-- The clock data are initial workload, terminal height of the negative
net input, and maximum of the negative net input. -/
abbrev BrownianQueueWindow := ℝ × ℝ × ℝ

/-- Time reversal of the Brownian queue's workload, driving increment,
and running maximum over one window. -/
@[expose] def brownianQueueWindowReverse (x : BrownianQueueWindow) : BrownianQueueWindow :=
  let L := max 0 (x.2.2-x.1)
  (x.1-x.2.1+L,2*L-x.2.1,x.2.2-x.2.1+L)

theorem measurable_brownianQueueWindowReverse : Measurable brownianQueueWindowReverse := by
  unfold brownianQueueWindowReverse
  fun_prop

theorem brownianQueueWindowReverse_involutive : Function.Involutive brownianQueueWindowReverse := by
  intro x
  have h : (brownianQueueWindowReverse x).2.2-(brownianQueueWindowReverse x).1 = x.2.2-x.1 := by
    unfold brownianQueueWindowReverse
    ring
  apply Prod.ext
  · change _ - _ + max 0 ((brownianQueueWindowReverse x).2.2-(brownianQueueWindowReverse x).1) = _
    rw [h]
    unfold brownianQueueWindowReverse
    ring
  · apply Prod.ext <;>
      simp only [brownianQueueWindowReverse,show x.2.2-x.2.1+max 0 (x.2.2-x.1) -
        (x.1-x.2.1+max 0 (x.2.2-x.1)) = x.2.2-x.1 by ring] <;> ring

private def queueWindowChart : (Fin 3 → ℝ) ≃ᵐ BrownianQueueWindow :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)))

private theorem queueWindowChart_apply (x : Fin 3 → ℝ) : queueWindowChart x = (x 0,x 1,x 2) := rfl

private theorem measurePreserving_queueWindowChart : MeasurePreserving queueWindowChart volume volume := by
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ (volume : Measure ℝ)))).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ (volume : Measure ℝ)) 0)

private def queueWindowReversalMatrix (reflected : Bool) : Matrix (Fin 3) (Fin 3) ℝ :=
  if reflected then !![0,-1,1; -2,-1,2; -1,-1,2] else !![1,-1,0; 0,-1,0; 0,-1,1]

private theorem det_queueWindowReversalMatrix (reflected : Bool) :
    (queueWindowReversalMatrix reflected).det = -1 := by
  cases reflected <;> norm_num [queueWindowReversalMatrix,Matrix.det_fin_three]

private def queueWindowLinearReverse (reflected : Bool) (x : BrownianQueueWindow) : BrownianQueueWindow :=
  queueWindowChart ((queueWindowReversalMatrix reflected).mulVecLin (queueWindowChart.symm x))

private theorem queueWindowLinearReverse_false (x : BrownianQueueWindow) :
    queueWindowLinearReverse false x = (x.1-x.2.1,-x.2.1,x.2.2-x.2.1) := by
  obtain ⟨v,rfl⟩ := queueWindowChart.surjective x
  unfold queueWindowLinearReverse
  rw [queueWindowChart.symm_apply_apply,queueWindowChart_apply,queueWindowChart_apply]
  simp [queueWindowReversalMatrix,Matrix.mulVec,Matrix.vecHead,Matrix.vecTail,sub_eq_add_neg]
  ring

private theorem queueWindowLinearReverse_true (x : BrownianQueueWindow) :
    queueWindowLinearReverse true x = (x.2.2-x.2.1,2*x.2.2-2*x.1-x.2.1,2*x.2.2-x.1-x.2.1) := by
  obtain ⟨v,rfl⟩ := queueWindowChart.surjective x
  unfold queueWindowLinearReverse
  rw [queueWindowChart.symm_apply_apply,queueWindowChart_apply,queueWindowChart_apply]
  simp [queueWindowReversalMatrix,Matrix.mulVec,Matrix.vecHead,Matrix.vecTail]
  ring_nf
  simp

private theorem measurePreserving_queueWindowLinearReverse (reflected : Bool) :
    MeasurePreserving (queueWindowLinearReverse reflected) volume volume := by
  have hA : MeasurePreserving (queueWindowReversalMatrix reflected).mulVecLin volume volume := by
    refine ⟨(queueWindowReversalMatrix reflected).mulVecLin.continuous_of_finiteDimensional.measurable,?_⟩
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [det_queueWindowReversalMatrix]; norm_num),
      det_queueWindowReversalMatrix]
    simp
  exact measurePreserving_queueWindowChart.comp (hA.comp (measurePreserving_queueWindowChart.symm _))

private theorem measurePreserving_brownianQueueWindowReverse :
    MeasurePreserving brownianQueueWindowReverse volume volume := by
  let B : Set BrownianQueueWindow := {x | x.2.2 ≤ x.1}
  have mB : MeasurableSet B := measurableSet_le (measurable_snd.comp measurable_snd) measurable_fst
  have h0 := measurePreserving_queueWindowLinearReverse false
  have h1 := measurePreserving_queueWindowLinearReverse true
  have h0B (x : BrownianQueueWindow) : queueWindowLinearReverse false x ∈ B ↔ x ∈ B := by
    rw [queueWindowLinearReverse_false]
    change x.2.2-x.2.1 ≤ x.1-x.2.1 ↔ x.2.2 ≤ x.1
    exact sub_le_sub_iff_right _
  have h1B (x : BrownianQueueWindow) : queueWindowLinearReverse true x ∈ B ↔ x ∈ B := by
    rw [queueWindowLinearReverse_true]
    change 2*x.2.2-x.1-x.2.1 ≤ x.2.2-x.2.1 ↔ x.2.2 ≤ x.1
    constructor <;> intro h <;> linarith
  have hCases (x : BrownianQueueWindow) :
      brownianQueueWindowReverse x = if x ∈ B then queueWindowLinearReverse false x
                                    else queueWindowLinearReverse true x := by
    by_cases hx : x ∈ B
    · have hx' : x.2.2 ≤ x.1 := hx
      simp only [ite_eq_left hx,brownianQueueWindowReverse,queueWindowLinearReverse_false,
        max_eq_left (sub_nonpos.mpr hx'),add_zero,mul_zero,zero_sub]
    · have hx' : ¬x.2.2 ≤ x.1 := hx
      simp only [ite_eq_right hx,brownianQueueWindowReverse,queueWindowLinearReverse_true,
        max_eq_right (sub_nonneg.mpr (le_of_not_ge hx'))]
      apply Prod.ext
      · dsimp; ring
      · apply Prod.ext <;> dsimp <;> ring
  refine ⟨measurable_brownianQueueWindowReverse,?_⟩
  ext1 s hs
  rw [Measure.map_apply measurable_brownianQueueWindowReverse hs]
  have hSplit : brownianQueueWindowReverse ⁻¹' s =
      (queueWindowLinearReverse false ⁻¹' (s ∩ B)) ∪ (queueWindowLinearReverse true ⁻¹' (s ∩ Bᶜ)) := by
    ext x
    simp only [mem_preimage,hCases,mem_union,mem_inter_iff,mem_compl_iff,h0B,h1B]
    by_cases hx : x ∈ B <;> simp [hx]
  have hDisj : Disjoint (queueWindowLinearReverse false ⁻¹' (s ∩ B))
      (queueWindowLinearReverse true ⁻¹' (s ∩ Bᶜ)) := by
    refine Set.disjoint_left.mpr fun x h j ↦ ?_
    exact (h1B x).not.mp j.2 ((h0B x).mp h.2)
  have hSplit' : s ∩ B ∪ s ∩ Bᶜ = s := by
    rw [← inter_union_distrib_left,union_compl_self,inter_univ]
  rw [hSplit,measure_union hDisj ((hs.inter mB.compl).preimage h1.measurable),
    h0.measure_preimage (hs.inter mB).nullMeasurableSet,h1.measure_preimage (hs.inter mB.compl).nullMeasurableSet,
    ← measure_union _ (hs.inter mB.compl),hSplit']
  exact Set.disjoint_left.mpr fun _ h j ↦ j.2 h.2

private def queueWindowDensity (b : ℝ) (T : ℝ≥0) (x : BrownianQueueWindow) : ℝ≥0∞ :=
  exponentialPDF (2*b) x.1 * (ENNReal.ofReal (brownianEndpointMaximumDensity T x.2) *
    brownianEndpointDriftLikelihood b T x.2.1)

private theorem measurable_queueExponentialPDF (b : ℝ) : Measurable (exponentialPDF (2*b)) :=
  (measurable_exponentialPDFReal (2*b)).ennreal_ofReal

private theorem measurable_queueEndpointDensity (b : ℝ) (T : ℝ≥0) :
    Measurable (fun z : ℝ × ℝ ↦ ENNReal.ofReal (brownianEndpointMaximumDensity T z) *
      brownianEndpointDriftLikelihood b T z.1) := by
  have h : Measurable (brownianEndpointMaximumDensity T) := by
    unfold brownianEndpointMaximumDensity
    apply Measurable.ite (measurableSet_lt (measurable_const.max measurable_fst) measurable_snd) _ measurable_const
    simp only [heatKernel_apply]
    fun_prop
  exact h.ennreal_ofReal.mul ((measurable_brownianEndpointDriftLikelihood b T).comp measurable_fst)

private theorem measurable_queueWindowDensity (b : ℝ) (T : ℝ≥0) : Measurable (queueWindowDensity b T) :=
  ((measurable_queueExponentialPDF b).comp measurable_fst).mul
    ((measurable_queueEndpointDensity b T).comp measurable_snd)

private theorem queueWindowReverse_mem_support (x : BrownianQueueWindow) :
    (0 < (brownianQueueWindowReverse x).1 ∧ max 0 (brownianQueueWindowReverse x).2.1 <
      (brownianQueueWindowReverse x).2.2) ↔ (0 < x.1 ∧ max 0 x.2.1 < x.2.2) := by
  have hForward (z : BrownianQueueWindow) (hz : 0 < z.1 ∧ max 0 z.2.1 < z.2.2) :
      0 < (brownianQueueWindowReverse z).1 ∧
        max 0 (brownianQueueWindowReverse z).2.1 < (brownianQueueWindowReverse z).2.2 := by
    rcases hz with ⟨hq,hm⟩
    rw [max_lt_iff] at hm ⊢
    unfold brownianQueueWindowReverse
    by_cases h : z.2.2 ≤ z.1
    · simp only [max_eq_left (sub_nonpos.mpr h)]
      exact ⟨by linarith [hm.2],by linarith [hm.2],by linarith [hm.1]⟩
    · simp only [max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
      exact ⟨by linarith [hm.2],by linarith [hm.2],by linarith [hq]⟩
  exact ⟨fun hx ↦ by simpa only [brownianQueueWindowReverse_involutive x] using hForward _ hx,hForward x⟩

private theorem queueWindowDensity_reverse {b : ℝ} (hb : 0 < b) (T : ℝ≥0) (x : BrownianQueueWindow)
    (hX : x.1 ≠ 0) (hY : (brownianQueueWindowReverse x).1 ≠ 0) :
    queueWindowDensity b T (brownianQueueWindowReverse x) = queueWindowDensity b T x := by
  have hCore : 2*(brownianQueueWindowReverse x).2.2-(brownianQueueWindowReverse x).2.1 =
      2*x.2.2-x.2.1 := by unfold brownianQueueWindowReverse; ring
  have hExp : -(2*b*(brownianQueueWindowReverse x).1) +
       (b*(brownianQueueWindowReverse x).2.1-b^2*(T:ℝ)/2) =
       -(2*b*x.1)+(b*x.2.1-b^2*(T:ℝ)/2) := by unfold brownianQueueWindowReverse; ring
  let good (z : BrownianQueueWindow) := 0 < z.1 ∧ max 0 z.2.1 < z.2.2
  by_cases hx : good x
  · have hy : good (brownianQueueWindowReverse x) := (queueWindowReverse_mem_support x).2 hx
    simp only [queueWindowDensity,brownianEndpointMaximumDensity,hx.2,hy.2,ite_true,
      exponentialPDF_of_nonneg hx.1.le,exponentialPDF_of_nonneg hy.1.le,brownianEndpointDriftLikelihood,hCore]
    have hMul (a c : ℝ) (D : ℝ≥0∞) :
        ENNReal.ofReal (2*b*Real.exp a)*(D*ENNReal.ofReal (Real.exp c)) =
          D*ENNReal.ofReal (2*b*Real.exp (a+c)) := by
      rw [mul_left_comm,← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*b*Real.exp a),Real.exp_add,mul_assoc]
    simp only [hMul,hExp]
  · have hy : ¬ good (brownianQueueWindowReverse x) := (queueWindowReverse_mem_support x).not.mpr hx
    have hZero (z : BrownianQueueWindow) (hz : ¬ good z) (hN : z.1 ≠ 0) : queueWindowDensity b T z = 0 := by
      by_cases hq : 0 < z.1
      · have hm : ¬ max 0 z.2.1 < z.2.2 := fun h ↦ hz ⟨hq,h⟩
        simp [queueWindowDensity,brownianEndpointMaximumDensity,hm]
      · simp [queueWindowDensity,exponentialPDF_of_neg (lt_of_le_of_ne (le_of_not_gt hq) hN)]
    rw [hZero _ hy hY,hZero _ hx hX]

/-- The full one-window data of the stationary queue have the exact
same law when the Brownian input and reflected path are reversed. -/
theorem map_brownianQueueWindowReverse_eq {b : ℝ} (hb : 0 < b) {T : ℝ≥0} (hT : 0 < T) :
    let μ := (expMeasure (2*b)).prod
      (brownianPathLaw.map fun p ↦ ((addBrownianLinearDrift b p) T,
        brownianRunningMaximum T (addBrownianLinearDrift b p)))
    μ.map brownianQueueWindowReverse = μ := by
  dsimp only
  rw [map_brownianDriftEndpoint_runningMaximum_eq_density hT b]
  have hExp : expMeasure (2*b) = volume.withDensity (exponentialPDF (2*b)) := rfl
  rw [hExp,prod_withDensity (measurable_queueExponentialPDF b) (measurable_queueEndpointDensity b T)]
  change (volume.withDensity (queueWindowDensity b T)).map brownianQueueWindowReverse = _
  have hNoZero : ∀ᵐ x : BrownianQueueWindow ∂volume, x.1 ≠ 0 := by
    have h : ∀ᵐ q : ℝ ∂volume, q ≠ 0 := by
      rw [ae_iff]
      simp
    exact Measure.quasiMeasurePreserving_fst.ae h
  have hMap := measurePreserving_brownianQueueWindowReverse
  have hA : queueWindowDensity b T =ᵐ[volume] queueWindowDensity b T ∘ brownianQueueWindowReverse := by
    filter_upwards [hNoZero,hMap.quasiMeasurePreserving.ae hNoZero] with x hX hY
    exact (queueWindowDensity_reverse hb T x hX hY).symm
  rw [show (volume.withDensity (queueWindowDensity b T)).map brownianQueueWindowReverse =
      (volume.withDensity (queueWindowDensity b T ∘ brownianQueueWindowReverse)).map brownianQueueWindowReverse from
    congrArg (Measure.map brownianQueueWindowReverse) (withDensity_congr_ae hA)]
  exact map_withDensity_of_comp hMap _ (measurable_queueWindowDensity b T)

/-- With an independent stationary incoming workload, the outgoing
workload and the reflected net increment are again independent, with
their original exponential and Gaussian laws. -/
theorem map_brownianQueueStep_eq_prod {b : ℝ} (hb : 0 < b) {T : ℝ≥0} (hT : 0 < T) :
    ((expMeasure (2*b)).prod brownianPathLaw).map (fun x : ℝ × C(ℝ≥0,ℝ) ↦
      let p := addBrownianLinearDrift b x.2
      let L := max 0 (brownianRunningMaximum T p-x.1)
      (x.1-p T+L,2*L-p T)) = (expMeasure (2*b)).prod (gaussianReal (b*(T:ℝ)) T) := by
  let E (p : C(ℝ≥0,ℝ)) := ((addBrownianLinearDrift b p) T,
    brownianRunningMaximum T (addBrownianLinearDrift b p))
  let S := Prod.map (id : ℝ → ℝ) E
  let J (x : BrownianQueueWindow) := (x.1,x.2.1)
  have mE : Measurable E := ((ContinuousMap.measurable_eval T).comp (measurable_addBrownianLinearDrift b)).prodMk
    ((measurable_brownianRunningMaximum T).comp (measurable_addBrownianLinearDrift b))
  have mS : Measurable S := measurable_id.prodMap mE
  have mJ : Measurable J := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  change (((expMeasure (2*b)).prod brownianPathLaw).map ((J ∘ brownianQueueWindowReverse) ∘ S)) = _
  rw [← Measure.map_map (mJ.comp measurable_brownianQueueWindowReverse) mS]
  unfold S
  rw [← Measure.map_prod_map _ _ measurable_id mE,Measure.map_id,
    ← Measure.map_map mJ measurable_brownianQueueWindowReverse]
  have hR := map_brownianQueueWindowReverse_eq hb hT
  change (((expMeasure (2*b)).prod (brownianPathLaw.map E)).map brownianQueueWindowReverse) = _ at hR
  rw [hR]
  have hJ : J = Prod.map (id : ℝ → ℝ) (Prod.fst : ℝ × ℝ → ℝ) := rfl
  rw [hJ,← Measure.map_prod_map _ _ measurable_id measurable_fst,Measure.map_id,
    Measure.map_map measurable_fst mE]
  have he : Prod.fst ∘ E = (fun y : ℝ ↦ y+b*(T:ℝ)) ∘ (fun p : C(ℝ≥0,ℝ) ↦ p T) := rfl
  have mA : Measurable (fun y : ℝ ↦ y+b*(T:ℝ)) := measurable_id.add_const _
  rw [he,← Measure.map_map mA (ContinuousMap.measurable_eval T),
    (isBrownianReal_eval_brownianPathLaw.hasLaw_eval T).map_eq,gaussianReal_map_add_const,zero_add]

end HalfSpaceKPZ.Polymer

module

public import HalfSpaceKPZ.Polymer.BrownianMelonDysonLaw
public import HalfSpaceKPZ.Probability.BrownianDrift

/-! # Brownian oscillations on one time slab -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem measure_gaussianReal_zero_Ici_le {T : ℝ≥0} (hT : 0 < T) {w : ℝ} (hw : 0 ≤ w) :
    gaussianReal 0 T (Ici w) ≤ ENNReal.ofReal (exp (-w^2/(2*(T:ℝ)))) := by
  let u := w/(T:ℝ)
  have hTp := NNReal.coe_pos.mpr hT
  have hInt : Integrable (fun z : ℝ ↦ exp (u*z)) (gaussianReal 0 T) := by
    exact integrable_exp_mul_gaussianReal u
  have hh := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 T) (X := id) w
    (div_nonneg hw hTp.le) hInt
  rw [mgf_id_gaussianReal] at hh
  change (gaussianReal 0 T).real (Ici w) ≤ _ at hh
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  refine hh.trans_eq ?_
  rw [← exp_add]
  congr 1
  field_simp
  ring

/-- Reflection and the centered Gaussian tail bound the Brownian sup norm
on an interval. The reflection formula is used on a slightly larger interval
so that the estimate includes the right endpoint. -/
theorem measure_brownianPathLaw_slab_sup_le {T : ℝ≥0} (hT : 0 < T) {w : ℝ} (hw : 0 < w) :
    brownianPathLaw {p | ∃ s ≤ T, w < |p s|} ≤
      4*ENNReal.ofReal (exp (-w^2/(4*(T:ℝ)))) := by
  have hD : T < 2*T := by
    rw [two_mul]
    exact lt_add_of_pos_right _ hT
  let U := brownianDriftCrossingBefore w 0 (2*T)
  have mU : MeasurableSet U := by
    rw [show U = ⋃ s : Iio ((2:ℝ≥0)*T), {p : C(ℝ≥0,ℝ) | w < p s.val} by
      ext p
      simp only [U,brownianDriftCrossingBefore,zero_mul,sub_zero,mem_ofPred_eq,mem_iUnion]
      exact ⟨fun ⟨s,hs,h⟩ ↦ ⟨⟨s,hs⟩,h⟩,fun ⟨s,h⟩ ↦ ⟨s,s.property,h⟩⟩]
    exact (isOpen_iUnion fun (s : Iio ((2:ℝ≥0)*T)) ↦ isOpen_lt continuous_const
      (continuous_id.eval_const s.val)).measurableSet
  have hU : brownianPathLaw U ≤ 2*ENNReal.ofReal (exp (-w^2/(4*(T:ℝ)))) := by
    rw [show U = brownianDriftCrossingBefore w 0 (2*T) from rfl,
      measure_brownianDriftCrossingBefore w 0 hw (hT.trans hD)]
    simp only [neg_zero,zero_mul,mul_zero,exp_zero,ENNReal.ofReal_one,one_mul]
    have h := measure_gaussianReal_zero_Ici_le (hT.trans hD) hw.le
    rw [NNReal.coe_mul,NNReal.coe_ofNat,show (2:ℝ)*(2*(T:ℝ)) = 4*(T:ℝ) by ring] at h
    exact (add_le_add h ((measure_mono Ioi_subset_Ici_self).trans h)).trans_eq (by rw [two_mul])
  let N := (fun p : C(ℝ≥0,ℝ) ↦ -p) ⁻¹' U
  have hN : brownianPathLaw N = brownianPathLaw U := by
    rw [← Measure.map_apply measurePreserving_neg_brownianPath.measurable mU,
      measurePreserving_neg_brownianPath.map_eq]
  refine (measure_mono (t := U ∪ N) ?_).trans ((measure_union_le _ _).trans ?_)
  · rintro p ⟨s,hs,h⟩
    rw [lt_abs] at h
    rcases h with h|h
    · exact Or.inl ⟨s,hs.trans_lt hD,by simpa using h⟩
    · exact Or.inr ⟨s,hs.trans_lt hD,by simpa using h⟩
  · rw [hN]
    exact (add_le_add hU hU).trans_eq (by rw [← add_mul]; norm_num)

theorem isOpen_brownianDriverSlabBad (i : ℕ) (a T : ℝ≥0) (w : ℝ) :
    IsOpen {p : ℕ → C(ℝ≥0,ℝ) | ∃ s ≤ T, w < |p i (a+s)-p i a|} := by
  rw [show {p : ℕ → C(ℝ≥0,ℝ) | ∃ s ≤ T, w < |p i (a+s)-p i a|} =
      ⋃ s : Iic T, {p : ℕ → C(ℝ≥0,ℝ) | w < |p i (a+s.val)-p i a|} by
    ext p; simp only [mem_ofPred_eq,mem_iUnion]
    exact ⟨fun ⟨s,hs,h⟩ ↦ ⟨⟨s,hs⟩,h⟩,fun ⟨s,h⟩ ↦ ⟨s,s.property,h⟩⟩]
  exact isOpen_iUnion fun s ↦ isOpen_lt continuous_const
    ((((continuous_apply i).eval_const _).sub ((continuous_apply i).eval_const _)).abs)

theorem measure_brownianDriverSlabBad_le (i : ℕ) (a : ℝ≥0) {T : ℝ≥0} (hT : 0 < T)
    {w : ℝ} (hw : 0 < w) :
    brownianMelonDriverLaw {p | ∃ s ≤ T, w < |p i (a+s)-p i a|} ≤
      4*ENNReal.ofReal (exp (-w^2/(4*(T:ℝ)))) := by
  let E : Set C(ℝ≥0,ℝ) := {p | ∃ s ≤ T, w < |p s|}
  have mE : MeasurableSet E := by
    rw [show E = ⋃ s : Iic T, {p : C(ℝ≥0,ℝ) | w < |p s.val|} by
      ext p; simp only [E,mem_ofPred_eq,mem_iUnion]
      exact ⟨fun ⟨s,hs,h⟩ ↦ ⟨⟨s,hs⟩,h⟩,fun ⟨s,h⟩ ↦ ⟨s,s.property,h⟩⟩]
    exact (isOpen_iUnion fun s ↦ isOpen_lt continuous_const ((continuous_id.eval_const _).abs)).measurableSet
  have h := (hasLaw_shiftedBrownianPath a).comp
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ brownianPathLaw) i).hasLaw
  change brownianMelonDriverLaw ((shiftedBrownianPath a ∘ fun p ↦ p i) ⁻¹' E) ≤ _
  rw [← Measure.map_apply ((measurable_shiftedBrownianPath a).comp (measurable_pi_apply i)) mE]
  change ((Measure.infinitePi (fun _ : ℕ ↦ brownianPathLaw)).map (shiftedBrownianPath a ∘ Function.eval i)) E ≤ _
  rw [h.map_eq]
  exact measure_brownianPathLaw_slab_sup_le hT hw

end HalfSpaceKPZ.Polymer
